// Coalescing and specialization share a context and recurse into each other:
// parents need specialized child types before resolving their own type.
// See `src/ccl/design/type-inference.md`, "Coalescing in two passes".

use crate::ccl::Label;
use crate::ccl::infer::solver::Solver;

use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

use crate::ccl::ccl_utils::{PredMemo, canonical_cast_types};
use crate::ccl::expr::CallObligation;
use crate::ccl::infer::InferError;
use crate::ccl::infer::emit::read_through;
use crate::ccl::infer::solver::barrier::EdgeReport;
use crate::ccl::infer::solver::coalesce::FailedPosition;
use crate::ccl::infer::solver::traits::{
    Answer, Assoc, Implementation, InstanceBody, InstanceHead, InstanceTable, OperatorCall,
    Signature, TraitInstance, function_over, replace_params,
};
use crate::ccl::infer::solver::{
    CoalesceError, ConstrainCache, FreshenCache, FreshenLevel, SpecKey, coalesce_compact,
    compact_type, compact_type_polarity_only, constrain_subtype, constrain_subtype_in,
    freshen_above, simplify_type, spec_key,
};
use crate::ccl::infer_var::InferVarId;
use crate::ccl::provenance::NodeId;
use crate::ccl::scope::{Binders, ScopedItem, for_each_scoped_item};
use crate::ccl::symbolic::symbolic;
use crate::ccl::ty::{TraitRequirement, TypeParamId};
use crate::ccl::{
    BindingTransparency, Expr, Level, Name, Pattern, Type, TypedBinding, TypedExprNode,
};

use super::context::{
    ReplayBody, ReplayUnavailable, RetainedEmission, RetainedScope, SpecializationBindings,
    should_generalize,
};
use super::{EmissionCheckpoint, LocatedInferError, map_coalesce_err, map_constrain_err};
use crate::ccl::Duplicate;
use crate::ccl::infer::solver::scheme::{InstanceCopy, InstantiationSite, SpecializationScope};

/// Push `new_err` onto `errors`, blamed on `blame`, dropping a repeat of an
/// [`InferError::OpaqueEscape`] or an [`InferError::NoJoinOverBinder`].
///
/// An `OpaqueEscape` naming the same binders as an existing one is dropped: each
/// specialization of a function copies its barrier variable, and every copy reports it. A
/// `NoJoinOverBinder` equal to an existing one is the same contribution met again. A
/// failure to resolve a node's type is pushed by [`CoalesceCtx::push_read_error`], which
/// drops the nodes that only carry a defect already reported.
fn push_coalesce_err(errors: &mut Vec<LocatedInferError>, new_err: InferError, blame: NodeId) {
    // An instance binds its own copy of each opaque binder its definition binds, so the copies
    // of one binder escaping are one defect at one site: the same blamed node, the binders
    // spelled alike.
    fn spelled(names: &[Name]) -> Vec<&str> {
        names.iter().map(Name::base).collect()
    }
    if let InferError::OpaqueEscape { names, .. } = &new_err
        && errors.iter().any(|e| {
            e.node_id == blame
                && matches!(&e.error, InferError::OpaqueEscape { names: seen, .. }
                    if spelled(seen) == spelled(names))
        })
    {
        return;
    }
    if let InferError::NoJoinOverBinder { .. } = &new_err
        && errors.iter().any(|e| e.error == new_err)
    {
        return;
    }
    errors.push(LocatedInferError::new(new_err, blame));
}

/// State for coalescing and in-walk specialization.
///
/// A generalized use specializes before its parent reads the resolved result.
/// The scope holds definition-site frames and shadow markers; the predicate memo
/// preserves sharing under the walk's rewrite conditions.
///
/// The walk runs twice over the tree ([`Pass`]): once to pin and specialize, recording on the
/// graph, and once to stamp every node from the graph that leaves. See
/// `src/ccl/design/type-inference.md`, "Coalescing in two passes".
pub(super) struct CoalesceCtx {
    /// Which of the two passes over the tree is running ([`Pass`]).
    pass: Pass,
    /// What the write pass decided, which the stamp pass carries out ([`Plan`]).
    plan: Plan,
    /// The errors the write pass raised, by the node raising them, which the stamp pass reports
    /// when it reaches that node, so they stand among the stamp pass's errors where a single walk
    /// raised them.
    replay: HashMap<NodeId, Vec<LocatedInferError>>,
    /// The predicates the write pass has walked, by allocation: a predicate shared by several
    /// types is one term, whose uses are specialized once.
    walked_predicates:
        HashMap<(*const crate::ccl::ty::HeldTerm, Vec<Name>), Rc<crate::ccl::ty::HeldTerm>>,
    /// The program's trait instances: the module a run's instances come from, an instance
    /// function's specialization arguments, and the associated types an instance states.
    instances: Rc<InstanceTable>,
    /// The bindings declared instances' functions are lowered to, which a call in their own
    /// specializations may reach ([`specialize_use`]).
    instance_functions: std::collections::HashSet<Name>,
    /// The walk's lexical scope: one [`ScopeEntry::Generalized`] frame per
    /// in-scope generalized `let`, plus a [`ScopeEntry::Shadow`] marker per
    /// other binder so an inner binder hides an outer generalized binding of
    /// the same name (the same shadowing discipline emission's `ScopeStack`
    /// applies).
    scope: Vec<ScopeEntry>,
    /// The term binders in scope, at the types a refinement query assumes of them: what a
    /// membership this walk decides reads ([`decide_memberships`]).
    binders: crate::ccl::infer::solver::smt::BinderScope,
    /// The generalized bindings emission bound at their exact annotation
    /// ([`LetScheme::Generalized`](super::typing::LetScheme::Generalized)), whose
    /// specializations [`specialize_use`] pins one way.
    bound_at_annotation: std::collections::HashSet<Name>,
    /// The scope each generalized binding's definition stands in, as emission recorded it.
    definition_telescopes: HashMap<Name, crate::ccl::infer_var::Telescope>,
    replay_bodies: HashMap<Name, ReplayBody>,
    replay_scopes: Vec<RetainedScope>,
    /// Errors raised by the walk, each paired with the node whose rule raised it.
    /// Coalesce accumulates — it visits every node and collects what it finds —
    /// so the blame is per error, stamped at the raise site from
    /// [`current_node`](Self::current_node).
    errors: Vec<LocatedInferError>,
    /// Enclosing lambda-parameter names; see [`CoalesceCtx::is_lambda_param`].
    lambda_params: Vec<Name>,
    /// Pass-scoped predicate-rewrite memo: keeps every refinement occurrence
    /// that entered the coalesce walk sharing one predicate `Rc` sharing a
    /// single coalesced `Rc` on the way out, instead of splitting into one
    /// independently-coalesced copy per node. See [`PredMemo`].
    pred_memo: PredMemo<Vec<(Name, NodeId)>>,
    /// The type lets around a held term and their checked definition nodes. They key
    /// [`Self::pred_memo`]: the same term can read different definitions in different scopes.
    let_shadows: Vec<(Name, NodeId)>,
    /// Each generalized `let` the walk met, its binder to its node
    /// ([`specialize_generic_type_lets`]).
    generalized_lets: HashMap<Name, NodeId>,
    /// Each specialization spliced into the tree, by its plan index, with its binder and a copy
    /// of its definition, for the types holding the generalized definition
    /// ([`specialize_generic_type_lets`]).
    spliced: HashMap<usize, (Name, Rc<crate::ccl::ty::HeldTerm>)>,
    /// The coalesced held terms of each origin ([`crate::ccl::ty::HeldOrigin`]): copies of one
    /// held term made apart coalesce apart, and one equal to a term already here takes its
    /// allocation instead (`src/ccl/design/type-inference.md`, "Copies of one held term share
    /// after coalesce").
    coalesced_by_origin: HashMap<crate::ccl::ty::HeldOrigin, crate::ccl::ccl_utils::SharedTerms>,
    /// The node whose coalesce rule is running, maintained by
    /// [`coalesce_node`] on both exit paths. The same discipline `emit_node` and
    /// `check_node` use; seeded with the tree's root at construction.
    current_node: NodeId,
    /// For each node whose type failed to resolve, the inference variables that type
    /// reached ([`push_type_error`](Self::push_type_error)): whether the failure carries
    /// a failed use's instantiation ([`SpecializeFrame::failed_uses`]). A bound is
    /// recorded on one side of an edge, so the two are related when either reaches the
    /// other's variables.
    failed_type_vars: HashMap<NodeId, std::collections::HashSet<InferVarId>>,
    /// For each node a failure to resolve a type was reported at, each failing position and
    /// the message reporting it ([`push_read_error`](Self::push_read_error)).
    reported_at: HashMap<NodeId, Vec<(FailedPosition, InferError)>>,
    /// For each error a walk of a discarded definition kept, the node of the source tree
    /// it was raised at ([`source_node`](Self::source_node)).
    discarded_sources: HashMap<NodeId, NodeId>,
    /// Each definition the stamp pass checked alone ([`typecheck_discarded_definition`]), as
    /// that walk resolved it. The tree a run hands back holds only the definitions' clones, so
    /// the place checks read these beside it ([`super::check_places`]).
    checked_alone: Vec<Expr>,
    /// Whether a **discarded** subtree is being walked — a dead generalized
    /// definition, resolved for its diagnostics and then dropped
    /// ([`typecheck_discarded_definition`]).
    ///
    /// A specialization minted while this holds serves a use that is about to be
    /// dropped, so it is registered — the memo is what stops the walk re-cloning —
    /// but marked unreferenced ([`Specialization::referenced`]) unless its own
    /// frame is being dropped too ([`SpecializeFrame::inside_discarded`]).
    ///
    /// Deliberately *not* a `scope` depth. A depth answers "is this frame outside
    /// the discarded subtree" only while the stack grows monotonically, and
    /// [`specialize_use`] truncates it (`split_off(frame_idx)`) for the re-entrant
    /// clone walk: frames the clone's own body pushes then land at indices below
    /// the mark and read as surviving, though they die with the clone. Asking each
    /// frame what it is, at the moment it is created, is immune to that.
    discarding: bool,
    /// The specializations whose clones the walk is inside, outermost first: each
    /// one's use and the map from its clone's nodes to the definition's. A held
    /// error records them, so an error a use causes inside a clone is reported at the
    /// use that clone serves ([`coalesce_generalized_let`]).
    specializing: Vec<ActiveSpecialization>,
    /// The monomorphic `let`s whose right-hand sides the walk is inside: with
    /// [`specializing`](Self::specializing)'s, the definitions a trait function's call
    /// cannot be answered by, since a definition does not reach itself
    /// ([`use_instance_function`]).
    defining: Vec<Name>,
    /// The specializations placed under a binder rather than at their definition, each
    /// with the binder it stands under: a use's instance reads that binder, entered between
    /// the definition and the use ([`specialize_use`]). The walk leaving the binder splices
    /// them around its body ([`splice_placed`]).
    placed: Vec<Placed>,
    /// The levels of the type parameters held opaque by the definitions being checked
    /// alone, innermost last ([`typecheck_discarded_definition`]). A use there can
    /// carry one into a specialization of a binding declared further out, so
    /// [`specialize_use`] raises the clone to the innermost of these
    /// (`src/ccl/design/type-parameters.md`, "Specialization").
    opaque_params_at: Vec<Level>,
    /// The assumptions in scope at the walk's position: the `requires` clauses of
    /// the generic definitions being resolved in place, whose type parameters are
    /// still opaque ([`typecheck_discarded_definition`]). A use there reaches a
    /// specialization with those parameters, and the copy's
    /// [reset](crate::ccl::infer::solver::traits::TraitObligation::reset_for_specialization)
    /// obligations are answered by these (`src/ccl/design/type-parameters.md`,
    /// "Specialization").
    assumptions: Vec<Rc<TraitRequirement>>,
    /// Where each variable occurs in other variables' lower bounds, for the pins
    /// ([`position_type`]).
    occurrences: OccurrenceIndex,
    /// How many terms a type holds enclose the walk's position within the tree being walked:
    /// refinement predicates, a witness projection's term, a family's arguments
    /// ([`HeldTerm`](crate::ccl::ty::HeldTerm)). A specialization's clone is a tree of its own
    /// and starts at zero. The stamp pass rewrites a held term's nodes as the write pass
    /// rewrites the tree's ([`rewrites_here`]), and [`specialize_use`] asserts with it that two
    /// uses in a tree never share instantiation variables.
    in_held: usize,
    /// Predicate-resolution inputs on the current recursion path, including held type
    /// slots. Equal predicates alone do not identify a resolution input.
    predicates_in_progress: Vec<crate::ccl::Refinement>,
    /// The held terms [`walk_type_predicates`] is inside, outermost first: the write pass's
    /// [`Self::predicates_in_progress`] ([`assert_resolution_not_repeated`]).
    held_on_path: Vec<Rc<crate::ccl::HeldTerm>>,
    /// The right-hand sides [`pin_unreached_values`] skipped as generalized, whose
    /// literals only the walk's copies pin. The walk checks that it generalizes each of
    /// them too: one it walked as monomorphic would keep a literal nothing pins. Debug
    /// builds only.
    #[cfg(debug_assertions)]
    skipped_as_generalized: std::collections::HashSet<NodeId>,
}

impl CoalesceCtx {
    /// Record `error`, blamed on the node whose rule is running — the coalesce
    /// counterpart of [`Typing::raise`](super::typing::Typing::raise).
    fn push_error(&mut self, error: InferError) {
        push_coalesce_err(&mut self.errors, error, self.current_node);
    }

    /// [`push_error`](Self::push_error) for a failure to resolve `ty`, recording the
    /// variables `ty` reaches against the node ([`CoalesceCtx::failed_type_vars`]).
    fn push_type_error(&mut self, solver: &mut Solver, ty: &Type, error: InferError) {
        self.failed_type_vars
            .entry(self.current_node)
            .or_default()
            .extend(reachable_vars(solver, ty));
        self.push_read_error(solver, ty, error);
    }

    /// The node `node` copies in the tree the walk started from: through each
    /// specialization the walk is inside, innermost first, to the definition's node its
    /// clone copies. A node a specialization minted copies none and is its own.
    fn source_node(&self, node: NodeId) -> NodeId {
        self.specializing.iter().rev().fold(node, |at, spec| {
            spec.instance.origins.get(&at).copied().unwrap_or(at)
        })
    }

    /// [`push_error`](Self::push_error) for a failure to resolve `ty`, unless the node only
    /// carries a defect already reported.
    ///
    /// A defect is one failing position of the graph, and every node whose type reads that
    /// position meets it again: the literal joining `1` and `"a"`, the binding holding it,
    /// each use of the binding, and each value built from a use ([`failing_position`]). The
    /// node that reports it is the first the walk meets, which is the innermost, since the
    /// walk resolves a node's children before the node. A later failure carries a reported
    /// one when its message is the reported one's and its position meets the reported one
    /// ([`meets_reported`]), and its node joins the reported error's
    /// [`LocatedInferError::also`]. Two positions that fail alike over different values are
    /// two defects, and each is reported.
    fn push_read_error(&mut self, solver: &mut Solver, ty: &Type, error: InferError) {
        let failing = failing_position(solver, ty);
        self.push_position_error(solver, failing, error);
    }

    /// [`push_read_error`](Self::push_read_error) for a failure at a known position.
    fn push_position_error(
        &mut self,
        solver: &mut Solver,
        position: Option<FailedPosition>,
        error: InferError,
    ) {
        let node = self.current_node;
        let Some(position) = position else {
            self.push_error(error);
            return;
        };
        let reported_at = &self.reported_at;
        let carried = self.errors.iter_mut().find(|e| {
            reported_at.get(&e.node_id).is_some_and(|seen| {
                seen.iter()
                    .any(|(seen, said)| said.same_defect(&error) && meets_reported(seen, &position))
            }) && e.error.same_defect(&error)
        });
        if let Some(reported) = carried {
            if reported.node_id != node && !reported.also.contains(&node) {
                reported.also = reported.also.iter().copied().chain([node]).collect();
            }
            return;
        }
        let contributions: Vec<_> = position
            .origins
            .contributions()
            .map(|(at, ty)| (at, super::coalesce_for_error(solver, ty)))
            .collect();
        self.reported_at
            .entry(node)
            .or_default()
            .push((position, error.clone()));
        self.push_error(error);
        if let Some(located) = self.errors.last_mut() {
            for (at, ty) in contributions {
                located.related.add_contribution(at, ty);
            }
        }
    }

    /// Whether `name` is an enclosing **lambda parameter**. Only that binder's slot is
    /// authoritative over its uses: its type is fixed by the contravariant domain of the
    /// function it binds, which a standalone read of the shared variable cannot see. A `let`
    /// binding is the other way round — an annotated one is resolved *by* its uses — so a
    /// use of one keeps its own read.
    ///
    /// Being a lambda parameter is *necessary* but not sufficient for the slot to take
    /// over: the use also has to have hit the specific failure the lost context causes.
    /// See the read at the end of [`coalesce_node`].
    fn is_lambda_param(&self, name: &Name) -> bool {
        self.lambda_params.iter().any(|n| n == name)
    }
}

/// The two passes coalescing makes over a tree.
///
/// Everything that records on the inference graph runs in the first: the pins, and each
/// use's specialization, whose clone is pinned to the use's instantiation. Everything that
/// reads a node's resolved type runs in the second, over the graph the first leaves, so each
/// read sees the graph every other read sees (`src/ccl/design/type-inference.md`, "Coalescing in
/// two passes").
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Pass {
    /// Specialize every use and pin every variable the walk pins, stamping nothing.
    Write,
    /// Stamp every node, carrying out what the write pass decided for each use.
    Stamp,
}

/// What the write pass decided, for the stamp pass ([`CoalesceCtx::plan`]).
#[derive(Default)]
struct Plan {
    /// Memberships refused by the write pass that a check on a still-open bound would skip.
    refused_memberships: Vec<crate::ccl::infer::solver::coalesce::PendingMembership>,
    /// Each use the write pass reached, by its node, and what was done for it.
    uses: HashMap<NodeId, UseDecision>,
    /// Rejected uses by definition and instantiation, for copies with fresh node IDs.
    rejected: HashMap<NodeId, Vec<(Type, UseDecision)>>,
    /// Every specialization the write pass made, indexed by [`Specialization::plan`].
    specs: Vec<PlannedSpecialization>,
    /// The nodes whose walk the write pass ended at the node, having reported why: the stamp
    /// pass ends there too.
    stopped: std::collections::HashSet<NodeId>,
}

impl Plan {
    fn reject(&mut self, definition: NodeId, use_expr: &Expr, outcome: UseDecision) {
        self.rejected
            .entry(definition)
            .or_default()
            .push((use_expr.ty.clone(), outcome.clone()));
        self.uses.insert(use_expr.node_id(), outcome);
    }
}

/// What the write pass did for one use of a generalized binding ([`Plan::uses`]).
#[derive(Clone)]
enum UseDecision {
    /// The use's instantiation did not resolve, so no specialization serves it.
    Failed,
    /// The use raised an error that stops its specialization, which the stamp pass reports.
    Refused,
    /// The scheme checks this use in a discarded definition with an abstract borrowed input.
    CheckedByContract,
    /// Constraint emission failed in a specialization. The stamp pass attributes the errors
    /// alongside the errors of the original definition.
    EmissionFailed(Rc<[(Option<NodeId>, LocatedInferError)]>),
    /// The specialization [`Plan::specs`] holds at this index serves the use.
    Served { spec: usize },
}

/// A specialization the write pass made, before the stamp pass stamps its clone.
struct PlannedSpecialization {
    /// The generalized `let` whose binding it specializes ([`SpecializeFrame::let_node`]).
    let_node: NodeId,
    name: Name,
    key: SpecKey,
    open: Option<OpenKey>,
    instantiation: Type,
    /// The binder it stands under, with the binders its variables entered, when it is placed
    /// below its definition ([`CoalesceCtx::placed`]).
    placement: Option<(Name, Vec<Name>)>,
    /// The clone, pinned and walked by the write pass; taken by the stamp pass when it stamps it.
    clone: Option<Expr>,
    /// Each node of the clone paired with the node of the definition it copies.
    origins: Rc<HashMap<NodeId, NodeId>>,
    /// The level the clone is walked at.
    level: Level,
    arguments: Vec<(smol_str::SmolStr, Type)>,
    pin_succeeded: bool,
    #[cfg(debug_assertions)]
    held: bool,
    #[cfg(debug_assertions)]
    instance_call: bool,
}

/// One entry of the coalesce walk's lexical scope.
enum ScopeEntry {
    /// An in-scope generalized `let`, awaiting per-use specialization.
    /// (Boxed: a frame carries a whole definition subtree, dwarfing the
    /// shadow variant.)
    Generalized(Box<SpecializeFrame>),
    /// Any other binder (lambda param, monomorphic `let`, `Case` pattern,
    /// `Loop` accumulator). Recorded purely so name lookup stops here: a use
    /// under this binder refers to it, not to an outer generalized binding.
    Shadow(Name),
    /// A checked type let's value. Held reads use this lexical type.
    TypeLet(Name, Rc<crate::ccl::ty::HeldTerm>),
}

impl ScopeEntry {
    fn name(&self) -> &Name {
        match self {
            ScopeEntry::Generalized(frame) => &frame.name,
            ScopeEntry::Shadow(name) | ScopeEntry::TypeLet(name, _) => name,
        }
    }
}

/// Specialization state for one generalized `let`, live while its body is
/// being coalesced.
struct SpecializeFrame {
    name: Name,
    /// The generalized `let`'s node, which identifies this binding's specializations across
    /// the two passes ([`PlannedSpecialization::let_node`]).
    let_node: NodeId,
    /// The generalized binder's occurrence, which each specialization's binder copies.
    occurrence: NodeId,
    /// The uncoalesced definition, cloned (and freshened) once per distinct use
    /// type by [`specialize_use`]. Its predicates are immutable, so a use-site
    /// clone never disturbs it — no privatization needed.
    def: Expr,
    /// The binding's polymorphism level — the freshen cutoff: variables
    /// deeper than this are the quantified ones.
    cutoff: Level,
    /// Whether the binding is bound at its exact annotation rather than at the
    /// definition's own type, so that each use is typed at an instance of the
    /// annotation ([`specialize_use`] pins a clone to it one way).
    bound_at_annotation: bool,
    /// The binding's own type parameters, those of the polymorphic type annotating
    /// it: what a specialization's obligation copies stop assuming
    /// ([`TraitObligation::reset_for_specialization`](crate::ccl::infer::solver::traits::TraitObligation::reset_for_specialization)).
    own_params: Rc<[TypeParamId]>,
    /// The opened parameters in the annotation's declaration order.
    parameters: Vec<Rc<crate::ccl::ty::TypeParam>>,
    /// The scope the definition stands in: where a variable a specialization mints for one
    /// of [`own_params`](Self::own_params) stands, with the binders its placement enters.
    telescope: crate::ccl::infer_var::Telescope,
    /// The binding's own type parameters that stand for an associated type of a requirement
    /// its clause names, `a::Output` under `requires a: Addable(T, T)`, each with the
    /// requirement and the associated type: what a specialization defines it as, the
    /// instance's type at the clone's operands, rather than solving for it.
    members: Vec<(TypeParamId, Rc<TraitRequirement>, Assoc)>,
    /// The binding's transparency, which every specialization of it carries.
    transparency: BindingTransparency,
    parameter_mode: crate::ccl::place::ParameterMode,
    /// Whether this binding is itself inside a subtree being discarded — recorded
    /// from [`CoalesceCtx::discarding`] when the frame is pushed, the one moment
    /// the answer is unambiguous.
    ///
    /// A specialization minted on such a frame is spliced as usual: the `let` it
    /// splices into is going away with the subtree, so liveness there is moot. It
    /// is the frames that **outlive** a discarded walk whose splices need filtering.
    inside_discarded: bool,
    /// The errors raised while coalescing a specialization whose pin succeeded, each
    /// with the use it specializes, held until the definition is checked alone.
    ///
    /// One the definition alone also raises is the definition's, and is reported there
    /// once rather than once per specialization, at nodes the specialization re-minted.
    /// Any other is the use's: its types are what the body fails at, and an error a
    /// use causes is reported at the use (`docs/chl-spec.md`, "A use that checks
    /// compiles"; [`coalesce_generalized_let`]).
    held: Vec<HeldError>,
    /// The errors of uses whose instantiation failed to resolve, so that no
    /// specialization was made, each with the variables its instantiation reaches.
    /// The user's nodes whose types carry that instantiation raise the same defect when
    /// they are coalesced; where the definition alone raises it too, those reports are a
    /// cascade of the definition's and are dropped ([`coalesce_generalized_let`]).
    failed_uses: Vec<(InferError, std::collections::HashSet<InferVarId>)>,
    /// The failed uses' own nodes.
    failed_use_nodes: std::collections::HashSet<NodeId>,
    /// Specializations indexed by a linear scan of their pre-pin [`SpecKey`]s.
    ///
    /// Retain the originating use's key, not the materialized clone's type.
    /// For graph-state differences and comparison cost, see
    /// `src/ccl/design/type-inference.md`, "Key timing and precision limits".
    specs: Vec<Specialization>,
    emission_failures: Vec<FailedEmission>,
}

struct FailedEmission {
    key: SpecKey,
    open: Option<OpenKey>,
    instantiation: Type,
    errors: Rc<[(Option<NodeId>, LocatedInferError)]>,
}

/// An error a specialization raised after its pin succeeded ([`SpecializeFrame::held`]).
struct HeldError {
    /// The use the specialization is for.
    at_use: NodeId,
    /// The definition's node the specialization's node raising it is a copy of, if it
    /// is one: `None` for a node a nested specialization minted.
    origin: Option<NodeId>,
    /// The specializations whose clones held `at_use` when the error was raised
    /// ([`CoalesceCtx::specializing`]).
    enclosing: Vec<ActiveSpecialization>,
    error: LocatedInferError,
}

/// A specialization whose clone the coalesce walk is inside
/// ([`CoalesceCtx::specializing`]).
#[derive(Clone)]
struct ActiveSpecialization {
    /// The binding the clone specializes.
    name: Name,
    /// The use's key, and the types an instance function's specialization instantiates its
    /// type parameters at ([`InstanceTable::specialization_arguments`]): what a call of the
    /// same function inside the clone is compared with.
    key: SpecKey,
    arguments: Vec<(smol_str::SmolStr, Type)>,
    /// The use the clone serves and the correspondence between its nodes and the
    /// definition's nodes ([`copied_nodes`]).
    instance: InstanceCopy,
}

/// Each node of `clone` paired with the node of `def` it copies, for a `clone` of
/// `def` that nothing has rewritten yet: a duplicate re-mints every id and keeps the
/// shape ([`Duplicate::duplicate`]), so a walk of the two in step pairs them.
fn copied_nodes(def: &Expr, clone: &Expr, out: &mut HashMap<NodeId, NodeId>) {
    // The node's own id and each occurrence it holds, which a duplicate re-mints alike.
    let mut own = Vec::new();
    def.for_each_own_id(|id| own.push(id));
    let mut own_copies = Vec::new();
    clone.for_each_own_id(|id| own_copies.push(id));
    debug_assert_eq!(
        own.len(),
        own_copies.len(),
        "a clone holds its original's occurrences"
    );
    out.extend(own_copies.into_iter().zip(own));
    let mut originals = Vec::new();
    def.walk_children(|c| originals.push(c));
    let mut copies = Vec::new();
    clone.walk_children(|c| copies.push(c));
    debug_assert_eq!(
        originals.len(),
        copies.len(),
        "a clone keeps its original's shape"
    );
    for (d, c) in originals.into_iter().zip(copies) {
        copied_nodes(d, c, out);
    }
}

/// Add the origins of the copied terms in type slots of a lowered definition. Their marks
/// are needed when emission enters an annotation or a predicate.
fn copied_held_nodes(def: &Expr, clone: &Expr, out: &mut HashMap<NodeId, NodeId>) {
    fn walk(
        def: &Expr,
        clone: &Expr,
        out: &mut HashMap<NodeId, NodeId>,
        seen: &mut std::collections::HashSet<(NodeId, NodeId)>,
    ) {
        let mut original_terms = Vec::new();
        let mut copied_terms = Vec::new();
        def.walk_held_terms(&mut |term| original_terms.push(term));
        clone.walk_held_terms(&mut |term| copied_terms.push(term));
        assert_eq!(
            original_terms.len(),
            copied_terms.len(),
            "renaming preserves held term slots"
        );
        for (original, copy) in original_terms.into_iter().zip(copied_terms) {
            if seen.insert((original.node_id(), copy.node_id())) {
                copied_nodes(original, copy, out);
                walk(original, copy, out, seen);
            }
        }
        let mut originals = Vec::new();
        let mut copies = Vec::new();
        def.walk_children(|child| originals.push(child));
        clone.walk_children(|child| copies.push(child));
        for (original, copy) in originals.into_iter().zip(copies) {
            walk(original, copy, out, seen);
        }
    }
    walk(def, clone, out, &mut std::collections::HashSet::new());
}

/// One memoized specialization of a generalized definition.
struct Specialization {
    /// The memo key: the [`SpecKey`] of the use that minted this specialization,
    /// taken from its live instantiation type *before* its pin —
    /// the same procedure at the same point every candidate's key is taken, which
    /// is what makes the comparison self-consistent (see
    /// `src/ccl/design/type-inference.md`, "Keying a specialization").
    key: SpecKey,
    /// What the clone's pins read from the use's context, for an instantiation that leaves
    /// variables to them; `None` for one that leaves none ([`clone_key`]).
    open: Option<OpenKey>,
    /// The instantiation of the use that minted this specialization, as it stood before the
    /// pin. A use with this same instantiation, the same variables, is a copy of that use (a
    /// refinement predicate holds the term it refines by), so the pins answered its join, and
    /// it shares this clone whether or not the key determines it.
    instantiation: Type,
    /// Whether the use that minted this specialization sits inside a refinement
    /// predicate. Debug builds only, for the assertion in [`specialize_use`].
    #[cfg(debug_assertions)]
    held: bool,
    /// Whether the use that minted this specialization is a trait function's call
    /// [`use_instance_function`] made. Debug builds only, for the assertion in
    /// [`specialize_use`].
    #[cfg(debug_assertions)]
    instance_call: bool,
    /// Its binding name — a [`Name::mono`] carrying the source binding's name
    /// as provenance and a globally-fresh uid for identity (so it can neither
    /// capture nor be captured).
    name: Name,
    /// Its index in [`Plan::specs`].
    plan: usize,
    /// The specialized, fully-coalesced definition. Spliced as a `let`
    /// binding around the generalized `let`'s body once that body's walk
    /// completes — if [`referenced`](Self::referenced).
    def: Expr,
    /// Whether a use that **survives** refers to this specialization.
    ///
    /// A use inside a discarded subtree still needs a clone — pinning and
    /// coalescing it is what typechecks the call — but the `let` it would splice
    /// outlives the subtree its only use is in, so splicing would leave the
    /// program a definition nothing references. Splitting that from the memo is
    /// what lets the clone be *shared*: declining to register instead made every
    /// dead use re-clone and re-coalesce its callee, which compounds through a
    /// call chain (see `src/ccl/design/type-inference.md`,
    /// "Checking a definition alone").
    ///
    /// False at mint for a discarded use; a later surviving use that *hits* this
    /// entry sets it, because sharing the clone is exactly what makes it live.
    referenced: bool,
    /// The errors the clone raised after its pin succeeded, each with the
    /// definition's node it copies. A use that shares this specialization holds them
    /// too ([`SpecializeFrame::held`]): its types are the same, so the clone's errors
    /// are its own.
    raised: Vec<(Option<NodeId>, LocatedInferError)>,
}

/// A specialization placed under a binder between its definition and its use
/// ([`CoalesceCtx::placed`]).
struct Placed {
    /// The binder the specialization stands under, the innermost one its instance reads.
    binder: Name,
    /// The generalized binding it specializes.
    frame_name: Name,
    /// The generalized binder's occurrence ([`SpecializeFrame::occurrence`]).
    occurrence: NodeId,
    transparency: BindingTransparency,
    parameter_mode: crate::ccl::place::ParameterMode,
    spec: Specialization,
}

/// Find the scope entry a free use of `name` refers to: scanning innermost-
/// out, the nearest matching entry decides — a generalized frame means
/// "specialize here" (returning its index), a shadow marker means the use is
/// an ordinary monomorphic reference.
fn lookup_generalized(scope: &[ScopeEntry], name: &Name) -> Option<usize> {
    let (i, entry) = scope
        .iter()
        .enumerate()
        .rfind(|(_, entry)| entry.name() == name)?;
    matches!(entry, ScopeEntry::Generalized(_)).then_some(i)
}

/// Run `f` with `names` pushed as shadow markers, restoring the scope on the
/// way out. Mirrors emission's monomorphic `scoped` binding.
fn with_shadows<R>(
    ctx: &mut CoalesceCtx,
    names: impl IntoIterator<Item = Name>,
    f: impl FnOnce(&mut CoalesceCtx) -> R,
) -> R {
    let depth = ctx.scope.len();
    ctx.scope.extend(names.into_iter().map(ScopeEntry::Shadow));
    let r = f(ctx);
    ctx.scope.truncate(depth);
    r
}

/// Pin an unreachable pattern payload to a type satisfying its recorded requirements.
///
/// Call only during use-site coalescing, before walking the scrutinee and branches.
/// Generalized definitions must retain their payload variables: the walk that checks one
/// alone skips the pin where no value reaches the scrutinee (the `Case` arm of
/// [`coalesce_node`]). The pin is recorded on the variable, not merely on the binding
/// slot, so the scrutinee and enclosing function types observe it too.
///
/// The caller checks that no value reached the arm's binding.
/// Choice order and bound-resolution requirements are specified in
/// `src/ccl/design/type-inference.md`, "An unobservable arm payload is pinned to
/// what its uses require".
fn pin_unobservable_arm_payload(solver: &mut Solver, p: &Pattern, ctx: &mut CoalesceCtx) {
    let chosen = payload_pin(solver, &p.binding.ty, ctx);
    let pinned = pin_both_ways(solver, &chosen, &p.binding.ty);
    assert!(
        pinned.is_ok(),
        "pinning an unreachable payload variable cannot fail: its only bounds are \
         the requirements its own body stated, and `{chosen}` is a type they all \
         still accept (arm `{}`)",
        p.head,
    );
}

/// Pin the element variable of a syntactically empty list after constraints are recorded.
///
/// Pin the variable, not just the node slot: bindings and iteration targets share it.
/// Emission must leave it open so later use sites can require a type other than `Unit`.
/// Unlike an unreachable arm, a literal can have incompatible uses; report their conflict
/// as a type error. See `src/ccl/design/collections.md`, "The empty literal names no element type".
fn pin_empty_list_element(solver: &mut Solver, list_ty: &Type, ctx: &mut CoalesceCtx) {
    // `emit_list` builds a bare `Fun`, so this is an invariant and not a case: a list node
    // whose type grew a wrapper would stop being pinned, and every unannotated `[]` would
    // reach the wall as an unresolved variable with nothing pointing here.
    debug_assert!(
        matches!(list_ty, Type::Fun { .. }),
        "an empty list literal's type is the bare function `emit_list` built, got {list_ty}"
    );
    let Type::Fun { codomain, .. } = list_ty else {
        return;
    };
    if value_reaches(solver, codomain) {
        return;
    }
    let chosen = payload_pin(solver, codomain, ctx);
    let pinned = pin_both_ways(solver, &chosen, codomain)
        .map(|()| pin_open_components(solver, &chosen, ctx));
    // **Reported, not asserted.** `position_type` takes the first answer, and the premise
    // that every other position still accepts it holds for the unreachable arm payload the
    // rule came from — one position, one demand. An empty literal is ordinary reachable
    // code, so any number of use sites can constrain it and two of them can disagree:
    // `xs = []` read at `Int` and at `String` fails here
    // (`an_empty_literal_read_at_two_types_is_a_type_error`).
    if let Err(err) = pinned {
        let label = "this empty collection".to_string();
        ctx.push_error(map_constrain_err(solver, err, &label));
    }
}

/// Pin each component of a pinned tuple that no value reaches, as the tuple was: a position
/// can fix an empty literal's element to a product, `map`'s pair, whose components only
/// demands reach.
fn pin_open_components(solver: &mut Solver, chosen: &Type, ctx: &mut CoalesceCtx) {
    let Type::Tuple(components) = chosen.peel_refinements() else {
        return;
    };
    for component in components {
        if value_reaches(solver, component) {
            continue;
        }
        let pinned = payload_pin(solver, component, ctx);
        if let Err(err) = pin_both_ways(solver, &pinned, component) {
            let label = format!("empty collection literal's component pinned to `{pinned}`");
            ctx.push_error(map_constrain_err(solver, err, &label));
            continue;
        }
        pin_open_components(solver, &pinned, ctx);
    }
}

/// [`pin_empty_list_element`] over every empty list literal, and [`pin_valueless_call`] over
/// every call no value returns from, in the tree a walk is about to coalesce, before the walk
/// reads anything.
///
/// Skips the right-hand side of a generalized `let`: each use's specialization clone is
/// walked, and pinned, on its own, so a literal there takes each use's type rather than
/// one chosen for the definition. `level` follows the walk's levels, which is what
/// [`should_generalize`] reads.
///
/// Term nodes only: a refinement predicate rides a *type* slot, which this walk does not
/// enter, so a predicate's copy keeps its own variables and is answered by whatever the
/// original resolves to.
fn pin_unreached_values(solver: &mut Solver, expr: &Expr, level: Level, ctx: &mut CoalesceCtx) {
    if matches!(expr.node, TypedExprNode::Apply { .. }) {
        let prev = std::mem::replace(&mut ctx.current_node, expr.node_id());
        pin_valueless_call(solver, expr, ctx);
        ctx.current_node = prev;
    }
    match &expr.node {
        TypedExprNode::List(elts) if elts.is_empty() => {
            let prev = std::mem::replace(&mut ctx.current_node, expr.node_id());
            pin_empty_list_element(solver, &expr.ty, ctx);
            ctx.current_node = prev;
        }
        // The scope lookup `should_generalize` takes answers only for a right-hand side
        // that is a bare name, which holds no literal to pin.
        TypedExprNode::Let {
            bound_expr, body, ..
        } => {
            if should_generalize(solver, bound_expr, level, |_| false) {
                #[cfg(debug_assertions)]
                ctx.skipped_as_generalized.insert(bound_expr.node_id());
            } else {
                pin_unreached_values(solver, bound_expr, level + 1, ctx);
            }
            pin_unreached_values(solver, body, level, ctx);
            return;
        }
        TypedExprNode::MutDecl { init, body, .. } => {
            pin_unreached_values(solver, init, level + 1, ctx);
            pin_unreached_values(solver, body, level, ctx);
            return;
        }
        _ => {}
    }
    expr.walk_children(|child| pin_unreached_values(solver, child, level, ctx));
}

/// Pin the result of a call that may raise and that no value returns from, to the type of its
/// position: every path through its callee raises, so it contributes no value
/// (`docs/chl-spec.md`, "Exceptions"), and its type is what its uses require, as a `raise`'s
/// is. `def g(x): raise x` returns its parameter `B`, which nothing below bounds at a use. See
/// `src/ccl/design/type-inference.md`, "Pin sites".
fn pin_valueless_call(solver: &mut Solver, call: &Expr, ctx: &mut CoalesceCtx) {
    // `value_reaches` re-resolves the type, minting the predicate terms it rebuilds, so it is
    // asked last: a call that raises nothing mints no id here.
    if !matches!(call.ty, Type::Infer(_))
        || !call.capabilities.set_in(solver).may_raise(solver)
        || value_reaches(solver, &call.ty)
    {
        return;
    }
    let chosen = payload_pin(solver, &call.ty, ctx);
    if let Err(err) = pin_both_ways(solver, &chosen, &call.ty) {
        let label = "this call".to_string();
        ctx.push_error(map_constrain_err(solver, err, &label));
    }
}

/// Pin a lambda's parameter when neither a value nor a demand reaches it, to the type of
/// its position. With no answer the variable stays, for the post-inference check to
/// report. See `src/ccl/design/type-inference.md`, "Pin sites".
fn pin_unobservable_param(solver: &mut Solver, lambda_ty: &Type, ctx: &mut CoalesceCtx) {
    let lambda_ty = lambda_ty.lets_distributed();
    let Type::Fun { domain, .. } = lambda_ty.peel_refinements() else {
        return;
    };
    // Several parameters are the components of the domain, each one parameter's type.
    match domain.as_ref() {
        Type::Tuple(ts) => ts
            .iter()
            .for_each(|t| pin_unobservable_type(solver, t, ctx)),
        Type::DepTuple(cs) => cs
            .iter()
            .for_each(|(_, t)| pin_unobservable_type(solver, t, ctx)),
        one => pin_unobservable_type(solver, one, ctx),
    }
}

/// [`pin_unobservable_param`] for one parameter's type `domain`.
fn pin_unobservable_type(solver: &mut Solver, domain: &Type, ctx: &mut CoalesceCtx) {
    let Type::Infer(v) = domain else {
        return;
    };
    if !matches!(resolve_var_type(solver, domain), Ok(Type::Infer(_))) {
        return;
    }
    let Some(chosen) = accepted_position_type(solver, v, ctx) else {
        return;
    };
    if let Err(err) = pin_both_ways(solver, &chosen, domain) {
        let label = "this parameter".to_string();
        ctx.push_error(map_constrain_err(solver, err, &label));
    }
}

/// Pin each argument of a constructed nominal value that its payload does not reach: to what a
/// demand on it resolves to, or with none to the type of its position (`Opt::none` joined with
/// `Opt::some(1)` is an `Opt(Int)`). With no answer the variable stays, for the post-inference
/// check to report
/// (`docs/chl-spec.md`, "Type parameters"). See
/// `src/ccl/design/type-inference.md`, "Pin sites".
fn pin_unobservable_ctor_args(solver: &mut Solver, value_ty: &Type, ctx: &mut CoalesceCtx) {
    let value_ty = value_ty.lets_distributed();
    let Type::Nominal(decl, args) = value_ty.peel_refinements() else {
        return;
    };
    for arg in args {
        let Type::Infer(v) = arg else {
            continue;
        };
        if value_reaches(solver, arg) {
            continue;
        }
        let chosen = match resolve_var_type(solver, arg) {
            Ok(Type::Infer(_)) => accepted_position_type(solver, v, ctx),
            // A demand alone determines the argument, and the walk reads it from that demand.
            // The pin makes the reading a value, so a join the argument flows into covers it:
            // `y.unwrap_or(2)` with `y = Option::none` and the result demanded `Int` reads
            // `y : Option(Int)`, and `unwrap_or`'s `T3` lies above `Int` and `Int@2`.
            Ok(read) => Some(read),
            Err(_) => None,
        };
        let Some(chosen) = chosen else {
            continue;
        };
        if let Err(err) = pin_both_ways(solver, &chosen, arg) {
            let label = format!("an argument of `{}`", decl.name);
            ctx.push_error(map_constrain_err(solver, err, &label));
        }
    }
}

/// The type to pin an unobservable arm payload or empty-literal element to: the type of
/// its position, else one its operator reads accept, else `Unit`. See
/// `src/ccl/design/type-inference.md`, "An unobservable arm payload is pinned to what its
/// uses require".
fn payload_pin(solver: &mut Solver, payload: &Type, ctx: &mut CoalesceCtx) -> Type {
    let Type::Infer(v) = payload else {
        return Type::Base(crate::ccl::BaseType::Unit);
    };
    if let Some(position) = accepted_position_type(solver, v, ctx) {
        return position;
    }
    Type::Base(payload_trait_default(solver, v))
}

/// [`position_type`], when every trait obligation on `v` accepts it.
fn accepted_position_type(
    solver: &mut Solver,
    v: &Rc<crate::ccl::infer_var::InferVar>,
    ctx: &mut CoalesceCtx,
) -> Option<Type> {
    let position = position_type(solver, v, &mut ctx.occurrences)?;
    let watches = position_obligations(solver, v);
    watches
        .iter()
        .all(|(obligation, pos)| obligation.accepts_pin(solver, *pos, &position))
        .then_some(position)
}

/// Pin `var` to `chosen` in both directions, so every occurrence of the variable reads it.
///
/// `var` is a position no value reaches, so `chosen` is checked against its bounds but not
/// against its guarded bounds ([`ConstrainCache::without_guarded_checks`]).
fn pin_both_ways(
    solver: &mut Solver,
    chosen: &Type,
    var: &Type,
) -> Result<(), crate::ccl::infer::solver::ConstrainError> {
    let mut cache = ConstrainCache::new().without_guarded_checks();
    constrain_subtype(solver, chosen, var, &mut cache)
        .and_then(|()| constrain_subtype(solver, var, chosen, &mut cache))
}

/// One step from a type to a type it contains. A path of these is a position, read the
/// same way in a lower bound and in the type its holder resolves to.
///
/// A refinement takes no step: [`read_at`] looks through it, as the occurrence sweep does.
#[derive(Debug, Clone, PartialEq, Eq)]
enum PositionStep {
    Domain,
    Codomain,
    Component(usize),
    Field(Label),
    Arm(crate::ccl::FieldKey),
    HistoryValue,
    HistoryDomain,
    /// An argument of an application of this declaration.
    Argument(Rc<crate::ccl::nominal::NominalDecl>, usize),
    /// The domain of a family's binder at this position ([`Type::Family`]).
    FamilyIndex(usize),
    /// A family's body.
    FamilyBody,
    /// The input side of a bipolar parameter's argument ([`Type::Split`]).
    Input,
    /// Its output side.
    Output,
    /// The base of a candidate the sum's witness at this index lists. A variable there is a
    /// candidate's key type, not a value at a position, and the only answer read there is
    /// another candidate's base ([`position_answer`]).
    Candidate(usize),
}

/// Every [`Type::Infer`] in `ty`, with the position it occupies.
///
/// Kinds and polymorphic types are not entered: a variable there stands for a candidate or
/// a quantified type, not a value at a position. The one exception is the bare base of a
/// candidate a sum's witness lists, at [`PositionStep::Candidate`].
fn for_each_positioned_var(
    ty: &Type,
    path: &mut Vec<PositionStep>,
    f: &mut impl FnMut(&Rc<crate::ccl::infer_var::InferVar>, &[PositionStep]),
) {
    for (i, witness) in ty.sum().into_iter().flatten().enumerate() {
        let crate::ccl::ty::TypeKind::Enumerated(candidates) = witness.type_kind() else {
            continue;
        };
        for candidate in &candidates {
            if let Type::Infer(base) = candidate.peel_refinements() {
                path.push(PositionStep::Candidate(i));
                f(base, path);
                path.pop();
            }
        }
    }
    let mut step = |child: &Type, s: PositionStep, path: &mut Vec<PositionStep>| {
        path.push(s);
        for_each_positioned_var(child, path, f);
        path.pop();
    };
    match ty {
        Type::Infer(v) => f(v, path),
        Type::Fun {
            domain, codomain, ..
        } => {
            step(domain, PositionStep::Domain, path);
            step(codomain, PositionStep::Codomain, path);
        }
        Type::Tuple(ts) | Type::OpenTuple(ts) => {
            for (i, t) in ts.iter().enumerate() {
                step(t, PositionStep::Component(i), path);
            }
        }
        Type::DepTuple(cs) => {
            for (i, (_, t)) in cs.iter().enumerate() {
                step(t, PositionStep::Component(i), path);
            }
        }
        Type::Record(fs) => {
            for (name, t) in fs {
                step(t, PositionStep::Field(name.clone()), path);
            }
        }
        Type::Variant(arms, _) => {
            for (key, t) in arms {
                step(t, PositionStep::Arm(key.clone()), path);
            }
        }
        Type::History { .. } => {
            let (domain, value, _) = ty.history_parts().expect("matched a history");
            step(value, PositionStep::HistoryValue, path);
            step(domain, PositionStep::HistoryDomain, path);
        }
        Type::Nominal(decl, args) => {
            for (i, t) in args.iter().enumerate() {
                step(t, PositionStep::Argument(Rc::clone(decl), i), path);
            }
        }
        Type::Family { binders, body } => {
            for (j, (_, t)) in binders.iter().enumerate() {
                step(t, PositionStep::FamilyIndex(j), path);
            }
            step(body, PositionStep::FamilyBody, path);
        }
        Type::Split { input, output } => {
            step(input, PositionStep::Input, path);
            step(output, PositionStep::Output, path);
        }
        Type::Refinement(base, _) | Type::BoundedHole(base) => {
            for_each_positioned_var(base, path, f);
        }
        // A type `let`'s body is at the `let`'s position; its definition is a held term, no
        // position.
        Type::Let(l) => for_each_positioned_var(&l.body, path, f),
        Type::Base(_)
        | Type::UIntRange(_)
        | Type::DataSource(_)
        | Type::Undetermined(_)
        | Type::ChanDom(..)
        | Type::Txn(_)
        | Type::Hole
        | Type::BarrierHole(_)
        | Type::SharedHole(_)
        | Type::Param(_)
        | Type::WitnessRef(_)
        | Type::CollectionProjection(_)
        | Type::FamilyApp(_)
        | Type::Poly(_) => {}
    }
}

/// The type at `path` inside `ty`, looking through refinements; `None` where `ty` has no
/// such position. A type `let` stands over each position of its body, so what is read under
/// one keeps it.
fn read_at(ty: &Type, path: &[PositionStep]) -> Option<Type> {
    let Some((first, rest)) = path.split_first() else {
        return Some(ty.clone());
    };
    if let Type::Let(l) = ty.peel_refinements() {
        return read_at(&l.body, path).map(|at| l.over(at));
    }
    let shape = ty.lets_distributed();
    let inner = match (shape.peel_refinements(), first) {
        (Type::Fun { domain, .. }, PositionStep::Domain) => domain.as_ref(),
        (Type::Fun { codomain, .. }, PositionStep::Codomain) => codomain.as_ref(),
        (Type::Tuple(ts) | Type::OpenTuple(ts), PositionStep::Component(i)) => ts.get(*i)?,
        (Type::DepTuple(cs), PositionStep::Component(i)) => &cs.get(*i)?.1,
        (Type::Record(fs), PositionStep::Field(name)) => &fs.iter().find(|(n, _)| n == name)?.1,
        (Type::Variant(arms, _), PositionStep::Arm(key)) => &arms.iter().find(|(k, _)| k == key)?.1,
        (Type::History { .. }, PositionStep::HistoryValue) => ty.history_parts()?.1,
        (Type::History { .. }, PositionStep::HistoryDomain) => ty.history_parts()?.0,
        (Type::Nominal(decl, args), PositionStep::Argument(at, i)) if decl == at => args.get(*i)?,
        (Type::Family { binders, .. }, PositionStep::FamilyIndex(j)) => &binders.get(*j)?.1,
        (Type::Family { body, .. }, PositionStep::FamilyBody) => body.as_ref(),
        (Type::Split { input, .. }, PositionStep::Input) => input.as_ref(),
        (Type::Split { output, .. }, PositionStep::Output) => output.as_ref(),
        // An argument that is not split is both its sides.
        (_, PositionStep::Input | PositionStep::Output) => return read_at(ty, rest),
        _ => return None,
    };
    read_at(inner, rest)
}

/// For each variable, the lower bounds it occurs in: the variable holding the bound and
/// the position inside it. The solver records a bound only on the variable receiving it,
/// so this is what lets [`position_type`] ask what a variable is part of.
///
/// Built lazily. A walk registers its tree's types as roots
/// ([`OccurrenceIndex::add_roots`]), and the first question after that sweeps the bound
/// graph reachable from them. A variable is swept once, so a lower bound recorded on it
/// afterwards is not indexed. See `src/ccl/design/type-inference.md`, "Finding the
/// occurrences".
#[derive(Default)]
pub(super) struct OccurrenceIndex {
    pending: Vec<Type>,
    swept: std::collections::HashSet<InferVarId>,
    occurrences: HashMap<InferVarId, Vec<Occurrence>>,
}

/// A variable's occurrence in a lower bound of `holder`, at `position` inside it.
#[derive(Clone)]
struct Occurrence {
    holder: Rc<crate::ccl::infer_var::InferVar>,
    position: Rc<[PositionStep]>,
}

impl OccurrenceIndex {
    /// Register every type slot in `expr`'s tree as a root of the next sweep.
    fn add_roots(&mut self, expr: &Expr) {
        expr.walk_type_slots(|ty| {
            if crate::ccl::subst::type_contains_infer(ty) {
                self.pending.push(ty.clone());
            }
        });
        if let TypedExprNode::Case { branches, .. } = &expr.node {
            for p in branches.iter().filter_map(|b| b.pattern.as_ref()) {
                self.pending.push(p.binding.ty.clone());
            }
        }
        expr.walk_children(|child| self.add_roots(child));
    }

    /// The occurrences of `v`, after sweeping whatever roots are pending.
    fn of(&mut self, solver: &mut Solver, v: InferVarId) -> Vec<Occurrence> {
        self.sweep(solver);
        self.occurrences.get(&v).cloned().unwrap_or_default()
    }

    fn sweep(&mut self, solver: &mut Solver) {
        let mut stack = std::mem::take(&mut self.pending);
        while let Some(ty) = stack.pop() {
            let mut found = Vec::new();
            for_each_positioned_var(&ty, &mut Vec::new(), &mut |v, _| found.push(Rc::clone(v)));
            for v in found {
                if !self.swept.insert(v.uid) {
                    continue;
                }
                let (lower, upper) = {
                    let bounds = v.bounds(solver);
                    (Rc::clone(bounds.lower()), Rc::clone(bounds.upper()))
                };
                for b in lower.iter() {
                    let bound_ty = b.render_subst(solver).apply_type_in(solver, &b.ty);
                    // A substitution that reaches a variable suspends it, so the rendered
                    // bound holds the suspension where the bound itself holds the variable.
                    // Both stand at the same position of the holder, so both occur there:
                    // read through the rendering alone, the variable a suspension waits on
                    // occurs nowhere.
                    let rendered_differs = bound_ty != b.ty;
                    for ty in std::iter::once(&bound_ty).chain(rendered_differs.then_some(&b.ty)) {
                        for_each_positioned_var(ty, &mut Vec::new(), &mut |u, position| {
                            self.occurrences.entry(u.uid).or_default().push(Occurrence {
                                holder: Rc::clone(&v),
                                position: position.into(),
                            });
                        });
                    }
                    if rendered_differs {
                        stack.push(b.ty.clone());
                    }
                    stack.push(bound_ty);
                }
                stack.extend(upper.iter().map(|b| b.ty.clone()));
            }
        }
    }
}

/// The type of `v`'s position, if one is determined.
///
/// The answers come from `v`'s upper bounds and from the lower bounds it occurs in, each
/// read where it stands and, where that reading is a bare variable, through that variable's
/// own position. A fully resolved answer wins over a partial one, and the first of each
/// kind wins over the rest. See `src/ccl/design/type-inference.md`, "The type of a
/// position".
fn position_type(
    solver: &mut Solver,
    v: &Rc<crate::ccl::infer_var::InferVar>,
    index: &mut OccurrenceIndex,
) -> Option<Type> {
    let mut partial = None;
    let mut question = PositionQuestion::default();
    let full = position_type_go(solver, v, index, &mut question, &mut partial);
    full.or(partial)
}

/// What one [`position_type`] question has learned so far.
#[derive(Default)]
struct PositionQuestion {
    /// Each variable the question has asked about.
    answers: HashMap<InferVarId, PositionAnswer>,
    /// The variables met again while their own answers were being computed, in order: each
    /// is a cycle cut short, and an answer computed under one still open is not cached.
    cuts: Vec<InferVarId>,
}

/// One variable's answer within a [`position_type`] question.
enum PositionAnswer {
    /// Being computed: a variable met again here is a cycle and contributes nothing.
    Asking,
    /// The fully resolved answer, if any, and the first partial one.
    Answered {
        full: Option<Type>,
        partial: Option<Type>,
    },
}

/// [`position_type`] for one variable of the question; `partial` holds the first answer
/// with an unresolved position inside it.
///
/// A variable met a second time, through another holder or at another position of the
/// same one, reuses its answer, so each path reads that answer at its own position. An
/// answer is reused only when it is final: one computed while a cycle through a variable
/// still being asked about was cut short could differ on a path that reaches it after
/// that variable is answered, so it is computed again there.
fn position_type_go(
    solver: &mut Solver,
    v: &Rc<crate::ccl::infer_var::InferVar>,
    index: &mut OccurrenceIndex,
    question: &mut PositionQuestion,
    partial: &mut Option<Type>,
) -> Option<Type> {
    let (full, own_partial) = match question.answers.get(&v.uid) {
        Some(PositionAnswer::Asking) => {
            question.cuts.push(v.uid);
            return None;
        }
        Some(PositionAnswer::Answered { full, partial }) => (full.clone(), partial.clone()),
        None => {
            question.answers.insert(v.uid, PositionAnswer::Asking);
            let mark = question.cuts.len();
            let mut own_partial = None;
            let full = position_answer(solver, v, index, question, &mut own_partial);
            // A cycle back to `v` closes here; one through a variable asked about above
            // `v` is still open.
            let mut k = mark;
            while k < question.cuts.len() {
                if question.cuts[k] == v.uid {
                    question.cuts.remove(k);
                } else {
                    k += 1;
                }
            }
            if question.cuts.len() > mark {
                question.answers.remove(&v.uid);
            } else {
                question.answers.insert(
                    v.uid,
                    PositionAnswer::Answered {
                        full: full.clone(),
                        partial: own_partial.clone(),
                    },
                );
            }
            (full, own_partial)
        }
    };
    if full.is_none()
        && let Some(own) = own_partial
    {
        partial.get_or_insert(own);
    }
    full
}

/// The answer [`position_type_go`] records for `v`, read from its upper bounds and the
/// lower bounds it occurs in.
fn position_answer(
    solver: &mut Solver,
    v: &Rc<crate::ccl::infer_var::InferVar>,
    index: &mut OccurrenceIndex,
    question: &mut PositionQuestion,
    partial: &mut Option<Type>,
) -> Option<Type> {
    // A candidate answer, sorted into the full and the partial ones; a bare variable is
    // not an answer.
    fn offer(t: &Type, partial: &mut Option<Type>) -> Option<Type> {
        match t {
            Type::Infer(_) => None,
            t if !crate::ccl::subst::type_contains_infer(t) => Some(t.clone()),
            t => {
                partial.get_or_insert_with(|| t.clone());
                None
            }
        }
    }
    // Cloned out of the `RefCell` before resolving: resolution reads bound lists across
    // the graph, and the pin's `constrain_subtype` takes them mutably.
    let upper = Rc::clone(v.bounds(solver).upper());
    for b in upper.iter() {
        // Each bound is resolved as its own position: `resolve_var_type` enters at that
        // type, so a collapse it causes happens there rather than along `v`'s chain.
        let ty = b.render_subst(solver).apply_type_in(solver, &b.ty);
        if let Ok(resolved) = resolve_var_type(solver, &ty)
            && let Some(answer) = offer(&resolved, partial)
        {
            return Some(answer);
        }
        if let Type::Infer(u) = &ty
            && let Some(answer) = position_type_go(solver, u, index, question, partial)
        {
            return Some(answer);
        }
        // A substitution reaching the bound's variable suspends it, and the position is the
        // variable's as much as the suspension's, as in the occurrence index's sweep.
        if ty != b.ty
            && let Type::Infer(u) = &b.ty
            && let Some(answer) = position_type_go(solver, u, index, question, partial)
        {
            return Some(answer);
        }
    }
    // A recorded membership in `SubtypesOf(𝑈)` is a demand as an upper bound is: the variable
    // stands for a type below `𝑈`, and `𝑈` is one. One recorded on a suspension of the variable,
    // where an edge read it through a substitution, is a demand on it too.
    let mut kinds = v.bounds(solver).type_kinds.clone();
    kinds.extend(crate::ccl::infer_var::suspended_kinds_over(solver, v));
    for k in kinds.iter() {
        if let crate::ccl::ty::TypeKind::SubtypesOf(b) = k
            && let Ok(resolved) = resolve_var_type(solver, b)
            && let Some(answer) = offer(&resolved, partial)
        {
            return Some(answer);
        }
    }
    for Occurrence { holder, position } in index.of(solver, v.uid) {
        // A candidate's base: the other candidates the same witness lists in the holder's lower
        // bounds are collections joined with this one, and their key type is a use of its key
        // type, as a joined value is a use of an empty literal's element
        // (`src/ccl/design/collections.md`, "The empty collection's key type comes from its
        // uses").
        if let Some((PositionStep::Candidate(i), at)) = position.split_last() {
            let lower = Rc::clone(holder.bounds(solver).lower());
            for b in lower.iter() {
                let bound_ty = b.render_subst(solver).apply_type_in(solver, &b.ty);
                let Some(witness) = read_at(&bound_ty, at)
                    .and_then(|sum| sum.peel_refinements().sum()?.get(*i).cloned())
                else {
                    continue;
                };
                let crate::ccl::ty::TypeKind::Enumerated(candidates) = witness.type_kind() else {
                    continue;
                };
                // The key type, without what a candidate's own elements refine it to: the
                // candidate's domain states its membership, and the joined one states its own.
                for candidate in &candidates {
                    if let Ok(resolved) = resolve_var_type(solver, candidate.peel_refinements())
                        && let Some(answer) = offer(resolved.peel_refinements(), partial)
                    {
                        return Some(answer);
                    }
                }
            }
            continue;
        }
        let holder_ty = Type::Infer(Rc::clone(&holder));
        if let Ok(reading) = coalesce_positive(solver, &holder_ty)
            && let Some(at) = read_at(&reading, &position)
            && let Some(answer) = offer(&at, partial)
        {
            return Some(answer);
        }
        let mut outer_partial = None;
        let outer = position_type_go(solver, &holder, index, question, &mut outer_partial);
        for outer in outer.iter().chain(outer_partial.iter()) {
            if let Some(at) = read_at(outer, &position)
                && let Some(answer) = offer(&at, partial)
            {
                return Some(answer);
            }
        }
    }
    None
}

/// The type an unreachable payload's *operator* reads accept — the trait half of
/// [`payload_pin`].
fn payload_trait_default(
    solver: &mut Solver,
    v: &crate::ccl::infer_var::InferVar,
) -> crate::ccl::BaseType {
    // An empty intersection means the body's own requirements cannot be met together,
    // which is a real type error in the arm — one this function has no business
    // reporting. Leave `Unit` to fail the pin's assertion rather than inventing a type
    // that hides it.
    obligation_choices(solver, v)
        .and_then(|choices| choices.first().cloned())
        .unwrap_or(crate::ccl::BaseType::Unit)
}

/// The obligations watching a variable or a variable it flows into.
fn position_obligations(
    solver: &mut Solver,
    v: &crate::ccl::infer_var::InferVar,
) -> Vec<(Rc<crate::ccl::infer::solver::traits::TraitObligation>, u8)> {
    // The obligations watching the payload, or any variable it flows into: an operand
    // variable an operator minted sits above the payload, as does a variable of a
    // generalized definition the payload reaches from an enclosing scope.
    let mut watches = v.watches(solver).to_vec();
    let mut pending: Vec<Rc<crate::ccl::infer_var::InferVar>> = v
        .bounds(solver)
        .upper()
        .iter()
        .filter_map(|b| match &b.ty {
            Type::Infer(w) => Some(Rc::clone(w)),
            _ => None,
        })
        .collect();
    let mut seen = std::collections::HashSet::from([v.uid]);
    while let Some(w) = pending.pop() {
        if !seen.insert(w.uid) {
            continue;
        }
        watches.extend(w.watches(solver).iter().cloned());
        pending.extend(w.bounds(solver).upper().iter().filter_map(|b| match &b.ty {
            Type::Infer(u) => Some(Rc::clone(u)),
            _ => None,
        }));
    }
    // An obligation whose candidates take any type at the position restricts nothing there.
    watches.retain(|(obligation, pos)| !obligation.has_variable_at(*pos));
    watches
}

/// The bases every watching obligation accepts, in instance-table order.
fn obligation_choices(
    solver: &mut Solver,
    v: &crate::ccl::infer_var::InferVar,
) -> Option<Vec<crate::ccl::BaseType>> {
    let watches = position_obligations(solver, v);
    let ((first, pos), rest) = watches.split_first()?;
    // Every requirement on the payload has to hold at once, so the choices are the
    // *intersection* of what each still accepts. No test separates this from taking
    // the first watch's own list, because every trait table today begins with `Int`
    // — but the pin must not choose a type some requirement rejects, and that is a
    // property of the tables rather than of this code.
    let mut candidates = first.accepted_bases_at(*pos);
    for (obligation, pos) in rest {
        let also = obligation.accepted_bases_at(*pos);
        candidates.retain(|c| also.contains(c));
    }
    Some(candidates)
}

/// Run [`solve_barrier_vars`](crate::ccl::infer::solver::barrier::solve_barrier_vars) and push
/// each failure onto `errors`, blamed on the node its bound came from, or on `fallback` for a
/// bound written in a polymorphic type or recorded with no origin.
///
/// A failed upper bound raises the error its edge's caller gave it
/// ([`EdgeReport`]). One with none is a mismatch labeled `label`, a phrase for what the
/// blamed node is.
pub(super) fn push_barrier_failures(
    solver: &mut Solver,
    errors: &mut Vec<LocatedInferError>,
    fallback: NodeId,
    label: &str,
) {
    use crate::ccl::infer::solver::barrier::{BarrierFailure, solve_barrier_vars};
    use crate::ccl::infer_var::Origin;
    let blame = |origin: Option<Origin>| match origin {
        Some(Origin::Node(node)) => node,
        Some(Origin::Written(_)) | None => fallback,
    };
    for failure in solve_barrier_vars(solver) {
        match failure {
            BarrierFailure::Escape {
                names,
                resolved,
                origin,
            } => {
                let error = InferError::OpaqueEscape {
                    names,
                    ty: Box::new(resolved),
                };
                push_coalesce_err(errors, error, blame(origin));
            }
            BarrierFailure::Upper {
                error,
                origin,
                report,
                failure,
            } => {
                let node = blame(origin);
                let error = match report.as_deref() {
                    Some(EdgeReport::Fixed(error)) => error.clone(),
                    Some(EdgeReport::Labeled(at)) => map_constrain_err(solver, error, at),
                    None => map_constrain_err(solver, error, label),
                };
                errors.push(LocatedInferError::new(error, node).with_failure(failure));
            }
        }
    }
}

/// Coalesce `expr`: its errors, and each definition the walk checked alone
/// ([`CoalesceCtx::checked_alone`]), settled as `expr` is.
pub(super) fn coalesce_pass(
    solver: &mut Solver,
    expr: &mut Expr,
    bound_at_annotation: std::collections::HashSet<Name>,
    definition_telescopes: HashMap<Name, crate::ccl::infer_var::Telescope>,
    instances: Rc<InstanceTable>,
    retained: RetainedEmission,
) -> (Vec<LocatedInferError>, Vec<Expr>) {
    let mut ctx = CoalesceCtx {
        pass: Pass::Write,
        plan: Plan::default(),
        replay: HashMap::new(),
        walked_predicates: HashMap::new(),
        instance_functions: instances.function_binders().cloned().collect(),
        instances,
        defining: Vec::new(),
        scope: Vec::new(),
        binders: Default::default(),
        bound_at_annotation,
        definition_telescopes,
        replay_bodies: retained.bodies,
        replay_scopes: vec![retained.scope],
        current_node: expr.node_id(),
        failed_type_vars: HashMap::new(),
        reported_at: HashMap::new(),
        discarded_sources: HashMap::new(),
        checked_alone: Vec::new(),
        lambda_params: Vec::new(),
        errors: Vec::new(),
        pred_memo: PredMemo::new(),
        let_shadows: Vec::new(),
        generalized_lets: HashMap::new(),
        spliced: HashMap::new(),
        coalesced_by_origin: HashMap::new(),
        discarding: false,
        specializing: Vec::new(),
        placed: Vec::new(),
        opaque_params_at: Vec::new(),
        assumptions: Vec::new(),
        occurrences: OccurrenceIndex::default(),
        in_held: 0,
        predicates_in_progress: Vec::new(),
        held_on_path: Vec::new(),
        #[cfg(debug_assertions)]
        skipped_as_generalized: std::collections::HashSet::new(),
    };
    // Before the walk, because the walk cannot reach the literal first: the `Apply` arm
    // descends into `function` before `argument` on purpose, so a comprehension over an
    // inline `[]` reads the lambda's parameter before it ever sees the list. See
    // [`pin_empty_list_element`] for what the pin is and why it runs here.
    ctx.occurrences.add_roots(expr);
    pin_unreached_values(solver, expr, 0, &mut ctx);
    coalesce_node(solver, expr, 0, &mut ctx);
    debug_assert!(
        ctx.scope.is_empty() && ctx.placed.is_empty() && ctx.specializing.is_empty(),
        "coalesce scope must be balanced: every frame/shadow pushed during the \
         walk is popped when its binder's subtree completes"
    );
    settle_open_memberships(solver, &mut ctx);
    // The write pass's errors are reported where the stamp pass reaches their nodes.
    for error in std::mem::take(&mut ctx.errors) {
        ctx.replay.entry(error.node_id).or_default().push(error);
    }
    ctx.pass = Pass::Stamp;
    ctx.current_node = expr.node_id();
    // The stamp pass reads the graph the write pass left, and records nothing on it.
    crate::ccl::infer::solver::compact::reading_fixed_graph(solver, |solver| {
        coalesce_node(solver, expr, 0, &mut ctx);
        specialize_generic_type_lets(solver, expr, &ctx);
    });
    debug_assert!(
        ctx.plan.specs.iter().all(|spec| spec.clone.is_none()),
        "the stamp pass left a planned specialization unstamped"
    );
    debug_assert!(
        ctx.replay.is_empty(),
        "the stamp pass missed errors at nodes {:?}",
        ctx.replay.keys().collect::<Vec<_>>()
    );
    // Preserve the original errors if a release build misses a node carrying one.
    let mut unreached: Vec<_> = std::mem::take(&mut ctx.replay)
        .into_values()
        .flatten()
        .collect();
    unreached.sort_by_key(|e| e.node_id);
    ctx.errors.extend(unreached);
    decide_suspended_memberships(solver, expr.node_id(), &mut ctx);
    debug_assert!(
        ctx.scope.is_empty(),
        "coalesce scope must be balanced: every frame/shadow pushed during the \
         walk is popped when its binder's subtree completes"
    );
    // Every node's capabilities are known once inference ends, those of a node the walk
    // resolves no type at included.
    settle_capabilities(solver, expr);
    for def in &mut ctx.checked_alone {
        settle_capabilities(solver, def);
    }
    (ctx.errors, ctx.checked_alone)
}

/// Hold, in every type of `expr`, the specializations its reads of a generalized definition need
/// in place of the definition: a held `let f = 𝑑 in 𝑇` reading `f` at an instantiation the tree
/// specialized `f` at as `f₁` becomes `let f₁ = 𝑑₁ in 𝑇[f ↦ f₁]`, as the tree's `let` did. A
/// read matches the specialization whose instantiation resolves to the type the read has.
///
/// Runs once the stamp pass has spliced every specialization ([`CoalesceCtx::spliced`]): a type
/// holding the definition stands outside its scope, before or after it in the walk.
fn specialize_generic_type_lets(solver: &mut Solver, expr: &mut Expr, ctx: &CoalesceCtx) {
    if ctx.generalized_lets.is_empty() {
        return;
    }
    let mut held = GenericTypeLets {
        ctx,
        solver,
        specs: HashMap::new(),
    };
    let _g = crate::ccl::provenance::enter(
        expr.node_id(),
        "mono.type_let_specialize",
        crate::ccl::provenance::Nature::Machinery,
    );
    held.in_expr(expr);
}

/// What [`specialize_generic_type_lets`] rewrites a held generalized definition with.
struct GenericTypeLets<'a> {
    ctx: &'a CoalesceCtx,
    solver: &'a mut Solver,
    /// Each generalized `let`'s spliced specializations by its node, each with the type it was
    /// instantiated at, its binder and its definition: resolved when a type first holds the
    /// `let` ([`Self::specs_of`]).
    specs: HashMap<NodeId, Vec<(Type, Name, Rc<crate::ccl::ty::HeldTerm>)>>,
}

impl GenericTypeLets<'_> {
    /// The spliced specializations of the generalized `let` at `node`
    /// ([`CoalesceCtx::spliced`]), each with the type it was instantiated at.
    fn specs_of(&mut self, node: NodeId) -> Vec<(Type, Name, Rc<crate::ccl::ty::HeldTerm>)> {
        if let Some(specs) = self.specs.get(&node) {
            return specs.clone();
        }
        let mut specs = Vec::new();
        for (i, planned) in self.ctx.plan.specs.iter().enumerate() {
            if planned.let_node != node {
                continue;
            }
            let Some((name, definition)) = self.ctx.spliced.get(&i) else {
                continue;
            };
            if let Ok(at) = resolve_var_type(self.solver, &planned.instantiation) {
                specs.push((at, name.clone(), Rc::clone(definition)));
            }
        }
        self.specs.insert(node, specs.clone());
        specs
    }

    fn in_expr(&mut self, e: &mut Expr) -> bool {
        let mut changed = false;
        e.walk_type_slots_mut(|t| changed |= self.in_type(t));
        e.walk_children_mut(|c| changed |= self.in_expr(c));
        changed
    }

    /// Rewrite each held term of `ty` that holds a generalized definition, as a fresh copy.
    fn in_held_terms(&mut self, ty: &mut Type) -> bool {
        let mut changed = false;
        for quoted in ty.held_terms_mut() {
            let mut term = quoted.held().clone_preserving_ids();
            if self.in_expr(&mut term) {
                let copy =
                    crate::ccl::ty::HeldTerm::derived(Duplicate::duplicate(&term), quoted.held());
                quoted.replace_held(copy);
                changed = true;
            }
        }
        changed
    }

    fn in_type(&mut self, ty: &mut Type) -> bool {
        let mut changed = false;
        if let Type::Refinement(_, refinements) = ty {
            refinements.rewrite_each(|_, r| {
                let mut term = r.predicate.clone_preserving_ids();
                if self.in_expr(&mut term) {
                    *r = crate::ccl::Refinement::born(crate::ccl::ty::HeldTerm::derived(
                        Duplicate::duplicate(&term),
                        &r.predicate,
                    ));
                    changed = true;
                }
            });
        } else {
            changed |= self.in_held_terms(ty);
        }
        ty.walk_children_mut(|c| changed |= self.in_type(c));
        if let Type::Let(l) = ty
            && let Some(&node) = self.ctx.generalized_lets.get(&l.name)
        {
            let specs = self.specs_of(node);
            let name = l.name.clone();
            let mut body = l.body.clone();
            let mut used: Vec<usize> = Vec::new();
            rename_reads_in_type(&mut body, &name, &mut |read_ty: &Type| {
                let at = specs
                    .iter()
                    .position(|(at, _, _)| at == read_ty)
                    .unwrap_or_else(|| {
                        panic!(
                            "internal error: a type holds the generalized definition of `{name}` \
                             and reads it at {read_ty}, which no specialization of it has"
                        )
                    });
                if !used.contains(&at) {
                    used.push(at);
                }
                specs[at].1.clone()
            });
            *ty = used.iter().fold(body, |body, &at| {
                let (_, spec, definition) = &specs[at];
                crate::ccl::ty::TypeLet::innermost(spec.clone(), Rc::clone(definition), body)
            });
            changed = true;
        }
        changed
    }
}

/// Rename each read of `name` in the terms `ty` holds to the binder `to` picks for the read's
/// type, each renamed term a fresh copy.
fn rename_reads_in_type(ty: &mut Type, name: &Name, to: &mut dyn FnMut(&Type) -> Name) -> bool {
    fn in_expr(e: &mut Expr, name: &Name, to: &mut dyn FnMut(&Type) -> Name) -> bool {
        let mut changed = false;
        if let TypedExprNode::Var(n) = &e.node
            && n == name
        {
            e.node = TypedExprNode::Var(to(&e.ty));
            changed = true;
        }
        e.walk_type_slots_mut(|t| changed |= rename_reads_in_type(t, name, to));
        e.walk_children_mut(|c| changed |= in_expr(c, name, to));
        changed
    }
    let mut changed = false;
    if let Type::Refinement(_, refinements) = ty {
        refinements.rewrite_each(|_, r| {
            let mut term = r.predicate.clone_preserving_ids();
            if in_expr(&mut term, name, to) {
                *r = crate::ccl::Refinement::born(crate::ccl::ty::HeldTerm::derived(
                    Duplicate::duplicate(&term),
                    &r.predicate,
                ));
                changed = true;
            }
        });
    } else {
        for quoted in ty.held_terms_mut() {
            let mut term = quoted.held().clone_preserving_ids();
            if in_expr(&mut term, name, to) {
                let copy =
                    crate::ccl::ty::HeldTerm::derived(Duplicate::duplicate(&term), quoted.held());
                quoted.replace_held(copy);
                changed = true;
            }
        }
    }
    ty.walk_children_mut(|c| changed |= rename_reads_in_type(c, name, to));
    changed
}

/// Settle `expr` as its run ends ([`Settler`]): every capability value and ordering requirement
/// it holds, those of the terms its types hold included.
///
/// A run that fails before coalesce settles here too ([`super::run_once`]): the passes after a
/// failed inference still read the tree.
pub(super) fn settle_capabilities(solver: &mut Solver, expr: &mut Expr) {
    use crate::ccl::infer::solver::held::HoldsSolverState;
    // The walk covers the whole tree, so it reaches every occurrence of each held term, which
    // replacing requires.
    let memo = PredMemo::replacing();
    expr.rewrite_held(&mut Settler::new(solver, &memo, &mut ReadSets::default()));
}

/// Panic on anything of the run's left in `expr` once inference has closed it: a node's
/// capabilities, or a function type's, that still read a variable, an ordering requirement
/// the run has not closed, or a call obligation. A term a type holds is included.
/// A pass after inference would read the run's state when it reads one.
#[cfg(debug_assertions)]
pub(super) fn assert_capabilities_settled(expr: &Expr) {
    assert_settled(expr, &mut std::collections::HashSet::new());
}

/// Panic on a capability variable, an ordering requirement not closed, or a call obligation that
/// `value` still holds once the run is closed ([`assert_capabilities_settled`]), inside a closed
/// requirement included. `seen` holds the held terms already checked, which types share.
#[cfg(debug_assertions)]
pub(super) fn assert_settled(
    value: &dyn crate::ccl::infer::solver::held::HoldsSolverState,
    seen: &mut std::collections::HashSet<*const Expr>,
) {
    use crate::ccl::infer::solver::held::{Held, HeldKey, HeldVisitor};
    type Scope = std::collections::HashSet<HeldKey>;
    struct Settled<'s> {
        seen: &'s mut std::collections::HashSet<*const Expr>,
        scopes: Vec<Scope>,
        scoped_seen: std::collections::HashSet<(*const Expr, Vec<*const crate::ccl::ty::PolyType>)>,
        scope_ids: Vec<*const crate::ccl::ty::PolyType>,
    }
    impl HeldVisitor for Settled<'_> {
        fn held(&mut self, held: Held) {
            if held.is_quantified() {
                assert!(
                    self.scopes.iter().any(|scope| scope.contains(&held.key())),
                    "a quantified handle {:?} is not declared in the enclosing type",
                    held.key()
                );
                return;
            }
            match held {
                Held::Capability(var) => panic!(
                    "the capability variable {var:?} is still held once inference has closed capabilities"
                ),
                Held::Ordering(r) => assert!(
                    r.ordering().is_some_and(|order| order.decided.is_some()),
                    "an ordering requirement is not closed once inference has closed capabilities"
                ),
                Held::Obligation(_) => {
                    panic!("a call obligation survived closing its inference run")
                }
                Held::Infer(_) | Held::FunKind(_) => {}
            }
        }

        fn type_node(&mut self, ty: &Type) {
            if let Type::Poly(poly) = ty {
                self.scopes.push(poly.declared_handles());
                self.scope_ids.push(Rc::as_ptr(poly));
            }
        }

        fn leave_type(&mut self, ty: &Type) {
            if matches!(ty, Type::Poly(_)) {
                self.scopes.pop();
                self.scope_ids.pop();
            }
        }

        fn enter_term(&mut self, term: &Rc<crate::ccl::ty::HeldTerm>) -> bool {
            let ptr = std::ptr::from_ref::<Expr>(term);
            if self.scopes.is_empty() {
                self.seen.insert(ptr)
            } else {
                self.scoped_seen.insert((ptr, self.scope_ids.clone()))
            }
        }
    }

    value.walk_held(&mut Settled {
        seen,
        scopes: Vec::new(),
        scoped_seen: Default::default(),
        scope_ids: Vec::new(),
    });
}

/// Close what a run hands back besides its tree, as [`settle_capabilities`] closes the tree:
/// each type an error holds, each scheme the run records, and each capability the run's top
/// level holds. Nothing the run recorded is left in them to be read once it ends.
pub(super) fn close_outputs(
    solver: &mut Solver,
    errors: &mut [LocatedInferError],
    schemes: &mut [super::NotedScheme],
    top_level: &mut [crate::ccl::capabilities::LocatedCapability],
) {
    use crate::ccl::infer::solver::held::HoldsSolverState;
    let memo = PredMemo::replacing();
    let read = &mut ReadSets::default();
    let mut settler = Settler::new(solver, &memo, read);
    for e in errors {
        e.error.map_types(&mut |ty| {
            let mut ty = ty.clone();
            ty.rewrite_held(&mut settler);
            ty
        });
    }
    for noted in schemes {
        let mut ty = Type::Poly(Rc::new(noted.scheme.poly.clone()));
        ty.rewrite_held(&mut settler);
        let Type::Poly(poly) = ty else {
            unreachable!("settlement keeps the scheme's declarations")
        };
        noted.scheme.poly = (*poly).clone();
        if let Some(callable) = &mut noted.callable {
            callable.rewrite_held(&mut settler);
        }
    }
    for capability in top_level {
        capability.item.rewrite_held(&mut settler);
    }
}

/// What a settling pass remembers: each pending value it has read, by allocation
/// ([`crate::ccl::capabilities::Capabilities::set_reading`]), and each ordering requirement it
/// has closed by operand allocation or is closing by proof identity. Views of one proof may
/// carry different operands.
#[derive(Default)]
pub(super) struct ReadSets {
    read: crate::ccl::capabilities::ReadValues,
    closed: HashMap<
        *const crate::ccl::capabilities::OrderableIfRequiredBy,
        (
            Rc<crate::ccl::capabilities::OrderableIfRequiredBy>,
            crate::ccl::capabilities::Requirement,
        ),
    >,
    closing: HashMap<u32, Closing>,
}

/// An ordering requirement a settling pass is closing: the run's answer for it, and the stand-in
/// a requirement nested in its own parts is closed to, once made.
struct Closing {
    satisfied: bool,
    nested: Option<crate::ccl::capabilities::Requirement>,
}

/// The rewrite that closes a run's state as the run ends
/// ([`crate::ccl::infer::solver::held::HoldsSolverState::rewrite_held`]). Each capability value
/// becomes the set it resolves to, its raised exceptions at their resolved types. Each ordering
/// requirement the run has not closed is closed ([`crate::ccl::capabilities::Requirement::closed`]):
/// whether it is satisfied is decided now, while its capabilities can still say whether an
/// effect input is open, and what it holds is settled by this same rewrite. A requirement a run
/// closed is entered like any value. A term a type holds is settled where it stands.
///
/// A requirement's capabilities can hold the requirement itself, a loop's body requiring what the
/// loop does. One met inside its own parts is closed to the run's answer with no capabilities:
/// rendering a requirement writes only the effects it reads, and its answer is decided.
pub(super) struct Settler<'s> {
    solver: &'s mut Solver,
    memo: &'s PredMemo,
    read: &'s mut ReadSets,
    /// How many requirements being closed enclose the value being rewritten.
    closing: usize,
}

impl<'s> Settler<'s> {
    pub(super) fn new(solver: &'s mut Solver, memo: &'s PredMemo, read: &'s mut ReadSets) -> Self {
        Settler {
            solver,
            memo,
            read,
            closing: 0,
        }
    }

    /// Rewrite the parts of `r`, a requirement being closed, resolving the types they hold.
    fn close_parts(&mut self, r: &mut crate::ccl::capabilities::Requirement) {
        self.closing += 1;
        r.rewrite_ordering_parts(self);
        self.closing -= 1;
    }
}

impl crate::ccl::infer::solver::held::HeldRewriter for Settler<'_> {
    fn type_node(&mut self, ty: &mut Type) -> bool {
        if let Type::Poly(poly) = ty {
            super::solver::generalize::close_captured_capabilities(self.solver, Rc::make_mut(poly))
        } else {
            false
        }
    }

    /// Inside a requirement being closed, a variable resolves as a node's type does: the
    /// closed requirement reads what is left of the run once the run has ended. Elsewhere it is
    /// kept: coalesce decides a node's types, and an error's are reported as found.
    fn type_variable(&mut self, ty: &Type) -> Option<Type> {
        if self.closing == 0 {
            return None;
        }
        resolve_var_type(self.solver, ty).ok()
    }

    fn capabilities(
        &mut self,
        capabilities: &crate::ccl::capabilities::Capabilities,
    ) -> Option<crate::ccl::capabilities::Capabilities> {
        use crate::ccl::capabilities::{Capabilities, Effect, Repr};
        if capabilities.has_quantified_parts() {
            // The rewriter settles any live parts and retains the quantified union.
            return None;
        }
        match capabilities.repr() {
            Repr::Clause(clause)
                if !clause.is_materialized()
                    || !clause
                        .set
                        .causes
                        .iter()
                        .any(|e| matches!(e, Effect::Raise(_))) =>
            {
                None
            }
            Repr::Clause(_) | Repr::Var(_) | Repr::Split { .. } | Repr::Children(_) => {
                Some(Capabilities::known(
                    capabilities
                        .set_reading(self.solver, &mut self.read.read)
                        .with_raises_resolved(self.solver),
                ))
            }
        }
    }

    fn ordering(
        &mut self,
        r: &crate::ccl::capabilities::Requirement,
    ) -> Option<crate::ccl::capabilities::Requirement> {
        use crate::ccl::capabilities::Capabilities;
        let order = r.ordering().expect("an ordering requirement");
        if order.quantified || order.decided.is_some() {
            return None;
        }
        let key = Rc::as_ptr(order);
        if let Some((_, done)) = self.read.closed.get(&key) {
            return Some(done.clone());
        }
        if let Some(closing) = self.read.closing.get_mut(&order.id) {
            if let Some(nested) = &closing.nested {
                return Some(nested.clone());
            }
            let satisfied = closing.satisfied;
            let mut nested = r.closed(
                self.solver,
                order.positions.clone(),
                Capabilities::none(),
                satisfied,
            );
            closing.nested = Some(nested.clone());
            self.close_parts(&mut nested);
            if let Some(closing) = self.read.closing.get_mut(&order.id) {
                closing.nested = Some(nested.clone());
            }
            return Some(nested);
        }
        let satisfied = r.is_satisfied(self.solver);
        self.read.closing.insert(
            order.id,
            Closing {
                satisfied,
                nested: None,
            },
        );
        let mut done = r.closed(
            self.solver,
            order.positions.clone(),
            order.capabilities.clone(),
            satisfied,
        );
        self.close_parts(&mut done);
        self.read.closing.remove(&order.id);
        self.read
            .closed
            .insert(key, (Rc::clone(order), done.clone()));
        Some(done)
    }

    fn held_term(&mut self, held: &mut dyn crate::ccl::ty::TermHolder) -> bool {
        use crate::ccl::infer::solver::held::HoldsSolverState;
        let memo = self.memo;
        crate::ccl::infer::solver::held::rewrite_held_term(memo, held, |term| {
            term.rewrite_held(self)
        })
    }
}

/// What a run closes as it ends (`src/ccl/design/type-inference.md`, "A run closes what it
/// hands back"): each inference variable left in what it hands back becomes the
/// [`Type::Undetermined`] it stands for, and each funkind variable it minted an unowned one
/// minted alike ([`crate::ccl::ty::FunKindVar::closed`]), one per variable. Closing reads
/// nothing recorded on a variable: coalesce has decided every type a node holds, and an
/// error's types are reported as found.
///
/// Closing is a rewrite of held state ([`crate::ccl::infer::solver::held::HeldRewriter`]), so it
/// reaches every part a walk of held state reports. A held term is rebuilt through `memo` only
/// where closing changes it, so one that holds no variable of the run keeps its allocation, and no
/// copy of it with its ids lives beside it.
pub(super) struct Closer<'m> {
    memo: &'m PredMemo,
    kinds: HashMap<crate::ccl::ty::FunKindVarId, Rc<crate::ccl::ty::FunKindVar>>,
}

impl<'m> Closer<'m> {
    pub(super) fn new(memo: &'m PredMemo) -> Self {
        Closer {
            memo,
            kinds: HashMap::new(),
        }
    }

    /// Close `ty` in place, the terms it holds included; whether it held a variable of the run.
    pub(super) fn ty(&mut self, ty: &mut Type) -> bool {
        use crate::ccl::infer::solver::held::HoldsSolverState;
        ty.rewrite_held(self)
    }

    /// Close every type slot and capability slot of `expr` and of each term under it; whether
    /// it held a variable of the run.
    pub(super) fn expr(&mut self, expr: &mut Expr) -> bool {
        use crate::ccl::infer::solver::held::HoldsSolverState;
        expr.rewrite_held(self)
    }

    /// Close each type and term `error` holds, its labels' included.
    pub(super) fn error(&mut self, error: &mut LocatedInferError) {
        error.map_types(&mut |ty| {
            let mut ty = ty.clone();
            self.ty(&mut ty);
            ty
        });
        if let InferError::NoJoinOverBinder { predicate, .. } = &mut error.error {
            let mut term = predicate.clone_preserving_ids();
            if self.expr(&mut term) {
                *predicate = Rc::new(term);
            }
        }
    }

    /// A funkind variable's closed copy, one per variable.
    fn kind(&mut self, k: &Rc<crate::ccl::ty::FunKindVar>) -> Rc<crate::ccl::ty::FunKindVar> {
        if let Some(closed) = self.kinds.get(&k.uid) {
            return Rc::clone(closed);
        }
        // A proxy binds its original's binders, so its copy binds those of the original's copy.
        let owner = k.binders_of().map(|owner| self.kind(owner));
        let closed = k.closed(owner);
        self.kinds.insert(k.uid, Rc::clone(&closed));
        closed
    }
}

impl crate::ccl::infer::solver::held::HeldRewriter for Closer<'_> {
    fn type_variable(&mut self, ty: &Type) -> Option<Type> {
        match ty {
            Type::Infer(v) => Some(Type::Undetermined(v.uid)),
            _ => None,
        }
    }

    /// A funkind variable no run minted is kept: no run recorded on it.
    fn fun_kind_variable(
        &mut self,
        k: &Rc<crate::ccl::ty::FunKindVar>,
    ) -> Option<Rc<crate::ccl::ty::FunKindVar>> {
        k.home().is_some().then(|| self.kind(k))
    }

    fn obligation(&mut self, slot: &mut CallObligation) -> bool {
        // A scheme's premise reference is part of its type, not run-owned proof state.
        if matches!(slot, CallObligation::Placed(_)) {
            *slot = CallObligation::Unplaced;
            true
        } else {
            false
        }
    }

    fn held_term(&mut self, held: &mut dyn crate::ccl::ty::TermHolder) -> bool {
        use crate::ccl::infer::solver::held::HoldsSolverState;
        let memo = self.memo;
        crate::ccl::infer::solver::held::rewrite_held_term(memo, held, |term| {
            term.rewrite_held(self)
        })
    }
}

/// Check term and witness references in each node's type against its enclosing scope.
///
/// Runs in every build after coalescing. A witness retained during bottom-up materialization
/// must be bound in the complete tree; bound recording checks term names, not witnesses.
/// Each violation returns a `ScopeViolation` blamed on the node carrying the ill-scoped type.
/// See `src/ccl/design/type-inference.md`, "The witness context".
pub(super) fn check_scope_valid(
    expr: &Expr,
    scope: &BTreeSet<Name>,
    errors: &mut Vec<LocatedInferError>,
) {
    // A failed definition has no value to discharge (ScopeExit::Keep), so its name can occur
    // in types above its `let`. It is present only in an error-bearing tree; admitting its name
    // does not admit a successful transparent definition whose name escaped substitution. An
    // opaque binder is bound by its function body, or by the tree's top level, as inference
    // binds it ([`crate::ccl::infer_var::body_opaque_binders`]).
    let mut scope = scope.clone();
    collect_kept_let_binders(expr, &mut scope);
    scope.extend(crate::ccl::infer_var::body_opaque_binders(expr));
    check_scope_valid_go(expr, &scope, errors)
}

/// Record let binders whose definitions cannot be discharged and return whether the subtree
/// holds a recovery placeholder. One postorder walk supplies both facts.
fn collect_kept_let_binders(expr: &Expr, out: &mut BTreeSet<Name>) -> bool {
    if let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = &expr.node
    {
        let failed = collect_kept_let_binders(bound_expr, out);
        let body_failed = collect_kept_let_binders(body, out);
        if failed {
            out.insert(binding.name.clone());
        }
        return failed || body_failed;
    }
    let mut failed = matches!(expr.node, TypedExprNode::Error);
    expr.walk_children(|child| failed |= collect_kept_let_binders(child, out));
    failed
}

fn check_scope_valid_go(expr: &Expr, scope: &BTreeSet<Name>, errors: &mut Vec<LocatedInferError>) {
    // A function body binds its opaque binders for the whole of itself.
    let with_body_binders;
    let scope = match &expr.node {
        TypedExprNode::Lambda { body, .. } => {
            let mut s = scope.clone();
            s.extend(crate::ccl::infer_var::body_opaque_binders(body));
            with_body_binders = s;
            &with_body_binders
        }
        _ => scope,
    };
    // The construction boundary holds from the outside too: a coalesced type is
    // stored, so every dependent function in it spells its own binder as an index.
    // The opening tripwires (`subst::open_codomain`, this file's `Fun`/`Fun` arm)
    // fire once a name-spelled reference has already escaped its binder; this
    // catches the type that carries one before anything reads it.
    #[cfg(debug_assertions)]
    debug_assert!(
        crate::ccl::subst::name_spelled_stored_binders(&expr.ty).is_empty(),
        "a stored function's codomain references its own binder by name ({:?}): built \
         field-wise instead of through `Type::pi`/`pi_kinded`/`fun_like`, which close — at {}",
        crate::ccl::subst::name_spelled_stored_binders(&expr.ty),
        symbolic(expr),
    );
    // A sum binds its witnesses within its own type and nowhere else, so a node's type names
    // only the witnesses its own sums bind. Checked on the complete tree, after coalescing has
    // settled every type.
    if crate::ccl::ty::has_free_witness_ref(&expr.ty, &[]) {
        errors.push(LocatedInferError::new(
            InferError::ScopeViolation {
                at: symbolic(expr),
                ty: Box::new(expr.ty.clone()),
                unbound: vec!["a witness reference free in its node's type".to_string()],
            },
            expr.node_id(),
        ));
    }

    let unbound = crate::ccl::subst::scope_gaps(&expr.ty, |n| scope.contains(n));
    if !unbound.is_empty() {
        errors.push(LocatedInferError::new(
            InferError::ScopeViolation {
                at: symbolic(expr),
                ty: Box::new(expr.ty.clone()),
                unbound: unbound.iter().map(|n| n.to_string()).collect(),
            },
            expr.node_id(),
        ));
    }
    // The binders are the ones `for_each_scoped_item` states for every node, so a node that
    // introduces one is checked under it without this walk restating which nodes bind. A
    // scope's children are consecutive, so one extended set serves the whole run.
    let mut opened: Option<(Binders<'_>, BTreeSet<Name>)> = None;
    for_each_scoped_item(expr, &mut |item| {
        let ScopedItem::Child {
            expr: child,
            binders,
        } = item
        else {
            return;
        };
        if binders.is_empty() {
            check_scope_valid_go(child, scope, errors);
            return;
        }
        if !opened
            .as_ref()
            .is_some_and(|(open, _)| open.is_same_scope(binders))
        {
            let mut s = scope.clone();
            s.extend(binders.names().cloned());
            opened = Some((binders, s));
        }
        let (_, s) = opened.as_ref().expect("opened above");
        check_scope_valid_go(child, s, errors);
    });
}

/// Resolve a type that may contain inference variables into a concrete
/// `Type`, via the compact → simplify → coalesce pipeline.
/// Whether every path through `e` raises, so that it has no value: a `raise`, and a `try`,
/// a conditional, or a statement sequence all of whose values are one.
fn never_has_value(e: &Expr) -> bool {
    match &e.node {
        TypedExprNode::Raise { .. } => true,
        TypedExprNode::Try { body, handlers } => {
            never_has_value(body) && handlers.iter().all(|h| never_has_value(&h.body))
        }
        TypedExprNode::Case { branches, .. } => {
            !branches.is_empty() && branches.iter().all(|b| never_has_value(&b.body))
        }
        TypedExprNode::Let { body, .. }
        | TypedExprNode::ExprStmt { body, .. }
        | TypedExprNode::MutDecl { body, .. } => never_has_value(body),
        _ => false,
    }
}

/// The type a node with no value stands at ([`never_has_value`]), from `ty`, the variable
/// emission gave it: no value reaches it, so it is what its position expects, the bound the
/// join or the use above it puts on it, or `Unit` where nothing does, as for a `raise`
/// standing as a statement.
fn stands_at(solver: &mut Solver, ty: &Type) -> Type {
    // The bound above may be another node with no value, a `try` whose every path raises
    // inside one that has a value: its own bound is what both stand at.
    let mut current = ty.clone();
    let mut seen = std::collections::HashSet::new();
    while let Type::Infer(v) = &current {
        if !seen.insert(v.uid) {
            break;
        }
        let Some(upper) = v.bounds(solver).upper().first().map(|b| b.ty.clone()) else {
            break;
        };
        if let Ok(resolved) = resolve_var_type(solver, &upper)
            && !crate::ccl::subst::type_contains_infer(&resolved)
        {
            return resolved;
        }
        current = upper;
    }
    Type::Base(crate::ccl::BaseType::Unit)
}

pub(crate) fn resolve_var_type(solver: &mut Solver, ty: &Type) -> Result<Type, CoalesceError> {
    resolve_var_type_with(solver, ty, false)
}

/// [`resolve_var_type`], with each position's contribution origins collected where `origins`
/// holds: what a failure reported at a position reads
/// ([`compact_type_with_origins`](crate::ccl::infer::solver::compact::compact_type_with_origins)).
fn resolve_var_type_with(
    solver: &mut Solver,
    ty: &Type,
    origins: bool,
) -> Result<Type, CoalesceError> {
    // A generalized type is born after inference, resolved: the solver has nothing to say about it
    // (`src/ccl/design/type-parameters.md`, "Generalized types").
    if crate::ccl::generalize::holds_generalized_type(ty)
        && !crate::ccl::subst::type_contains_infer(ty)
    {
        return Ok(ty.clone());
    }
    let compacted = if origins {
        crate::ccl::infer::solver::compact::compact_type_with_origins(solver, ty)
    } else {
        compact_type(solver, ty)
    };
    let resolved = resolve_compact(solver, compacted)?;
    #[cfg(debug_assertions)]
    if let Type::Infer(v) = ty {
        assert_resolves_in_scope(v, &resolved);
    }
    Ok(resolved)
}

fn resolve_compact(
    solver: &mut Solver,
    graph: super::solver::compact::CompactGraph,
) -> Result<Type, CoalesceError> {
    super::solver::coalesce::refuse_param_joined_with_outer_variable(solver, &graph)?;
    coalesce_compact(solver, &simplify_type::simplify_type_for_resolution(graph))
}

/// Resolve the contributions to a join independently of demands on its result.
pub(super) fn resolve_join(solver: &mut Solver, ty: &Type) -> Result<Type, CoalesceError> {
    let graph = compact_type_polarity_only(solver, ty);
    resolve_compact(solver, graph)
}

/// The position where `ty` fails to resolve, or `None` where the failure names none.
///
/// [`resolve_var_type`] coalesces the simplified graph, and simplification drops variables
/// from positions. It drops no contribution, so the unsimplified graph fails at the same
/// position, which still lists them.
pub(super) fn failing_position(solver: &mut Solver, ty: &Type) -> Option<FailedPosition> {
    let compacted = crate::ccl::infer::solver::compact::compact_type_with_origins(solver, ty);
    let error = crate::ccl::infer::solver::coalesce::refuse_param_joined_with_outer_variable(
        solver, &compacted,
    )
    .and_then(|()| coalesce_compact(solver, &compacted).map(drop))
    .err()?;
    error.position().cloned()
}

/// Whether a failure at `later` meets the defect reported at `reported`: the variables merged
/// at one include the other's, or the births of the contributions at one include the other's.
///
/// A variable a failing position merges carries the conflict to every position merging it.
/// Closing an edge copies a variable's concrete bounds to the next one, and a copy keeps the
/// birth of what it copies, so a position the conflict reached only by copies merges none of
/// the failing variables and is known by the births. A position holding every contribution
/// born where the other's were holds the values that conflicted there.
fn meets_reported(reported: &FailedPosition, later: &FailedPosition) -> bool {
    fn nested<T: Ord>(a: &BTreeSet<T>, b: &BTreeSet<T>) -> bool {
        !a.is_empty() && !b.is_empty() && (a.is_subset(b) || b.is_subset(a))
    }
    let vars = |p: &FailedPosition| p.vars.iter().copied().collect::<BTreeSet<InferVarId>>();
    nested(&vars(reported), &vars(later))
        || reported
            .origins
            .known()
            .zip(later.origins.known())
            .is_some_and(|(a, b)| nested(&a, &b))
}

/// Hold a variable to the invariant every vacuity test relies on: it resolves to a type naming
/// its telescope's binders and nothing else (`src/ccl/design/type-inference.md`, "The
/// invariant"). The record-time check holds each bound to it as recorded, but a bound holding a
/// variable says nothing there about what that variable resolves to, so only the resolved type
/// shows the whole of it.
#[cfg(debug_assertions)]
fn assert_resolves_in_scope(v: &crate::ccl::InferVar, resolved: &Type) {
    let outside: Vec<Name> = crate::ccl::subst::type_free_vars(resolved)
        .into_iter()
        .filter(|n| !v.telescope.contains(n))
        .collect();
    assert!(
        outside.is_empty(),
        "?{} resolved to `{resolved}`, which names {outside:?} outside its telescope {:?} \
         (see type-inference.md, \"The invariant\")",
        v.uid,
        v.telescope,
    );
}

/// Tags whose scrutinee payload received a value, before pinning can supply one.
#[cfg(debug_assertions)]
fn inhabited_scrutinee_tags(solver: &mut Solver, scrutinee: Option<&Expr>) -> BTreeSet<Label> {
    let Some(Ok(reached)) = scrutinee.map(|s| coalesce_positive(solver, &s.ty)) else {
        return BTreeSet::new();
    };
    let Type::Variant(tags, _) = crate::ccl::ccl_utils::strip_refinements_in(solver, &reached)
    else {
        return BTreeSet::new();
    };
    tags.into_iter()
        .filter_map(|(key, payload)| match key {
            crate::ccl::FieldKey::Name(tag)
                if !matches!(
                    crate::ccl::ccl_utils::strip_refinements_in(solver, &payload),
                    Type::Infer(_)
                ) =>
            {
                Some(tag)
            }
            _ => None,
        })
        .collect()
}

/// Whether a **value** has reached `ty` — as opposed to merely something
/// determining what it must be.
///
/// [`resolve_var_type`] answers the second question: where the polarity-correct
/// walk finds nothing it takes the opposite side instead, so a position carrying
/// only a *demand* still resolves to a type. That is the right answer for
/// materializing a type and the wrong one for deciding whether a position was
/// ever inhabited — an upper bound deposited by the trait-requirement sweep makes
/// a value-free position look settled.
///
/// So this asks the polarity-correct walk alone
/// ([`compact_type_polarity_only`]): a bare variable means nothing flowed here.
fn value_reaches(solver: &mut Solver, ty: &Type) -> bool {
    !matches!(coalesce_positive(solver, ty), Ok(Type::Infer(_)))
}

/// Whether `ty`, a type read by the values that reached it ([`coalesce_positive`]), holds a
/// variable at a position of polarity `pol` that is an output: one no value reached.
///
/// A variable at an input position is read from what its uses demand, so it is not an
/// output here; whether anything reaches it is what [`resolve_var_type`] answers.
fn has_output_variable(ty: &Type, pol: bool) -> bool {
    match ty {
        Type::Infer(_) => pol,
        Type::Fun {
            domain, codomain, ..
        } => has_output_variable(domain, !pol) || has_output_variable(codomain, pol),
        Type::Nominal(decl, args) => args
            .iter()
            .zip(&decl.body().variances)
            .any(|(t, v)| has_output_variable(t, v.polarity(pol))),
        Type::Refinement(base, _) => has_output_variable(base, pol),
        other => other.any_child(|child| has_output_variable(child, pol)),
    }
}

/// [`resolve_var_type`] with the opposite-polarity fallback suppressed — what a
/// value has made of `ty`, never what something demanded of it.
fn coalesce_positive(solver: &mut Solver, ty: &Type) -> Result<Type, CoalesceError> {
    let compacted = compact_type_polarity_only(solver, ty);
    coalesce_compact(solver, &simplify_type(compacted))
}

/// The type a value has given `ty`, or `None` when nothing has flowed there and
/// when the resolution fails.
///
/// What a solver query may assume about an in-scope binder
/// (`src/ccl/design/type-inference.md`, "The scope a query runs in"). The
/// positive reading is the load-bearing part: a binder's slot also carries what
/// its uses demanded of it, and assuming a demand would let an entailment prove
/// itself from the very thing it was asked to establish.
pub(super) fn value_type(solver: &mut Solver, ty: &Type) -> Option<Type> {
    match coalesce_positive(solver, ty) {
        Ok(Type::Infer(_)) | Err(_) => None,
        Ok(resolved) => Some(resolved),
    }
}

/// Resolve a **binder slot** — a type the bottom-up `expr.ty` walk does not
/// reach (a `let`/`letrec`/mutable-variable binder, a `Case` pattern payload, a
/// `for` target).
///
/// Resolving such a slot is two jobs, not one, and doing only the first is a
/// silent defect. [`resolve_var_type`] settles the type's *structure*; the
/// refinement predicates riding it are expression trees hanging off type slots,
/// with their own inference variables, and they are resolved by
/// [`coalesce_type_predicates`] — which is what `coalesce_node` runs for every
/// `expr.ty`. A slot that skips it keeps the pre-coalesce predicate `Rc`: the
/// memo redirects only the occurrences it visits, so the stale copy survives
/// with unresolved variables in a program where nothing else rebuilds the
/// binder (a *value* binding — one that is not generalized, so no
/// [`specialize_use`] re-coalesce reaches it).
fn resolve_binder_slot(
    solver: &mut Solver,
    slot: &mut Type,
    label: impl Fn() -> String,
    level: Level,
    ctx: &mut CoalesceCtx,
) {
    // The write pass specializes the uses in the slot's predicates; resolving it is the stamp
    // pass's.
    if ctx.pass == Pass::Write {
        walk_type_predicates(solver, slot, level, ctx);
        return;
    }
    let source = slot.clone();
    let (resolved, pending) =
        crate::ccl::infer::solver::coalesce::collecting_memberships(solver, |solver| {
            resolve_var_type(solver, slot)
        });
    match resolved {
        Ok(ty) => *slot = ty,
        Err(err) => {
            ctx.push_type_error(solver, slot, map_coalesce_err(err, &label()));
        }
    }
    coalesce_type_predicates(solver, slot, level, ctx);
    decide_memberships(solver, &source, pending, level, ctx, &|_| label());
}

/// Resolve a node's capabilities and its own where they are still pending, as coalesce resolves
/// the node's type (`src/ccl/design/type-inference.md`, "Capabilities on every expression").
fn settle_node_capabilities(solver: &mut Solver, expr: &mut Expr) {
    for slot in [&mut expr.capabilities, &mut expr.own_capabilities] {
        if slot.is_pending() {
            *slot = crate::ccl::capabilities::Capabilities::known(
                slot.set_in(solver).with_raises_resolved(solver),
            );
        }
    }
}

/// Decide the memberships a materialization of `source` collected, now that the types they read
/// are types with their predicates coalesced, under the binders in scope here.
///
/// The first failure materializes `source` again to collect contribution origins. If the
/// membership at that index still has the same kind and variables, its origins supply the
/// secondary labels. Otherwise the original position identifies the failure.
fn decide_memberships(
    solver: &mut Solver,
    source: &Type,
    pending: Vec<crate::ccl::infer::solver::coalesce::PendingMembership>,
    level: Level,
    ctx: &mut CoalesceCtx,
    label: &dyn Fn(&mut Solver) -> String,
) {
    let mut with_origins: Option<Vec<crate::ccl::infer::solver::coalesce::PendingMembership>> =
        None;
    for (i, mut m) in pending.into_iter().enumerate() {
        let refused = ctx
            .plan
            .refused_memberships
            .iter()
            .any(|other| m.same_membership(other));
        coalesce_type_predicates(solver, &mut m.found, level, ctx);
        let kind = resolved_kind(solver, &m.kind, level, ctx);
        let admitted = crate::ccl::infer::solver::constrain::admits_resolved(
            solver,
            &m.found,
            &kind,
            &m.witnesses,
            &ResolvingScope(&ctx.binders),
        );
        if !admitted
            || (refused
                && kind
                    .children()
                    .iter()
                    .any(crate::ccl::subst::type_contains_infer))
        {
            if with_origins.is_none() {
                let (_, again) =
                    crate::ccl::infer::solver::coalesce::collecting_memberships(solver, |solver| {
                        resolve_var_type_with(solver, source, true)
                    });
                with_origins = Some(again);
            }
            let mut position = m.position;
            if let Some(again) = with_origins.as_ref().and_then(|again| again.get(i))
                && again.kind == m.kind
                && again.position.vars == position.vars
            {
                position.origins = again.position.origins.clone();
            }
            let err = CoalesceError::KindMismatch {
                resolved: Box::new(m.found.clone()),
                type_kind: m.kind,
            };
            ctx.failed_type_vars
                .entry(ctx.current_node)
                .or_default()
                .extend(reachable_vars(solver, &m.found));
            let label = label(solver);
            ctx.push_position_error(solver, Some(position), map_coalesce_err(err, &label));
        }
    }
}

/// `kind` with each type it holds resolved, predicates included, as a membership's found type
/// is: a membership decided at materialization compares two types. A bound still a variable
/// would be constrained rather than read, recording on the graph the stamp pass reads; one
/// that does not resolve stays as it is, and the check abstains on it
/// ([`admits_resolved`](crate::ccl::infer::solver::constrain::admits_resolved)).
fn resolved_kind(
    solver: &mut Solver,
    kind: &crate::ccl::ty::TypeKind,
    level: Level,
    ctx: &mut CoalesceCtx,
) -> crate::ccl::ty::TypeKind {
    let mut resolved = Vec::new();
    for ty in kind.children() {
        let mut ty = resolve_var_type(solver, ty).unwrap_or_else(|_| ty.clone());
        coalesce_type_predicates(solver, &mut ty, level, ctx);
        resolved.push(ty);
    }
    let mut resolved = resolved.into_iter();
    kind.map_children(|_| {
        resolved
            .next()
            .expect("one resolved type per type the kind holds")
    })
}

/// Relate each variable to the bound its membership names wherever that bound is still open, so
/// the stamp pass reads a graph no membership check writes to.
///
/// A membership `𝑑 ∈ SubtypesOf(𝐵)` is the edge `𝑑 <: 𝐵`. Solving defers it while `𝑑` is a
/// variable, and an annotation hole `𝐵` (`g: Map(_, _) = …`) has no other bound. Each variable
/// carrying such a membership is materialized, and every membership its materialization collects
/// whose bound still resolves to an open type is recorded
/// ([`settle_open_membership`](crate::ccl::infer::solver::constrain::settle_open_membership)). A
/// recording can open another, so the sweep runs until one records nothing. See
/// `src/ccl/design/type-inference.md`, "Membership is decided at materialization".
fn settle_open_memberships(solver: &mut Solver, ctx: &mut CoalesceCtx) {
    let mut settled = Vec::new();
    loop {
        let mut recorded = false;
        for var in solver.infer_vars().to_vec() {
            let kinds = var.bounds(solver).type_kinds.clone();
            if !kinds.iter().any(|k| bound_is_open(solver, k)) {
                continue;
            }
            let (resolved, pending) =
                crate::ccl::infer::solver::coalesce::collecting_memberships(solver, |solver| {
                    resolve_var_type(solver, &Type::Infer(Rc::clone(&var)))
                });
            if resolved.is_err() {
                continue;
            }
            for m in pending {
                if !bound_is_open(solver, &m.kind)
                    || settled
                        .iter()
                        .chain(&ctx.plan.refused_memberships)
                        .any(|other| m.same_membership(other))
                {
                    continue;
                }
                let admitted = crate::ccl::infer::solver::constrain::settle_open_membership(
                    solver,
                    &m.found,
                    &m.kind,
                    &m.witnesses,
                    &ResolvingScope(&ctx.binders),
                );
                if admitted {
                    settled.push(m);
                } else {
                    ctx.plan.refused_memberships.push(m);
                }
                recorded = true;
            }
        }
        if !recorded {
            break;
        }
    }
}

/// Whether `kind` bounds its members by a type that does not resolve to a closed type.
fn bound_is_open(solver: &mut Solver, kind: &crate::ccl::ty::TypeKind) -> bool {
    match kind {
        crate::ccl::ty::TypeKind::SubtypesOf(b) => {
            crate::ccl::subst::type_contains_infer(b)
                && resolve_var_type(solver, b)
                    .map_or(true, |b| crate::ccl::subst::type_contains_infer(&b))
        }
        _ => false,
    }
}

/// Decide each membership recorded on a suspension, under the witness context of the edge that
/// recorded it, blamed on that edge's value. The suspension is a sum's candidate, so it is read
/// as one: a candidate naming a binder its edge joins widens to every subtype of the rest
/// (`src/ccl/design/type-inference.md`, "A contribution crosses the binders after its target"),
/// and the question is whether the sum's resolved kind is contained in the one recorded.
fn decide_suspended_memberships(solver: &mut Solver, root: NodeId, ctx: &mut CoalesceCtx) {
    for m in crate::ccl::infer_var::take_suspended_memberships(solver) {
        let sum = Type::sum_over(
            crate::ccl::ty::TypeKind::Enumerated(vec![Type::Infer(Rc::clone(&m.var))]),
            None,
            Type::Base(crate::ccl::BaseType::Int),
        );
        ctx.current_node = match m.origin {
            Some(crate::ccl::infer_var::Origin::Node(node)) => node,
            _ => root,
        };
        let label = "a membership recorded on a suspension".to_string();
        let (resolved, _) =
            crate::ccl::infer::solver::coalesce::collecting_memberships(solver, |solver| {
                resolve_var_type(solver, &sum)
            });
        let mut sum = match resolved {
            Ok(sum) => sum,
            Err(err) => {
                ctx.push_type_error(solver, &sum, map_coalesce_err(err, &label));
                continue;
            }
        };
        coalesce_type_predicates(solver, &mut sum, 0, ctx);
        let Type::Fun {
            fun_kind: crate::ccl::FunKind::Data(Some(witnesses)),
            ..
        } = &sum
        else {
            panic!("a sum over one candidate resolved to a type that is not a sum: {sum}")
        };
        let found = witnesses[0].type_kind();
        if crate::ccl::infer::solver::constrain::contains_resolved(
            solver,
            &found,
            &m.kind,
            m.witnesses.witnesses(),
            &ResolvingScope(&ctx.binders),
        ) {
            continue;
        }
        let resolved = witnesses[0]
            .sole_candidate()
            .unwrap_or_else(|| Type::sum_over(found, None, Type::Hole));
        let err = CoalesceError::KindMismatch {
            resolved: Box::new(resolved.clone()),
            type_kind: m.kind,
        };
        ctx.push_type_error(solver, &resolved, map_coalesce_err(err, &label));
    }
}

/// The coalesce walk's binders as a query reads them: a binder whose type is still an inference
/// variable (a lambda's parameter, resolved from the lambda's domain after its body) answers
/// with what that variable resolves to.
struct ResolvingScope<'a>(&'a crate::ccl::infer::solver::smt::BinderScope);

impl crate::ccl::infer::solver::smt::ScopeEnv for ResolvingScope<'_> {
    fn binder_type(&self, solver: &mut Solver, name: &Name) -> Option<Type> {
        let ty = self.0.binder_type(solver, name)?;
        Some(resolve_var_type(solver, &ty).unwrap_or(ty))
    }
    fn facts(&self) -> Vec<Expr> {
        self.0.facts()
    }
    fn is_skip_smt(&self) -> bool {
        false
    }
}

/// Resolve expression and binder types while specializing generalized uses.
///
/// Children resolve before their parent; applications visit the function before
/// the argument. The write pass pins and specializes, and the stamp pass resolves every
/// node from the graph that leaves ([`Pass`]). See `src/ccl/design/type-inference.md`,
/// "Coalescing in two passes".
///
/// Binder slots and predicates require explicit visits beyond expression children.
/// Let RHSs and mutable initializers retain emission's one-level increment.
/// See `src/ccl/design/type-inference.md`, "Binder-slot resolution".
fn coalesce_node(solver: &mut Solver, expr: &mut Expr, level: Level, ctx: &mut CoalesceCtx) {
    // Mark this node as the one whose rule is running, so `push_error` stamps
    // its errors with it; restored on exit. An inner rule overwrites the mark
    // for its own extent, so an error is blamed on the node that raised it
    // rather than on an ancestor. Mirrors `emit_node` / `check_node`.
    let prev = std::mem::replace(&mut ctx.current_node, expr.node_id());
    if ctx.pass == Pass::Stamp
        && let Some(raised) = ctx.replay.remove(&expr.node_id())
    {
        ctx.errors.extend(raised);
    }
    // One stack frame per node over the whole tree; grow on demand, as the other
    // pass-level walks do.
    crate::util::ensure_sufficient_stack(|| coalesce_node_inner(solver, expr, level, ctx));
    ctx.current_node = prev;
}

/// Replace a selected method with its target, preserving the call's node identity.
/// Return the selected function's checked type.
pub(super) fn replace_selected_method(expr: &mut Expr) -> Option<Type> {
    let TypedExprNode::Method {
        candidates,
        obligation,
        ..
    } = &mut expr.node
    else {
        return None;
    };
    let call = obligation.get()?;
    let Answer::Instance(selected) = call.answer() else {
        return None;
    };
    let [InstanceHead::Nominal(decl)] = selected.heads() else {
        unreachable!("a method's row is headed by the type declaring it")
    };
    let at = candidates
        .iter()
        .position(|c| c.decl == *decl)
        .expect("a deferred call keeps the candidate it reaches for each row it can select");
    let ty = call.method_function();
    expr.node = candidates.swap_remove(at).function.node;
    Some(ty)
}

/// A held read's collection keys are the keys of the value its lexical
/// definition supplies. Keep the type the graph checked, with those keys
/// read in the lexical scope in which the held term stands.
fn type_of_held_read(ctx: &CoalesceCtx, name: &Name, ty: Type) -> Type {
    let Some(ScopeEntry::TypeLet(_, definition)) =
        ctx.scope.iter().rfind(|entry| entry.name() == name)
    else {
        return ty;
    };
    if !ty.holds_type(&|part| matches!(part, Type::CollectionProjection(_)))
        || crate::ccl::subst::references_binder_within(&definition.ty, u32::MAX)
    {
        return ty;
    }
    rebase_collection_keys(&ty, &definition.ty, false)
}

/// Rebase the keys of this value and its structural components. Inside a
/// data domain or an exact witness candidate the keys are invariant.
fn rebase_collection_keys(ty: &Type, declared: &Type, invariant: bool) -> Type {
    use crate::ccl::pairing::{PartAt, rebuilt};
    use crate::ccl::ty::FunKind;

    if let Type::Refinement(base, refinements) = ty {
        return Type::refined(
            rebase_collection_keys(base, declared, invariant),
            refinements.clone(),
        );
    }
    let declared = declared.peel_refinements();
    if invariant
        && let (Type::CollectionProjection(l), Type::CollectionProjection(r)) = (ty, declared)
        && l.part == r.part
    {
        return declared.clone();
    }

    let kinds = match (ty, declared) {
        (
            Type::Fun {
                fun_kind: l @ FunKind::Data(_),
                ..
            },
            Type::Fun {
                fun_kind: r @ FunKind::Data(_),
                ..
            },
        ) => Some((l, r)),
        _ => None,
    };
    rebuilt(ty, declared, &mut |part| {
        // A projection under a different binder view would need transport
        // before it can be used at the checked position.
        if part.binders.iter().any(|(l, r)| l != r) {
            return part.left.clone();
        }
        let same_keys = match part.at {
            PartAt::Component(_) | PartAt::Field(_) | PartAt::Tag(_) | PartAt::LetBody => invariant,
            PartAt::Domain if kinds.is_some() => true,
            PartAt::Candidate { witness, .. }
                if kinds.is_some_and(|(l, r)| {
                    l.witnesses()[witness].sole_candidate().is_some()
                        && r.witnesses()[witness].sole_candidate().is_some()
                }) =>
            {
                true
            }
            _ => return part.left.clone(),
        };
        rebase_collection_keys(part.left, part.right, same_keys)
    })
}

/// The body of [`coalesce_node`]. The wrapper records error attribution.
fn coalesce_node_inner(solver: &mut Solver, expr: &mut Expr, level: Level, ctx: &mut CoalesceCtx) {
    let expr_id = expr.node_id();
    if ctx.pass == Pass::Stamp && ctx.plan.stopped.contains(&expr_id) {
        return;
    }
    let rewrites = rewrites_here(ctx);
    // A call a trait answers becomes what its obligation's answer says, before anything reads
    // the node, here and in each copy a predicate holds, so no pass after inference meets it
    // (`src/ccl/design/type-inference.md`, "A call reads its obligation's answer"). A walk
    // whose types are dropped carries out no answer: the definition's own obligations are
    // answered by its assumptions, and each use's clone carries out its copies' answers.
    let mut instance_call = false;
    if rewrites && !ctx.discarding {
        // `c ▷ Iterable::elements` whose obligation the collection rule answered is `c`: the
        // collection is its own `Elements`, and `elements` the identity
        // (`src/ccl/design/type-inference.md`, "A collection is answered off the table").
        if let Some(collection) = elements_of_a_collection(expr) {
            *expr = collection;
            return coalesce_node_inner(solver, expr, level, ctx);
        }
        dispatch_operator(solver, expr, &ctx.instances);
        // A trait function's call answered by an instance whose `def`s implement it becomes a
        // use of the function the instance's `def` binds: the use then specializes below, as
        // any use of a generalized definition does.
        if let TypedExprNode::TraitFn { obligation, .. } = &expr.node
            && let Some(Answer::Instance(instance)) = obligation.get().map(|o| o.answer())
            && instance.binds_functions()
        {
            if !use_instance_function(expr, &instance, ctx) {
                ctx.plan.stopped.insert(expr.node_id());
                return;
            }
            instance_call = true;
        }
    }
    // A method call emission deferred becomes a use of the method its receiver's type
    // selected, before anything reads the node, as one resolved where it stands already is
    // (`src/ccl/design/nominal-types.md`, "Method calls"). Every one is selected: emission
    // refuses one its definition leaves open, and coalescing follows no error.
    if rewrites
        && matches!(&expr.node, TypedExprNode::Method { obligation, .. } if obligation.get().is_some())
    {
        expr.ty = replace_selected_method(expr).unwrap_or_else(|| {
            let call = expr.node.call_obligation().and_then(CallObligation::get);
            panic!("emission refuses a method call nothing resolves, got {call:?}")
        });
    }
    // Specialization stamps the resolved type itself; skip the generic tail.
    // Shadow markers prevent lookup through a same-named inner binder.
    if let TypedExprNode::Var(name) = &expr.node
        && let Some(frame_idx) = lookup_generalized(&ctx.scope, name)
    {
        if ctx.discarding {
            if ctx.pass == Pass::Stamp {
                match resolve_var_type(solver, &expr.ty) {
                    Ok(mut ty) => {
                        coalesce_type_predicates(solver, &mut ty, level, ctx);
                        expr.ty = ty;
                    }
                    Err(_) => {
                        report_failed_use(solver, expr, frame_idx, ctx);
                        expr.node = TypedExprNode::Error;
                    }
                }
            }
            return;
        }
        match ctx.pass {
            Pass::Write => specialize_use(solver, expr, frame_idx, instance_call, ctx),
            Pass::Stamp => stamp_use(solver, expr, frame_idx, ctx),
        }
        return;
    }
    // A generalized `let` rebuilds itself around its body's demanded
    // specializations; its node type and binder slots are set there, so the
    // generic tail is skipped likewise.
    if let TypedExprNode::Let { bound_expr, .. } = &expr.node
        && should_generalize(solver, bound_expr, level, |name| {
            lookup_generalized(&ctx.scope, name).is_some()
        })
    {
        coalesce_generalized_let(solver, expr, level, ctx);
        return;
    }

    // Recurse into sub-expressions first so child types are settled
    // before we coalesce this node's (which may reference them).
    //
    // Mirror emission's levels: let RHSs and mutable initializers are one level
    // deeper; their bodies return to the enclosing level. This lets
    // `should_generalize` recognize the same generalized lets as emission.
    match &mut expr.node {
        TypedExprNode::Comprehension { .. } => {
            unreachable!("a Comprehension reached inference; the comprehension phase eliminates it")
        }
        TypedExprNode::DefGroup { .. } => {
            unreachable!("a DefGroup reached coalesce; emission rewrites it into `Let`s")
        }
        TypedExprNode::Lit(_)
        | TypedExprNode::Var(_)
        | TypedExprNode::Builtin(_)
        | TypedExprNode::Source(..)
        | TypedExprNode::LoadFrom(_)
        | TypedExprNode::Reading(_)
        | TypedExprNode::Proj(_) => {}
        TypedExprNode::Apply { function, argument } => {
            coalesce_node(solver, function, level, ctx);
            coalesce_node(solver, argument, level, ctx);
            // A projection requirement does not determine its input's width.
            // Use the resolved argument; predicates reach this same branch.
            // See `src/ccl/design/type-inference.md`,
            // "Closing the single-sided blind spots (no separate pass)".
            if ctx.pass == Pass::Stamp {
                specialize_projection_domain(function, &argument.ty);
            }
        }
        // **A cast's predicates are read once, below, after its two slots converge.** The
        // `target` is a type slot the `expr.ty` walk does not reach, so it needs its own
        // resolution — but reading it here would read it too early. [`PredMemo`] rebuilds a
        // shared predicate at the first occurrence the walk reaches and redirects the rest,
        // so the first read fixes the spelling for every occurrence; and lowering leaves the
        // born target's domain base a hole, which is what
        // [`type_element_reads_from_base`](crate::ccl::ccl_utils::type_element_reads_from_base)
        // types a predicate's element reads from. So the first read has to be the one that has a
        // base, which is the one after [`canonical_cast_types`] has put the view's bases on
        // both slots.
        TypedExprNode::Cast { value, .. } => {
            coalesce_node(solver, value, level, ctx);
        }
        TypedExprNode::BinOp { left, right, .. } => {
            coalesce_node(solver, left, level, ctx);
            coalesce_node(solver, right, level, ctx);
        }
        TypedExprNode::UnaryOp(_, inner, _) => coalesce_node(solver, inner, level, ctx),
        TypedExprNode::Borrow(place) => {
            for key in place.indices_mut() {
                coalesce_node(solver, key, level, ctx);
            }
            if let Some(root_ty) = &mut place.root_ty {
                resolve_binder_slot(
                    solver,
                    root_ty,
                    || format!("borrow of `{}`", place.root),
                    level,
                    ctx,
                );
            }
        }
        TypedExprNode::Lambda { params, body } => {
            // Before the body reads the parameters. In a walk whose types are dropped, an
            // unbounded parameter is the definition's own, and the uses supply it.
            if ctx.pass == Pass::Write && !ctx.discarding {
                pin_unobservable_param(solver, &expr.ty, ctx);
            }
            let names: Vec<Name> = params.iter().map(|p| p.name.clone()).collect();
            ctx.lambda_params.extend(names.iter().cloned());
            // The kind is still a variable here — the node's type is coalesced in the tail,
            // below — so what this function's binders correspond to is readable, and it is
            // what every type inside its body is written against.
            for param in params.iter() {
                ctx.binders.push(&param.name, param.ty.clone());
            }
            with_shadows(ctx, names.iter().cloned(), |ctx| {
                coalesce_node(solver, body, level, ctx)
            });
            splice_placed(solver, ctx, &names, body);
            for _ in &names {
                ctx.binders.pop();
                ctx.lambda_params.pop();
            }
            // `param.ty` is resolved from the lambda's coalesced domain in
            // the end-of-function block (it can't be coalesced standalone:
            // body-usage refinements are negative-polarity upper-bound
            // facts that only materialize in the contravariant domain
            // position of `expr.ty`). Domain-refinement predicates ride
            // `expr.ty` and are coalesced with it.
        }
        TypedExprNode::Aggregate { input, .. } => coalesce_node(solver, input, level, ctx),
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => {
            // Monomorphic `let` (the generalized case rebuilt itself above):
            // the RHS lives one level deeper, and the binder slot is filled
            // from it. CCL `let` is non-recursive, so the RHS coalesces
            // outside the binding's shadow.
            #[cfg(debug_assertions)]
            assert!(
                !ctx.skipped_as_generalized.contains(&bound_expr.node_id()),
                "the pin pre-pass skipped this `let` as generalized and the walk \
                 coalesces it as monomorphic, so its literals are never pinned: the two must \
                 agree on `should_generalize`"
            );
            ctx.defining.push(binding.name.clone());
            coalesce_node(solver, bound_expr, level + 1, ctx);
            ctx.defining.pop();
            // Binder slot: resolve the type `emit_let` bound the variable at,
            // in place. The bottom-up `expr.ty` resolution doesn't reach this
            // slot, so it is handled explicitly — exactly as the `LetRec`
            // binder slots are.
            //
            // Resolving the slot is not the same as copying the coalesced RHS
            // type onto it, which is what this did before: the two agree for an
            // unannotated `let` (the binder is bound at its initializer's type)
            // and disagree for the annotated ones — a deref-copy binds at the
            // value type where the RHS is a place, and a mutable variable introduction
            // binds at the place type where the RHS is a value.
            let name = binding.name.clone();
            resolve_binder_slot(
                solver,
                &mut binding.ty,
                || format!("let binding `{name}`"),
                level,
                ctx,
            );
            let binding_name = binding.name.clone();
            ctx.binders.push_let(binding, bound_expr);
            with_shadows(ctx, [binding_name.clone()], |ctx| {
                coalesce_node(solver, body, level, ctx)
            });
            splice_placed(solver, ctx, &[binding_name], body);
            ctx.binders.pop();
        }
        TypedExprNode::LetType { .. } => {
            unreachable!("uniquify removes every `LetType`")
        }
        TypedExprNode::Run { .. } => unreachable!("linking expands every `Run`"),
        // A mutable variable introduction, resolved exactly like a monomorphic `let`: the
        // seed one level deeper, the binder slot resolved in place (it holds the
        // history `emit_mut_decl` bound it at), the body under the shadow. A
        // mutable variable is never generalized, so there is no specialization arm.
        TypedExprNode::MutDecl {
            binding,
            init,
            body,
            ..
        } => {
            coalesce_node(solver, init, level + 1, ctx);
            let name = binding.name.clone();
            resolve_binder_slot(
                solver,
                &mut binding.ty,
                || format!("mutable `{name}`"),
                level,
                ctx,
            );
            let binding_name = binding.name.clone();
            ctx.binders.push(&binding_name, binding.ty.clone());
            with_shadows(ctx, [binding_name.clone()], |ctx| {
                coalesce_node(solver, body, level, ctx)
            });
            splice_placed(solver, ctx, &[binding_name], body);
            ctx.binders.pop();
        }
        TypedExprNode::List(elts)
        | TypedExprNode::Tuple(elts)
        | TypedExprNode::Arguments(elts)
        | TypedExprNode::Copair(elts)
        | TypedExprNode::DisjointJoin(elts)
        | TypedExprNode::Realized { legs: elts, .. } => {
            for e in elts.iter_mut() {
                coalesce_node(solver, e, level, ctx);
            }
        }
        TypedExprNode::Compose(elts) => {
            for e in elts.iter_mut() {
                coalesce_node(solver, e, level, ctx);
            }
            if ctx.pass == Pass::Write {
                return walk_annotation_predicates(solver, expr, level, ctx);
            }
            // A direct projection's requirement can omit untouched input fields.
            // Specialize its domain from the preceding resolved codomain, then
            // rebuild the chain from its endpoints. Lambdas derive their parameter
            // slots from their own domains; this helper only handles Proj nodes.
            // Reading resolved inputs remains applicable after specialization has
            // freshened the emit-time variables. Peel outer refinements to expose
            // the preceding function without removing codomain refinements.
            //
            // The preceding codomain is opened at its own binder, the name the morphisms
            // after it read its position by (`src/ccl/design/type-inference.md`, "A chain
            // names each position").
            let position = match (expr.ty.lets_distributed().peel_refinements(), elts.first()) {
                (
                    Type::Fun {
                        binder: crate::ccl::FunBinder::Whole(k),
                        ..
                    },
                    _,
                ) => Some(k.clone()),
                (_, Some(head)) => match head.ty.lets_distributed().peel_refinements() {
                    Type::Fun { binder, .. } => binder.whole().cloned(),
                    _ => None,
                },
                _ => None,
            };
            for i in 1..elts.len() {
                let Some(prev_cod) = elts[i - 1].ty.peel_refinements().codomain() else {
                    continue;
                };
                let prev_cod =
                    crate::ccl::subst::open_codomain_in(solver, &elts[i - 1].ty, &prev_cod);
                specialize_projection_domain(&mut elts[i], &prev_cod);
            }
            if let (Some(first), Some(last)) = (elts.first(), elts.last())
                && let (
                    Type::Fun {
                        domain: first_dom,
                        fun_kind: first_kind,
                        ..
                    },
                    Type::Fun {
                        binder: _last_name,
                        codomain: last_cod,
                        ..
                    },
                ) = (first.ty.peel_refinements(), last.ty.peel_refinements())
            {
                // The chain's type by the rule for chains, as `emit_compose` types it
                // ([`crate::ccl::ccl_utils::chain_type_of`]): a last morphism whose codomain
                // reads its own binder is read at each position, or keeps its binder where the
                // prefix maps each position to itself. Rebuilt with a bare function type, the
                // codomain's reference to that binder would be left with none.
                expr.ty = crate::ccl::ccl_utils::chain_type_of(
                    solver,
                    elts,
                    Type::Fun {
                        // The chain's own input binder where a morphism's type reads it,
                        // which keeps the binder those types were written with; otherwise
                        // none, and the rule names the input
                        // (`ccl_utils::chain_input_binder`).
                        binder: position
                            .clone()
                            .filter(|k| elts.iter().any(|e| crate::ccl::ccl_utils::is_free(k, e)))
                            .into(),
                        // FunKind is the first morphism's (mirrors `emit_compose`): a
                        // chain over a data source is a data collection.
                        fun_kind: first_kind.clone(),
                        domain: Box::new((**first_dom).clone()),
                        codomain: Box::new((**last_cod).clone()),
                        capabilities: crate::ccl::capabilities::Capabilities::none(),
                    },
                );
            }
        }
        TypedExprNode::Record(fs) => {
            for entry in fs.iter_mut() {
                coalesce_node(solver, &mut entry.value, level, ctx);
            }
        }
        TypedExprNode::Raise { value } => coalesce_node(solver, value, level, ctx),
        TypedExprNode::Try { body, handlers } => {
            coalesce_node(solver, body, level, ctx);
            for h in handlers.iter_mut() {
                with_shadows(ctx, Some(h.binding.name.clone()), |ctx| {
                    coalesce_node(solver, &mut h.body, level, ctx);
                });
                resolve_binder_slot(
                    solver,
                    &mut h.binding.ty,
                    || "except clause's exception".to_string(),
                    level,
                    ctx,
                );
                resolve_binder_slot(
                    solver,
                    &mut h.catches,
                    || "except clause's type".to_string(),
                    level,
                    ctx,
                );
            }
        }
        TypedExprNode::Case {
            scrutinee,
            branches,
            ..
        } => {
            // Before any occurrence of an arm's payload variable is read: an arm
            // nothing reaches has no bound that determines its payload, and needs
            // one recorded on the *variable* to resolve consistently everywhere it
            // appears. The scrutinee is such an occurrence — its type is the
            // variant these payload variables sit inside — so the pin precedes its
            // walk, not just the branches': the pins of a scrutinee's own subtree read
            // the payload variables too. The pin reads only the constraint graph,
            // which emission has already finished building, so nothing here depends
            // on the scrutinee having been coalesced.
            //
            // In a walk whose types are dropped — a definition checked alone, or dead
            // code — a scrutinee no value reaches stands for what the uses supply, so
            // an arm with no value at its payload is not unreachable: its payload is
            // a parameter of the definition, and pinning it would decide a type no
            // use chose.
            if ctx.pass == Pass::Write {
                let pin = !ctx.discarding
                    || scrutinee
                        .as_ref()
                        .is_some_and(|s| value_reaches(solver, &s.ty));
                if pin {
                    #[cfg(debug_assertions)]
                    let mut inhabited = None;
                    for p in branches.iter().filter_map(|b| b.pattern.as_ref()) {
                        if value_reaches(solver, &p.binding.ty) {
                            continue;
                        }
                        #[cfg(debug_assertions)]
                        debug_assert!(
                            !inhabited
                                .get_or_insert_with(|| inhabited_scrutinee_tags(
                                    solver,
                                    scrutinee.as_deref()
                                ))
                                .contains(&p.tag()),
                            "no value reached arm {}, but its scrutinee payload received a value",
                            p.head,
                        );
                        pin_unobservable_arm_payload(solver, p, ctx);
                    }
                }
            }
            if let Some(s) = scrutinee {
                coalesce_node(solver, s, level, ctx);
            }
            // An arm knows which constructor built the value it matched, and a default arm
            // which ones did not (`src/ccl/design/type-inference.md`, "Arm facts").
            let case_facts = match scrutinee.as_deref() {
                Some(s) => crate::ccl::nominal::typed_case_facts(solver, s, branches),
                None => std::iter::repeat_with(Vec::new)
                    .take(branches.len())
                    .collect(),
            };
            for (b, facts) in branches.iter_mut().zip(case_facts) {
                // A pattern's payload binding scopes the branch's guard and
                // body, shadowing an outer generalized binding of its name.
                let pattern_name = b.pattern.as_ref().map(|p| p.binding.name.clone());
                let depth = ctx.binders.facts_len();
                ctx.binders.extend_facts(facts);
                with_shadows(ctx, pattern_name.clone(), |ctx| {
                    coalesce_node(solver, &mut b.guard, level, ctx);
                    coalesce_node(solver, &mut b.body, level, ctx);
                });
                ctx.binders.truncate_facts(depth);
                assert_none_placed(ctx, pattern_name.as_slice(), "pattern");
                // Binder slot: resolve the pattern's payload-binding type.
                // `emit_case` wrote the per-tag narrowed var into
                // `Pattern::binding.ty`; run it through the same pipeline used
                // for `expr.ty` so it ends up concrete.
                if let Some(p) = &mut b.pattern {
                    let tag = p.tag().to_string();
                    resolve_binder_slot(
                        solver,
                        &mut p.binding.ty,
                        || format!("Case pattern `.{tag}` payload"),
                        level,
                        ctx,
                    );
                }
            }
        }
        TypedExprNode::VariantCtor { payload, .. } => coalesce_node(solver, payload, level, ctx),
        TypedExprNode::NominalCtor { payload, .. } => {
            // Before anything reads the value's type. In a walk whose types are dropped, an
            // argument nothing determines is the definition's own, and the uses supply it.
            if ctx.pass == Pass::Write && !ctx.discarding {
                pin_unobservable_ctor_args(solver, &expr.ty, ctx);
            }
            coalesce_node(solver, payload, level, ctx);
        }
        TypedExprNode::Method { .. } => {
            unreachable!("a method call is a use of its method before its children are walked")
        }
        // A leaf; its instance is chosen once its type and operands resolve, below.
        TypedExprNode::TraitFn { .. } => {}
        TypedExprNode::ExprStmt { expr: e, body } => {
            coalesce_node(solver, e, level, ctx);
            coalesce_node(solver, body, level, ctx);
        }
        // A `Defer` leaf's `Feed(ρ)` resolves through the standard
        // end-of-function `resolve_var_type` like any other node type.
        TypedExprNode::Defer => {}
        TypedExprNode::Abstract => {}
        // Feed/Define: recurse into the contributed value; the node's own `Unit` type
        // needs no resolution. A feed's row resolves in place. It is the lower bound of the
        // channel's contribution, so a row that does not resolve fails the contribution too,
        // which reports it.
        TypedExprNode::Feed { value, row, .. } => {
            coalesce_node(solver, value, level, ctx);
            if ctx.pass == Pass::Write {
                return walk_annotation_predicates(solver, expr, level, ctx);
            }
            let source = row.clone();
            let (resolved, pending) =
                crate::ccl::infer::solver::coalesce::collecting_memberships(solver, |solver| {
                    resolve_var_type(solver, row)
                });
            if let Ok(ty) = resolved {
                *row = ty;
                coalesce_type_predicates(solver, row, level, ctx);
                decide_memberships(solver, &source, pending, level, ctx, &|_| {
                    "a feed's row".to_string()
                });
            }
        }
        TypedExprNode::Define { value, .. } => {
            coalesce_node(solver, value, level, ctx);
        }
        // A write: the written value, and a keyed write's **key**. The key is a value
        // position like the value, and its type reaches no other slot — a write is
        // `Unit`, so nothing downstream carries it. A variable left raw here therefore
        // survives inference silently: the pre-desugar wall tolerates residual `Infer`
        // (`collect_type_errors`, [`Strictness`]), so it surfaces only once a later phase
        // reads the slot and puts the type somewhere reachable.
        TypedExprNode::MutWrite { place, value } => {
            for key in place.indices_mut() {
                coalesce_node(solver, key, level, ctx);
            }
            coalesce_node(solver, value, level, ctx);
        }
        // A `Begin` block: recurse into its body chain. It binds no name.
        TypedExprNode::Begin { body, .. } => coalesce_node(solver, body, level, ctx),
        TypedExprNode::For {
            position,
            target,
            iter,
            body,
        } => {
            coalesce_node(solver, iter, level, ctx);
            // The loop's position and target bind only inside the body.
            let names = [(**position).clone(), target.name.clone()];
            with_shadows(ctx, names.clone(), |ctx| {
                coalesce_node(solver, body, level, ctx)
            });
            splice_placed(solver, ctx, &names, body);
            // The target's slot resolves in place, like `Loop` params (`emit_for` wrote the
            // slot var).
            resolve_binder_slot(
                solver,
                &mut target.ty,
                || "For target".to_string(),
                level,
                ctx,
            );
        }
        // `Transact` is born by `planning::plan_loops`, after inference (and
        // so after coalesce), so a `Transact` never reaches here.
        TypedExprNode::Transact { .. } => {
            unreachable!(
                "Transact is born post-inference by letrec recognition; Coalesce never sees it"
            )
        }

        TypedExprNode::LetRec { bindings, body } => {
            // Every group binder scopes every binding body and the letrec
            // body (mutual recursion), so all of them shadow outer
            // generalized bindings throughout the group.
            let names: Vec<Name> = bindings.iter().map(|(b, _)| b.name.clone()).collect();
            with_shadows(ctx, names.clone(), |ctx| {
                for (_, def) in bindings.iter_mut() {
                    coalesce_node(solver, def, level, ctx);
                }
                coalesce_node(solver, body, level, ctx);
            });
            assert_none_placed(ctx, &names, "letrec");
            // Binder slots: resolve each declared type in place (`emit_letrec`
            // normalized the slot, possibly to a fresh var for a `Hole`).
            for (binding, _) in bindings.iter_mut() {
                let name = binding.name.clone();
                resolve_binder_slot(
                    solver,
                    &mut binding.ty,
                    || format!("LetRec binding `{name}`"),
                    level,
                    ctx,
                );
            }
        }

        // The stand-in for a statement's expression that failed in an earlier run
        // (`run_with_params`): emission typed nothing under it, and nothing reads it.
        TypedExprNode::Error => return,
    }

    // Resolve this node's type in place. `emit_node` wrote the emitted
    // type (carrying inference vars) into `expr.ty`; run it through the
    // compact → simplify → coalesce pipeline to materialize a concrete
    // `Type`.
    //
    // Refinements ride the lattice as refinements, so a refined
    // domain coalesces straight onto `expr.ty` here — downstream passes
    // (`lambda_elim` included) read it from the type.
    // A **use of a binder** carries the binder's own inference variable, and a binder's
    // type cannot be coalesced standalone: the facts that determine it are
    // negative-polarity upper bounds, which only materialize in the *contravariant domain
    // position* of the enclosing function (the same reason `refresh_lambda_param_slot` derives
    // `param.ty` from the coalesced domain instead of resolving the slot). Reading it here
    // would resolve the same variable in a position that has lost that context — and for a
    // data-function domain the loss is not merely imprecision: the candidate domains of a
    // conditional collection are *alternatives* only when read as a domain, and collide as
    // an untagged sum when read bare.
    //
    // The read still *happens*, because it is load-bearing elsewhere: a parent's structural
    // recovery of a contravariant domain (`specialize_projection_domain`) reads it, so a
    // record-typed parameter's uses are how a projection's domain is recovered at all. So
    // the binder takes over only for the failure that *is* the collision above: a
    // positive-polarity `IncompatibleBounds`, which is what an untagged join of
    // alternatives looks like from a bare position. The use is then left var-laden, and
    // the parameter slot is what downstream reads.
    //
    // Note the standing gap: nothing stamps such a use from its binder afterwards, so if
    // this branch ever fires, the use reaches the post-inference wall var-laden and is
    // reported there. It does
    // not fire today: no test in the suite reaches it. Whoever makes it reachable owns
    // giving the use a type at the point of the yield.
    //
    // Any *other* coalesce failure here is reported as usual — the narrow condition is
    // what keeps this from swallowing unrelated errors. Note that yielding to the binder
    // is not itself a claim that the type resolves: where the collision is genuine (arms
    // whose *element* types disagree), the parameter slot fails too and the error surfaces
    // from there instead. Deferring says which position owns the answer, not that there is
    // one.
    if ctx.pass == Pass::Write {
        return walk_annotation_predicates(solver, expr, level, ctx);
    }
    // The node rendered for a message, only where one is written. Rendering spells the
    // node's whole subtree, so rendering every node would cost time quadratic in the tree's
    // depth. The resolution error below renders the node before the arms after it change it;
    // a failed membership renders it as coalescing leaves it.
    let label = |solver: &mut Solver, expr: &Expr| {
        crate::ccl::symbolic::symbolic_in(&crate::ccl::ty::RenderCtx::new(solver), expr)
    };
    // A spine node (a `let`, an effect statement, a mutable introduction) takes its body's
    // coalesced type below (`let_closed`), so its own variable is not resolved: resolving it
    // would compact the whole spine under it, quadratic in the spine's length, for a type the
    // node then replaces. An effect statement's or a mutable introduction's type is its body's
    // own. A `let`'s is a variable whose one lower bound is the body's type, through the
    // binder's discharge (`Typing::close_let_type`), and an upper bound reaching it is passed to
    // the body's variable when it is recorded. Either way a conflict on it is the body's, and is
    // reported at the body. A node every path through which raises has no body type to take,
    // and resolves.
    let spine = matches!(
        expr.node,
        TypedExprNode::Let { .. } | TypedExprNode::ExprStmt { .. } | TypedExprNode::MutDecl { .. }
    ) && !never_has_value(expr);
    let source = expr.ty.clone();
    let pending = if spine {
        settle_node_capabilities(solver, expr);
        Vec::new()
    } else {
        let (resolved, pending) =
            crate::ccl::infer::solver::coalesce::collecting_memberships(solver, |solver| {
                resolve_var_type(solver, &expr.ty)
            });
        match resolved {
            // A node every path through which raises has no value, so nothing bounds its type
            // from below: it stands at what its position expects of it. Its own variable resolves
            // from its upper bounds alone, which may be wider than the join it stands in (the
            // annotation above a `try`), so the join's type is read instead.
            Ok(_) if never_has_value(expr) => {
                expr.ty = stands_at(solver, &expr.ty);
            }
            Ok(ty) => {
                // Log the graph read for the ordering-invariant check. The
                // var-laden `expr.ty` shares the live `InferVar`s, so the
                // end-of-pass re-resolution sees every bound a later
                // specialization added — and must still yield `ty`. (Parent arms
                // may overwrite `expr.ty` afterwards via *structural* recovery
                // — `specialize_projection_domain`, let-closing — which is not a
                // graph read and so is not what this guards.)
                expr.ty = match &expr.node {
                    TypedExprNode::Var(name) if !ctx.let_shadows.is_empty() => {
                        type_of_held_read(ctx, name, ty)
                    }
                    _ => ty,
                };
                // The node's capabilities and its own, resolved as its type is (`src/ccl/design/
                // type-inference.md`, "4.9 Capabilities").
                settle_node_capabilities(solver, expr);
            }
            Err(CoalesceError::IncompatibleBounds { polarity: true, .. }) if matches!(&expr.node, TypedExprNode::Var(name) if ctx.is_lambda_param(name)) =>
            {
                return;
            }
            Err(err) => {
                let ty = expr.ty.clone();
                let label = label(solver, expr);
                ctx.push_type_error(solver, &ty, map_coalesce_err(err, &label))
            }
        }
        pending
    };

    // Codomain extraction (design §6.2 move site): a `let x = v in body` node's
    // type is the body's type, whose refinement predicates may close over `x`.
    // As the type is lifted out of the let's scope, discharge `[x ↦ v]` into it
    // so the lifted type is well-formed (closed over `x`) — the same
    // term-substitution dependent application uses (§5). It is derived from the
    // *body's* already-coalesced type rather than re-resolved from the let's own
    // var, so chained `let`s compose to fixpoint: an inner let has already
    // discharged its binding into `body.ty`, and this layer discharges `x` on
    // top. The post-inference `check` reconciles because it re-runs the same
    // discharge, producing structurally equal predicates (see
    // `Subst::force_refinement`). Only monomorphic `let`s reach here; a
    // generalized one rebuilt itself in `coalesce_generalized_let`, which runs
    // the same closing per spliced specialization.
    let let_closed = match &expr.node {
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => {
            let body_ty = body.ty.clone();
            // A stand-in definition has no value to discharge.
            Some(if matches!(bound_expr.node, TypedExprNode::Error) {
                body_ty
            } else {
                crate::ccl::ccl_utils::closed_let_type(solver, binding, bound_expr, body_ty)
            })
        }
        // An effect statement carries its continuation's type, so the lifted type has
        // to follow it too: without this the chain breaks at every `ExprStmt`, and a
        // discharge performed by a `let` below one never reaches the binder above it.
        // (The `Let` arm above composes to fixpoint precisely because it reads its
        // *body's* already-coalesced type; a spine link that does not propagate is a
        // hole in that composition.)
        //
        // Through the **deref**, because that is what the node's rule reports: an
        // effect statement emits its continuation in a value position
        // (`emit_expr_stmt`'s `read_mut`), so a tail that reads a mutable variable denotes
        // the mutable variable's *value*. Lifting `body.ty` verbatim would re-stamp the node
        // with the place type the read just looked through, contradicting the rule that
        // typed it — and the wall that re-runs that rule would then have to accept a
        // value against a place.
        TypedExprNode::ExprStmt { body, .. } => Some(read_through(&body.ty)),
        // A mutable introduction's result type cannot name its binder: every read that
        // reaches a type is named first (`src/ccl/design/mutability.md`, "A read is named
        // while inference runs"), so one that did would be a compiler bug, which the scope
        // check reports.
        TypedExprNode::MutDecl { body, .. } => {
            // Dereffed for the same reason as `ExprStmt`: `emit_mut_decl` reports its
            // body in a value position, so `x := 0; …; x` denotes `x`'s value.
            Some(read_through(&body.ty))
        }
        _ => None,
    };
    if let Some(closed) = let_closed {
        expr.ty = closed;
    }

    // Resolve any refinement predicates that ride on this node's type but
    // aren't reached through the main expression tree — e.g. a filter-feed
    // source annotation `Fun(Refinement(_, r), _)`. Their expression trees
    // were emitted (in `emit_annotation_predicates`); resolve their var
    // slots so the post-inference checks see concrete types.
    // A `Cast` is the exception and resolves both its slots below, once they carry the same
    // bases: the memo's first read of a shared predicate is the one that decides its
    // spelling, so for a cast that read must come after the convergence rather than before.
    if !matches!(expr.node, TypedExprNode::Cast { .. }) {
        coalesce_type_predicates(solver, &mut expr.ty, level, ctx);
    }

    // A lambda's param binding slot mirrors its coalesced domain (see
    // `refresh_lambda_param_slot`). Run it *after* `coalesce_type_predicates`
    // so the slot copies the domain's *resolved* refinement predicate (the
    // immutable predicate is a distinct `Rc`, so copying it before resolution
    // would strand the param slot on an unresolved predicate).
    refresh_param_references(solver, expr);
    refresh_lambda_param_slot(solver, expr);

    // A cast's target and result share the coalesced view's shape and bases. The target
    // keeps its born refinements; the result also includes the value's restrictions.
    // Keeping the two distinct lets Check reconstruct the result without applying the
    // value's filters twice.
    if matches!(expr.node, TypedExprNode::Cast { .. }) {
        let view = expr.ty.clone();
        if let TypedExprNode::Cast { value, target } = &mut expr.node {
            let (born, result) = canonical_cast_types(solver, target, &value.ty, view);
            *target = born;
            expr.ty = result;
        }
        // **Both slots' predicates, here and nowhere else.** They carry the view's bases
        // now, which is what a predicate's index spelling is answered from, and the memo
        // gives the answer to every occurrence of a shared predicate — so this is the one
        // read, for the node type and the target alike.
        coalesce_type_predicates(solver, &mut expr.ty, level, ctx);
        if let TypedExprNode::Cast { target, .. } = &mut expr.node {
            coalesce_type_predicates(solver, target, level, ctx);
        }
    }
    decide_memberships(solver, &source, pending, level, ctx, &|solver| {
        label(solver, expr)
    });

    // A compiler instance builds its function at the type the call resolved to, so it is
    // built once that type is.
    if let TypedExprNode::TraitFn {
        trait_,
        function,
        obligation,
        ..
    } = &expr.node
        && !ctx.discarding
    {
        match obligation.get().map(|o| o.answer()) {
            Some(Answer::Instance(instance)) => build_instance_function(solver, expr, &instance),
            _ => ctx.push_error(InferError::UnresolvedTraitFunction {
                trait_: trait_.to_string(),
                function: function.to_string(),
            }),
        }
    }
    if !ctx.discarding {
        run_instance_primitive(expr, &ctx.instances);
    }
}

/// The write pass at the end of a node: the predicates on the node's types, the slots emission
/// typed an annotation's predicates on (`emit_annotation_predicates`), each walked as a tree of
/// its own so that a use of a generalized binding inside one is specialized, and its clone
/// pinned, before the stamp pass reads anything.
///
/// The stamp pass meets these predicates again, and copies of them: resolving a type copies the
/// predicates it carries, and a substitution acting on one rewrites its terms. A copy's use is
/// served by the specialization of the use it copies: the same instantiation, or one its key
/// shares ([`stamp_use`]).
fn walk_annotation_predicates(
    solver: &mut Solver,
    expr: &mut Expr,
    level: Level,
    ctx: &mut CoalesceCtx,
) {
    let mut slots: Vec<Type> = vec![expr.ty.clone()];
    slots.extend(expr.user_annotation.clone());
    let binding = |b: &TypedBinding, slots: &mut Vec<Type>| {
        slots.push(b.ty.clone());
        slots.extend(b.user_annotation.as_ref().map(|a| a.ty.clone()));
    };
    match &expr.node {
        TypedExprNode::Cast { target, .. } => slots.push(target.clone()),
        TypedExprNode::Feed { row, .. } => slots.push(row.clone()),
        TypedExprNode::Lambda { params, .. } => {
            for param in params {
                binding(param, &mut slots);
            }
        }
        TypedExprNode::Let { binding: b, .. } | TypedExprNode::MutDecl { binding: b, .. } => {
            binding(b, &mut slots)
        }
        _ => {}
    }
    for slot in &slots {
        walk_type_predicates(solver, slot, level, ctx);
    }
    // Application substitutes its argument into the codomain. A predicate reached
    // through that result's bounds can contain another instantiation of a generalized
    // use, so plan the materialized result while pins are still allowed.
    if matches!(expr.node, TypedExprNode::Apply { .. })
        && let Ok(ty) = solver.read_for_specialization(|solver| resolve_var_type(solver, &expr.ty))
    {
        walk_type_predicates(solver, &ty, level, ctx);
    }
}

/// [`walk_annotation_predicates`] for one type: each predicate it carries, once per allocation.
fn walk_type_predicates(solver: &mut Solver, ty: &Type, level: Level, ctx: &mut CoalesceCtx) {
    /// Each term `ty` holds, with the binders of the type `let`s around it, which it reads as
    /// the definitions the type holds ([`CoalesceCtx::let_shadows`]).
    fn collect(
        ty: &Type,
        held: &mut Vec<Name>,
        out: &mut Vec<(Rc<crate::ccl::ty::HeldTerm>, Vec<Name>)>,
    ) {
        use crate::ccl::ty::TermHolder;
        match ty {
            Type::Refinement(_, refinements) => out.extend(
                refinements
                    .iter()
                    .map(|r| (Rc::clone(r.held()), held.clone())),
            ),
            Type::CollectionProjection(p) => out.push((Rc::clone(p.held()), held.clone())),
            Type::FamilyApp(app) => {
                out.extend(app.args.iter().map(|a| (Rc::clone(a.held()), held.clone())))
            }
            Type::Let(l) => {
                out.push((Rc::clone(&l.definition), held.clone()));
                held.push(l.name.clone());
                collect(&l.body, held, out);
                held.pop();
                return;
            }
            _ => {}
        }
        ty.walk_children(|child| collect(child, held, out));
    }
    let mut predicates = Vec::new();
    collect(ty, &mut Vec::new(), &mut predicates);
    for (predicate, held) in predicates {
        let at = (Rc::as_ptr(&predicate), held.clone());
        if ctx.walked_predicates.contains_key(&at) {
            continue;
        }
        // The stamp pass would refuse the same input; this walk would not reach it.
        assert_resolution_not_repeated(&ctx.held_on_path, &predicate);
        ctx.walked_predicates.insert(at, Rc::clone(&predicate));
        // A copy at the predicate's own ids: what the write pass decides for a use inside it,
        // the stamp pass finds by that use's node.
        let mut walked = predicate.clone_preserving_ids();
        ctx.held_on_path.push(Rc::clone(&predicate));
        ctx.in_held += 1;
        with_shadows(ctx, held, |ctx| {
            coalesce_node(solver, &mut walked, level, ctx)
        });
        ctx.in_held -= 1;
        ctx.held_on_path.pop();
    }
}

/// Whether the walk rewrites the node it is at before reading it: a trait function's call
/// into a use of the instance's function, an operator into a call, a collection's `elements`
/// into the collection. The write pass rewrites the tree, and the stamp pass each predicate,
/// whose copies the write pass never meets: a type's predicates are made as its types are
/// read.
fn rewrites_here(ctx: &CoalesceCtx) -> bool {
    ctx.pass == Pass::Write || ctx.in_held > 0
}

/// Replace an arithmetic operator answered by an instance whose `def`s implement it with the call of
/// the instance's function the operator makes ([`OperatorCall`]): `a + b` is `add` of
/// `(a, b)`. The call's `TraitFn` holds the operator's obligation, and the walk reaches it
/// as it reaches any trait function's, which becomes a use of the instance's function
/// (`src/ccl/design/type-inference.md`, "An operator's instance"). An operator a `@Builtin`
/// instance answers stays, and runs that instance's primitive ([`run_instance_primitive`]); a
/// comparison calls no function.
fn dispatch_operator(solver: &mut Solver, expr: &mut Expr, instances: &InstanceTable) {
    let (call, operands, obligation) = match &expr.node {
        TypedExprNode::BinOp {
            left,
            op,
            right,
            obligation,
        } => (
            OperatorCall::of_binop(*op, instances),
            vec![&**left, &**right],
            obligation,
        ),
        TypedExprNode::UnaryOp(op, inner, obligation) => (
            OperatorCall::of_unary(*op, instances),
            vec![&**inner],
            obligation,
        ),
        _ => return,
    };
    let Some(call) = call else {
        return;
    };
    let Some(function) = call.function() else {
        return;
    };
    let Some(Answer::Instance(instance)) = obligation.get().map(|o| o.answer()) else {
        return;
    };
    if !instance.binds_functions() {
        return;
    }
    let obligation = obligation.clone();
    // The call is typed by its function's signature at the operands' types.
    let Ok(types) = operands
        .iter()
        .map(|e| {
            resolve_var_type(solver, &e.ty)
                .map(|t| crate::ccl::ccl_utils::strip_refinements_in(solver, &t))
        })
        .collect::<Result<Vec<Type>, _>>()
    else {
        return;
    };
    call_instance_function(solver, expr, &call, function, types, obligation);
}

/// Bind `value` to a fresh name around the term `body` builds from a read of it.
fn bind(value: Expr, body: impl FnOnce(Expr) -> Expr) -> Expr {
    let name = Name::anf_temp();
    let read = Expr::var(name.clone()).with_ty(value.ty.clone());
    let body = body(read);
    let ty = body.ty.clone();
    Expr::let_bind(name, crate::ccl::Occurrence::mint(), value, body).with_ty(ty)
}

/// Rewrite an operator a declared instance answers into the call its [`OperatorCall`]
/// makes, at the operands' resolved `types`, keeping the node's identity and its type. The
/// call holds the operator's `obligation`.
fn call_instance_function(
    solver: &mut Solver,
    expr: &mut Expr,
    call: &OperatorCall,
    function: &str,
    types: Vec<Type>,
    obligation: CallObligation,
) {
    let id = expr.node_id();
    let ty = expr.ty.clone();
    let _f = crate::ccl::provenance::enter(
        id,
        "infer.dispatch_operator",
        crate::ccl::provenance::Nature::Machinery,
    );
    let mut operands = match std::mem::replace(&mut expr.node, TypedExprNode::Defer) {
        TypedExprNode::BinOp { left, right, .. } => vec![*left, *right],
        TypedExprNode::UnaryOp(_, inner, _) => vec![*inner],
        _ => unreachable!("`dispatch_operator` rewrites an operator"),
    };
    let Signature {
        params,
        inputs,
        output,
        requires,
        capabilities,
    } = &call
        .trait_
        .function(function)
        .expect("an operator calls a function its trait declares")
        .signature;
    debug_assert!(
        params.is_empty() && requires.is_empty() && capabilities.is_none(solver),
        "an operator's function has no type parameters, no requirements and no effects of its own"
    );
    // The signature at the operands' types, whose `Output` is the operator's own result.
    let at_result: Vec<(Assoc, Type)> = call
        .trait_
        .assocs()
        .into_iter()
        .map(|name| (name, ty.clone()))
        .collect();
    let opened = call.trait_.params_at(&types, &at_result);
    let callee = Expr::new(TypedExprNode::TraitFn {
        trait_: call.trait_.clone(),
        function: function.into(),
        operands: types,
        assoc: Vec::new(),
        obligation,
    })
    .with_ty(replace_params(
        &function_over(inputs, output.clone()),
        &opened,
    ));
    let applied = |argument: Expr| Expr::apply(argument, callee).with_ty(ty.clone());
    let called = match operands.len() {
        1 => applied(operands.pop().expect("one operand")),
        _ => {
            let tuple_ty = Type::Tuple(operands.iter().map(|e| e.ty.clone()).collect());
            bind(Expr::tuple(operands).with_ty(tuple_ty), applied)
        }
    };
    *expr = Expr::preserve(id, called.node).with_ty(ty);
}

/// Make an operator a compiler instance answers run that instance's primitive: `+` of two
/// strings is `Concat`. An operator whose primitive is what it already computes keeps its
/// own kind, so a `^` sibling (`^-` answered by `Sub`) keeps the operation its result type
/// names. The operator then lets go of its obligation: no node holds solver state past
/// inference.
fn run_instance_primitive(expr: &mut Expr, instances: &InstanceTable) {
    let obligation = match &mut expr.node {
        TypedExprNode::BinOp { obligation, .. } | TypedExprNode::UnaryOp(_, _, obligation) => {
            std::mem::take(obligation)
        }
        _ => return,
    };
    let TypedExprNode::BinOp { op, .. } = &mut expr.node else {
        return;
    };
    let Some(call) = OperatorCall::of_binop(*op, instances) else {
        return;
    };
    let Some(function) = call.function() else {
        return;
    };
    let Some(Answer::Instance(instance)) = obligation.get().map(|o| o.answer()) else {
        return;
    };
    if let Some(Implementation::Primitive(InstanceBody::Binary(primitive))) =
        instance.implementation(function)
        && *primitive != op.unrefined()
    {
        *op = *primitive;
    }
}

/// Move the collection out of a structural `Iterable::elements` call.
pub(crate) fn elements_of_a_collection(expr: &mut Expr) -> Option<Expr> {
    let argument = collection_elements_argument(expr)?;
    debug_assert!(
        !matches!(argument.node, TypedExprNode::Error),
        "an `elements` call's argument is a lowered source"
    );
    let TypedExprNode::Apply { argument, .. } = std::mem::take(expr).node else {
        unreachable!("matched an application above")
    };
    Some(*argument)
}

pub(crate) fn collection_elements_argument(expr: &Expr) -> Option<&Expr> {
    let TypedExprNode::Apply { argument, function } = &expr.node else {
        return None;
    };
    let TypedExprNode::TraitFn { obligation, .. } = &function.node else {
        return None;
    };
    matches!(obligation.get()?.answer(), Answer::Collection).then_some(argument)
}

/// Replace a `TraitFn` a compiler instance answers with the function the instance builds at
/// the node's type, the signature at the call's types.
fn build_instance_function(solver: &mut Solver, expr: &mut Expr, instance: &TraitInstance) {
    let TypedExprNode::TraitFn {
        trait_, function, ..
    } = &expr.node
    else {
        unreachable!("`build_instance_function` is called on a `TraitFn`")
    };
    let Some(Implementation::Primitive(body)) = instance.implementation(function) else {
        panic!(
            "an instance of `{trait_}` the compiler provides runs a primitive for each function its trait declares"
        )
    };
    let id = expr.node_id();
    let built = {
        let _f = crate::ccl::provenance::enter(
            id,
            "infer.dispatch_trait_fn",
            crate::ccl::provenance::Nature::Machinery,
        );
        body.build(solver, &expr.ty)
    };
    let Expr { node, ty, .. } = built;
    *expr = Expr::preserve(id, node).with_ty(ty);
}

/// Replace a `TraitFn` answered by an instance whose `def`s implement it with a use of the function
/// the instance's `def` binds, keeping the node's identity and its type, which is the
/// trait's signature at the call's types. Returns whether it did: an instance declared
/// below the call is not in scope there, which is reported.
fn use_instance_function(expr: &mut Expr, instance: &TraitInstance, ctx: &mut CoalesceCtx) -> bool {
    let TypedExprNode::TraitFn {
        trait_, function, ..
    } = &expr.node
    else {
        unreachable!("`use_instance_function` is called on a `TraitFn`")
    };
    let Some(Implementation::Binding(binding)) = instance.implementation(function) else {
        panic!("a declared instance of `{trait_}` binds every function its trait declares")
    };
    let binding = binding.clone();
    // Every run or import of the instance's module binds a copy of the function, and the call
    // takes the innermost copy in scope.
    let copies = |name: &Name| ctx.instances.declared_binding(name) == Some(&binding);
    let in_scope = ctx.scope.iter().rev().find_map(|entry| {
        let name = entry.name();
        copies(name).then(|| name.clone())
    });
    let Some(copy) = in_scope else {
        let declared = instance
            .declared
            .as_ref()
            .expect("an instance with a function is a module's");
        let function = format!("{trait_}::{function}");
        let instance = declared.head.clone();
        let inside =
            ctx.defining.iter().any(copies) || ctx.specializing.iter().any(|s| copies(&s.name));
        // A definition of another module, specialized here, reaches the instances of the
        // modules its own reaches, not those of a module that imports it
        // (`docs/chl-spec.md`, "Traits and instances across modules [Decided]", **\[Open\]**).
        let defined_in = ctx.specializing.last().and_then(|s| match s.name.home()? {
            crate::ccl::Home::Import(shared) => Some(shared.module.segments().to_vec()),
            crate::ccl::Home::Run(run) => Some(ctx.instances.run_module(run).to_vec()),
        });
        let error = if inside {
            InferError::InstanceCallsItself {
                function,
                at: instance,
            }
        } else if let Some(defined_in) = defined_in.filter(|m| *m != declared.module) {
            let module = |path: &[smol_str::SmolStr]| match path {
                [] => "the root module".to_string(),
                path => format!("module `{}`", path.join("::")),
            };
            InferError::InstanceOfAnotherModule {
                function,
                instance,
                definition_module: module(&defined_in),
                instance_module: module(&declared.module),
            }
        } else {
            InferError::InstanceAfterUse { function, instance }
        };
        ctx.push_error(error);
        return false;
    };
    expr.node = TypedExprNode::Var(copy);
    true
}

/// Coalesce refinement predicates embedded anywhere in `ty` (see the call
/// site in `coalesce_node`). Each predicate is an immutable term, so its var
/// slots are resolved by coalescing a copy and reinstalling it as a fresh
/// `Rc`. Idempotent for predicates already resolved by the `Lambda` arm.
/// `level` is forwarded to the predicate's own [`coalesce_node`] (a predicate
/// is emitted in the enclosing scope), and the walk's scope travels with
/// `ctx`, so a generalized-binding use living only inside a predicate
/// specializes here.
///
/// This can't delegate the type-walk to
/// [`walk_refined_predicates_mut`]: its per-predicate transform is
/// `coalesce_node`, which needs `&mut CoalesceCtx` — and the memo lives *in*
/// that ctx, so the combinator's `&mut PredMemo` and the transform's `&mut ctx`
/// would alias. Pulling the memo out would force it through `coalesce_node`'s
/// whole recursion (far more threading than the ctx field). So the sharing is
/// preserved inline here via the same [`PredMemo::rebuild`] the combinator uses —
/// which is possible because the memo is a handle, so reaching it needs only
/// `&ctx` and the callback can re-enter it through `coalesce_node`'s own recursion.
///
/// **Why `C = ()`** (see [`PredMemo`]'s note on what `C` is). `coalesce_node` is
/// level- and scope-dependent, so declaring no context means: for two occurrences
/// of one shared `Rc` reached under different scopes, whichever the walk reaches
/// first wins. That is sound here
/// because sharing means *literally the same term with the same inference
/// variables*: resolution reads those variables out of the one live constraint
/// graph, so both occurrences would resolve identically and the first result is
/// the only result. It is the converse that must not happen — two refinements
/// that should resolve differently must not share an `Rc` — which holds because a
/// shared `Rc` is only ever created by copying one occurrence of one refinement.
///
/// Contrast constraint *emission*, where the same reasoning fails: it is
/// parameterized by a domain minted per occurrence, so it must run at each one and
/// uses `TermMemo` instead (`emit_bare_predicate`).
fn coalesce_type_predicates(
    solver: &mut Solver,
    ty: &mut Type,
    level: Level,
    ctx: &mut CoalesceCtx,
) {
    coalesce_type_predicates_go(
        solver,
        ty,
        level,
        ctx,
        &mut crate::ccl::subst::RefinementScope::default(),
    );
}

/// A predicate and every type slot it reads, without following inference-variable bounds.
/// A repeated input on the active path repeats the same resolution dependency. A finite
/// chain of equal predicates has different nested type slots at each step.
#[derive(PartialEq, Eq)]
struct PredicateResolution {
    predicate: crate::ccl::Refinement,
    slots: Vec<Type>,
}

impl PredicateResolution {
    fn of(predicate: &crate::ccl::Refinement) -> Self {
        Self {
            predicate: predicate.clone(),
            slots: resolution_slots(&predicate.predicate),
        }
    }
}

/// What the stamp pass panics with where a predicate resolution repeats ([`PredicateResolution`]).
const RESOLUTION_REPEATED: &str = "predicate resolution repeated inside its own type slots";

/// Every type slot `term` reads, and every slot of the terms those types hold, without following
/// inference-variable bounds: with the term, the input of a predicate resolution.
fn resolution_slots(term: &Expr) -> Vec<Type> {
    fn go(
        e: &Expr,
        slots: &mut Vec<Type>,
        seen: &mut std::collections::HashSet<*const crate::ccl::HeldTerm>,
    ) {
        e.walk_type_slots(|ty| {
            slots.push(ty.clone());
            ty.walk_held_terms(&mut |held| {
                if seen.insert(Rc::as_ptr(held)) {
                    go(held, slots, seen);
                }
            });
        });
        e.walk_children(|child| go(child, slots, seen));
    }
    let mut slots = Vec::new();
    go(term, &mut slots, &mut Default::default());
    slots
}

/// Panic where a walk resolving the held terms `path` holds, outermost first, meets `term` as
/// the same input as one of them: an equal term at the same type slots ([`resolution_slots`]).
/// Resolving a type copies the predicates it carries, so a term whose own type slots carry it
/// would be met again at every level, each copy a new allocation. A finite chain of equal terms
/// has different slots at each step, and is walked.
pub(super) fn assert_resolution_not_repeated(path: &[Rc<crate::ccl::HeldTerm>], term: &Expr) {
    let slots = std::cell::OnceCell::new();
    let repeats = path.iter().any(|on| {
        crate::ccl::ty::eq_term_modulo_ty_slots(on, term)
            && resolution_slots(on) == *slots.get_or_init(|| resolution_slots(term))
    });
    assert!(
        !repeats,
        "{RESOLUTION_REPEATED}: {} reads itself",
        symbolic(term),
    );
}

/// [`coalesce_type_predicates`] carrying the functions it has descended
/// through, so a predicate it rebuilds leaves closed against them.
///
/// A predicate's sub-expression type slots hold inference variables that
/// `compact_go` steps over, and resolving them here reads their content out of
/// the live constraint graph, where every reference is name-spelled. That runs
/// once `compact_go` has already closed the refinement, so a resolved slot
/// naming an enclosing Pi binder puts a name back into a stored type, which
/// `check_scope_valid`'s tripwire rejects. This walk closes what it rebuilt, at
/// the crossings `compact_go` counts (see `src/ccl/design/type-inference.md`,
/// "Where the conversions run").
fn coalesce_type_predicates_go(
    solver: &mut Solver,
    ty: &mut Type,
    level: Level,
    ctx: &mut CoalesceCtx,
    scope: &mut crate::ccl::subst::RefinementScope,
) {
    match ty {
        // `BoundedHole` is a *pre-inference* annotation marker: `normalize_annotation`
        // erases it into a bounded variable before any constraint is emitted, so
        // the solver never sees one.
        Type::BoundedHole(_) => {
            unreachable!(
                "Type::BoundedHole reached the solver; `normalize_annotation` must erase it"
            )
        }
        Type::Refinement(inner, refinements) => {
            // The base first: the binder below is bound to it, so it has to be the
            // materialized one.
            coalesce_type_predicates_go(solver, inner, level, ctx, scope);
            // A base that materialized refined (a determined projection's candidate is a
            // filtered domain) contributes its refinements to this position's one set.
            if matches!(**inner, Type::Refinement(..)) {
                let Type::Refinement(base, own) = std::mem::replace(&mut **inner, Type::Hole)
                else {
                    unreachable!("matched a refinement above")
                };
                **inner = *base;
                *refinements = own.union(refinements);
            }
            // A handle clone, so `ctx` stays freely borrowable for the rebuild —
            // which re-enters this same memo through `coalesce_node` →
            // `coalesce_type_predicates`.
            let memo = ctx.pred_memo.clone();
            let held = ctx.let_shadows.clone();
            let base = inner.clone();
            refinements.rewrite_each(|_, r| {
                let entered = Rc::clone(&r.predicate);
                let this = r.clone();
                memo.rebuild(r, &held, |pred| {
                    let input = std::cell::OnceCell::new();
                    let repeats = ctx.predicates_in_progress.iter().any(|prior| {
                        *prior == this
                            && &PredicateResolution::of(prior)
                                == input.get_or_init(|| PredicateResolution::of(&this))
                    });
                    assert!(
                        !repeats,
                        "{RESOLUTION_REPEATED}: {} reads itself",
                        symbolic(&entered),
                    );
                    ctx.predicates_in_progress.push(this.clone());
                    ctx.in_held += 1;
                    coalesce_node(solver, pred, level, ctx);
                    ctx.in_held -= 1;
                    ctx.predicates_in_progress.pop();
                    crate::ccl::ccl_utils::type_element_reads_from_base(pred, &base);
                    true
                });
                *r = scope.close(solver, r);
                share_with_its_origin(ctx, r, refinement_reads);
            });
        }
        Type::Fun { .. }
        | Type::Tuple(_)
        | Type::OpenTuple(_)
        | Type::Nominal(..)
        | Type::Split { .. }
        | Type::DepTuple(_)
        | Type::Record(_)
        | Type::Variant(..)
        | Type::History { .. }
        | Type::Family { .. }
        | Type::Poly(_) => {
            scope.walk_children_mut(ty, |scope, child| {
                coalesce_type_predicates_go(solver, child, level, ctx, scope)
            });
            if let Type::DepTuple(cs) = ty {
                // A resolved projection can leave no component reading an earlier one.
                let rebuilt = Type::closed_dep_tuple(solver, cs.clone(), crate::ccl::Ids::Fresh);
                if !matches!(rebuilt, Type::DepTuple(_)) {
                    *ty = rebuilt;
                }
            }
        }
        Type::FamilyApp(app) if app.param.generalized => {
            unreachable!("a generalized family is born after inference")
        }
        // A declared family's arguments are held terms, resolved as a projection's is.
        Type::FamilyApp(app) => {
            if let Some(result) = app.known_lookup(solver) {
                *ty = scope.closed_type(solver, &result);
                return;
            }
            let memo = ctx.pred_memo.clone();
            let held = ctx.let_shadows.clone();
            for arg in &mut app.args {
                memo.rebuild(arg, &held, |term| {
                    ctx.in_held += 1;
                    coalesce_node(solver, term, level, ctx);
                    ctx.in_held -= 1;
                    true
                });
                scope.close_held(solver, arg);
            }
        }
        // The definition is a held term, resolved as a family's argument is; the body stands
        // where the `let` does, under a binder that crosses no function.
        Type::Let(l) => {
            let l = Rc::make_mut(l);
            let memo = ctx.pred_memo.clone();
            let held = ctx.let_shadows.clone();
            memo.rebuild(l, &held, |term| {
                ctx.in_held += 1;
                coalesce_node(solver, term, level, ctx);
                ctx.in_held -= 1;
                true
            });
            scope.close_held(solver, l);
            share_with_its_origin(ctx, l, |l| crate::ccl::ccl_utils::term_reads(&l.definition));
            // The body reads the binder as the definition the type holds.
            ctx.let_shadows
                .push((l.name.clone(), l.definition.node_id()));
            ctx.scope.push(ScopeEntry::TypeLet(
                l.name.clone(),
                Rc::clone(&l.definition),
            ));
            coalesce_type_predicates_go(solver, &mut l.body, level, ctx, scope);
            ctx.scope.pop();
            ctx.let_shadows.pop();
            // Resolving can leave the body reading the binder no more, as a projection
            // resolved to its one candidate does: the `let` then holds nothing.
            if !crate::ccl::subst::type_free_vars(&l.body).contains(&l.name) {
                let body = std::mem::replace(&mut l.body, Type::Hole);
                *ty = body;
                return;
            }
            // Resolving can leave the definition a variable, which is discharged
            // ([`crate::ccl::ty::TypeLet::inline_atomic`]).
            if let Some(inlined) = l.inline_atomic() {
                *ty = inlined;
            }
        }
        // A projection holds a term as a predicate does, so its slots resolve the same way
        // and it leaves closed against the functions entered.
        Type::CollectionProjection(p) => {
            let memo = ctx.pred_memo.clone();
            let held = ctx.let_shadows.clone();
            memo.rebuild(p, &held, |term| {
                ctx.in_held += 1;
                coalesce_node(solver, term, level, ctx);
                ctx.in_held -= 1;
                true
            });
            if let Some(projected) = p.known_type(solver) {
                *ty = scope.closed_type(solver, &projected);
                return;
            }
            scope.close_held(solver, p);
            share_with_its_origin(ctx, p, |p| crate::ccl::ccl_utils::term_reads(&p.term));
        }
        // A barrier var survives coalescing only in a slot whose
        // resolution failed, as an `Infer` does, and
        // `resolve_binder_slot` has already reported that failure.
        Type::BarrierHole(_)
        | Type::Undetermined(_)
        | Type::Base(_)
        | Type::UIntRange(_)
        | Type::DataSource(_)
        | Type::ChanDom(..)
        | Type::WitnessRef(_)
        | Type::Txn(_)
        | Type::Hole
        | Type::SharedHole(_)
        | Type::Param(_)
        | Type::Infer(_) => {}
    }
}

/// Point `held` at a coalesced term of its origin that equals it and reads the same names and
/// witnesses (`reads`), or record it as one ([`CoalesceCtx::coalesced_by_origin`]). Equality
/// compares refinements nested in type slots type-blind, and two copies made under different
/// substitutions can differ there in the names they read, so both reads are compared too: the
/// allocation kept is in scope wherever the discarded one was.
fn share_with_its_origin<H: crate::ccl::ty::TermHolder>(
    ctx: &mut CoalesceCtx,
    held: &mut H,
    reads: impl FnOnce(&H) -> crate::ccl::ccl_utils::TermReads,
) {
    let term = Rc::clone(held.held());
    let kept = ctx
        .coalesced_by_origin
        .entry(term.origin())
        .or_default()
        .share(&term, || reads(held));
    if let Some(kept) = kept {
        held.replace_held(kept);
    }
}

/// What a refinement reads, for [`share_with_its_origin`]: the names its predicate reads from
/// outside the refinement, and its witnesses.
fn refinement_reads(r: &crate::ccl::Refinement) -> crate::ccl::ccl_utils::TermReads {
    (
        crate::ccl::free_names::names_in_refinement(r),
        crate::ccl::ccl_utils::free_witnesses(&r.predicate),
    )
}

// Specialization runs in the write pass while each use still exposes its live
// instantiation graph, and the stamp pass stamps each clone where it first serves a
// use. Parents consume resolved clones, and the enclosing let retains only referenced
// specializations. See `src/ccl/design/type-inference.md`, "Specialization scope and
// lifecycle" and "Coalescing in two passes".

/// The names the arguments reaching a use read: each parameter's domain as the values flowing
/// into it make it, through a curried function's codomains.
fn argument_reads(solver: &mut Solver, ty: &Type) -> BTreeSet<Name> {
    let mut read = BTreeSet::new();
    let mut at = ty;
    while let Type::Fun {
        domain, codomain, ..
    } = at.peel_refinements()
    {
        if let Ok(arg) = coalesce_positive(solver, domain) {
            read.extend(crate::ccl::free_names::names_in_type_with_capabilities(
                &arg,
            ));
        }
        at = codomain;
    }
    read
}

/// What a failed specialization pin reports its edge as.
const PIN_LABEL: &str = "this use";

/// The types of a specialization's named arguments.
fn types_of(arguments: &[(smol_str::SmolStr, Type)]) -> Vec<Type> {
    arguments.iter().map(|(_, t)| t.clone()).collect()
}

/// Rewrite a generalized use to its specialization and stamp the resolved type.
///
/// `frame_idx` identifies the generalized binding in `ctx.scope`, and `instance_call` says
/// the use is a trait function's call [`use_instance_function`] made. Key the live
/// instantiation before pinning; coalesce new clones in the definition's scope,
/// not the caller's. Memo hits are not pinned again.
/// See `src/ccl/design/type-inference.md`, "Specialization scope and lifecycle".
// `ConstrainCache` keys on `Type`, whose `Refinement` predicates carry interior
// mutability; the solver relies on identity-by-`uid`, not the mutable payload
// (matching the solver's module-level allow).
#[allow(clippy::mutable_key_type)]
pub(super) fn specialize_use(
    solver: &mut Solver,
    use_expr: &mut Expr,
    frame_idx: usize,
    #[cfg_attr(not(debug_assertions), allow(unused_variables))] instance_call: bool,
    ctx: &mut CoalesceCtx,
) {
    let ScopeEntry::Generalized(frame) = &ctx.scope[frame_idx] else {
        unreachable!("lookup_generalized returns indices of Generalized entries only");
    };
    let definition = frame.let_node;
    // Resolve against the current graph, including pins made before this visit: a use
    // inside another specialization sees that outer clone's pin. A use whose
    // instantiation does not resolve gets no specialization, and the stamp pass reports it.
    let Ok(resolved) = resolve_var_type(solver, &use_expr.ty) else {
        ctx.plan.reject(definition, use_expr, UseDecision::Failed);
        return;
    };
    // The specialization key: what decides whether this use may share an
    // existing clone. Read off the live graph *before* the pin, exactly as every
    // other use's is, so both sides of the comparison below are one procedure at
    // one point in the pin's lifecycle. It is deliberately not `resolved` — a
    // resolved type is a polarity-correct rendering, which narrows away positions
    // the definition body ignores and cannot see an argument's refinement on a
    // domain's lower bounds; see `src/ccl/design/type-inference.md`,
    // "Keying a specialization".
    //
    // An under-determined instantiation (a generic definition the program never
    // exercises at a concrete type) keys as the canonical empty `SpecKey` rather
    // than on fresh `Infer` placeholder ids. Inference deliberately tolerates the
    // residue (`Type::Infer`'s invariant); the strict post-inference typecheck rejects it.
    //
    // A use whose instantiation leaves variables for the clone's pins also keys on what those
    // pins read from the use's context ([`clone_key`]).
    let (key, open) = clone_key(solver, &use_expr.ty, &resolved, ctx);
    // A copy of a use already specialized shares its clone: its instantiation is the same
    // variables, so the clone's pins answered the one join around both. See
    // `src/ccl/design/type-inference.md`, "A use shares the clone its pins answer alike".
    let instantiation = use_expr.ty.clone();
    let discarding = ctx.discarding;
    let by_key = clone_key_can_share(open.as_ref(), discarding);
    let shares = |s: &Specialization| {
        s.instantiation == instantiation
            || (by_key
                && s.key == key
                && s.open == open
                && clone_key_can_share(s.open.as_ref(), discarding))
    };
    // **A use whose instance reads a binder entered between the definition and the use** —
    // a definition applied to a group, whose type reads the group's key — has a
    // specialization whose types read that binder, so it stands under it rather than where
    // the definition stands: under the innermost such binder, with every binder from the
    // definition to there entered in its variables' scopes. See
    // `src/ccl/design/type-inference.md`, "A specialization stands where its types are in
    // scope".
    //
    // What the instance reads includes its arguments: the pin gives the clone each argument's
    // type, and an argument failing its parameter's demand (its candidates meeting the
    // parameter's kind at none) leaves the resolved instance reading less than it does.
    let read = crate::ccl::free_names::names_in_type_with_capabilities(&resolved);
    let argument_reads = argument_reads(solver, &use_expr.ty);
    let between: Vec<Name> = ctx.scope[frame_idx + 1..]
        .iter()
        .filter_map(|entry| match entry {
            ScopeEntry::Shadow(name) | ScopeEntry::TypeLet(name, _) => Some(name.clone()),
            ScopeEntry::Generalized(_) => None,
        })
        .collect();
    let placement = between
        .iter()
        .rposition(|n| read.contains(n) || argument_reads.contains(n))
        .map(|innermost| (between[innermost].clone(), between[..=innermost].to_vec()));
    if let Some((binder, _)) = &placement {
        let ScopeEntry::Generalized(frame) = &ctx.scope[frame_idx] else {
            unreachable!("lookup_generalized returns indices of Generalized entries only");
        };
        let frame_name = frame.name.clone();
        if let Some(placed) = ctx
            .placed
            .iter()
            .find(|p| p.frame_name == frame_name && p.binder == *binder && shares(&p.spec))
        {
            let spec = placed.spec.plan;
            if placed.spec.instantiation != instantiation {
                pin_answered(solver, open.as_ref(), use_expr.node_id(), ctx);
            }
            ctx.plan
                .uses
                .insert(use_expr.node_id(), UseDecision::Served { spec });
            return;
        }
    }
    let ScopeEntry::Generalized(frame) = &mut ctx.scope[frame_idx] else {
        unreachable!("lookup_generalized returns indices of Generalized entries only");
    };
    if placement.is_none()
        && let Some(spec) = frame.specs.iter().find(|s| shares(s))
    {
        // Equal instantiations identify copies of one use only while inference instantiates
        // every use with fresh variables. Two uses in the tree itself are distinct, so where
        // the key would not share, one of the two is a predicate's copy, or both are calls of
        // a trait function, typed at the operands their call states rather than fresh ones.
        #[cfg(debug_assertions)]
        assert!(
            (spec.key == key && spec.open == open)
                || spec.held
                || ctx.in_held > 0
                || (spec.instance_call && instance_call),
            "two uses of `{}` in the tree share the instantiation {instantiation}: \
             inference instantiates each use with fresh variables, and only a refinement \
             predicate's copy of a use may carry them (`src/ccl/design/type-inference.md`, \
             \"A use shares the clone its pins answer alike\")",
            spec.name.base(),
        );
        let (spec, by_instantiation) = (spec.plan, spec.instantiation == instantiation);
        ctx.plan
            .uses
            .insert(use_expr.node_id(), UseDecision::Served { spec });
        if !by_instantiation {
            pin_answered(solver, open.as_ref(), use_expr.node_id(), ctx);
        }
        // A hit is *not* re-pinned against its clone, and the reason is worth recording because
        // pinning here looks like the obvious way to make the key's faithfulness
        // checked rather than argued. It is not available: a miss pins a
        // *var-laden* clone, so its pin identifies variables, while a hit's
        // specialization is already coalesced and concrete — pinning that against
        // a still-var-laden use type is a strictly stronger demand, and it
        // rejects uses the key correctly considers shareable (an unrefined lower
        // bound on the use's domain variable that the clone's own coalesce would
        // have intersected away instead fails `T ⊀ {T | p}` outright). Checking a
        // hit needs a non-recording *subsumption* test rather than a constrain,
        // which the solver has no notion of today.
        return;
    }
    if placement.is_none()
        && let Some(failure) = frame.emission_failures.iter().find(|failure| {
            failure.instantiation == instantiation
                || (by_key && failure.key == key && failure.open == open)
        })
    {
        ctx.plan.reject(
            definition,
            use_expr,
            UseDecision::EmissionFailed(Rc::clone(&failure.errors)),
        );
        return;
    }
    let base_name = frame.name.clone();
    let cutoff = frame.cutoff;
    // An instance's function reached again while one of its specializations is being built:
    // at the same types it would never end, and at types containing the specialization's the
    // chain need not end (`docs/chl-spec.md`, "Declaring an instance").
    let arguments = if ctx.instance_functions.contains(&base_name) {
        let arguments = ctx
            .instances
            .specialization_arguments(solver, &base_name, &resolved)
            .unwrap_or_else(|| {
                vec![(
                    smol_str::SmolStr::default(),
                    crate::ccl::ccl_utils::strip_refinements_in(solver, &resolved),
                )]
            });
        let active: Vec<&ActiveSpecialization> = ctx
            .specializing
            .iter()
            .filter(|s| s.name == base_name)
            .collect();
        let function = base_name.base().to_string();
        let error = if active.iter().any(|s| s.key == key) {
            Some(InferError::InstanceCallsItself {
                function,
                at: resolved.to_string(),
            })
        } else {
            active
                .iter()
                .find(|s| {
                    crate::ccl::infer::solver::containment::all_inside(
                        &types_of(&s.arguments),
                        &types_of(&arguments),
                    )
                })
                .map(|s| InferError::InstanceCallContains {
                    function,
                    at: arguments.clone(),
                    within: s.arguments.clone(),
                })
        };
        if let Some(error) = error {
            ctx.push_error(error);
            ctx.plan.reject(definition, use_expr, UseDecision::Refused);
            return;
        }
        arguments
    } else {
        Vec::new()
    };
    #[cfg(test)]
    clone_probe::record();
    // A monomorphization name carrying the source binding as provenance and a
    // globally-fresh uid for identity — so it can neither capture nor be
    // captured (the uid is what the old `__mono{N}` counter hand-rolled).
    let spec_name = Name::mono(base_name.clone());

    // Sink for the clone's `on_copy` pairs, which each keep their own origin
    // rather than inheriting the parent. The recording names the use site: it is the
    // node this rewrite is performed for, and already what a failed pin blames.
    let _spec = crate::ccl::provenance::enter(
        use_expr.node_id(),
        "mono.specialize",
        crate::ccl::provenance::Nature::Expansion,
    );
    // The clone must come *after* the recording opens. `duplicate` re-mints every
    // `NodeId` in the copy, so N specializations cannot collide on one id, and
    // each re-mint fires `on_copy(origin, fresh)` — complete parentage on its
    // own, but only an open recording captures it. Cloning first leaves every pair
    // uncaptured and the whole specialization folds as `Unrecorded`; measured at
    // 28 such nodes on `generator_pipeline` before this ordering was fixed.
    let specialization_scope = SpecializationScope {
        definition: frame.telescope.clone(),
        entered: placement
            .as_ref()
            .map(|(_, entered)| entered.clone())
            .unwrap_or_default(),
    };
    let replay = (|| {
        let body = ctx
            .replay_bodies
            .get(&base_name)
            .ok_or(ReplayUnavailable::Unsupported)?;
        if placement.is_some() && ctx.binders.facts_len() != 0 {
            return Err(ReplayUnavailable::Unsupported);
        }
        let scope = SpecializationBindings::new(
            &specialization_scope,
            &ctx.replay_scopes,
            &read,
            ctx.discarding,
        )
        .ok_or(ReplayUnavailable::Unsupported)?;
        let channel_names = ctx
            .replay_scopes
            .iter()
            .rev()
            .find_map(|scope| scope.channel_names(use_expr.node_id()))
            .unwrap_or_default();
        body.inputs(solver, &use_expr.ty, &resolved, &channel_names, scope)
            .map(|inputs| (body, inputs))
    })();
    if matches!(replay, Err(ReplayUnavailable::AbstractBorrow)) {
        // The original call instantiated the contract. Its caller owns the abstract
        // storage type, which is outside the scope where this specialization could stand.
        // A concrete use of the caller will re-emit the call with that use's storage type.
        debug_assert!(ctx.discarding);
        ctx.plan
            .uses
            .insert(use_expr.node_id(), UseDecision::CheckedByContract);
        return;
    }
    let Ok((body, inputs)) = replay else {
        fn failed_definition(expr: &Expr) -> bool {
            matches!(expr.node, TypedExprNode::Error) || expr.any_child(failed_definition)
        }
        if !failed_definition(&frame.def) {
            ctx.push_error(InferError::Unsupported(format!(
                "cutover trial: no lowered body or replay inputs for `{base_name}`"
            )));
        }
        ctx.plan.reject(definition, use_expr, UseDecision::Refused);
        return;
    };
    let source = &body.lowered;
    let mut clone = source.duplicate();
    let mut origins = HashMap::new();
    crate::ccl::scope::freshen_bound_names(&mut clone, crate::ccl::Ids::Fresh);
    copied_held_nodes(source, &clone, &mut origins);
    copied_nodes(source, &clone, &mut origins);
    let origins = Rc::new(origins);
    let mut instance_copies: Vec<_> = ctx
        .specializing
        .iter()
        .map(|outer| outer.instance.clone())
        .collect();
    let site = InstantiationSite::in_copies(use_expr.node_id(), &instance_copies);
    let instance = InstanceCopy {
        site: site.clone(),
        origins: Rc::clone(&origins),
    };
    let mut fresh = FreshenCache::for_specialization(
        specialization_scope,
        Rc::clone(&frame.own_params),
        site,
        ctx.assumptions.clone(),
        HashMap::new(),
    );
    // Inside a definition checked alone, the use's types can hold that definition's
    // opaque type parameters, which sit deeper than this binding's own variables. The
    // clone is raised to stand at least as deep, so a parameter flows into it as any
    // type does rather than reaching a variable below its level, where it would escape.
    let raise = ctx
        .opaque_params_at
        .last()
        .map_or(0, |at| at.saturating_sub(cutoff + 1));
    let target = if raise == 0 {
        FreshenLevel::Preserve
    } else {
        FreshenLevel::Raise(raise)
    };
    let record_emission_failure = |ctx: &mut CoalesceCtx, errors: Vec<LocatedInferError>| {
        let errors: Rc<[_]> = errors
            .into_iter()
            .map(|error| (origins.get(&error.node_id).copied(), error))
            .collect();
        assert!(
            !errors.is_empty(),
            "a failed specialization emission must report an error"
        );
        let ScopeEntry::Generalized(frame) = &mut ctx.scope[frame_idx] else {
            unreachable!("lookup_generalized returns indices of Generalized entries only");
        };
        frame.emission_failures.push(FailedEmission {
            key: key.clone(),
            open: open.clone(),
            instantiation: instantiation.clone(),
            errors: Rc::clone(&errors),
        });
        ctx.plan
            .reject(definition, use_expr, UseDecision::EmissionFailed(errors));
    };
    let reemitted = {
        #[cfg(test)]
        clone_probe::record_reemission(ctx.discarding, ctx.in_held > 0);
        let checkpoint = EmissionCheckpoint::of(solver);
        let parameters = frame
            .parameters
            .iter()
            .map(|param| fresh.specialization_parameter(solver, cutoff, target, param))
            .collect();
        instance_copies.push(instance.clone());
        match body.emit(
            solver,
            &mut clone,
            &origins,
            inputs.instantiated(
                parameters,
                checkpoint,
                instance_copies,
                ctx.assumptions.clone(),
            ),
            cutoff + 1 + raise,
        ) {
            Ok(emitted) => emitted,
            Err(errors) => {
                record_emission_failure(ctx, errors);
                return;
            }
        }
    };

    // Pin the clone to the use's live instantiation type. Outward, clone below
    // use, the pin connects the clone into the use's component of the live
    // graph, so a parent reading through emit-time edges reaches the clone's
    // content, and carries the use's arguments into the clone's domain. Inward,
    // use below clone, it drives the use site's remaining accumulated bounds into
    // the clone's freshened variables. Together the two make the clone equal to
    // the use's type, which is an instance of the definition's own: what makes the
    // clone *this* use's specialization. The pin gets a fresh constraint cache:
    // the emit-pass σ-aware cache is long gone, and sharing one cache across pins
    // could only conflate edges between independent specializations.
    //
    // A binding bound at its exact annotation is pinned outward only. The use's
    // type is then an instance of the annotation, not of the definition's type,
    // and the annotation check has already put the definition below the
    // annotation, so being below the use is all the use can ask of the clone:
    // `\x -> x` checks against `{Int where _ > 0} => Int`. The inward edge would
    // equate the definition with the annotation instead, pushing the annotation's
    // codomain into the definition's domain through their shared variable, a demand
    // the annotation does not make.
    //
    // The outward edge decides a refinement deficit with the solver, as the
    // annotation check does, so a refinement the annotation states and the clone
    // meets is discharged (`Int@5 <: {Int | __elem > 0}`). Both edges run under the
    // binders in scope at the use ([`ResolvingScope`]): the use's types name them, as a
    // dependent codomain does once the use's argument is substituted into it. The
    // inward edge re-delivers the use's own bounds into the clone, so a deficit it
    // decides without the solver lands on the clone's variable instead: for
    // `x.unwrap_or(2)` with `x = Option::some(1)` annotated `{Int where _ == 1}`, the
    // payload variable would acquire `Int@1` and refuse the argument `Int@2`, where
    // the solver proves the result is `1` and the payload joins to `Int`.
    let ScopeEntry::Generalized(frame) = &ctx.scope[frame_idx] else {
        unreachable!("lookup_generalized returns indices of Generalized entries only");
    };
    let one_way = frame.bound_at_annotation;
    let mut cache = ConstrainCache::new();
    let use_origin = Some(crate::ccl::infer_var::Origin::Node(use_expr.node_id()));
    cache.at(use_origin, use_origin);
    let pinned = constrain_subtype_in(
        solver,
        &clone.ty,
        &use_expr.ty,
        &mut cache,
        &ResolvingScope(&ctx.binders),
    )
    .and_then(|()| {
        if one_way {
            Ok(())
        } else {
            constrain_subtype_in(
                solver,
                &use_expr.ty,
                &clone.ty,
                &mut cache,
                &ResolvingScope(&ctx.binders),
            )
        }
    });
    // An obligation the copy reset, having assumed one of the binding's own type
    // parameters, resolves against its trait's instances at the use's types, which
    // the pin has just delivered to its operands' variables
    // (`src/ccl/design/type-parameters.md`, "Specialization").
    //
    // A use inside a generic definition resolved in place can carry that
    // definition's opaque type parameters, which its own assumptions answer.
    let pinned = pinned.and_then(|()| {
        fresh.reset_obligations.iter().try_for_each(|obligation| {
            obligation.settle_assumptions(|t| {
                resolve_var_type(solver, t)
                    .ok()
                    .map(|settled| settled.peel_refinements().clone())
            });
            obligation.redeliver(solver, &mut cache)
        })?;
        crate::ccl::infer::solver::traits::settle_held_answers(solver, None, &mut cache)
    });
    // A parameter standing for an associated type is the instance's type at the clone's
    // operands, which the pin has just delivered: it is defined there, not solved for, so
    // the clone's copies of what the definition typed through it read that type
    // (`src/ccl/design/type-parameters.md`, "Specialization").
    let pinned = pinned.and_then(|()| {
        let ScopeEntry::Generalized(frame) = &ctx.scope[frame_idx] else {
            unreachable!("lookup_generalized returns indices of Generalized entries only");
        };
        let members = frame.members.clone();
        for (member, requirement, name) in &members {
            let Some(standing) = fresh.parameter_copy(*member) else {
                continue;
            };
            let at_operands: Option<Vec<Type>> = requirement
                .args
                .iter()
                .map(|a| {
                    let a = freshen_above(solver, cutoff, a, target, &mut fresh);
                    resolve_var_type(solver, &a)
                        .ok()
                        .filter(Type::names_no_variable)
                })
                .collect();
            let Some(at_operands) = at_operands else {
                continue;
            };
            let Some(associated) =
                ctx.instances
                    .associated_at(solver, &requirement.trait_, &at_operands, name)
            else {
                continue;
            };
            constrain_subtype(solver, &associated, &standing, &mut cache)?;
            constrain_subtype(solver, &standing, &associated, &mut cache)?;
        }
        Ok(())
    });
    // A variable of the clone's that an obligation watches and that no contribution reaches is
    // offered its resolution, as emission offers the program's (`src/ccl/design/type-inference.md`,
    // "An operand nothing reaches is judged by its resolution"): the pin can bound it from above
    // alone, and coalescing reads the obligation's answer.
    let mut failure_at = (use_expr.node_id(), PIN_LABEL);
    let pinned = pinned.and_then(|()| {
        let mut vars: Vec<_> = fresh
            .copies::<Rc<crate::ccl::infer_var::InferVar>>()
            .map(|(_, copy)| copy)
            .collect();
        vars.sort_unstable_by_key(|v| v.uid);
        crate::ccl::infer::solver::traits::deliver_resolutions(
            solver,
            &vars,
            &mut cache,
            |solver, ty| resolve_var_type(solver, ty).ok(),
        )
        .map_err(|(error, node)| {
            failure_at = (node, "a value a trait requires");
            error
        })
    });
    cache.report_recorded(solver, || EdgeReport::Labeled(PIN_LABEL.to_string()));
    // The pin added bounds to the clone's copies of the definition's barrier variables,
    // and the walk below compacts them, so they are checked first.
    let emitted = match reemitted.finish(solver, &clone, pinned.is_ok()) {
        Ok(emitted) => emitted,
        Err(errors) => {
            record_emission_failure(ctx, errors);
            return;
        }
    };
    if std::env::var_os("CAMBRA_TRACE_REEMISSION").is_some() {
        eprintln!("re-emitted specialization of {}", base_name.base());
    }
    ctx.definition_telescopes
        .extend(emitted.definition_telescopes);
    ctx.bound_at_annotation.extend(emitted.bound_at_annotation);
    let nested_replays: Vec<_> = emitted.retained.bodies.keys().cloned().collect();
    ctx.replay_bodies.extend(emitted.retained.bodies);
    if let Err(e) = &pinned {
        let e = e.clone();
        ctx.errors.push(
            LocatedInferError::new(map_constrain_err(solver, e, failure_at.1), failure_at.0)
                .with_failure(cache.take_failure()),
        );
    }

    // Walk the clone re-entrantly, in the definition site's scope: every entry above the
    // frame (including the frame itself — CCL `let` is non-recursive, so the definition
    // cannot reference its own name and a same-named *outer* binding below the frame must
    // stay visible) was introduced between the definition and this use and is suspended
    // for the duration. Nested generalized `let`s inside the clone push their own frames
    // on the truncated stack and specialize recursively. The stamp pass walks it again,
    // in the same scope, to stamp it ([`stamp_use`]).
    let pin_succeeded = pinned.is_ok();
    let level = cutoff + 1 + raise;
    let at_use = use_expr.node_id();
    let suspended = suspend_for_clone(ctx, frame_idx, &base_name, placement.as_ref());
    ctx.specializing.push(ActiveSpecialization {
        name: base_name.clone(),
        key: key.clone(),
        arguments: arguments.clone(),
        instance,
    });
    // The clone is a tree of its own, with variables no earlier walk could register or
    // pin. See `src/ccl/design/type-inference.md`, "When the pins run". Its roots are
    // registered in a discarding walk too, since an arm whose scrutinee a value reaches is
    // pinned there.
    ctx.occurrences.add_roots(&clone);
    if !ctx.discarding {
        pin_unreached_values(solver, &clone, level, ctx);
    }
    let in_held = std::mem::take(&mut ctx.in_held);
    ctx.replay_scopes.push(emitted.retained.scope);
    coalesce_node(solver, &mut clone, level, ctx);
    ctx.replay_scopes.pop();
    for name in nested_replays {
        ctx.replay_bodies.remove(&name);
    }
    ctx.in_held = in_held;
    ctx.specializing.pop();
    restore_after_clone(ctx, suspended);

    let plan = ctx.plan.specs.len();
    ctx.plan
        .uses
        .insert(at_use, UseDecision::Served { spec: plan });
    let ScopeEntry::Generalized(frame) = &mut ctx.scope[frame_idx] else {
        unreachable!("suspended entries were restored above the frame");
    };
    #[cfg(debug_assertions)]
    let held = ctx.in_held > 0;
    ctx.plan.specs.push(PlannedSpecialization {
        let_node: frame.let_node,
        name: spec_name.clone(),
        key: key.clone(),
        open: open.clone(),
        instantiation: instantiation.clone(),
        placement: placement.clone(),
        clone: Some(clone),
        origins,
        level,
        arguments,
        pin_succeeded,
        #[cfg(debug_assertions)]
        held,
        #[cfg(debug_assertions)]
        instance_call,
    });
    let spec = Specialization {
        key,
        open,
        instantiation,
        #[cfg(debug_assertions)]
        held,
        #[cfg(debug_assertions)]
        instance_call,
        name: spec_name,
        plan,
        def: Expr::default(),
        referenced: false,
        raised: Vec::new(),
    };
    if let Some((binder, _)) = placement {
        let (frame_name, occurrence, transparency, parameter_mode) = (
            frame.name.clone(),
            frame.occurrence,
            frame.transparency,
            frame.parameter_mode,
        );
        ctx.placed.push(Placed {
            binder,
            frame_name,
            occurrence,
            transparency,
            parameter_mode,
            spec,
        });
        return;
    }
    // The entry is keyed on the pre-pin key computed above — *not* on
    // `clone.ty`. A clone type is the pin's output and a candidate's key is its
    // input; keying an entry on one and the lookup on the other is what made this
    // table write-only (see `src/ccl/design/type-inference.md`,
    // "Keying a specialization").
    debug_assert!(
        !by_key
            || frame
                .specs
                .iter()
                .all(|s| s.key != spec.key || s.open != spec.open),
        "specialization memo invariant (one entry per distinct key) violated: \
         minting a second specialization of `{}` for key {} — the lookup and \
         the insert disagree about what identifies a specialization",
        frame.name,
        spec.key,
    );
    frame.specs.push(spec);
}

/// Suspend the scope entries a clone of the binding at `frame_idx` does not see, and enter the
/// binders its placement stands under: the scope the definition stands in, where the clone is
/// walked. Every entry above the frame was introduced between the definition and the use.
///
/// An instance's function is the exception: a trait function's call in its body may be
/// answered by the same instance at other types, `Area(Two(T))`'s `area` calling `Area` at
/// `T`, so its frame stays in scope and that call specializes it again. No source names the
/// binding, so nothing else reaches it.
fn suspend_for_clone(
    ctx: &mut CoalesceCtx,
    frame_idx: usize,
    base_name: &Name,
    placement: Option<&(Name, Vec<Name>)>,
) -> (usize, Vec<ScopeEntry>) {
    let kept_to = if ctx.instance_functions.contains(base_name) {
        frame_idx + 1
    } else {
        frame_idx
    };
    let suspended = ctx.scope.split_off(kept_to);
    // A placed clone stands under the binders its variables entered, so a use inside it whose
    // instance reads one of them is placed there too.
    if let Some((_, entered)) = placement {
        ctx.scope
            .extend(entered.iter().cloned().map(ScopeEntry::Shadow));
    }
    (kept_to, suspended)
}

/// What decides the clone a use gets, besides an instantiation it shares with a copy of
/// itself: its [`SpecKey`], and, where its instantiation leaves variables for the clone's
/// pins, what those pins read from the use's context (`src/ccl/design/type-inference.md`, "A
/// use shares the clone its pins answer alike").
///
/// A variable is left to the pins where nothing reaches it, or, at an output, no value does:
/// the pins' own test. The second part is then the instantiation as resolved and as the values
/// reaching it read it, each variable left standing replaced by the type its position gives it
/// where one is determined ([`accepted_position_type`], the pins' answer), and every other one
/// numbered in order of occurrence. Two uses with equal parts get clones pinned alike: what
/// differs between their contexts the pins do not read.
fn clone_key(
    solver: &mut Solver,
    use_ty: &Type,
    resolved: &Type,
    ctx: &mut CoalesceCtx,
) -> (SpecKey, Option<OpenKey>) {
    let key = spec_key(solver, use_ty);
    let values = coalesce_positive(solver, use_ty);
    if !crate::ccl::subst::type_contains_infer(resolved)
        && !values
            .as_ref()
            .is_ok_and(|values| has_output_variable(values, true))
    {
        return (key, None);
    }
    let mut numbering = OpenNumbering::default();
    let resolved = numbering.read(solver, resolved, ctx);
    let values = values.unwrap_or(Type::Hole);
    // Each read can choose a different representative of an unanswered slot.
    // A discarded use shares by the shape of each read and needs no relation
    // between the representatives chosen by the two reads.
    let values = if ctx.discarding {
        let mut incoming = OpenNumbering::default();
        let values = incoming.read(solver, &values, ctx);
        let mut answered: std::collections::HashSet<_> =
            numbering.answered.iter().map(|(v, _)| v.uid).collect();
        numbering.answered.extend(
            incoming
                .answered
                .into_iter()
                .filter(|(v, _)| answered.insert(v.uid)),
        );
        numbering.open |= incoming.open;
        values
    } else {
        numbering.read(solver, &values, ctx)
    };
    let read = Type::Tuple(vec![resolved, values]);
    let open = OpenKey {
        read,
        answered: numbering.answered,
        unanswered: numbering.open,
    };
    (key, Some(open))
}

/// Pin each variable of a use sharing another use's clone that a position determines to that
/// position's type, as the use's own clone's pins would have: the shared clone was pinned to the
/// other use's variables, which the key says read alike (`src/ccl/design/type-inference.md`, "A
/// use shares the clone its pins answer alike").
fn pin_answered(
    solver: &mut Solver,
    open: Option<&OpenKey>,
    at_use: NodeId,
    ctx: &mut CoalesceCtx,
) {
    let Some(open) = open else {
        return;
    };
    for (var, position) in &open.answered {
        if let Err(error) = pin_both_ways(solver, position, &Type::Infer(Rc::clone(var))) {
            ctx.errors.push(LocatedInferError::new(
                map_constrain_err(solver, error, PIN_LABEL),
                at_use,
            ));
        }
    }
}

/// [`clone_key`]'s second part, for a use whose instantiation leaves variables to the clone's
/// pins.
#[derive(Clone)]
struct OpenKey {
    /// What the pins read from the use's context, the part two uses compare.
    read: Type,
    /// Each variable a position determines, with its position's type: a use sharing a clone is
    /// pinned to these, as its own clone's pins would pin it, so nothing relates it to the use
    /// the clone was minted for.
    answered: Vec<(Rc<crate::ccl::infer_var::InferVar>, Type)>,
    /// Whether some variable no position determines stands in the instantiation. A use with one
    /// shares a clone only where the walk's types are dropped: elsewhere its own clone would
    /// leave that variable for the use's later context, which a shared one cannot.
    unanswered: bool,
}

/// An unanswered key identifies a clone only in a walk whose types are discarded.
fn clone_key_can_share(open: Option<&OpenKey>, discarding: bool) -> bool {
    !open.is_some_and(|o| o.unanswered) || discarding
}

impl PartialEq for OpenKey {
    fn eq(&self, other: &Self) -> bool {
        self.read == other.read
    }
}

/// [`clone_key`]'s reading of the variables an instantiation leaves standing: each one's
/// position type, or its number.
#[derive(Default)]
struct OpenNumbering {
    read: HashMap<InferVarId, Type>,
    /// Each variable read as its position's type, with that type: what a use sharing the clone
    /// is pinned to ([`OpenKey::answered`]).
    answered: Vec<(Rc<crate::ccl::infer_var::InferVar>, Type)>,
    /// Whether a variable no position determines was numbered.
    open: bool,
}

impl OpenNumbering {
    fn read(&mut self, solver: &mut Solver, ty: &Type, ctx: &mut CoalesceCtx) -> Type {
        let mut out = ty.clone();
        self.replace(solver, &mut out, ctx, true);
        out
    }

    /// Replace each variable in `ty`: by its position's type where `answer` and one is
    /// determined, and by its number otherwise. A position type's own variables are numbered,
    /// not answered, so the reading ends.
    fn replace(&mut self, solver: &mut Solver, ty: &mut Type, ctx: &mut CoalesceCtx, answer: bool) {
        if let Type::Infer(v) = ty {
            let v = Rc::clone(v);
            if let Some(read) = self.read.get(&v.uid) {
                *ty = read.clone();
                return;
            }
            let number = Type::SharedHole(
                u32::try_from(self.read.len()).expect("fewer than 2^32 variables in one key"),
            );
            self.read.insert(v.uid, number.clone());
            let read = match answer
                .then(|| accepted_position_type(solver, &v, ctx))
                .flatten()
            {
                Some(position) => {
                    self.answered.push((Rc::clone(&v), position.clone()));
                    let mut read = position;
                    self.replace(solver, &mut read, ctx, false);
                    read
                }
                None => {
                    self.open = true;
                    number
                }
            };
            self.read.insert(v.uid, read.clone());
            *ty = read;
            return;
        }
        ty.walk_children_mut(|child| self.replace(solver, child, ctx, answer));
    }
}

/// Undo [`suspend_for_clone`].
fn restore_after_clone(ctx: &mut CoalesceCtx, (kept_to, suspended): (usize, Vec<ScopeEntry>)) {
    ctx.scope.truncate(kept_to);
    ctx.scope.extend(suspended);
}

/// The stamp pass at a use of a generalized binding: what the write pass decided for it
/// ([`Plan::uses`]), carried out. The graph records nothing more here: the use's
/// specialization was made, and its clone pinned, by the write pass ([`specialize_use`]).
fn stamp_use(solver: &mut Solver, use_expr: &mut Expr, frame_idx: usize, ctx: &mut CoalesceCtx) {
    let decision = ctx
        .plan
        .uses
        .get(&use_expr.node_id())
        .cloned()
        .unwrap_or_else(|| copied_use_decision(solver, use_expr, frame_idx, ctx));
    match decision {
        UseDecision::Refused => {}
        UseDecision::CheckedByContract => {
            debug_assert!(ctx.discarding);
            return;
        }
        UseDecision::EmissionFailed(errors) => {
            let ScopeEntry::Generalized(frame) = &mut ctx.scope[frame_idx] else {
                unreachable!("lookup_generalized returns indices of Generalized entries only");
            };
            frame
                .held
                .extend(errors.iter().map(|(origin, error)| HeldError {
                    at_use: use_expr.node_id(),
                    origin: *origin,
                    enclosing: ctx.specializing.clone(),
                    error: error.clone(),
                }));
        }
        UseDecision::Served { spec } => return serve_use(solver, use_expr, frame_idx, spec, ctx),
        UseDecision::Failed => report_failed_use(solver, use_expr, frame_idx, ctx),
    }
    use_expr.node = TypedExprNode::Error;
}

/// Report a use whose instantiation did not resolve, so that no specialization serves it.
fn report_failed_use(
    solver: &mut Solver,
    use_expr: &mut Expr,
    frame_idx: usize,
    ctx: &mut CoalesceCtx,
) {
    let err = match resolve_var_type(solver, &use_expr.ty) {
        Err(err) => err,
        Ok(resolved) => panic!(
            "internal error: the use `{}` failed to resolve while uses were specialized, and \
             resolves to {resolved} once they all are, though specializing records nothing \
             on a use's own instantiation that would let it resolve",
            crate::ccl::symbolic::symbolic_in(&crate::ccl::ty::RenderCtx::new(solver), use_expr),
        ),
    };
    let label =
        crate::ccl::symbolic::symbolic_in(&crate::ccl::ty::RenderCtx::new(solver), use_expr);
    let error = map_coalesce_err(err, &label);
    let carried = reachable_vars(solver, &use_expr.ty);
    let node = ctx.current_node;
    let ScopeEntry::Generalized(frame) = &mut ctx.scope[frame_idx] else {
        unreachable!("lookup_generalized returns indices of Generalized entries only");
    };
    frame.failed_uses.push((error.clone(), carried));
    frame.failed_use_nodes.insert(node);
    ctx.push_read_error(solver, &use_expr.ty, error);
}

/// A copy of a use inherits the decision for its instantiation. A successful specialization
/// can also serve a copy with a shared key (`src/ccl/design/type-inference.md`,
/// "A use shares the clone its pins answer alike").
fn copied_use_decision(
    solver: &mut Solver,
    use_expr: &Expr,
    frame_idx: usize,
    ctx: &mut CoalesceCtx,
) -> UseDecision {
    let ScopeEntry::Generalized(frame) = &ctx.scope[frame_idx] else {
        unreachable!("lookup_generalized returns indices of Generalized entries only");
    };
    assert!(
        ctx.in_held > 0,
        "internal error: the write pass reaches every use of `{}` outside a predicate, and \
         not this one",
        frame.name,
    );
    let (let_node, name) = (frame.let_node, frame.name.clone());
    if let Some(at) = ctx
        .plan
        .specs
        .iter()
        .position(|s| s.let_node == let_node && s.instantiation == use_expr.ty)
    {
        return UseDecision::Served { spec: at };
    }
    if let Some((_, outcome)) = ctx.plan.rejected.get(&let_node).and_then(|uses| {
        uses.iter()
            .find(|(instantiation, _)| *instantiation == use_expr.ty)
    }) {
        return outcome.clone();
    }
    let shared = resolve_var_type(solver, &use_expr.ty)
        .ok()
        .and_then(|resolved| {
            let (key, open) = clone_key(solver, &use_expr.ty, &resolved, ctx);
            shared_predicate_spec(
                &ctx.plan.specs,
                let_node,
                &key,
                open.as_ref(),
                ctx.discarding,
            )
        });
    let spec = shared.unwrap_or_else(|| {
        panic!(
            "internal error: a predicate's copy of a use of `{}` needs a specialization the \
             use it copies did not make: its instantiation is not that use's, and its key \
             shares none",
            name,
        )
    });
    UseDecision::Served { spec }
}

/// Find a planned clone for a predicate copied during the read-only stamp pass.
fn shared_predicate_spec(
    specs: &[PlannedSpecialization],
    let_node: NodeId,
    key: &SpecKey,
    open: Option<&OpenKey>,
    discarding: bool,
) -> Option<usize> {
    if !clone_key_can_share(open, discarding) {
        return None;
    }
    specs.iter().position(|s| {
        s.let_node == let_node
            && &s.key == key
            && s.open.as_ref() == open
            && clone_key_can_share(s.open.as_ref(), discarding)
    })
}

/// Serve `use_expr` by the write pass's specialization at `spec`: stamp its clone where the
/// stamp pass first meets one of its uses, and point the use at it.
fn serve_use(
    solver: &mut Solver,
    use_expr: &mut Expr,
    frame_idx: usize,
    spec: usize,
    ctx: &mut CoalesceCtx,
) {
    let surviving = surviving_use(ctx, frame_idx);
    let at_use = use_expr.node_id();
    let Some(mut clone) = ctx.plan.specs[spec].clone.take() else {
        return share_specialization(use_expr, frame_idx, spec, surviving, ctx);
    };
    let planned = &ctx.plan.specs[spec];
    let (name, key, arguments, origins, level, placement, pin_succeeded) = (
        planned.name.clone(),
        planned.key.clone(),
        planned.arguments.clone(),
        Rc::clone(&planned.origins),
        planned.level,
        planned.placement.clone(),
        planned.pin_succeeded,
    );
    let ScopeEntry::Generalized(frame) = &ctx.scope[frame_idx] else {
        unreachable!("lookup_generalized returns indices of Generalized entries only");
    };
    let base_name = frame.name.clone();
    let before = ctx.errors.len();
    let suspended = suspend_for_clone(ctx, frame_idx, &base_name, placement.as_ref());
    let copies: Vec<_> = ctx
        .specializing
        .iter()
        .map(|outer| outer.instance.clone())
        .collect();
    ctx.specializing.push(ActiveSpecialization {
        name: base_name,
        key: key.clone(),
        arguments,
        instance: InstanceCopy {
            site: InstantiationSite::in_copies(at_use, &copies),
            origins: Rc::clone(&origins),
        },
    });
    let in_held = std::mem::take(&mut ctx.in_held);
    coalesce_node(solver, &mut clone, level, ctx);
    ctx.in_held = in_held;
    ctx.specializing.pop();
    restore_after_clone(ctx, suspended);
    let mut kept: Vec<(Option<NodeId>, LocatedInferError)> = Vec::new();
    if pin_succeeded {
        let raised = ctx.errors.split_off(before);
        let enclosing = ctx.specializing.clone();
        kept = raised
            .into_iter()
            .map(|error| (origins.get(&error.node_id).copied(), error))
            .collect();
        let ScopeEntry::Generalized(frame) = &mut ctx.scope[frame_idx] else {
            unreachable!("suspended entries were restored above the frame");
        };
        frame
            .held
            .extend(kept.iter().map(|(origin, error)| HeldError {
                at_use,
                origin: *origin,
                enclosing: enclosing.clone(),
                error: error.clone(),
            }));
    }
    use_expr.node = TypedExprNode::Var(name.clone());
    use_expr.ty = clone.ty.clone();
    let planned = &ctx.plan.specs[spec];
    let stamped = Specialization {
        key,
        open: planned.open.clone(),
        instantiation: planned.instantiation.clone(),
        #[cfg(debug_assertions)]
        held: planned.held,
        #[cfg(debug_assertions)]
        instance_call: planned.instance_call,
        name,
        plan: spec,
        def: clone,
        referenced: surviving,
        raised: kept,
    };
    let ScopeEntry::Generalized(frame) = &mut ctx.scope[frame_idx] else {
        unreachable!("suspended entries were restored above the frame");
    };
    match placement {
        Some((binder, _)) => {
            let (frame_name, occurrence, transparency, parameter_mode) = (
                frame.name.clone(),
                frame.occurrence,
                frame.transparency,
                frame.parameter_mode,
            );
            ctx.placed.push(Placed {
                binder,
                frame_name,
                occurrence,
                transparency,
                parameter_mode,
                spec: stamped,
            });
        }
        None => frame.specs.push(stamped),
    }
}

/// Serve `use_expr` by a specialization the stamp pass has already stamped for another use.
///
/// The use takes the clone's errors too: its types are the clone's, so they are its own
/// ([`Specialization::raised`]). Sharing is what makes an entry live: one minted for a
/// discarded use is spliced after all once a surviving use adopts it.
fn share_specialization(
    use_expr: &mut Expr,
    frame_idx: usize,
    spec: usize,
    surviving: bool,
    ctx: &mut CoalesceCtx,
) {
    let enclosing = ctx.specializing.clone();
    let at_use = use_expr.node_id();
    let name = &ctx.plan.specs[spec].name;
    let ScopeEntry::Generalized(frame) = &mut ctx.scope[frame_idx] else {
        unreachable!("lookup_generalized returns indices of Generalized entries only");
    };
    let stamped = match ctx.placed.iter_mut().find(|p| p.spec.name == *name) {
        Some(placed) => &mut placed.spec,
        None => frame
            .specs
            .iter_mut()
            .find(|s| s.name == *name)
            .expect("a stamped specialization stands in its frame or under its binder"),
    };
    stamped.referenced |= surviving;
    let shared: Vec<HeldError> = stamped
        .raised
        .iter()
        .map(|(origin, error)| HeldError {
            at_use,
            origin: *origin,
            enclosing: enclosing.clone(),
            error: error.clone(),
        })
        .collect();
    use_expr.node = TypedExprNode::Var(stamped.name.clone());
    use_expr.ty = stamped.def.ty.clone();
    frame.held.extend(shared);
}

/// Whether a use being specialized on `frame_idx` will still be in the program
/// when the walk finishes — the predicate deciding whether its specialization is
/// spliced ([`Specialization::referenced`]).
///
/// It is not, exactly when the use sits in a discarded subtree that its binding
/// outlives. A binding *inside* that subtree is dropped along with the use, so
/// what it splices is moot and this reads `true`.
fn surviving_use(ctx: &CoalesceCtx, frame_idx: usize) -> bool {
    let ScopeEntry::Generalized(frame) = &ctx.scope[frame_idx] else {
        unreachable!("lookup_generalized returns indices of Generalized entries only");
    };
    !ctx.discarding || frame.inside_discarded
}

/// Coalesce a generalized `let`: walk the body under a specialization frame
/// for the binding, then rebuild the node as the chain of per-type
/// specializations the body demanded.
///
/// Every use of the binding was renamed to its specialization's name and
/// stamped with its resolved type during the body walk ([`specialize_use`]),
/// so the spliced `let`s are ordinary monomorphic bindings — concrete
/// definition, concrete binder slot. Each layer closes the lifted body type
/// over its binding (`[name_i ↦ def_i]`, the §6.2 move site), exactly as
/// `coalesce_node`'s tail does for a monomorphic `let` — the specializations
/// are concrete here, so the discharge splices resolved types. The definition
/// itself is resolved for its diagnostics ([`typecheck_discarded_definition`])
/// and dropped, so a binding the body never demanded leaves nothing behind.
pub(super) fn coalesce_generalized_let(
    solver: &mut Solver,
    expr: &mut Expr,
    level: Level,
    ctx: &mut CoalesceCtx,
) {
    let saved_annotation = expr.user_annotation.take();
    let node = std::mem::replace(&mut expr.node, TypedExprNode::Error);
    let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = node
    else {
        unreachable!("coalesce_generalized_let is only called on a generalized Let");
    };
    // The write pass leaves the `let` as it found it, for the stamp pass to rebuild.
    let unchanged = (ctx.pass == Pass::Write).then(|| binding.clone_preserving_ids());
    let mut body = *body;
    // Every specialization is the one binding, split by use type, so each
    // carries its transparency.
    let transparency = binding.transparency;
    // A definition annotated with a polymorphic type holds its type parameters
    // opaque, opened one level above the binding, while it is checked alone, under
    // the `requires` clause `emit_let` left on the opened annotation.
    let (parameters, requires): (Vec<_>, _) = match binding.annotation_ty() {
        Some(Type::Poly(poly)) => (
            poly.params.iter().map(|p| Rc::clone(&p.param)).collect(),
            poly.requires.clone(),
        ),
        _ => (Vec::new(), Vec::new()),
    };
    let own_params: Rc<[TypeParamId]> = parameters.iter().map(|p| p.id).collect();
    let has_type_params = !own_params.is_empty();
    let members = requires
        .iter()
        .flat_map(|r| {
            r.assoc.iter().filter_map(|(name, ty)| match ty {
                Type::Param(p) if own_params.contains(&p.id) => {
                    Some((p.id, Rc::clone(r), name.clone()))
                }
                _ => None,
            })
        })
        .collect();
    let bound_at_annotation = ctx.bound_at_annotation.contains(&binding.name);
    let telescope = ctx
        .definition_telescopes
        .get(&binding.name)
        .unwrap_or_else(|| {
            panic!(
                "emission records the scope of every binding it generalizes, and not `{}`'s",
                binding.name
            )
        })
        .clone();
    ctx.generalized_lets
        .insert(binding.name.clone(), expr.node_id());
    ctx.scope
        .push(ScopeEntry::Generalized(Box::new(SpecializeFrame {
            occurrence: binding.occurrence.id(),
            let_node: expr.node_id(),
            name: binding.name,
            def: *bound_expr,
            cutoff: level,
            bound_at_annotation,
            own_params,
            parameters,
            telescope,
            members,
            transparency,
            parameter_mode: binding.parameter_mode,
            inside_discarded: ctx.discarding,
            held: Vec::new(),
            failed_uses: Vec::new(),
            failed_use_nodes: std::collections::HashSet::new(),
            specs: Vec::new(),
            emission_failures: Vec::new(),
        })));
    let body_errors = ctx.errors.len();
    coalesce_node(solver, &mut body, level, ctx);
    let Some(ScopeEntry::Generalized(mut frame)) = ctx.scope.pop() else {
        unreachable!("the binding's frame still tops the scope after a balanced body walk");
    };
    if let Some(binding) = unchanged {
        // The definition is walked alone after its last use, as the stamp pass checks it, so
        // the uses inside it are specialized too.
        if has_type_params {
            ctx.opaque_params_at.push(level + 1);
        }
        typecheck_discarded_definition(solver, &mut frame.def, level, &requires, ctx);
        if has_type_params {
            ctx.opaque_params_at.pop();
        }
        expr.node = TypedExprNode::Let {
            binding,
            bound_expr: Box::new(frame.def),
            body: Box::new(body),
        };
        expr.user_annotation = saved_annotation;
        return;
    }
    // The body walk's reports of a defect a failed use of this binding carries, at a
    // node whose type carries that use's instantiation, set aside until the definition
    // alone says whether the defect is its own.
    let mut cascade = Vec::new();
    let mut i = body_errors;
    while i < ctx.errors.len() {
        let error = &ctx.errors[i];
        let failed_vars = ctx.failed_type_vars.get(&error.node_id);
        let carries = |carried: &std::collections::HashSet<InferVarId>| {
            failed_vars.is_some_and(|vars| !vars.is_disjoint(carried))
        };
        if frame.failed_uses.iter().any(|(e, carried)| {
            e.same_defect(&error.error)
                && (frame.failed_use_nodes.contains(&error.node_id) || carries(carried))
        }) {
            cascade.push(ctx.errors.remove(i));
        } else {
            i += 1;
        }
    }

    // Every definition is checked alone, with its quantified variables flexible and its
    // type parameters opaque (`src/ccl/design/type-inference.md`, "Checking a definition
    // alone"). Every use has been specialized by now, so nothing clones from it any more
    // and it can be resolved in place.
    if has_type_params {
        ctx.opaque_params_at.push(level + 1);
    }
    let raised = typecheck_discarded_definition(solver, &mut frame.def, level, &requires, ctx);
    if has_type_params {
        ctx.opaque_params_at.pop();
    }
    // A use whose instantiation failed reports the definition's defect again at every
    // node of the user that carries it. Where the definition alone raises the defect,
    // it is reported there, once.
    ctx.errors.extend(
        cascade
            .into_iter()
            .filter(|e| !raised.iter().any(|(_, r)| r.same_defect(&e.error))),
    );
    // A held error is the definition's when the definition alone raises it too: of the
    // same kind at the node it was copied from, or the same defect, which a node a
    // nested specialization minted has no other way to show.
    let the_definitions = |held: &HeldError| {
        raised.iter().any(|(node, error)| {
            held.origin == Some(*node)
                && std::mem::discriminant(error) == std::mem::discriminant(&held.error.error)
                || error.same_defect(&held.error.error)
        })
    };
    let held = std::mem::take(&mut frame.held);
    let mut at_uses: Vec<LocatedInferError> = Vec::new();
    for h in &held {
        if the_definitions(h) {
            continue;
        }
        // The definition alone is sound and this use's types fail its body, so the
        // error is the use's, once per use.
        let Some(at_use) = blamed_use(h, &held) else {
            continue;
        };
        if at_uses
            .iter()
            .any(|e| e.node_id == at_use && e.error.same_defect(&h.error.error))
        {
            continue;
        }
        // Labelled where the body failed: the definition's node the specialization's node
        // copies, which has a source position where a re-minted node has none.
        let in_body = crate::ccl::infer_var::Origin::Node(h.origin.unwrap_or(h.error.node_id));
        at_uses.push(
            LocatedInferError {
                error: h.error.error.clone(),
                node_id: at_use,
                also: Box::default(),
                related: h.error.related.clone(),
            }
            .with_failure((None, Some(in_body))),
        );
    }
    ctx.errors.extend(at_uses);

    // Wrap the body in one specialized `let` per distinct type. Built in
    // reverse so first-demanded types end up outermost; ordering is
    // immaterial since the specializations never reference one another.
    //
    // Stamping replaces rejected uses with error placeholders, so no use names
    // the original binding after this splice.
    //
    // The recording names the generalized `let`: the chain of K specialized layers
    // replaces it, one origin and K products.
    let _chain = crate::ccl::provenance::enter(
        expr.node_id(),
        "mono.coalesce_let",
        crate::ccl::provenance::Nature::Expansion,
    );
    let mut result = body;
    for spec in frame.specs.into_iter().rev().filter(|s| s.referenced) {
        result = specialization_let(
            solver,
            &mut ctx.spliced,
            spec,
            frame.occurrence,
            transparency,
            frame.parameter_mode,
            result,
        );
    }
    *expr = result;
    expr.user_annotation = saved_annotation;
}

/// `body` under the `let` binding `spec`'s clone, its type closed over the binder.
fn specialization_let(
    solver: &mut Solver,
    spliced: &mut HashMap<usize, (Name, Rc<crate::ccl::ty::HeldTerm>)>,
    spec: Specialization,
    occurrence: NodeId,
    transparency: BindingTransparency,
    parameter_mode: crate::ccl::place::ParameterMode,
    body: Expr,
) -> Expr {
    // The discharge only does work when the specialization binder is free
    // in the body type's refinement predicates; skip cloning `spec.def`
    // otherwise (it is still moved into the rebuilt `let` below).
    let body_ty = if transparency == BindingTransparency::Transparent
        && crate::ccl::subst::type_free_vars(&body.ty).contains(&spec.name)
    {
        crate::ccl::subst::Subst::let_exit(
            &spec.name,
            crate::ccl::HeldTerm::new(spec.def.clone_preserving_ids()),
        )
        .apply_type_in(solver, &body.ty)
    } else {
        body.ty.clone()
    };
    {
        let _copy = crate::ccl::provenance::copy_frame("mono.type_let_specialization");
        spliced.insert(
            spec.plan,
            (
                spec.name.clone(),
                crate::ccl::ty::HeldTerm::new(Duplicate::duplicate(&spec.def)),
            ),
        );
    }
    Expr::new(TypedExprNode::Let {
        binding: TypedBinding {
            parameter_mode,
            name: spec.name,
            // Each specialization is a copy of the generalized binder.
            occurrence: crate::ccl::Occurrence::copied_from(occurrence),
            ty: spec.def.ty.clone(),
            user_annotation: None,
            transparency,
            site: None,
        },
        bound_expr: Box::new(spec.def),
        body: Box::new(body),
    })
    .with_ty(body_ty)
}

/// Splice the specializations placed under `binders` around `body`, the scope those
/// binders bind ([`CoalesceCtx::placed`]): the walk has left it, so every use under it has
/// been specialized.
fn splice_placed(solver: &mut Solver, ctx: &mut CoalesceCtx, binders: &[Name], body: &mut Expr) {
    let (here, rest): (Vec<Placed>, Vec<Placed>) = std::mem::take(&mut ctx.placed)
        .into_iter()
        .partition(|p| binders.contains(&p.binder));
    ctx.placed = rest;
    // The write pass only decides which uses share a placed specialization; the stamp pass
    // splices them.
    if here.is_empty() || ctx.pass == Pass::Write {
        return;
    }
    let _chain = crate::ccl::provenance::enter(
        body.node_id(),
        "mono.place_let",
        crate::ccl::provenance::Nature::Expansion,
    );
    let mut result = std::mem::take(body);
    for placed in here.into_iter().rev().filter(|p| p.spec.referenced) {
        result = specialization_let(
            solver,
            &mut ctx.spliced,
            placed.spec,
            placed.occurrence,
            placed.transparency,
            placed.parameter_mode,
            result,
        );
    }
    *body = result;
}

/// Panic if a specialization was placed under one of `binders`, whose scope is not one body
/// a `let` can wrap: a `match` arm's guard and body, or a `letrec`'s bindings and body.
fn assert_none_placed(ctx: &CoalesceCtx, binders: &[Name], what: &str) {
    if let Some(p) = ctx.placed.iter().find(|p| binders.contains(&p.binder)) {
        panic!(
            "a specialization of `{}` reads the {what} binder `{}`, and placing a \
             specialization under that binder is not supported yet",
            p.frame_name, p.binder
        );
    }
}

/// The inference variables `ty` reaches: those it mentions and, transitively, those
/// their bounds mention, in either direction.
fn reachable_vars(solver: &mut Solver, ty: &Type) -> std::collections::HashSet<InferVarId> {
    let mut seen = std::collections::HashSet::new();
    let mut stack: Vec<Type> = vec![ty.clone()];
    while let Some(t) = stack.pop() {
        t.walk_infer_vars(&mut |v| {
            if seen.insert(v.uid) {
                let bounds = v.bounds(solver);
                stack.extend(
                    bounds
                        .lower()
                        .iter()
                        .chain(bounds.upper().iter())
                        .map(|b| b.ty.clone()),
                );
            }
        });
    }
    seen
}

/// The use an error `held` describes is reported at, or `None` when another held error
/// already reports it.
///
/// A use inside a specialization's clone is a copy of a use in the enclosing
/// definition's body. That definition, checked alone, met the same use at the node the
/// copy copies. If that walk raised the same defect, the error is the enclosing
/// definition's and is reported there, by the held error that walk produced. Otherwise
/// the enclosing definition is sound alone and its use's types are what fail, so the
/// error moves to the use the clone serves, and on outward while that use is itself
/// inside a clone (`docs/chl-spec.md`, "A use that checks compiles").
fn blamed_use(held: &HeldError, all: &[HeldError]) -> Option<NodeId> {
    let mut at = held.at_use;
    for spec in held.enclosing.iter().rev() {
        let Some(&copied) = spec.instance.origins.get(&at) else {
            break;
        };
        if all
            .iter()
            .any(|h| h.at_use == copied && h.error.error.same_defect(&held.error.error))
        {
            return None;
        }
        at = spec.instance.site.node;
    }
    Some(at)
}

/// Resolve a generalized definition for its diagnostics alone, returning every error
/// the walk raised, repeats included. Only the definition's specializations are spliced
/// into the tree. The stamp pass moves the definition itself out of `def` into
/// [`CoalesceCtx::checked_alone`] for the place checks.
///
/// A used definition comes here once every use has been specialized: coalescing a
/// definition in place overwrites the bound-bearing variables its per-use clones
/// freshen from (see [`coalesce_node`]), which is harmless only after the last
/// clone. An unused definition has no clone, and the binding goes out of scope here,
/// so nothing can clone it later. What is left is the under-determination, which
/// inference tolerates (`Type::Infer`'s invariant). The place checks read the
/// definition, and an unresolved position is neither a place nor a function, so no place rule
/// reads it.
///
/// What the walk is *for* is the class of error only resolution sees. Emission
/// visits a definition body whether or not it is used, so a demand that conflicts
/// with a *concrete* type is already reported (`λ 𝑎 → 𝑎 and 3`); what emission
/// records without judging is a demand on a **quantified** variable, one bound
/// among several. `λ 𝑎 → (𝑎.0, 𝑎.foo)` asks `𝑎` to be both a tuple and a record,
/// and that is a conflict only when the bounds are read together — which is what
/// resolution does. Before this walk existed, such a definition was accepted
/// precisely as long as nobody called it.
///
/// See `src/ccl/design/type-inference.md`, "Checking a definition alone".
///
/// Runs in the definition site's scope: the binding's frame is popped before the
/// call, so `ctx.scope` is already what was in scope where the definition was
/// written. `level` is the enclosing `let`'s level, and the definition — like
/// every `let` RHS — was emitted one deeper (`in_let_rhs`).
///
/// `assumptions` is the definition's `requires` clause, in scope while it is walked:
/// its type parameters stay opaque here, so a use inside it can specialize another
/// generic definition at them.
fn typecheck_discarded_definition(
    solver: &mut Solver,
    def: &mut Expr,
    level: Level,
    assumptions: &[Rc<TraitRequirement>],
    ctx: &mut CoalesceCtx,
) -> Vec<(NodeId, InferError)> {
    let before = ctx.errors.len();
    let was_discarding = std::mem::replace(&mut ctx.discarding, true);
    let saved = (!was_discarding).then(|| {
        (
            std::mem::replace(&mut ctx.pred_memo, PredMemo::new()),
            std::mem::take(&mut ctx.coalesced_by_origin),
            std::mem::take(&mut ctx.walked_predicates),
        )
    });
    let depth = ctx.assumptions.len();
    ctx.assumptions.extend(assumptions.iter().cloned());
    coalesce_node(solver, def, level + 1, ctx);
    ctx.assumptions.truncate(depth);
    ctx.discarding = was_discarding;
    if let Some((memo, origins, walked)) = saved {
        ctx.pred_memo = memo;
        ctx.coalesced_by_origin = origins;
        ctx.walked_predicates = walked;
    }
    // The write pass's errors are reported, and judged, where the stamp pass raises them.
    if ctx.pass == Pass::Write {
        return Vec::new();
    }
    // A message names the binder an A-normalization temp or a mutable variable's read was
    // given rather than the term or the variable it stands for, and the caller respells it
    // against the tree inference leaves, which this definition is dropped from. Respelled
    // here, against the definition, while it holds those bindings.
    if ctx.errors.len() > before {
        // The respelling's terms only reach messages, so its copies keep the ids they copy.
        let temps = crate::ccl::anf::temp_respelling_in(solver, def, crate::ccl::Ids::Kept);
        let respelling = crate::ccl::subst::Subst::then(
            solver,
            &temps,
            &crate::ccl::mut_read::read_respelling(def, crate::ccl::Ids::Kept),
        );
        for error in &mut ctx.errors[before..] {
            error.error.respell(solver, &respelling);
        }
    }
    let raised = ctx.errors[before..]
        .iter()
        .map(|e| (e.node_id, e.error.clone()))
        .collect();

    // A dead definition nested inside a *live* generalized one sits inside each of
    // its clones, so it is walked once per specialization of the enclosing binding
    // — and one defect would be reported once per clone (five uses of the enclosing
    // function, fifteen diagnostics for one bug). Walking per clone is right, since
    // the body can depend on the enclosing instantiation and so can fail in one and
    // not another; reporting the *same* diagnostic again is not. Drop a new error
    // that an earlier walk raised at a copy of the same node.
    //
    // Compared only against what preceded this walk, never within it: a walk reports
    // one error per defect already ([`CoalesceCtx::push_read_error`]), and dead code
    // should read the same as live code.
    let mut i = before;
    while i < ctx.errors.len() {
        let source = ctx.source_node(ctx.errors[i].node_id);
        if ctx.errors[..before].iter().any(|seen| {
            ctx.discarded_sources.get(&seen.node_id) == Some(&source)
                && seen.error.same_defect(&ctx.errors[i].error)
        }) {
            ctx.errors.remove(i);
        } else {
            ctx.discarded_sources.insert(ctx.errors[i].node_id, source);
            i += 1;
        }
    }
    // The tree keeps only the definition's specializations. The place checks read the
    // definition itself beside that tree, so it is kept for them.
    ctx.checked_alone.push(std::mem::take(def));
    raised
}

/// Monomorphize a projection to the value flowing into it — the **closed-form**
/// case of use-site specialization, the sibling of [`specialize_use`].
///
/// A projection `.i` is a *polymorphic* morphism: its principal type is
/// `∀ρ. ρ ⇒ ρ.i` for any record/tuple `ρ` carrying field `i`, and that is the type
/// the solver gives it. The width of `ρ` belongs to the use site rather than to
/// the projection, so a domain that does not name it is the principal type doing
/// its job — not information the graph lost. Op-conversion needs one concrete `ρ`
/// to emit a field access, and the use site is the only thing that has it.
///
/// The solver never generalizes `.i` (it is a builtin, not a `let`), so there is
/// no scheme to instantiate and overwriting the coalesced domain with `input` *is*
/// the instantiation — what [`specialize_use`] does for a generalized `let`, and
/// what `compact_go`'s opposite-polarity collapse does for a bare contravariant
/// domain var. The realizations differ only because the relationship differs: a
/// `let`'s use type relates to its definition by arbitrary subtyping (so it needs
/// freshen + pin + re-coalesce), whereas a projection's domain *equals* its input
/// (`domain = ρ`), so it collapses to a single overwrite — no clone, constraint,
/// or re-coalesce. The codomain (the field extracted) is preserved.
///
/// Where the argument's own type is already concrete when `arg <: domain` is
/// drawn, the width reaches the domain variable as a lower bound and the negative
/// reading meets it, so this is a no-op. What it is for is the argument that is
/// still a variable at that point, whose width arrives only as its coalesced node
/// type.
///
/// `input` is supplied by the use site: the argument at an `Apply`, or the
/// preceding morphism's codomain inside a `Compose`. At an `Apply` it is the
/// argument node's type, which can be a mutable variable's place type: `emit_apply` reads
/// through the place type in the `arg <: domain` edge rather than on the node. Rule 2
/// keeps `Mut` out of every composite, so a projection reads through a mutable
/// variable, never into one, and the domain is `input` read through. Without that
/// read, `acc.0` on a compound accumulator gets the place type as its domain and fails
/// `emit_proj`'s `domain <: {tuple/record}` requirement. No-op unless `morphism` is a
/// `Proj` whose coalesced type is a function.
///
/// Invoked from `coalesce_node`'s `Apply`/`Compose` arms, which run bottom-up so
/// `input` is already resolved. The cast-target / join-filter predicate case is
/// reached the same way: `coalesce_type_predicates` runs `coalesce_node` over each
/// refinement predicate, so its projections monomorphize through the `Apply` arm
/// too.
pub(super) fn specialize_projection_domain(morphism: &mut Expr, input: &Type) {
    if matches!(morphism.node, TypedExprNode::Proj(_))
        && let Type::Fun {
            binder, codomain, ..
        } = morphism.ty.peel_refinements()
    {
        // Only the domain is recovered. A projection out of a dependent tuple binds the
        // tuple, and its codomain reads it (`src/ccl/design/type-inference.md`,
        // "Projection"), so the binder and the stored codomain stay as they are.
        morphism.ty = Type::Fun {
            binder: binder.clone(),
            fun_kind: crate::ccl::FunKind::Compute,
            domain: Box::new(read_through(input)),
            codomain: codomain.clone(),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
    }
}

/// Fill a lambda's `param.ty` binder slot from its coalesced function type's
/// domain. Deriving the slot from the resolved domain — rather than
/// coalescing the slot var standalone — is what preserves body-usage
/// refinements, which are negative-polarity facts visible only in the
/// contravariant domain. No-op for non-lambdas and unresolved function types.
///
/// Read through [`Type::domain`], so a **Σ-typed** lambda is covered: a comprehension over
/// a conditional collection is a morphism `Σ (𝜎 : 𝐾). 𝜎 ⤇ 𝑉`, and its binder's type is that
/// sum's domain — the witness — exactly as an ordinary lambda's is its function's. Matching
/// `Type::Fun` alone left the slot an unresolved variable, which surfaces as an
/// `UnresolvedInfer` on `__iter_record` rather than as anything about sums.
///
/// Several parameters bind the domain's components, each slot the component opened at the
/// parameters before it.
fn refresh_lambda_param_slot(solver: &mut Solver, expr: &mut Expr) {
    let TypedExprNode::Lambda { params, .. } = &mut expr.node else {
        return;
    };
    let Some(dom) = expr.ty.domain() else {
        return;
    };
    match params.as_mut_slice() {
        [] => {}
        [param] => param.ty = dom,
        params => {
            let components: Vec<Type> = match dom.lets_distributed().peel_refinements() {
                Type::Tuple(ts) if ts.len() == params.len() => ts.clone(),
                Type::DepTuple(cs) if cs.len() == params.len() => {
                    crate::ccl::subst::open_tuple_components(
                        solver,
                        cs,
                        |j, _| crate::ccl::subst::Mapping::Rename(params[j].name.clone()),
                        crate::ccl::Ids::Fresh,
                    )
                }
                other => panic!(
                    "a lambda of {} parameters has a product domain, got {other}",
                    params.len()
                ),
            };
            for (param, ty) in params.iter_mut().zip(components) {
                param.ty = ty;
            }
        }
    }
}

/// Give every reference to this lambda's parameter the type its binder slot holds.
///
/// **A `Var` node's type is its binder's**, and a parameter's is materialized in exactly one
/// place — the enclosing function's contravariant domain
/// ([`refresh_lambda_param_slot`](refresh_lambda_param_slot)). A reference coalesced on its
/// own reaches that position by a different route and can come back spelling it in another
/// scope's binder: a comprehension's `__iter_record` names the source collection's index
/// where the lambda binds the result's, and the reference is then free in its own node's
/// type.
///
/// A lambda parameter is the case that needs this and the case that can have it: it is the
/// one binder whose type no rule derives from the term, and it always sits directly below
/// the lambda that resolves it, so the answer is in hand as soon as the node is coalesced.
///
/// **The witness, not the whole type.** A reference is deliberately bare where its binder
/// slot carries refinements (`emit_lambda` binds the parameter at its unrefined type so body
/// references stay bare), so replacing the type outright would undo that. What has to agree
/// is which index the two name.
fn refresh_param_references(solver: &mut Solver, expr: &mut Expr) {
    let Some(bound) = expr.ty.sum() else {
        return;
    };
    let bound = bound.to_vec();
    let TypedExprNode::Lambda { params, body } = &expr.node else {
        return;
    };
    // A sum's binder is a collection's position, the one parameter of its lambda.
    let [param] = params.as_slice() else {
        panic!(
            "a collection over a sum binds its position by one parameter, got {}",
            params.len()
        )
    };
    let name = param.name.clone();
    let mut renames = crate::ccl::subst::Subst::id();
    collect_param_spelling(body, &name, &bound, &mut renames);
    if renames.is_id() {
        return;
    }
    // **The lambda's own domain too.** A binder and the domain it binds are one index, and
    // this node materialized them by two routes — the binder off its kind, the domain off
    // the position — so a spelling that has to move in the body has to move here as well or
    // the function binds a name its own domain no longer says.
    expr.ty = renames.apply_type_in(solver, &expr.ty);
    let TypedExprNode::Lambda { body, .. } = &mut expr.node else {
        unreachable!("matched a lambda just above")
    };
    retype_body(solver, body, &renames);
}

/// Apply `renames` to every type in `expr` and below it.
///
/// **The whole body, not the references alone.** A node's type is derived from its
/// children's, so a projection off the parameter, and the application above that, carry the
/// index the parameter names — each materialized on its own and each able to come back
/// spelling it differently. One rename settles all of them, and it reaches no other index:
/// its domain is what a reference to *this* parameter named, which denotes this lambda's
/// domain wherever it occurs in the body.
fn retype_body(solver: &mut Solver, expr: &mut Expr, renames: &crate::ccl::subst::Subst) {
    expr.walk_type_slots_mut(|ty| *ty = renames.apply_type_in(solver, ty));
    expr.walk_children_mut(|child| retype_body(solver, child, renames));
}

/// Read off the spelling this lambda's parameter came back with, into `renames`.
///
/// **Position for position.** A reference and its binder are the same domain, so the
/// witnesses each names are that domain's positions in order — one for a single generator,
/// one per generator for a comprehension over several. A second index at a position is a
/// spelling from the route the reference happened to materialize by, and this is what maps
/// it back onto the binder.
///
/// Stops at a binder of the same name — the only thing that makes an inner occurrence a
/// different variable.
fn collect_param_spelling(
    expr: &Expr,
    name: &Name,
    bound: &[crate::ccl::ty::Witness],
    renames: &mut crate::ccl::subst::Subst,
) {
    if matches!(&expr.node, TypedExprNode::Var(n) if n == name) {
        for (id, w) in crate::ccl::ty::free_witness_refs(&expr.ty, &[])
            .into_iter()
            .zip(bound)
        {
            if id != *w.id() {
                *renames = renames.extended_witness_rename(&id, w.id());
            }
        }
    }
    let mut shadowed = false;
    for_each_scoped_item(expr, &mut |item| {
        if let ScopedItem::Child {
            expr: child,
            binders,
        } = item
        {
            shadowed = binders.shadows(name);
            if !shadowed {
                collect_param_spelling(child, name, bound, renames);
            }
        }
    });
}

/// Counts the clones [`specialize_use`] makes of a generalized definition, one per memo miss,
/// so a test can bound how they grow with a program's shape
/// (`a_dead_call_chain_clones_once_per_definition`).
///
/// Thread-local, because `cargo test` runs tests concurrently in one process.
#[cfg(test)]
mod clone_probe {
    use std::cell::Cell;

    thread_local! {
        static CLONES: Cell<usize> = const { Cell::new(0) };
        static REEMITTED: Cell<usize> = const { Cell::new(0) };
        static REEMITTED_HELD: Cell<usize> = const { Cell::new(0) };
        static REEMITTED_DISCARDED: Cell<usize> = const { Cell::new(0) };
    }

    pub fn record() {
        CLONES.with(|c| c.set(c.get() + 1));
    }

    pub fn record_reemission(discarding: bool, held: bool) {
        if discarding {
            REEMITTED_DISCARDED.with(|c| c.set(c.get() + 1));
        } else {
            REEMITTED.with(|c| c.set(c.get() + 1));
        }
        if held {
            REEMITTED_HELD.with(|c| c.set(c.get() + 1));
        }
    }

    pub fn count_reemitted_held(body: impl FnOnce()) -> usize {
        REEMITTED_HELD.with(|c| c.set(0));
        body();
        REEMITTED_HELD.with(Cell::get)
    }

    pub fn count_reemitted_discarded(body: impl FnOnce()) -> usize {
        REEMITTED_DISCARDED.with(|c| c.set(0));
        body();
        REEMITTED_DISCARDED.with(Cell::get)
    }

    /// Count re-emissions whose types survive the walk.
    pub fn count_reemitted(body: impl FnOnce()) -> usize {
        REEMITTED.with(|c| c.set(0));
        body();
        REEMITTED.with(Cell::get)
    }

    /// Run `body`, returning how many clones it made.
    pub fn count(body: impl FnOnce()) -> usize {
        CLONES.with(|c| c.set(0));
        body();
        CLONES.with(Cell::get)
    }
}

#[cfg(test)]
mod tests {
    use crate::ccl::infer::solver::Solver;

    #[test]
    fn closing_a_union_preserves_quantified_contributions() {
        use crate::ccl::capabilities::{
            Capabilities, Capability, CapabilityVar, Effect, LocatedCapability, Repr, of_parts,
        };
        use crate::ccl::ccl_utils::PredMemo;
        use crate::ccl::infer::solver::held::HoldsSolverState;
        use crate::ccl::infer_var::Telescope;

        let solver = &mut Solver::new();
        let scope = &Telescope::empty();
        let live = CapabilityVar::fresh(solver, 1, scope);
        live.record(
            solver,
            LocatedCapability {
                item: Capability::Causes(Effect::AffectWorld),
                at: None,
            },
        );
        let formal =
            Capabilities::var(CapabilityVar::declare(1, scope.clone(), Default::default()));
        let mut union = of_parts(&[&formal, &Capabilities::var(live)]);
        let memo = PredMemo::replacing();
        union.rewrite_held(&mut super::Settler::new(
            solver,
            &memo,
            &mut Default::default(),
        ));
        let Repr::Children(children) = union.repr() else {
            panic!("expected a quantified union")
        };
        let (mut parts, _) = children.structure();
        assert_eq!(parts.next().unwrap().0, &formal);
        let set = parts.next().unwrap().0.known_set().unwrap();
        assert_eq!(set.causes, [Effect::AffectWorld].into());
    }

    #[test]
    fn closing_two_views_of_one_requirement_preserves_their_operands() {
        use crate::ccl::capabilities::{Capabilities, CapabilitySet, Requirement};
        use crate::ccl::ccl_utils::PredMemo;
        use crate::ccl::infer::solver::held::HoldsSolverState;
        use crate::ccl::provenance::NodeId;
        use crate::ccl::{BaseType, Type};
        let solver = &mut Solver::new();
        let int = Type::Base(BaseType::Int);
        let string = Type::Base(BaseType::String);
        let r = Requirement::orderable_if_required_by(
            solver,
            int.clone(),
            Capabilities::none(),
            NodeId::PLACEHOLDER,
            NodeId::PLACEHOLDER,
            None,
            Vec::new(),
        );
        let other = r.with_ordering(string.clone(), Capabilities::none());
        let mut read = super::ReadSets::default();
        let memo = PredMemo::replacing();
        for (r, expected) in [(r, int), (other, string)] {
            let mut set = CapabilitySet {
                requires: [r].into(),
                ..Default::default()
            };
            set.rewrite_held(&mut super::Settler::new(solver, &memo, &mut read));
            assert_eq!(
                set.requires
                    .iter()
                    .next()
                    .unwrap()
                    .ordering()
                    .unwrap()
                    .positions,
                expected
            );
        }
    }

    #[test]
    fn closing_a_requirement_closes_both_ordering_operands() {
        use crate::ccl::capabilities::{Capabilities, Capability, Requirement};
        use crate::ccl::ccl_utils::PredMemo;
        use crate::ccl::provenance::NodeId;
        let solver = &mut Solver::new();
        let ty = crate::ccl::infer::solver::fresh_var(solver, 0);
        let mut item = Capability::Requires(Requirement::orderable_if_required_by(
            solver,
            ty.clone(),
            Capabilities::none(),
            NodeId::PLACEHOLDER,
            NodeId::PLACEHOLDER,
            Some(ty),
            Vec::new(),
        ));
        use crate::ccl::infer::solver::held::HoldsSolverState;
        item.rewrite_held(&mut super::Closer::new(&PredMemo::replacing()));
        let Capability::Requires(r) = item else {
            unreachable!()
        };
        let order = r.ordering().unwrap();
        assert!(matches!(order.positions, Type::Undetermined(_)));
        assert_eq!(order.iter.as_ref(), Some(&order.positions));
    }

    #[test]
    fn unresolved_materialization_preserves_variable_identity() {
        let solver = &mut Solver::new();
        let first = crate::ccl::infer::solver::fresh_var(solver, 0);
        let second = crate::ccl::infer::solver::fresh_var(solver, 0);
        let mut resolve = |ty: &Type| {
            let Type::Infer(var) = super::resolve_var_type(solver, ty).unwrap() else {
                panic!("an unconstrained variable must remain undetermined")
            };
            var.uid
        };
        assert_eq!(resolve(&first), resolve(&first));
        assert_ne!(resolve(&first), resolve(&second));
    }

    use super::super::test_helpers::*;
    use crate::ccl::infer::{int_lit_ty, str_lit_ty};
    use crate::ccl::symbolic::symbolic;
    use crate::ccl::{
        ArithmeticKind, BaseType, BinOpKind, BindingTransparency, Lit, Type, TypedExpr,
        TypedExprNode,
    };

    // ----- the projection's monomorphization (`specialize_projection_domain`) -----

    /// The projection's monomorphization overwrites a morphism's domain with the type
    /// read off the argument **node**, and that type is the mutable variable's *place type* —
    /// the read `emit_apply` performed lives in the `arg <: domain` edge, not on the
    /// node. So it has to redo the decision, and for a projection the answer is always
    /// to deref.
    ///
    /// Driven at [`specialize_projection_domain`] rather than through a program because a
    /// projection off a mutable variable needs a compound accumulator, and the wrong
    /// answer there is silent: the domain re-acquires the place type and fails
    /// `emit_proj`'s `domain <: {tuple/record}` requirement at the post-inference
    /// wall rather than at the projection.
    #[test]
    fn the_projection_monomorphization_reads_through_a_mut_var() {
        use super::specialize_projection_domain;
        use crate::ccl::Refinement;
        let mut_var = |value: Type| Type::mutable(Type::default_txn_for_tests(), value);
        // Refinements are built here rather than via `refined_int`, which is
        // `debug_assertions`-only: the rule under test is not.
        let refined = |inner: Type| {
            Type::refined(
                inner,
                Refinement::born(crate::ccl::ty::HeldTerm::new(TypedExpr::lit(Lit::Bool(
                    true,
                ))))
                .into(),
            )
        };
        let int = Type::Base(BaseType::Int);
        let place_ty = mut_var(int.clone());
        // The domain starts as a stand-in that no input below equals.
        let specialized_domain = |input: &Type| {
            let mut proj = TypedExpr::proj_index(0)
                .with_ty(Type::fun(Type::default_txn_for_tests(), int.clone()));
            specialize_projection_domain(&mut proj, input);
            proj.ty
        };
        let expected = Type::fun(int.clone(), int.clone());

        // The place type reads through to its value type.
        assert_eq!(specialized_domain(&place_ty), expected);
        // A refinement on the place type does not stop it being one (a refined mutable
        // variable is still a mutable variable), so it still reads through.
        assert_eq!(specialized_domain(&refined(place_ty.clone())), expected);
        // A non-mutable variable input is untouched.
        assert_eq!(specialized_domain(&int), expected);
    }

    // Scope validation runs in debug and no-assertions builds.
    #[test]
    fn scope_check_reports_out_of_scope_binder() {
        use super::check_scope_valid;
        use crate::ccl::infer::InferError;
        let mut e = lit_int(1);
        e.ty = refined_int(TypedExpr::var("x"));
        let mut errors = Vec::new();
        check_scope_valid(&e, &std::collections::BTreeSet::new(), &mut errors);
        let [located] = errors.as_slice() else {
            panic!("expected a single ScopeViolation, got {errors:?}");
        };
        let InferError::ScopeViolation { unbound, .. } = &located.error else {
            panic!("expected a ScopeViolation, got {:?}", located.error);
        };
        assert_eq!(unbound, &["x".to_string()]);
        assert_eq!(
            located.node_id,
            e.node_id(),
            "the violation is blamed on the ill-scoped node itself"
        );
    }

    // Appendix case K: the same refinement is accepted when the referenced binder
    // is bound on the path. The two nodes reach that differently, which is the
    // point of the case: the body's `x` is a name the enclosing lambda binds, and
    // the lambda's own dependent type spells its `x` as an index, so the type
    // contributes no free name at all.
    //
    // The type is built through `Type::pi` rather than as a `Fun` literal because
    // the literal does not close, and a stored function carrying its own binder by
    // name is what `name_spelled_stored_binders` rejects at this same walk.
    #[test]
    fn scope_check_accepts_enclosing_binder() {
        use super::check_scope_valid;
        let solver = &mut Solver::new();
        let mut body = lit_int(1);
        body.ty = refined_int(TypedExpr::var("x"));
        let mut lam = TypedExpr::lambda(
            "x",
            crate::ccl::Occurrence::mint(),
            Type::Base(BaseType::Int),
            body,
        );
        lam.ty = Type::pi_in(
            solver,
            "x",
            Type::Base(BaseType::Int),
            refined_int(TypedExpr::var("x")),
        );
        let mut errors = Vec::new();
        check_scope_valid(&lam, &std::collections::BTreeSet::new(), &mut errors);
        assert_eq!(errors, vec![]);
    }

    // A mutable variable introduction scopes like a `let`: its binder is in scope over the
    // body, where a filter reading the variable puts it in a refinement, and not over the
    // seed.
    #[test]
    fn scope_check_scopes_a_mutable_variable_over_its_body_only() {
        use super::check_scope_valid;
        use crate::ccl::infer::InferError;
        let mut body = lit_int(1);
        body.ty = refined_int(TypedExpr::var("x"));
        let mut init = lit_int(0);
        init.ty = refined_int(TypedExpr::var("x"));
        let init_id = init.node_id();
        let decl = TypedExpr::mut_decl("x", crate::ccl::Occurrence::mint(), Type::Hole, init, body);
        let mut errors = Vec::new();
        check_scope_valid(&decl, &std::collections::BTreeSet::new(), &mut errors);
        let [located] = errors.as_slice() else {
            panic!("expected one ScopeViolation, on the seed; got {errors:?}");
        };
        assert!(matches!(located.error, InferError::ScopeViolation { .. }));
        assert_eq!(located.node_id, init_id, "the seed is outside the binder");
    }

    // Appendix case L: a predicate whose only free variable is the
    // refinement's own implicit element binder is well-scoped in an empty
    // scope.
    #[test]
    fn scope_check_accepts_own_element_binder() {
        use super::check_scope_valid;
        let mut e = lit_int(1);
        e.ty = refined_int(lit_int(0));
        let mut errors = Vec::new();
        check_scope_valid(&e, &std::collections::BTreeSet::new(), &mut errors);
        assert_eq!(errors, vec![]);
    }

    #[test]
    fn scope_check_rejects_free_witness() {
        let sum = Type::sum_over(
            crate::ccl::TypeKind::UIntRanges,
            None,
            Type::Base(BaseType::Int),
        );
        let mut expr = lit_int(0);
        expr.ty = sum.domain().unwrap();
        let mut errors = Vec::new();
        super::check_scope_valid(&expr, &Default::default(), &mut errors);
        assert_eq!(errors.len(), 1);
        assert_eq!(errors[0].node_id, expr.node_id());
        assert!(matches!(
            errors[0].error,
            crate::ccl::infer::InferError::ScopeViolation { .. }
        ));
    }

    /// A sum binds its witness within its own type only: a node under a node typed by the sum
    /// reads the witness free, as it reads any other sum's.
    #[test]
    fn scope_check_binds_a_witness_within_its_sum_alone() {
        let sum = || {
            Type::sum_over(
                crate::ccl::TypeKind::UIntRanges,
                None,
                Type::Base(BaseType::Int),
            )
        };
        let own = sum();
        let foreign = sum();
        for domain in [own.domain().unwrap(), foreign.domain().unwrap()] {
            let mut body = lit_int(0);
            body.ty = domain.clone();
            let mut expr = TypedExpr::lambda("i", crate::ccl::Occurrence::mint(), domain, body);
            expr.ty = own.clone();
            let mut errors = Vec::new();
            super::check_scope_valid(&expr, &Default::default(), &mut errors);
            assert!(!errors.is_empty(), "{errors:?}");
        }
    }

    // ----- let-polymorphism / integrated monomorphization -----

    #[test]
    fn let_poly_identity_used_at_two_types() {
        // let id = λx. x in (id(1), id("a"))  →  (Int, String).
        //
        // The two use sites would collide under monomorphic `let` (both flow
        // into one shared param var → `IncompatibleBounds`). Let-generalization
        // instantiates `id` independently per use, and the coalesce walk emits
        // one specialized definition per distinct resolved use type.
        let id = TypedExpr::lambda(
            "x",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::var("x"),
        );
        let use_int = TypedExpr::apply(lit_int(1), TypedExpr::var("id"));
        let use_str = TypedExpr::apply(lit_string("a"), TypedExpr::var("id"));
        let body = TypedExpr::new(TypedExprNode::Tuple(vec![use_int, use_str]));
        let mut e = TypedExpr::let_bind("id", crate::ccl::Occurrence::mint(), id, body);
        let ty = run_inference(&mut e).expect("polymorphic identity type-checks");
        assert_eq!(ty, Type::Tuple(vec![int_lit_ty(1), str_lit_ty("a")]));
    }

    #[test]
    fn monomorphize_specializes_per_distinct_instantiation() {
        // let f = λx. x in (f 1, f 2, f "a")
        //
        // Three uses, three distinct instantiations. Every literal carries its own
        // singleton, so the two `Int` uses instantiate `f` at *different* refined
        // types and get a specialization each — and that is the intended rule, not
        // a shortfall: a refinement on an iterated domain is compiled (one
        // `restrict` filter per layer), so refinements are code and two clones
        // pinned to different ones are genuinely different code.
        let f = TypedExpr::lambda(
            "x",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::var("x"),
        );
        let body = TypedExpr::new(TypedExprNode::Tuple(vec![
            TypedExpr::apply(lit_int(1), TypedExpr::var("f")),
            TypedExpr::apply(lit_int(2), TypedExpr::var("f")),
            TypedExpr::apply(lit_string("a"), TypedExpr::var("f")),
        ]));
        let mut e = TypedExpr::let_bind("f", crate::ccl::Occurrence::mint(), f, body);
        let ty = run_inference(&mut e).expect("type-checks");
        assert_eq!(
            ty,
            Type::Tuple(vec![int_lit_ty(1), int_lit_ty(2), str_lit_ty("a"),])
        );
        let (specializations, used_names) = specialization_stats(&e);
        assert_eq!(
            specializations, 3,
            "one specialization per distinct instantiation"
        );
        assert_eq!(used_names.len(), 3);
    }

    /// The complement, and the guard on the memo actually memoizing: uses that
    /// instantiate the definition *identically* must share one specialization.
    ///
    /// This is the half that regressed when an entry was keyed on its clone's
    /// coalesced type while a candidate was keyed on its own pre-pin resolution.
    /// For any definition whose clone type gains a refinement across the pin, those
    /// two could never be equal, so the table was write-only — even these
    /// character-identical call sites missed each other and cloned per site, and
    /// the table accumulated several entries under one key.
    #[test]
    fn identical_instantiations_share_one_specialization() {
        // let f = λx. x in (f 1, f 1, f "a")
        let f = TypedExpr::lambda(
            "x",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::var("x"),
        );
        let body = TypedExpr::new(TypedExprNode::Tuple(vec![
            TypedExpr::apply(lit_int(1), TypedExpr::var("f")),
            TypedExpr::apply(lit_int(1), TypedExpr::var("f")),
            TypedExpr::apply(lit_string("a"), TypedExpr::var("f")),
        ]));
        let mut e = TypedExpr::let_bind("f", crate::ccl::Occurrence::mint(), f, body);
        run_inference(&mut e).expect("type-checks");
        let (specializations, used_names) = specialization_stats(&e);
        assert_eq!(
            specializations, 2,
            "the two identical `Int` uses share one specialization"
        );
        assert_eq!(used_names.len(), 2);
    }

    #[test]
    fn a_closed_term_keeps_no_call_obligation() {
        use crate::ccl::infer::solver::held::{Held, HoldsSolverState};
        let mut e = TypedExpr::binop(
            lit_int(1),
            BinOpKind::Arithmetic(ArithmeticKind::Add),
            lit_int(2),
        );
        run_inference(&mut e).expect("an arithmetic expression type-checks");
        e.walk_held(&mut |held| {
            assert!(!matches!(held, Held::Obligation(_)));
        });
    }

    #[test]
    fn closing_a_shared_held_term_updates_each_capability_set() {
        use super::Closer;
        use crate::ccl::capabilities::{Capabilities, CapabilitySet, Effect, Raised};
        use crate::ccl::ccl_utils::PredMemo;
        use crate::ccl::infer::solver::held::{Held, HoldsSolverState};
        use crate::ccl::provenance::NodeId;
        use crate::ccl::ty::{CollectionProjection, HeldTerm};
        let solver = &mut Solver::new();
        let v = crate::ccl::InferVar::fresh(solver, 0);
        let projection = Type::CollectionProjection(CollectionProjection::witness_at(
            HeldTerm::new(lit_int(1).with_ty(Type::Infer(v))),
            0,
        ));
        let fun = Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: crate::ccl::FunKind::Compute,
            domain: Box::new(Type::Base(BaseType::Int)),
            codomain: Box::new(Type::Base(BaseType::Int)),
            capabilities: Capabilities::known(CapabilitySet {
                causes: [Effect::Raise(Raised::at(NodeId::fresh(), projection))]
                    .into_iter()
                    .collect(),
                ..CapabilitySet::default()
            }),
        };
        let mut both = Type::Tuple(vec![fun.clone(), fun]);
        assert!(Closer::new(&PredMemo::replacing()).ty(&mut both));
        both.walk_held(&mut |held| assert!(!matches!(held, Held::Infer(_))));
    }

    /// Clones `infer` makes of generalized definitions in `code`.
    fn inference_clones(code: &str) -> usize {
        let mut lctx = crate::ccl::lower::LoweringContext::default();
        let lowered = crate::ccl::lower::modules::lower_program(
            &crate::ccl::load::LoadedProgram::test(code),
            &mut lctx,
        )
        .into_result()
        .expect("lower");
        let mut expr = crate::ccl::opaque_output::run(crate::ccl::comprehension::run(
            crate::ccl::uniquify::run(lowered),
            lctx.shared_holes(),
        ));
        let mut ictx =
            crate::ccl::infer::TypeInferenceContext::with_instances(lctx.take_instances());
        let mut typed = false;
        let clones = super::clone_probe::count(|| {
            typed = crate::ccl::infer::infer(&mut expr, &mut ictx).is_ok();
        });
        assert!(typed, "the chain type-checks");
        clones
    }

    #[test]
    fn a_specialization_reemits_a_type_reading_an_earlier_parameter() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            inference_clones(indoc::indoc! {"
                def pick(a: Int, b: {Int where _ >= a}):
                    b
                pick(1, 5)
            "});
        });
        assert_eq!(reemitted, 1);
    }

    #[test]
    fn a_specialization_reemits_an_open_use_in_a_discarded_definition() {
        let reemitted = super::clone_probe::count_reemitted_discarded(|| {
            inference_clones(indoc::indoc! {"
                def id(x):
                    x
                def outer(y):
                    id(y)
                1
            "});
        });
        assert_eq!(reemitted, 1);
    }

    #[test]
    fn a_specialization_reemits_a_use_in_a_retained_predicate() {
        let reemitted = super::clone_probe::count_reemitted_held(|| {
            let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {r#"
                p = \x -> x > 1
                g = \ys -> [y for y in ys if p(y)]
                sum(g([1, 2, 3]))
            "#});
            crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                .unwrap_or_else(|errors| panic!("{errors:?}"));
        });
        assert!(reemitted > 0);
    }

    #[test]
    fn a_specialization_reemits_once_per_key() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            inference_clones(indoc::indoc! {"
                def f(x):
                    x + 1
                f(1) + f(1) + f(2)
            "});
        });
        assert_eq!(reemitted, 2);
    }

    #[test]
    fn a_specialization_reemits_multiple_parameters() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            inference_clones(indoc::indoc! {"
                def f(x, y):
                    x + y
                f(1, 2)
            "});
        });
        assert_eq!(reemitted, 1);
    }

    #[test]
    fn a_specialization_reemits_a_product_argument() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            inference_clones(indoc::indoc! {"
                def f(p):
                    p.0 + p.1
                f((1, 2))
            "});
        });
        assert_eq!(reemitted, 1);
    }

    #[test]
    fn a_specialization_reemits_under_the_group_it_reads() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {r#"
                def small(g):
                    [z + 1 for z in g if z > 1]
                def big(g, n):
                    sum(small(g)) + n
                sum([big(g, 2) for g in groupby([1, 2, 3, 4], \e -> e // 3)])
            "#});
            assert!(
                crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                    .is_ok()
            );
        });
        assert_eq!(reemitted, 2);
    }

    #[test]
    fn a_specialization_reemits_a_group_result_contributed_to_a_feed() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {r#"
                def big(g):
                    [z * 2 for z in g if z > 1]
                out: Feed(_)
                for g in groupby([1, 2, 3, 4, 5, 6, 7, 8], \e -> e // 3):
                    out << big(g)
                sum([sum(row) for row in out])
            "#});
            crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                .unwrap_or_else(|errors| panic!("{errors:?}"));
        });
        assert_eq!(reemitted, 1);
    }

    #[test]
    fn a_specialization_reemits_a_nested_group_argument() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {r#"
                nested = [groupby(grp, \x -> x > 3) for grp in groupby([1, 2, 3, 4], \x -> x > 2)]
                def same(V, x: V) => V:
                    x
                n = same(nested)
                sum([sum([sum(inner) for inner in outer]) for outer in n])
            "#});
            assert!(
                crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                    .is_ok()
            );
        });
        assert_eq!(reemitted, 1);
    }

    #[test]
    fn a_specialization_reemits_an_argument_reading_a_projected_witness() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {r#"
                def sum_list(c: List(Int)):
                    sum(c)
                def g(c):
                    sum_list(c)
                ys: List(Int) = box([1, 2, 3])
                g(box([x + 1 for x in ys]))
            "#});
            assert!(
                crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                    .is_ok()
            );
        });
        assert_eq!(reemitted, 2);
    }

    #[test]
    fn a_specialization_reemits_a_plain_collection_argument() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            inference_clones(indoc::indoc! {"
                def f(xs):
                    sum(xs)
                f([1, 2, 3])
            "});
        });
        assert_eq!(reemitted, 1);
    }

    #[test]
    fn a_specialization_reemits_a_collection_result_depending_on_its_argument() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            inference_clones(indoc::indoc! {"
                def f(xs):
                    [x for x in xs if x > 1]
                f([1, 2, 3])
            "});
        });
        assert_eq!(reemitted, 1);
    }

    #[test]
    fn a_specialization_reemits_nested_definitions() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            inference_clones(indoc::indoc! {"
                def f(a):
                    def g(b):
                        a + b
                    g(1)
                f(2) + f(3)
            "});
        });
        assert_eq!(reemitted, 4);
    }

    #[test]
    fn a_specialization_reuses_its_calls_channel_names() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            inference_clones(indoc::indoc! {"
                def ones(xs):
                    for x in xs:
                        yield 1
                def wrap(ys):
                    ones(ys)
                sum(wrap([1, 2, 3])) + sum(wrap([\"a\", \"b\"]))
            "});
        });
        assert_eq!(reemitted, 4);
    }

    #[test]
    fn a_specialization_keeps_distinct_channel_instances() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            inference_clones(indoc::indoc! {"
                def ones(xs):
                    for x in xs:
                        yield 1
                def both(ys):
                    (ones(ys), ones(ys))
                pair = both([1, 2, 3])
                sum(pair.0) + sum(pair.1)
            "});
        });
        assert_eq!(reemitted, 3);
    }

    #[test]
    fn a_specialization_reemits_a_generator_definition() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            inference_clones(indoc::indoc! {"
                def doubles(xs):
                    for x in xs:
                        yield x * 2
                sum(doubles([1, 2, 3]))
            "});
        });
        assert_eq!(reemitted, 1);
    }

    #[test]
    fn a_specialization_reemits_a_boxed_collection_argument() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            inference_clones(indoc::indoc! {"
                def f(xs):
                    sum(xs)
                f(box([1, 2, 3]))
            "});
        });
        assert_eq!(reemitted, 1);
    }

    #[test]
    fn a_specialization_reemits_a_function_argument() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            inference_clones(indoc::indoc! {r"
                def f(h):
                    h(1)
                f(\x -> x + 1)
            "});
        });
        assert_eq!(reemitted, 1);
    }

    #[test]
    fn a_specialization_reemits_a_variant_argument() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            inference_clones(indoc::indoc! {"
                def f(v):
                    match v:
                        case `some(x):
                            x
                        case `none:
                            0
                f(`some(3))
            "});
        });
        assert_eq!(reemitted, 1);
    }

    #[test]
    fn a_specialization_reemits_a_function_of_no_parameters() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            inference_clones(indoc::indoc! {"
                def f():
                    []
                xs: _ |=> Int = f()
                ys: _ |=> String = f()
                (xs, ys)
            "});
        });
        assert_eq!(reemitted, 2);
    }

    #[test]
    fn a_specialization_reemits_a_definition_bound_at_an_annotation() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            inference_clones(indoc::indoc! {r"
                f: Int => Int = \x -> x + 1
                f(2)
            "});
        });
        assert_eq!(reemitted, 1);
    }

    #[test]
    fn a_specialization_reemits_a_definition_with_annotation_holes() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            inference_clones(indoc::indoc! {r#"
                f: _ => _ = \x -> x
                (f(1), f("s"))
            "#});
        });
        assert_eq!(reemitted, 2);
    }

    #[test]
    fn a_specialization_reemits_an_explicit_type_parameter() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            inference_clones(indoc::indoc! {r#"
                def same(T, x: T) => T:
                    x
                (same(1), same("s"))
            "#});
        });
        assert_eq!(reemitted, 2);
    }

    #[test]
    fn a_specialization_reemits_a_forall_binding_annotation() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            inference_clones(indoc::indoc! {r#"
                f: forall (T) T => T = \x -> x
                (f(1), f("s"))
            "#});
        });
        assert_eq!(reemitted, 2);
    }

    #[test]
    fn a_specialization_reemits_a_nested_definition_reading_an_enclosing_parameter() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {r#"
                def outer(T, x: T) => T:
                    def inner(y: T) => T:
                        y
                    inner(x)
                outer(1)
            "#});
            crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                .unwrap_or_else(|errors| panic!("{errors:?}"));
        });
        assert_eq!(reemitted, 2);
    }

    #[test]
    fn a_specialization_reemits_a_nested_requirement_reading_an_enclosing_parameter() {
        for result in ["V", "s::Output"] {
            let reemitted = super::clone_probe::count_reemitted(|| {
                let code = indoc::formatdoc! {r#"
                    def scale(V, v: V) => V requires r: Addable(V, Int), r::Output <: V:
                        def add_to(T, b: V, a: T) => {result} requires s: Addable(V, T), s::Output <: V:
                            b + a
                        add_to(v, 1)
                    scale(10)
                "#};
                let program = crate::ccl::load::LoadedProgram::test(&code);
                crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                    .unwrap_or_else(|errors| panic!("{errors:?}"));
            });
            assert_eq!(reemitted, 2, "{result}");
        }
    }

    #[test]
    fn a_specialization_reemits_a_nested_product_requirement_reading_an_enclosing_parameter() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {r#"
                def outer(V, v: V) => Bool requires Equatable(V, V):
                    def same(T, x: {V, T}, y: {V, T}) => Bool requires Equatable({V, T}, {V, T}):
                        x == y
                    same((v, 1), (v, 1))
                outer(2)
            "#});
            crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                .unwrap_or_else(|errors| panic!("{errors:?}"));
        });
        assert_eq!(reemitted, 2);
    }

    #[test]
    fn a_specialization_reemits_a_nested_definition_reading_an_enclosing_family() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {r#"
                def total(K, V: K => Type, g: FullMap(K, V)) => Int requires forall (k: K) V(k) <: _ |=> Int:
                    def sum_groups(h: FullMap(K, V)) => Int:
                        sum([sum([x for x in grp]) for grp in h])
                    sum_groups(g)
                total(groupby([1, 2, 3], \x -> x > 1))
            "#});
            crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                .unwrap_or_else(|errors| panic!("{errors:?}"));
        });
        assert_eq!(reemitted, 2);
    }

    #[test]
    fn a_specialization_reemits_a_quantified_trait_requirement() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {r#"
                def double(K, V: K => Type, g: FullMap(K, V)) => Int requires forall (k: K) (a: Addable(V(k), V(k)), a::Output <: Int):
                    sum([x + x for x in g])
                double([1, 2, 3])
            "#});
            crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                .unwrap_or_else(|errors| panic!("{errors:?}"));
        });
        assert_eq!(reemitted, 1);
    }

    #[test]
    fn a_specialization_reemits_an_associated_effect_requirement() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {r#"
                type Parcel = Int
                trait Act(T):
                    Does <: Effect
                    def act(t: T) => Int causes Does
                instance Act(Parcel):
                    def act(t):
                        1
                def generic(T, a: T) requires t: Act(T) causes only t::Does:
                    t::act(a)
                generic(Parcel::new(1))
            "#});
            crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                .unwrap_or_else(|errors| panic!("{errors:?}"));
        });
        assert_eq!(reemitted, 3);
    }

    #[test]
    fn a_specialization_reemits_an_effectful_associated_effect_requirement() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {r#"
                stock: Cell(Int) := 10
                type Parcel = Int
                trait Take(T):
                    Writes <: Effect
                    def take(t: T, n: Int) => Int causes RunTransaction, Writes
                instance Take(Parcel):
                    def take(t, n):
                        with begin():
                            stock := stock - n
                        n
                def generic(T, a: T, n: Int) requires t: Take(T) causes only RunTransaction, t::Writes:
                    t::take(a, n)
                generic(Parcel::new(1), 3)
            "#});
            crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                .unwrap_or_else(|errors| panic!("{errors:?}"));
        });
        assert_eq!(reemitted, 3);
    }

    #[test]
    fn a_specialization_reemits_a_nested_definition_reading_an_enclosing_clause() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {r#"
                def outer(E <: Effect, f: (Int => Int causes E), x: Int) => Int causes only E:
                    def inner(g: (Int => Int causes E), y: Int) => Int causes only E:
                        g(y)
                    inner(f, x)
                outer(\y -> y + 1, 4)
            "#});
            crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                .unwrap_or_else(|errors| panic!("{errors:?}"));
        });
        assert_eq!(reemitted, 2);
    }

    #[test]
    fn a_specialization_reemits_an_explicit_bounded_parameter() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            inference_clones(indoc::indoc! {"
                def first(T, U <: T, x: U, y: T) => T:
                    x
                first(1, 2)
            "});
        });
        assert_eq!(reemitted, 1);
    }

    #[test]
    fn a_specialization_reemits_a_bounded_family_with_nested_loops() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {r#"
                def total(K, V: K => Type, g: FullMap(K, V)) => Int requires forall (k: K) V(k) <: _ |=> Int:
                    sum([sum([x for x in grp]) for grp in g])
                total(groupby([1, 2, 3], \x -> x > 1))
            "#});
            assert!(
                crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                    .is_ok()
            );
        });
        assert_eq!(reemitted, 1);
    }

    #[test]
    fn a_specialization_reemits_a_family_of_two_indices() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {r#"
                def total(A, B, V: {A, B} => Type, n: (a: A) |=> (b: B) |=> V(a, b)) => Int requires forall (a: A, b: B) V(a, b) <: Int:
                    sum([sum(row) for row in n])
                total([[1, 2], [3, 4]])
            "#});
            assert!(
                crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                    .is_ok()
            );
        });
        assert_eq!(reemitted, 1);
    }

    #[test]
    fn a_specialization_reemits_a_nominal_family_parameter() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {r#"
                type Groups(K, V: K => Type) requires forall (k: K) V(k) <: _ |=> Int = (k: K) |=> V(k)
                def total(K, V: K => Type, gs: Groups(K, V)) => Int:
                    match gs:
                        case Groups::new(g):
                            sum([sum([x for x in grp]) for grp in g])
                total(Groups::new(groupby([1, 2, 3], \x -> x > 1)))
            "#});
            assert!(
                crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                    .is_ok()
            );
        });
        assert_eq!(reemitted, 2);
    }

    #[test]
    fn a_specialization_reemits_a_clause_parameter() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {r#"
                def call(E <: Effect, f: (Int => Int causes E), x: Int) => Int causes only E:
                    f(x)
                call(\y -> y + 1, 4)
            "#});
            assert!(
                crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                    .is_ok()
            );
        });
        assert_eq!(reemitted, 1);
    }

    #[test]
    fn a_specialization_reemits_an_exception_from_its_argument() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {r#"
                def thrower(x: Int) => Int:
                    raise x
                def call(E <: Effect except RunTransaction, f: (Int => Int causes E), x: Int) => Int causes only E:
                    f(x)
                try:
                    call(thrower, 1)
                except Int as e:
                    2
                call(\y -> y, 3)
            "#});
            assert!(
                crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                    .is_ok()
            );
        });
        assert_eq!(reemitted, 3);
    }

    #[test]
    fn a_specialization_reemits_a_handler_for_its_argument() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {r#"
                def recover(f, x):
                    try:
                        f(x)
                    except Int as e:
                        e + 100
                def thrower(x: Int) => Int:
                    if x > 0:
                        raise x
                    x
                def pure(x: Int) => Int:
                    x
                (recover(thrower, 2), recover(pure, 3))
            "#});
            crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                .unwrap_or_else(|errors| panic!("{errors:?}"));
        });
        assert_eq!(reemitted, 4);
    }

    #[test]
    fn a_specialization_reemits_a_context_from_its_argument() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {r#"
                stock: Cell(Int) := 0
                g: Int => Int requires Transaction = \x -> x
                def call(R <: Context, f: (Int => Int requires R), x: Int) => Int requires only R:
                    f(x)
                with begin():
                    stock := call(g, 1)
                0
            "#});
            crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                .unwrap_or_else(|errors| panic!("{errors:?}"));
        });
        assert_eq!(reemitted, 2);
    }

    #[test]
    fn a_specialization_reemits_a_local_mutable() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {r#"
                def accumulate(x):
                    total: Mut(Int) := 0
                    total := total + x
                    total
                accumulate(3)
            "#});
            crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                .unwrap_or_else(|errors| panic!("{errors:?}"));
        });
        assert_eq!(reemitted, 1);
    }

    #[test]
    fn a_specialization_reemits_a_transaction_on_a_captured_place() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {r#"
                stock: Cell(Int) := 0
                def update(x):
                    with begin():
                        stock := stock + x
                    x
                update(3)
            "#});
            crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                .unwrap_or_else(|errors| panic!("{errors:?}"));
        });
        assert_eq!(reemitted, 1);
    }

    #[test]
    fn a_specialization_reemits_a_borrowing_writer() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {r#"
                def update(p: Mut(Int), x):
                    p := p + x
                    x
                stock: Mut(Int) := 0
                update(&stock, 3)
                stock
            "#});
            crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                .unwrap_or_else(|errors| panic!("{errors:?}"));
        });
        assert_eq!(reemitted, 1);
    }

    #[test]
    fn a_specialization_reemits_a_borrowing_feed_writer() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {r#"
                out: Feed(Int)
                def add(p: Feed(Int), x):
                    p << x
                    x
                add(&out, 3)
                sum(out)
            "#});
            crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                .unwrap_or_else(|errors| panic!("{errors:?}"));
        });
        assert_eq!(reemitted, 1);
    }

    #[test]
    fn a_specialization_reemits_a_nested_borrowing_signature() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {r#"
                def emit(value: Int, out: Feed(_)):
                    def inner(extra: Int, target: Feed(_)):
                        target << value ^+ extra
                    inner(1, &out)
                out: Feed(Int)
                emit(1, &out)
                sum(out)
            "#});
            crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                .unwrap_or_else(|errors| panic!("{errors:?}"));
        });
        assert_eq!(reemitted, 2);
    }

    #[test]
    fn a_written_type_parameter_and_a_borrowed_channel_instantiate_at_each_call() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {r#"
                def add(T, x: T, out: Feed(T)) => T:
                    out << x
                    x
                nums: Feed(Int)
                words: Feed(String)
                (add(2, &nums), add("ok", &words))
            "#});
            crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                .unwrap_or_else(|errors| panic!("{errors:?}"));
        });
        assert_eq!(reemitted, 2);
    }

    #[test]
    fn a_borrowed_feed_must_admit_the_value_appended_by_an_inner_function() {
        let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {r#"
            def emit(value: Int, out: Feed(_)):
                def inner(extra: Int, target: Feed(_)):
                    target << value ^+ extra
                inner(1, &out)
            out: Feed(String)
            emit(1, &out)
            out
        "#});
        let Err(errors) =
            crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
        else {
            panic!("a feed of strings accepted an integer append");
        };
        assert!(
            matches!(
                errors.as_slice(),
                [crate::ccl::context::CompileError::Infer {
                    error: crate::ccl::infer::InferError::TypeMismatch { .. },
                    ..
                }]
            ),
            "{errors:?}"
        );
    }

    #[test]
    fn a_specialization_reemits_a_call_to_a_captured_throwing_function() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {r#"
                def thrower(T, x: T) => Int:
                    raise x
                def outer(T, x: T) => Int:
                    thrower(x)
                try:
                    outer(1)
                except Int as e:
                    2
            "#});
            crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                .unwrap_or_else(|errors| panic!("{errors:?}"));
        });
        assert_eq!(reemitted, 2);
    }

    #[test]
    fn a_specialization_reemits_a_trait_requirement() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {r#"
                def add(T, a: T, b: T) => T requires r: Addable(T, T), r::Output <: T:
                    a + b
                (add(1, 2), add("a", "b"))
            "#});
            assert!(
                crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                    .is_ok()
            );
        });
        assert_eq!(reemitted, 2);
    }

    #[test]
    fn a_specialization_reemits_an_associated_result_type() {
        let reemitted = super::clone_probe::count_reemitted(|| {
            let program = crate::ccl::load::LoadedProgram::test(indoc::indoc! {"
                def add(A, B, a: A, b: B) => r::Output requires r: Addable(A, B):
                    a + b
                add(1, 2)
            "});
            assert!(
                crate::ccl::context::compile_to(&program, crate::ccl::context::Phase::Infer)
                    .is_ok()
            );
        });
        assert_eq!(reemitted, 1);
    }

    /// A never-called call chain is cloned once per definition, so its clones grow with its
    /// length, not with its call sites.
    ///
    /// A use inside a discarded subtree specializes like any other, and the memo is what stops
    /// it re-cloning the callee. That memo is separate from the decision of what to splice
    /// ([`Specialization::referenced`](super::Specialization)), and declining to register a
    /// specialization whose use is about to be dropped makes a clone per dead call site. The
    /// chain `aᵢ = λx. aᵢ₋₁(x) + aᵢ₋₁(x)` doubles the call sites at every level, so that clones
    /// exponentially in its length.
    #[test]
    fn a_dead_call_chain_clones_once_per_definition() {
        // `a1 … a{depth}`, each calling its predecessor twice, and `f` calling the last, never
        // applied.
        let chain = |depth: usize| {
            let mut s = String::from("a1 = \\x -> x + 1\n");
            for i in 2..=depth {
                s.push_str(&format!("a{i} = \\x -> a{p}(x) + a{p}(x)\n", p = i - 1));
            }
            s.push_str(&format!("f = \\q -> a{depth}(q)\n1\n"));
            s
        };
        for depth in [3, 6] {
            let clones = inference_clones(&chain(depth));
            assert_eq!(
                clones, depth,
                "typechecking a never-called chain {depth} deep made {clones} clones: the \
                 specialization memo is not being shared across uses inside the discarded \
                 subtree"
            );
        }
    }

    /// A call graph whose definitions each call the next twice, at the variables the caller
    /// leaves open, is cloned once per definition: every such use inside a definition checked
    /// alone reads alike, so its callee's clone is shared (`src/ccl/design/type-inference.md`,
    /// "A use shares the clone its pins answer alike"). Unshared, each use cloned its callee and
    /// each clone its own callees, which doubled the clones per level.
    #[test]
    fn a_call_graph_used_at_open_variables_clones_once_per_definition() {
        // `f0 … f{depth}`, each applying its predecessor twice, and a call of the last.
        let graph = |depth: usize| {
            let mut s = String::from("f0 = \\x -> x\n");
            for k in 1..=depth {
                s.push_str(&format!("f{k} = \\x -> f{p}(f{p}(x))\n", p = k - 1));
            }
            s.push_str(&format!("f{depth}(1)\n"));
            s
        };
        // Each level adds the definition's clone at the caller's open variables and its clone
        // at `Int`.
        let (shallow, deep) = (inference_clones(&graph(2)), inference_clones(&graph(4)));
        assert_eq!(
            deep - shallow,
            4,
            "two more levels of the call graph made {} more clones ({shallow} at depth 2, \
             {deep} at depth 4): uses at open variables are not sharing their callee's clone",
            deep - shallow,
        );
    }

    /// Across separate call sites, one concrete answer to a generalized definition needs
    /// only one specialization, even when that specialization has its own callees.
    #[test]
    fn repeated_concrete_calls_share_the_same_specializations() {
        let graph = |calls: usize| {
            let mut s = String::from("f0 = \\x -> x\n");
            for k in 1..=3 {
                s.push_str(&format!("f{k} = \\x -> f{p}(f{p}(x))\n", p = k - 1));
            }
            s.push_str(&vec!["f3(1)"; calls].join(" + "));
            s.push('\n');
            s
        };
        let one = inference_clones(&graph(1));
        let many = inference_clones(&graph(4));
        assert_eq!(
            one, many,
            "identical concrete calls made new specializations"
        );
    }

    /// A fully annotated call graph has concrete domains and codomains but inferred
    /// capabilities. Generalizing those capabilities must not specialize each call path.
    #[test]
    fn a_concrete_capability_graph_shares_specializations() {
        let graph = |depth: usize, calls: usize| {
            let mut s = String::from(indoc::indoc! {"
                def f0(x: Int) => Int:
                    x
            "});
            for k in 1..=depth {
                s.push_str(&format!(
                    "def f{k}(x: Int) => Int:\n    f{p}(f{p}(x))\n",
                    p = k - 1
                ));
            }
            let call = format!("f{depth}(1)");
            s.push_str(&vec![call.as_str(); calls].join(" + "));
            s.push('\n');
            s
        };
        let shallow = inference_clones(&graph(2, 1));
        let deep = inference_clones(&graph(4, 1));
        let repeated = inference_clones(&graph(4, 4));
        assert_eq!(
            deep, repeated,
            "four calls made {repeated} clones where one call made {deep}: the calls are not \
             sharing their callee's clone",
        );
        // Each definition is cloned once, at its written types.
        assert_eq!(
            deep - shallow,
            2,
            "two more levels of the call graph made {} more clones ({shallow} at depth 2, \
             {deep} at depth 4): each definition should clone once",
            deep - shallow,
        );
    }

    /// `x : history := 10 in λ y → body`, inferred, as the type its lambda has.
    fn lambda_over_a_mutable_variable(history: Type, body: TypedExpr) -> Type {
        let lambda = TypedExpr::lambda("y", crate::ccl::Occurrence::mint(), Type::Hole, body);
        let storage = if matches!(history.history_parts(), Some((Type::Txn(_), _, _))) {
            crate::ccl::StorageKind::Cell
        } else {
            crate::ccl::StorageKind::Induction
        };
        let mut e = TypedExpr::storage_decl(
            storage,
            "x",
            crate::ccl::Occurrence::mint(),
            history,
            lit_int(10),
            lambda,
        );
        run_inference(&mut e).expect("a lambda over a mutable variable type-checks")
    }

    fn lambda_over_a_transactional_variable(body: TypedExpr) -> Type {
        lambda_over_a_mutable_variable(
            Type::mutable(Type::default_txn_for_tests(), Type::Base(BaseType::Int)),
            body,
        )
    }

    /// Reading an induction variable bound outside the function requires a position in its
    /// history (`src/ccl/design/type-inference.md`, "Capability variables").
    #[test]
    fn an_induction_read_requires_a_position_in_its_history() {
        let ty = lambda_over_a_mutable_variable(
            Type::mutable(Type::Hole, Type::Base(BaseType::Int)),
            TypedExpr::binop(
                TypedExpr::var("x"),
                BinOpKind::Arithmetic(ArithmeticKind::Add),
                TypedExpr::var("y"),
            ),
        );
        let Type::Fun { capabilities, .. } = &ty else {
            panic!("a lambda has a function type, got {ty}");
        };
        assert_eq!(capabilities.to_string(), " requires Read(x)");
    }

    /// Reading a root cell requires a transaction and the variable's history, and
    /// a `with begin():` body supplies the transaction but not the history, which is the
    /// run's (`src/ccl/design/type-inference.md`, "Capability variables").
    #[test]
    fn a_transactional_read_requires_a_transaction_outside_a_block() {
        let read = || {
            TypedExpr::binop(
                TypedExpr::var("x"),
                BinOpKind::Arithmetic(ArithmeticKind::Add),
                TypedExpr::var("y"),
            )
        };
        let outside = lambda_over_a_transactional_variable(read());
        let inside = lambda_over_a_transactional_variable(TypedExpr::begin(
            Type::default_txn_for_tests(),
            TypedExpr::mut_write("x", crate::ccl::Occurrence::mint(), read()),
        ));
        let clauses = |ty: &Type| match ty {
            Type::Fun { capabilities, .. } => capabilities.to_string(),
            other => panic!("a lambda has a function type, got {other}"),
        };
        assert_eq!(clauses(&outside), " requires Transaction, ReadCell(x)");
        assert_eq!(
            clauses(&inside),
            " requires ReadCell(x) causes WriteCell(x), RunTransaction"
        );
    }

    /// Typechecking a dead definition must not resurrect it, and must not
    /// resurrect what it *calls* either.
    ///
    /// `f` is dead, so it is resolved for its diagnostics and dropped
    /// ([`typecheck_discarded_definition`]) — and that walk reaches `f`'s use of
    /// `g`, whose frame is still in scope beneath it. Specializing there is what
    /// typechecks the call, but registering the specialization would splice a
    /// definition into the surviving program whose only use is the one being
    /// dropped. Both bindings must vanish: the program is `1`.
    #[test]
    fn a_dead_definitions_calls_splice_no_specialization() {
        // let g = λx. x + 1 in let f = λa. g(1) in 1
        let g = TypedExpr::lambda(
            "x",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::binop(
                TypedExpr::var("x"),
                BinOpKind::Arithmetic(ArithmeticKind::Add),
                lit_int(1),
            ),
        );
        let f = TypedExpr::lambda(
            "a",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::apply(lit_int(1), TypedExpr::var("g")),
        );
        let mut e = TypedExpr::let_bind(
            "g",
            crate::ccl::Occurrence::mint(),
            g,
            TypedExpr::let_bind("f", crate::ccl::Occurrence::mint(), f, lit_int(1)),
        );
        let ty = run_inference(&mut e).expect("a dead definition's call type-checks");
        assert_eq!(ty, int_lit_ty(1));
        let (specializations, used_names) = specialization_stats(&e);
        assert_eq!(
            specializations, 0,
            "a specialization minted while walking a dead definition is dropped with it"
        );
        assert!(used_names.is_empty());
        assert!(
            matches!(e.node, TypedExprNode::Lit(Lit::Int(1))),
            "both dead bindings are gone, leaving the body: {}",
            symbolic(&e)
        );
    }

    /// Splice-liveness is a property of the *frame*, not of a position in the scope
    /// stack: a binding created inside the discarded subtree is dropped with it, so
    /// its splices are moot, while one that outlives the subtree must not gain a
    /// binding nothing references.
    ///
    /// Dead `f` contains `h`, used inside `f`, which calls the live `g`. `h` is
    /// created inside the discarded walk, so its specialization splices as usual —
    /// which is what carries the `g` call into a clone at all; `g` outlives the walk,
    /// so the specialization minted there is registered but not spliced. `g` is
    /// separately live at one type, so exactly one specialization survives. Marking
    /// `h`'s level unreferenced too would leave `h` looking dead and get its
    /// definition walked a second time.
    #[test]
    fn splice_liveness_follows_the_frame_not_the_scope_depth() {
        // let g = λx. x + 1 in let f = λa. (let h = λb. g(b) in h(2)) in g(5)
        let g = TypedExpr::lambda(
            "x",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::binop(
                TypedExpr::var("x"),
                BinOpKind::Arithmetic(ArithmeticKind::Add),
                lit_int(1),
            ),
        );
        let h = TypedExpr::lambda(
            "b",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::apply(TypedExpr::var("b"), TypedExpr::var("g")),
        );
        let f = TypedExpr::lambda(
            "a",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::let_bind(
                "h",
                crate::ccl::Occurrence::mint(),
                h,
                TypedExpr::apply(lit_int(2), TypedExpr::var("h")),
            ),
        );
        let mut e = TypedExpr::let_bind(
            "g",
            crate::ccl::Occurrence::mint(),
            g,
            TypedExpr::let_bind(
                "f",
                crate::ccl::Occurrence::mint(),
                f,
                TypedExpr::apply(lit_int(5), TypedExpr::var("g")),
            ),
        );
        run_inference(&mut e).expect("the nested dead call type-checks");
        let (specializations, used_names) = specialization_stats(&e);
        assert_eq!(
            specializations, 1,
            "only `g`'s live specialization survives; the dead walk's are dropped"
        );
        assert_eq!(used_names.len(), 1, "and the surviving one is referenced");
    }

    #[test]
    fn chained_poly_calls_poly_specializes_per_use_type() {
        // let f = λx. (x, x) in let g = λy. f(y) in (g(1), g("a"))
        //
        // `f`'s only use sits inside *another* generalized definition (`g`),
        // so it is reached only while a `g` clone's re-entrant walk runs —
        // after that clone's pin has driven the use's instantiation concrete.
        // Each `g` specialization demands its own `f` specialization, with
        // `f`'s frame still in scope below `g`'s. The body is structural
        // (`(x, x)`), so no pre-inference beta-reduction rescues the chain.
        let f = TypedExpr::lambda(
            "x",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::new(TypedExprNode::Tuple(vec![
                TypedExpr::var("x"),
                TypedExpr::var("x"),
            ])),
        );
        let g = TypedExpr::lambda(
            "y",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::apply(TypedExpr::var("y"), TypedExpr::var("f")),
        );
        let uses = TypedExpr::new(TypedExprNode::Tuple(vec![
            TypedExpr::apply(lit_int(1), TypedExpr::var("g")),
            TypedExpr::apply(lit_string("a"), TypedExpr::var("g")),
        ]));
        let mut e = TypedExpr::let_bind(
            "f",
            crate::ccl::Occurrence::mint(),
            f,
            TypedExpr::let_bind("g", crate::ccl::Occurrence::mint(), g, uses),
        );
        let ty = run_inference(&mut e).expect("chained poly-calls-poly type-checks");
        // `f` duplicates its argument, so each half of a pair is that argument's own
        // type — the literal's singleton, not its base.
        let pair = |t: Type| Type::Tuple(vec![t.clone(), t]);
        assert_eq!(
            ty,
            Type::Tuple(vec![pair(int_lit_ty(1)), pair(str_lit_ty("a"))])
        );
        // Two `g` specializations, each demanding its own `f` specialization
        // — and every minted specialization is referenced.
        // A refinement makes two uses distinct, so a literal argument mints its own
        // specialization — see `src/ccl/design/type-inference.md`,
        // "Key timing and precision limits".
        let (specializations, used_names) = specialization_stats(&e);
        assert_eq!(specializations, 4, "per-use g + f specializations");
        assert_eq!(used_names.len(), 4, "every specialization is used");
    }

    /// `let f = λm. match m { `a(v) → v; `b(w) → w } in
    ///  let p = f(`a(1)) in let q = f(`a(2)) in <tail>`
    ///
    /// built with `tail` reading `p` or reading `q`. Returns the specializations'
    /// parameter types in source order.
    #[cfg(test)]
    fn case_udf_specialization_domains(tail_reads: &str) -> Vec<Type> {
        use crate::ccl::{Branch, Pattern, TypedBinding};
        let arm = |tag: &str, b: &str| Branch {
            pattern: Some(Pattern {
                head_occurrence: crate::ccl::Occurrence::mint(),
                head: crate::ccl::PatternHead::Tag(tag.into()),
                binding: TypedBinding {
                    parameter_mode: Default::default(),
                    occurrence: crate::ccl::Occurrence::mint(),
                    name: b.into(),
                    ty: Type::Hole,
                    user_annotation: None,
                    transparency: BindingTransparency::Transparent,
                    site: None,
                },
                empty_payload: false,
            }),
            guard: TypedExpr::lit(Lit::Bool(true)),
            body: TypedExpr::var(b),
        };
        let f = TypedExpr::lambda(
            "m",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::new(TypedExprNode::Case {
                scrutinee: Some(Box::new(TypedExpr::var("m"))),
                branches: vec![arm("a", "v"), arm("b", "w")],
                refuted: Vec::new(),
            }),
        );
        // The tail is what makes the widening observable, and *any* consumer that
        // joins the use's result with another value does it — the domain used to
        // acquire that join. A list literal is the join site with the fewest
        // moving parts: its elements meet on one element variable, with no
        // operator signature in between.
        let tail = TypedExpr::list(vec![TypedExpr::var(tail_reads), lit_int(0)]);
        let call = |n: i64| {
            TypedExpr::apply(
                TypedExpr::variant_ctor("a", crate::ccl::Occurrence::mint(), lit_int(n)),
                TypedExpr::var("f"),
            )
        };
        let mut e = TypedExpr::let_bind(
            "f",
            crate::ccl::Occurrence::mint(),
            f,
            TypedExpr::let_bind(
                "p",
                crate::ccl::Occurrence::mint(),
                call(1),
                TypedExpr::let_bind("q", crate::ccl::Occurrence::mint(), call(2), tail),
            ),
        );
        run_inference(&mut e).expect("two-arm case UDF type-checks");
        collect_mono_param_types(&e)
    }

    /// A specialization's domain is its *own* use's argument — not the join of
    /// what the program does with any use's result.
    ///
    /// The two-arm `match` is the detector, not the cause. A too-wide domain is
    /// invisible under contravariance until something *reads* it: the dead arm's
    /// binder takes its type from the payload, that type enters the arms' join,
    /// and the post-inference wall compares the join against the per-instance
    /// codomain. A one-arm `match` is widened identically and simply never
    /// notices — so this must not be "fixed" by teaching the join to skip dead
    /// arms.
    ///
    /// The widening came from the domain's negative read running out of upper
    /// bounds inside the definition and continuing along the chain into the *call
    /// site's* consumers, where the opposite-polarity fallback read a join
    /// (`1 ⊔ 0` at the list literal) and handed it back as the domain's demand.
    /// See `fallback_allowed` in `src/ccl/infer/solver/compact.rs`.
    #[test]
    fn specialization_domain_is_its_own_argument() {
        let variant_of = |t: Type| {
            Type::variant(vec![(
                crate::ccl::FieldKey::Name(smol_str::SmolStr::new("a").into()),
                t,
            )])
        };
        assert_eq!(
            case_udf_specialization_domains("p"),
            vec![variant_of(int_lit_ty(1)), variant_of(int_lit_ty(2))],
            "each clone's domain is the variant its own call site passed"
        );
    }

    /// The companion: *which* use the consumer reads must not move the answer.
    ///
    /// This is the same program with the consumer reading `q` instead of `p`.
    /// Before the fix the widened clone followed the consumer — which is what
    /// made the defect look positional (in the original report the consumed use
    /// was also the first one).
    #[test]
    fn specialization_domains_do_not_follow_the_consumer() {
        assert_eq!(
            case_udf_specialization_domains("p"),
            case_udf_specialization_domains("q"),
            "the specializations are the same whichever use the tail reads"
        );
    }

    /// The positional restriction itself, with nothing else in the frame.
    ///
    /// `let g = λ x → x in let f = λ t → (t.0 ▷ g, t.2 ▷ g) in (0, 1, 2) ▷ f`
    ///
    /// `f`'s domain is the tuple its own call site passed, so component 2 is the
    /// singleton `2`. What makes the program a *detector* is the two `g` uses: their
    /// results meet in `f`'s result tuple, and that join is `0 ⊔ 2 = Int`. A collapse
    /// allowed to travel along the bound chain runs out of upper bounds inside `f`,
    /// continues through `g`'s codomain into the result tuple, and hands that join
    /// back as the demand on the position it started from — `(0, 1, Int)`.
    ///
    /// This is the companion the two `Case` tests above cannot be. Both of those are
    /// *also* repaired by the fallback's result handling — accumulating separately
    /// instead of merging into the polarity-correct walk's leftover — so neither
    /// isolates [`fallback_allowed`](super::solver::compact) and both stay green with
    /// the guard neutralized to `true`. Here nothing else can move the answer: no
    /// variant, no refinement set, just a projection whose result reaches a join.
    #[test]
    fn a_domain_does_not_read_back_the_join_its_results_meet_in() {
        let solver = &mut Solver::new();
        let g = TypedExpr::lambda(
            "x",
            crate::ccl::Occurrence::mint(),
            Type::infer(solver),
            TypedExpr::var("x"),
        );
        let through_g = |i: usize| {
            TypedExpr::apply(
                TypedExpr::apply(TypedExpr::var("t"), TypedExpr::proj_index(i)),
                TypedExpr::var("g"),
            )
        };
        let f = TypedExpr::lambda(
            "t",
            crate::ccl::Occurrence::mint(),
            Type::infer(solver),
            TypedExpr::tuple(vec![through_g(0), through_g(2)]),
        );
        let arg = TypedExpr::tuple(vec![lit_int(0), lit_int(1), lit_int(2)]);
        let mut e = TypedExpr::let_bind(
            "g",
            crate::ccl::Occurrence::mint(),
            g,
            TypedExpr::let_bind(
                "f",
                crate::ccl::Occurrence::mint(),
                f,
                TypedExpr::apply(arg, TypedExpr::var("f")),
            ),
        );
        run_inference(&mut e).expect("projection-through-identity program type-checks");
        // `g` generalizes too, its body's capability variable standing above the binding
        // level, and its clone's domain is `Int`: the assertion is about `f`'s, the tuple.
        let tuple_domains: Vec<Type> = collect_mono_param_types(&e)
            .into_iter()
            .filter(|t| matches!(t, Type::Tuple(_)))
            .collect();
        assert_eq!(
            tuple_domains,
            vec![Type::Tuple(vec![
                int_lit_ty(0),
                int_lit_ty(1),
                int_lit_ty(2),
            ])],
            "the domain is the argument tuple, not the join its components' results meet in"
        );
    }

    #[test]
    fn chained_poly_shares_inner_specialization_across_same_typed_clones() {
        // let f = λx. (x, x) in let g = λy. f(y) in (g(1), g(2), g("a"))
        //
        // Three `g` uses at two distinct types. The same-typed `g` uses share
        // one `g` clone (and so one interior `f` use), so `f` specializes
        // once per distinct type — sharing is per resolved type even when the
        // demanding uses live inside freshly minted clones.
        let f = TypedExpr::lambda(
            "x",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::new(TypedExprNode::Tuple(vec![
                TypedExpr::var("x"),
                TypedExpr::var("x"),
            ])),
        );
        let g = TypedExpr::lambda(
            "y",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::apply(TypedExpr::var("y"), TypedExpr::var("f")),
        );
        let uses = TypedExpr::new(TypedExprNode::Tuple(vec![
            TypedExpr::apply(lit_int(1), TypedExpr::var("g")),
            TypedExpr::apply(lit_int(2), TypedExpr::var("g")),
            TypedExpr::apply(lit_string("a"), TypedExpr::var("g")),
        ]));
        let mut e = TypedExpr::let_bind(
            "f",
            crate::ccl::Occurrence::mint(),
            f,
            TypedExpr::let_bind("g", crate::ccl::Occurrence::mint(), g, uses),
        );
        run_inference(&mut e).expect("chained poly with shared uses type-checks");
        let (specializations, used_names) = specialization_stats(&e);
        // A refinement makes two uses distinct, so a literal argument mints its own
        // specialization — see `src/ccl/design/type-inference.md`,
        // "Key timing and precision limits".
        assert_eq!(specializations, 6, "per-use g + f specializations");
        assert_eq!(used_names.len(), 6);
    }

    #[test]
    fn triple_chained_poly_specializes_through_every_layer() {
        // let f = λx. (x, x) in let g = λy. f(y) in let h = λz. g(z)
        // in (h(1), h("a"))
        //
        // Poly → poly → poly with concrete leaf uses. Each layer's uses
        // become concrete only inside the next-outer layer's clones, so the
        // re-entrant specialization must compound through every layer.
        let f = TypedExpr::lambda(
            "x",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::new(TypedExprNode::Tuple(vec![
                TypedExpr::var("x"),
                TypedExpr::var("x"),
            ])),
        );
        let g = TypedExpr::lambda(
            "y",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::apply(TypedExpr::var("y"), TypedExpr::var("f")),
        );
        let h = TypedExpr::lambda(
            "z",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::apply(TypedExpr::var("z"), TypedExpr::var("g")),
        );
        let uses = TypedExpr::new(TypedExprNode::Tuple(vec![
            TypedExpr::apply(lit_int(1), TypedExpr::var("h")),
            TypedExpr::apply(lit_string("a"), TypedExpr::var("h")),
        ]));
        let mut e = TypedExpr::let_bind(
            "f",
            crate::ccl::Occurrence::mint(),
            f,
            TypedExpr::let_bind(
                "g",
                crate::ccl::Occurrence::mint(),
                g,
                TypedExpr::let_bind("h", crate::ccl::Occurrence::mint(), h, uses),
            ),
        );
        let ty = run_inference(&mut e).expect("triple poly chain type-checks");
        // `f` duplicates its argument, so each half of a pair is that argument's own
        // type — the literal's singleton, not its base.
        let pair = |t: Type| Type::Tuple(vec![t.clone(), t]);
        assert_eq!(
            ty,
            Type::Tuple(vec![pair(int_lit_ty(1)), pair(str_lit_ty("a"))])
        );
        let (specializations, used_names) = specialization_stats(&e);
        assert_eq!(specializations, 6, "two specializations per chain layer");
        assert_eq!(used_names.len(), 6);
    }

    #[test]
    fn copied_predicate_uses_share_only_matching_answered_keys() {
        use super::{OpenKey, PlannedSpecialization, shared_predicate_spec, spec_key};
        use crate::ccl::{Name, provenance::NodeId};
        use std::{collections::HashMap, rc::Rc};
        let solver = &mut Solver::new();
        let int = Type::Base(BaseType::Int);
        let string = Type::Base(BaseType::String);
        let first = crate::ccl::infer_var::InferVar::fresh(solver, 1);
        let second = crate::ccl::infer_var::InferVar::fresh(solver, 1);
        let answer = |v, ty: &Type| OpenKey {
            read: ty.clone(),
            answered: vec![(v, ty.clone())],
            unanswered: false,
        };
        let key = spec_key(solver, &int);
        let let_node = NodeId::fresh();
        let mut plan = [PlannedSpecialization {
            let_node,
            name: Name::raw("predicate"),
            key: key.clone(),
            open: Some(answer(Rc::clone(&first), &int)),
            instantiation: Type::Infer(Rc::clone(&first)),
            placement: None,
            clone: None,
            origins: Rc::new(HashMap::new()),
            level: 0,
            arguments: Vec::new(),
            pin_succeeded: true,
            #[cfg(debug_assertions)]
            held: true,
            #[cfg(debug_assertions)]
            instance_call: false,
        }];
        let copied = answer(Rc::clone(&second), &int);
        assert_eq!(
            shared_predicate_spec(&plan, let_node, &key, Some(&copied), false),
            Some(0),
        );
        assert_eq!(
            shared_predicate_spec(
                &plan,
                let_node,
                &key,
                Some(&answer(Rc::clone(&second), &string)),
                false
            ),
            None,
        );
        let mut unanswered = copied;
        unanswered.unanswered = true;
        assert_eq!(
            shared_predicate_spec(&plan, let_node, &key, Some(&unanswered), false),
            None
        );
        assert_eq!(
            shared_predicate_spec(&plan, let_node, &key, Some(&unanswered), true),
            Some(0)
        );
        plan[0].open.as_mut().unwrap().unanswered = true;
        let answered = answer(Rc::clone(&second), &int);
        assert_eq!(
            shared_predicate_spec(&plan, let_node, &key, Some(&answered), false),
            None,
        );
        // A stamp lookup does not deposit a pin on the copied use.
        assert!(second.bounds(solver).lower().is_empty());
        assert!(second.bounds(solver).upper().is_empty());
    }

    #[test]
    fn poly_used_directly_and_through_wrapper_shares_specializations() {
        // let f = λx. (x, x) in let g = λy. f(y) in (f(1), g(1), g("a"))
        //
        // `f` is used both directly and through a generalized wrapper. The
        // direct Int use and the chained Int use (inside `g`'s Int clone)
        // resolve to the same type, so they must group onto ONE `f`
        // specialization — the memo is per frame, not per demanding region.
        let f = TypedExpr::lambda(
            "x",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::new(TypedExprNode::Tuple(vec![
                TypedExpr::var("x"),
                TypedExpr::var("x"),
            ])),
        );
        let g = TypedExpr::lambda(
            "y",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::apply(TypedExpr::var("y"), TypedExpr::var("f")),
        );
        let uses = TypedExpr::new(TypedExprNode::Tuple(vec![
            TypedExpr::apply(lit_int(1), TypedExpr::var("f")),
            TypedExpr::apply(lit_int(1), TypedExpr::var("g")),
            TypedExpr::apply(lit_string("a"), TypedExpr::var("g")),
        ]));
        let mut e = TypedExpr::let_bind(
            "f",
            crate::ccl::Occurrence::mint(),
            f,
            TypedExpr::let_bind("g", crate::ccl::Occurrence::mint(), g, uses),
        );
        run_inference(&mut e).expect("mixed direct + chained uses type-check");
        let (specializations, used_names) = specialization_stats(&e);
        // Two `g` specializations (Int, String) and two `f` ones — *not* three:
        // the direct `f(1)` and the `f(y)` reached inside `g`'s Int clone
        // instantiate `f` identically, so they key the same and group onto one
        // specialization. This is the "memo is per frame, not per demanding
        // region" property, and it is what keying on a `SpecKey` restores —
        // keying an entry on its clone's coalesced type instead made these two
        // miss each other (see `src/ccl/design/type-inference.md`,
        // "Keying a specialization").
        assert_eq!(specializations, 4, "one g + one f specialization per type");
        assert_eq!(used_names.len(), 4);
    }

    #[test]
    fn unexercised_chained_use_tolerated_as_residual_infer() {
        // let f = λx. (x, x) in let g = λy. f in g(1)
        //
        // `g(1)` pins `g`'s param, but `f` is merely *referenced* (never
        // applied) inside `g`, so its instantiation has nothing concrete to
        // resolve to. Inference tolerates the residue (`Type::Infer`'s
        // invariant — the strict post-inference typecheck owns rejection);
        // the pinned behavior here is "no panic, no error from infer".
        let f = TypedExpr::lambda(
            "x",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::new(TypedExprNode::Tuple(vec![
                TypedExpr::var("x"),
                TypedExpr::var("x"),
            ])),
        );
        let g = TypedExpr::lambda(
            "y",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::var("f"),
        );
        let mut e = TypedExpr::let_bind(
            "f",
            crate::ccl::Occurrence::mint(),
            f,
            TypedExpr::let_bind(
                "g",
                crate::ccl::Occurrence::mint(),
                g,
                TypedExpr::apply(lit_int(1), TypedExpr::var("g")),
            ),
        );
        let ty = run_inference(&mut e).expect("unexercised generic use is tolerated");
        // The result is the unapplied `f` specialization: a function type
        // whose domain/codomain stay unresolved.
        assert!(
            matches!(ty, Type::Fun { .. }),
            "expected residual function type, got {ty}"
        );
    }

    #[test]
    fn shadowed_generalized_binding_specializes_against_its_own_definition() {
        // let f = λx. (x, x) in let g = λy. f(y) in let f = λx. x
        // in (g(1), f("a"))
        //
        // The inner `f` *shadows* the outer one after `g`'s definition. `g`'s
        // clone references the OUTER `f` (in scope where `g` was written), so
        // its re-entrant walk must suspend the inner `f`'s frame — resolving
        // by use-site scope would specialize the wrong definition. The outer
        // `f` produces a pair, the inner is the identity; the result types
        // only come out right if each use hits its own definition.
        let outer_f = TypedExpr::lambda(
            "x",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::new(TypedExprNode::Tuple(vec![
                TypedExpr::var("x"),
                TypedExpr::var("x"),
            ])),
        );
        let g = TypedExpr::lambda(
            "y",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::apply(TypedExpr::var("y"), TypedExpr::var("f")),
        );
        let inner_f = TypedExpr::lambda(
            "x",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::var("x"),
        );
        let uses = TypedExpr::new(TypedExprNode::Tuple(vec![
            TypedExpr::apply(lit_int(1), TypedExpr::var("g")),
            TypedExpr::apply(lit_string("a"), TypedExpr::var("f")),
        ]));
        let e = TypedExpr::let_bind(
            "f",
            crate::ccl::Occurrence::mint(),
            outer_f,
            TypedExpr::let_bind(
                "g",
                crate::ccl::Occurrence::mint(),
                g,
                TypedExpr::let_bind("f", crate::ccl::Occurrence::mint(), inner_f, uses),
            ),
        );
        // Lowering uniquifies before inference, which binds every name once.
        let mut e = crate::ccl::uniquify::run(e);
        let ty = run_inference(&mut e).expect("shadowed generalized bindings type-check");
        assert_eq!(
            ty,
            Type::Tuple(vec![
                Type::Tuple(vec![int_lit_ty(1), int_lit_ty(1)]),
                str_lit_ty("a"),
            ])
        );
    }

    #[test]
    fn captured_var_exercises_extrude() {
        // (λouter. let g = λy. outer(y) in g(1)) (λz. z)  →  Int.
        //
        // `extrude`'s level-mismatch recovery, now that generalized `let` RHSs
        // mint variables one level deeper. `g`'s RHS (level 1) applies the
        // *captured* outer variable `outer` (level 0) to its local `y` (level
        // 1): `constrain(outer@0, ?y@1 ⇒ ?r@1)` is a level mismatch on `outer`,
        // routing through `extrude` (negative polarity — `outer` acquires a
        // function *upper* bound). The `Int` flowing in via `g(1)` must survive
        // extrusion to a level-0 proxy, or the result would coalesce to `Infer`.
        let g_def = TypedExpr::lambda(
            "y",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::apply(TypedExpr::var("y"), TypedExpr::var("outer")),
        );
        let outer_body = TypedExpr::let_bind(
            "g",
            crate::ccl::Occurrence::mint(),
            g_def,
            TypedExpr::apply(lit_int(1), TypedExpr::var("g")),
        );
        let outer = TypedExpr::lambda(
            "outer",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            outer_body,
        );
        let id = TypedExpr::lambda(
            "z",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::var("z"),
        );
        let mut e = TypedExpr::apply(id, outer);
        let ty = run_inference(&mut e).expect("captured-var application type-checks");
        assert_eq!(ty, int_lit_ty(1));
    }

    #[test]
    fn nested_generalized_let_exercises_extrude_two_levels() {
        // let mk = λp. (let g = λy. p(y) in g) in (mk(λz. z))(5)  →  Int.
        //
        // Two levels of generalization deep: `mk` is generalized (level-0 let),
        // and *its* RHS contains a second generalized let `g` whose RHS lives at
        // level 2. Applying the captured `p` (level 1) to `y` (level 2) drives a
        // level-2→1 `extrude` — deeper than `captured_var_exercises_extrude`.
        // It also exercises specialization recursing into a clone that
        // itself contains a generalized `let`.
        let g_def = TypedExpr::lambda(
            "y",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::apply(TypedExpr::var("y"), TypedExpr::var("p")),
        );
        let mk_body = TypedExpr::let_bind(
            "g",
            crate::ccl::Occurrence::mint(),
            g_def,
            TypedExpr::var("g"),
        );
        let mk = TypedExpr::lambda("p", crate::ccl::Occurrence::mint(), Type::Hole, mk_body);
        let id = TypedExpr::lambda(
            "z",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::var("z"),
        );
        let applied = TypedExpr::apply(lit_int(5), TypedExpr::apply(id, TypedExpr::var("mk")));
        let mut e = TypedExpr::let_bind("mk", crate::ccl::Occurrence::mint(), mk, applied);
        let ty = run_inference(&mut e).expect("two-level nested generalization type-checks");
        assert_eq!(ty, int_lit_ty(5));
    }

    #[test]
    fn nested_generalized_let_polymorphic_within_one_specialization() {
        let solver = &mut Solver::new();
        // let outer = λw. (let inner = λy. y in (inner(w), inner(1)))
        // in outer("a")                                 →  (String, Int).
        //
        // `inner` is a *generalized* `let` nested inside `outer`'s definition,
        // and within the single `outer("a")` specialization it is used at two
        // distinct types — `inner(w)` at `w`'s type (`String`) and `inner(1)`
        // at `Int`. The monomorphization pass must recurse into the `outer`
        // specialization and specialize `inner` per type *there*. This works
        // only because specialization freshens with `FreshenLevel::Preserve`:
        // collapsing `inner`'s deeper level makes it look monomorphic, so the
        // pass would not recurse and `inner` would stay a single bare-`Infer`
        // definition shared by both uses (under-determined, F1's concern).
        let inner = TypedExpr::lambda(
            "y",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::var("y"),
        );
        let inner_uses = TypedExpr::new(TypedExprNode::Tuple(vec![
            TypedExpr::apply(TypedExpr::var("w"), TypedExpr::var("inner")),
            TypedExpr::apply(lit_int(1), TypedExpr::var("inner")),
        ]));
        let outer = TypedExpr::lambda(
            "w",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::let_bind("inner", crate::ccl::Occurrence::mint(), inner, inner_uses),
        );
        let mut e = TypedExpr::let_bind(
            "outer",
            crate::ccl::Occurrence::mint(),
            outer,
            TypedExpr::apply(lit_string("a"), TypedExpr::var("outer")),
        );
        let ty = run_inference(&mut e).expect("nested generalization type-checks");
        assert_eq!(ty, Type::Tuple(vec![str_lit_ty("a"), int_lit_ty(1),]));
        // The discriminating check: three specializations — one for `outer`,
        // and *two* nested ones for `inner` (at `String` and `Int`). Without
        // level-preserving freshening the pass would not recurse into `inner`,
        // leaving a single `outer` specialization.
        let (specializations, _) = specialization_stats(&e);
        assert_eq!(
            specializations, 3,
            "outer + two per-type inner specializations"
        );
        // And the two inner specializations carry concrete, distinct param
        // types — never the under-determined shared definition.
        // The param types are the *arguments'* types, singletons and all; what this
        // test is about is which **base** each specialization was minted at.
        let mono_param_tys: Vec<Type> = collect_mono_param_types(&e)
            .iter()
            .map(|x| crate::ccl::ccl_utils::strip_refinements_in(solver, x))
            .collect();
        assert!(
            mono_param_tys.contains(&Type::Base(BaseType::String))
                && mono_param_tys.contains(&Type::Base(BaseType::Int)),
            "inner specialized at String and Int (Int proves per-type inner), got {mono_param_tys:?}"
        );
    }

    #[test]
    fn self_application_rejected_without_panic() {
        // let g = λy. y(y) in g(1)
        //
        // Feeding a self-applicator a non-function fails: the argument edge propagates `Int`
        // into `y`'s `domain ⇒ codomain` upper bound, surfacing `ExpectedFunction`. The point
        // here is that the handling of the self-referential bounds (`extrude`'s `(uid, pol)`
        // cache and coalesce's cycle break) surfaces a clean error, never a panic or a loop.
        let g_def = TypedExpr::lambda(
            "y",
            crate::ccl::Occurrence::mint(),
            Type::Hole,
            TypedExpr::apply(TypedExpr::var("y"), TypedExpr::var("y")),
        );
        let mut e = TypedExpr::let_bind(
            "g",
            crate::ccl::Occurrence::mint(),
            g_def,
            TypedExpr::apply(lit_int(1), TypedExpr::var("g")),
        );
        assert!(
            run_inference(&mut e).is_err(),
            "self-application must be rejected, not accepted or panic"
        );
    }
}

#[cfg(test)]
mod predicate_resolution_tests {
    use super::*;
    use crate::ccl::{BaseType, BinOpKind, Lit};

    #[test]
    fn finite_equal_refinements_are_not_a_cycle() {
        let solver = &mut Solver::new();
        let int = Type::Base(BaseType::Int);
        let mut ty = int.clone();
        for _ in 0..16 {
            let literal = Expr::lit(Lit::Int(5)).with_ty(ty);
            let element = Expr::var(Name::elem()).with_ty(int.clone());
            let predicate = Expr::binop(
                element,
                BinOpKind::Compare(crate::ccl::CompareKind::Equals),
                literal,
            )
            .with_ty(Type::Base(BaseType::Bool));
            ty = Type::refined_one(
                int.clone(),
                crate::ccl::Refinement::born(crate::ccl::ty::HeldTerm::new(predicate)),
            );
        }
        let mut expr = Expr::lit(Lit::Int(5)).with_ty(ty);
        assert!(
            coalesce_pass(
                solver,
                &mut expr,
                Default::default(),
                Default::default(),
                Rc::new(crate::ccl::lower::std_instances()),
                Default::default(),
            )
            .0
            .is_empty()
        );
    }

    #[test]
    #[should_panic(expected = "predicate resolution repeated inside its own type slots")]
    fn a_predicate_reading_its_own_solver_variable_is_a_cycle() {
        let solver = &mut Solver::new();
        let variable = crate::ccl::infer::solver::fresh_var(solver, 0);
        let predicate = Expr::binop(
            Expr::var(Name::elem()).with_ty(Type::Base(BaseType::Int)),
            BinOpKind::Compare(crate::ccl::CompareKind::Equals),
            Expr::lit(Lit::Int(5)).with_ty(variable.clone()),
        )
        .with_ty(Type::Base(BaseType::Bool));
        let refined = Type::refined_one(
            Type::Base(BaseType::Int),
            crate::ccl::Refinement::born(crate::ccl::ty::HeldTerm::new(predicate)),
        );
        constrain_subtype(solver, &refined, &variable, &mut ConstrainCache::new()).unwrap();
        let mut expr = Expr::lit(Lit::Int(5)).with_ty(variable);
        coalesce_pass(
            solver,
            &mut expr,
            Default::default(),
            Default::default(),
            Rc::new(crate::ccl::lower::std_instances()),
            Default::default(),
        );
    }
}
