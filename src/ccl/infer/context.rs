// ---------------------------------------------------------------------------
// InferCtx
// ---------------------------------------------------------------------------

use crate::ccl::expr::CallObligation;
use crate::ccl::infer::solver::Solver;
use crate::ccl::infer::solver::held::LexicalDefinition;

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};

use crate::ccl::capabilities::{
    Blame, Capabilities, Capability, CapabilitySet, CapabilityVar, CapabilityVarId, Effect, Every,
    Filter, KeyTransport, LocatedCapability, OrderableIfRequiredBy, Repr, Requirement, Upper,
};
use crate::ccl::ccl_utils::TermMemo;
use crate::ccl::infer::solver::barrier::EdgeReport;
use crate::ccl::infer::solver::display::poly_for_display;
use crate::ccl::infer::solver::generalize::scheme_obligations;
use crate::ccl::infer::solver::scheme::{ParameterBounds, ParameterValue, SchemeUse};
use crate::ccl::infer::solver::smt::{NoScope, ScopeEnv};
use crate::ccl::infer::solver::{
    ConstrainCache, PolyScheme, constrain_subtype_in, constrain_subtype_with_substs, type_level,
};
use crate::ccl::infer_var::Origin;
use crate::ccl::infer_var::{Telescope, TelescopeWalk, enforce_bound_scope};
use crate::ccl::nominal::Variance;
use crate::ccl::subst::Subst;
use std::rc::Rc;

use crate::ccl::infer::{InferError, LocatedInferError};
use crate::ccl::provenance::NodeId;
use crate::ccl::{
    BindingTransparency, Bound, Expr, InferVar, Level, Lit, Name, Refinement, Type, TypedBinding,
    TypedExprNode,
};
use crate::util::ScopeStack;

use super::emit::emit_node;
use super::schemes::OperatorSchemes;
use super::solve::value_type;
use super::typing::{LetScheme, MethodCallsEnd, Typing};
use super::{EmissionValidation, coalesce_for_error, map_constrain_err};
use crate::ccl::Duplicate;
use crate::ccl::infer::solver::traits::{
    Assoc, InstanceTable, MethodCall, MethodRow, StdTrait, Trait, TraitObligation,
};
use crate::ccl::mut_read::selections::Selecting;
use crate::ccl::ty::{KindPin, TraitRequirement};

mod reemit;
use reemit::Reemission;
pub(super) use reemit::{ReplayBody, RetainedEmission, RetainedScope, SpecializationBindings};

type OpenedParameters = Vec<(crate::ccl::ty::TypeParamId, ParameterValue)>;
type ClauseIdentities = Rc<RefCell<HashMap<crate::ccl::ty::TypeParamId, Rc<CapabilityVar>>>>;

/// Declared parameter names are lexical. Opened clause identities outlive their declaration's
/// scope because a requirement in a scheme can name one after that scope closes.
#[derive(Clone, Default)]
struct ParameterScope {
    active: OpenedParameters,
    clauses: ClauseIdentities,
}

impl ParameterScope {
    fn get(&self, id: crate::ccl::ty::TypeParamId) -> Option<&ParameterValue> {
        self.active
            .iter()
            .rev()
            .find(|(p, _)| *p == id)
            .map(|(_, value)| value)
    }

    fn clause(&self, id: crate::ccl::ty::TypeParamId) -> Option<Rc<CapabilityVar>> {
        self.get(id)
            .and_then(ParameterValue::capability)
            .cloned()
            .or_else(|| self.clauses.borrow().get(&id).cloned())
    }

    // An assumption states the enclosing specialization's parameter values where they
    // already have a reading, rather than the inference variables that carry them.
    fn read_assumptions(
        &self,
        solver: &mut Solver,
        rows: &[Rc<TraitRequirement>],
    ) -> Vec<Rc<TraitRequirement>> {
        if rows.is_empty() {
            return Vec::new();
        }
        let parameters: HashSet<_> = self
            .active
            .iter()
            .filter_map(|(_, value)| match value.ordinary_type()? {
                Type::Infer(v) => Some(v.uid),
                _ => None,
            })
            .collect();
        if parameters.is_empty() {
            return rows.to_vec();
        }
        let mut views = HashMap::new();
        rows.iter()
            .map(|row| {
                Rc::new(row.read_inferred_types(|v| {
                    if !parameters.contains(&v.uid) {
                        return None;
                    }
                    views
                        .entry(v.uid)
                        .or_insert_with(|| {
                            let ty = crate::ccl::infer::solve::resolve_var_type(
                                solver,
                                &Type::Infer(Rc::clone(v)),
                            )
                            .ok()?;
                            (!crate::ccl::subst::type_contains_infer(&ty)).then_some(ty)
                        })
                        .as_ref()
                        .map(|ty| {
                            if row.trait_.is_std(StdTrait::Join) {
                                ty.clone()
                            } else {
                                ty.peel_refinements().clone()
                            }
                        })
                }))
            })
            .collect()
    }

    fn enter(&mut self, id: crate::ccl::ty::TypeParamId, value: ParameterValue) {
        if let Some(param) = value.rigid_parameter()
            && let Some(variable) = value.capability()
        {
            let previous = self
                .clauses
                .borrow_mut()
                .insert(param.id, Rc::clone(variable));
            debug_assert!(previous.is_none_or(|old| Rc::ptr_eq(&old, variable)));
        }
        self.active.push((id, value));
    }
}

/// The family indices of a requirement's associated type as formal argument names.
fn name_member_arguments(
    member: &crate::ccl::ty::FamilyApp,
    domains: &[Type],
) -> Option<(crate::ccl::FunBinder, Vec<(Name, Type)>)> {
    use crate::ccl::FunBinder;

    let positions = member
        .args
        .iter()
        .map(|arg| match &arg.term.node {
            TypedExprNode::Var(Name::PiBound(reference)) if reference.index == 0 => {
                Some(reference.component)
            }
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    let indices: Vec<_> = domains
        .iter()
        .map(|domain| (Name::fresh("__member_argument"), domain.clone()))
        .collect();
    let binder = if positions == [None] {
        FunBinder::Whole(indices.first()?.0.clone())
    } else {
        let width = positions.iter().copied().max().flatten()? as usize + 1;
        let mut names = vec![None; width];
        for (position, (name, _)) in positions.into_iter().zip(&indices) {
            names[position? as usize] = Some(name.clone());
        }
        crate::ccl::subst::named_binder(&FunBinder::Parameters(names))
    };
    Some((binder, indices))
}

/// A lexical-scope entry: the binder's polymorphic scheme.
///
/// The solver works directly on [`Type`]: each node's inferred type (and each
/// binder's `.ty`) is written into the AST during emission and resolved in
/// place during coalesce.
#[derive(Clone)]
pub(super) struct Binding {
    /// The binder's scheme. Monomorphic binders quantify nothing (cutoff at
    /// their introduction level); a generalized `let` quantifies its RHS-local
    /// variables, so each `Var` use [`PolyScheme::instantiate`]s a fresh copy.
    /// Use-site *monomorphization* (turning each instantiation into concrete
    /// code) happens during the coalesce walk
    /// ([`specialize_use`](super::solve::specialize_use)).
    pub(super) scheme: PolyScheme,
    /// Whether the binder is a generalized `let`, which is what makes a `let`
    /// naming it polymorphic too ([`should_generalize`]). Recorded rather than read off
    /// `scheme`'s levels, which say what a use instantiates, not which binding the
    /// scope decided to generalize.
    pub(super) generalized: bool,
    /// The node that binds it: the `let` for a let binding, whose rule raises an error
    /// its definition causes ([`Typing::definition_alone_error`]).
    pub(super) defined_at: NodeId,
    /// Whether the binder is a `let` bound at the type its failed definition left
    /// unconstrained ([`LetScheme::Poisoned`]). Each use counts toward
    /// [`InferCtx::poisoned_reads`].
    pub(super) poisoned: bool,
}

/// Inference's lexical scope, read as the environment a solver query runs in.
///
/// A binder's slot mid-emission is an inference variable, so the scheme body is
/// resolved before it can be read as a fact —
/// [`value_type`](super::solve::value_type), which reports what a value has made
/// of the slot and never what a use demanded of it. `x = 2 ^+ 1` is the case: the
/// literal's own singleton is on the node, but the sum's is on the variable's
/// bounds. Unresolved, the variable encodes at an uninterpreted sort, which
/// carries none of those bounds.
///
/// The quantified variables of a generalized binder's scheme stay
/// uninstantiated, because there is no use site here to instantiate them at. A
/// quantified variable encodes at an uninterpreted sort, so
/// [`smt_sub`](super::solver::smt::smt_sub) assumes nothing of the value beyond
/// equality and the refinements its type states.
impl ScopeEnv for ScopeStack<Name, Binding> {
    fn binder_type(&self, solver: &mut Solver, name: &Name) -> Option<Type> {
        value_type(solver, &self.lookup(name)?.scheme.polymorphic.body)
    }
    fn is_skip_smt(&self) -> bool {
        false
    }
}

/// Whether `def` is a generalizable definition at `level`: a polymorphic form whose
/// type contains a variable above `level` to quantify.
///
/// The polymorphic forms are:
///
/// - A syntactic lambda whose function kind is not `Data`. A grouping can lower to
///   a lambda but is still a collection value whose uses must share it.
/// - A `Var` naming a generalized binding, which `generalized` answers from the
///   caller's scope. An alias of a generalized binding duplicates nothing: a use of
///   it specializes a copy of the `Var`, which specializes the binding it names
///   (`docs/chl-spec.md`, "6.10 Polymorphic types").
/// - A function of an instance, `summon(Area(_))::area`, whose signature each use opens
///   afresh (`src/ccl/design/type-inference.md`, "Trait functions").
///
/// Emission and coalescing use the same predicate. There is no use-count or
/// collection-producing-UDF exception. Specializations are keyed by the use's
/// `SpecKey`, not just its element type; later inlining expands non-data function
/// bindings. See `src/ccl/design/type-inference.md`, "Keying a specialization".
///
/// Generalizing a grouping would specialize its dependent domain filter per use.
/// That sharing decision is separate from function generalization; see
/// `src/ccl/design/type-inference.md`, "Generalizing a collection is filter pushdown".
pub(super) fn should_generalize(
    solver: &mut Solver,
    def: &Expr,
    level: Level,
    generalized: impl FnOnce(&Name) -> bool,
) -> bool {
    let polymorphic_form = match &def.node {
        // A data function is shared data rather than a callable interface, whether its kind
        // is written or a variable already pinned to one, as a comprehension's is.
        TypedExprNode::Lambda { .. } => !matches!(
            &def.ty,
            Type::Fun { fun_kind, .. }
                if matches!(fun_kind.resolved_in(solver), KindPin::Plain | KindPin::Sum(_))
        ),
        TypedExprNode::Var(name) => generalized(name),
        TypedExprNode::TraitFn { .. } => true,
        _ => false,
    };
    polymorphic_form && type_level(solver, &def.ty) > level
}

/// Emission context for Cambra's inference algorithm (Pass 1).
///
/// The solver works directly on [`Type`]: each node's inferred type is written
/// into the AST during emission and resolved in place during coalesce — there
/// is no side table.
pub(super) struct InferCtx {
    /// The run's solver: everything recorded on the variables this context mints.
    pub(super) solver: Solver,
    reemission: Reemission,
    /// The program's trait instances, from which every obligation emission mints takes
    /// its candidates.
    pub(super) instances: Rc<InstanceTable>,
    /// The function bodies under emission, innermost last, above the module's top level
    /// (`src/ccl/design/type-inference.md`, "Capability variables").
    capability_frames: Vec<CapabilityFrame>,
    /// The nodes under emission, innermost last: each one's capability variable, which its
    /// `capabilities` slot holds until coalesce resolves it.
    node_capabilities: Vec<NodeCapabilities>,
    /// The capability variable of the tree's root, once it has been emitted.
    root_capabilities: Option<Rc<CapabilityVar>>,
    /// How many refinement predicates of written types are under emission
    /// ([`Typing::in_type_predicate`]).
    written_type_predicates: u32,
    /// Local definitions enclosing a predicate being checked in an instantiated type.
    predicate_lets: Vec<crate::ccl::ty::TypeLet>,
    /// Whether the next node to enter emission is the root of a written type's refinement
    /// predicate.
    predicate_root_next: bool,
    /// Each mutable variable and feed emission has bound, keyed by its binder: what a read, a
    /// write or a written clause naming it records. Read only while the binder's own code is
    /// emitted; which capability variables a capability reaches is decided by their telescopes
    /// ([`CapabilityVar::in_scope`]).
    places: HashMap<Name, PlaceBinding>,
    /// Each statement emitted, with the variable collecting what it causes and the one of
    /// the body it stands in.
    capability_statements: Vec<(NodeId, Rc<CapabilityVar>, Option<CapabilityVarId>)>,
    /// Each `for` loop emitted, for [`InferCtx::check_loop_orders`]: its node, the variable
    /// collecting what its body causes, the mutable variables the body declares, and whether
    /// its iterations interacted when its body was emitted.
    effect_loops: Vec<EffectLoop>,
    /// Each ordered loop's source, for [`InferCtx::order_keyed_loops`].
    ordered_loops: Vec<OrderedLoop>,
    /// The transaction blocks emitted and their body capabilities.
    capability_transactions: Vec<TransactionBody>,
    /// How many of the run's failed relations have been taken as errors, and the nodes and the
    /// pairs of disagreeing items reported ([`Self::take_relation_failures`]).
    relations_taken: usize,
    relation_nodes: HashSet<NodeId>,
    relation_pairs: HashSet<(NodeId, NodeId)>,
    /// Each `try` emitted, innermost first: a `try` is recorded once its body is emitted.
    capability_tries: Vec<TryFrame>,
    /// Each `raise`'s node and the type of what it raises, which must be one the compiler carries
    /// as an exception ([`InferCtx::uncompiled_exceptions`]).
    effect_raises: Vec<(NodeId, Type)>,
    /// What lowering marks each marked node as: an expression statement, which an inert one
    /// is refused among; a sink binding, whose contributions cause `AffectWorld`; or a call's or a proven
    /// lookup's application, which decides the kind of the function it applies
    /// ([`Typing::kind_by_use`]).
    pub(super) marks: Rc<HashMap<NodeId, crate::ccl::lower::Mark>>,
    /// The copies of read selections the `let`s in scope bind, and the operands whose selections
    /// the nodes under emission take ([`super::selection`]).
    pub(super) selector: crate::ccl::mut_read::selections::Selector<super::selection::Selection>,
    /// The selection the rule of the node under emission began, at a read's mention.
    pub(super) selection: Option<super::selection::Selection>,

    /// Each public member of the module, with its type and its `let`.
    capability_public: Vec<(Name, Type, NodeId)>,
    /// Each generalized `def` whose `requires` clause is an upper bound: its type, the level
    /// it generalized at, the trait requirements it writes, where its clauses are written,
    /// and its node ([`InferCtx::requirements_beyond_clauses`]).
    bounded_requires: Vec<BoundedRequires>,
    /// Lexical scope: name → [`Binding`] for in-scope variables and let-bound
    /// names. Lambda params and `Case`/`Loop` binders bind monomorphically; a
    /// polymorphic `let` additionally stashes its typed definition subtree so
    /// each use site can splice a freshened, use-specialized copy (see
    /// `scoped_let` and the `Var` arm of `emit_node`).
    pub(super) scopes: ScopeStack<Name, Binding>,
    /// Externally-registered data sources (set by
    /// `TypeInferenceContext::register_source_type`).
    pub(super) sources: Rc<HashMap<String, Type>>,
    /// Constraint cycle cache, shared across one full inference pass.
    cache: ConstrainCache<'static>,
    /// Calls can share a clause family when its indices have the same domains.
    /// Each call supplies its own arguments to the family.
    shared_call_capabilities:
        HashMap<(crate::ccl::InferVarId, Option<usize>, Type), Rc<CapabilityVar>>,
    join_sites: Vec<JoinSite>,
    join_operands: HashMap<crate::ccl::InferVarId, Option<Vec<Type>>>,
    non_returning_types: HashSet<crate::ccl::InferVarId>,
    /// Operator/projection scheme registry.
    pub(super) schemes: Rc<OperatorSchemes>,
    /// Current polymorphism level. Bumped while emitting a `let` RHS (see
    /// `in_let_rhs`) so RHS-local variables are minted deeper than the
    /// defining scope and become generalizable at the binding site.
    pub(super) level: Level,
    pred_memo: TermMemo,
    place_reads: HashMap<crate::ccl::InferVarId, Type>,
    /// One predicate `Rc` per distinct literal *value*, for the singleton
    /// refinements `emit_node` stamps on `Lit` nodes.
    ///
    /// Without this every literal *occurrence* mints its own `{Int | __elem == 5}`,
    /// so a program's literals become a large family of structurally-equal but
    /// `Rc`-distinct predicates — exactly the shape that defeats planning's
    /// `Rc`-keyed compile memo and makes it compile one trivial predicate once per
    /// occurrence. Interning at birth is the cheapest place to prevent it: the
    /// term is ground (see [`singleton_predicate`](super::singleton_predicate)), so
    /// sharing it carries none of the context-dependence that makes sharing
    /// delicate elsewhere.
    lit_singletons: HashMap<Lit, Rc<crate::ccl::ty::HeldTerm>>,
    /// The node whose typing rule is currently running, maintained by the
    /// [`emit_node`](super::emit::emit_node) wrapper: set on entry and restored
    /// on exit, error path included. Read only through
    /// [`Typing::current_node`](super::typing::Typing::current_node), to stamp an
    /// error being raised — never after the walk unwinds, so it always names the
    /// node under emission and nothing else. Provenance metadata for
    /// diagnostics; it never influences inference.
    ///
    /// Not an `Option`: it is **seeded with the tree's root id** at construction,
    /// so a rule always has a node to blame. Nothing can raise before the root
    /// frame opens (the walk's first act is to enter it), but if the code ever
    /// grew such a path, the root is a truthful blame rather than an absent one —
    /// which is what lets `LocatedInferError` require a node instead of carrying
    /// an `Option` that every consumer must then interpret.
    current_node_id: NodeId,
    /// The variable each [`Type::SharedHole`] id normalizes to, so every
    /// occurrence of one id resolves to the *same* variable — which is the whole
    /// content of the marker (see [`Type::SharedHole`]).
    ///
    /// **First occurrence fixes the level.** Ids are minted per lowered construct
    /// and every occurrence of one id sits in the same expression, so the level is
    /// the same at each — but nothing here enforces that, and a future desugaring
    /// that shared an id across a `let` RHS boundary would silently take the first
    /// level it saw.
    shared_holes: HashMap<u32, Type>,
    /// The variable each [`Type::Undetermined`] reaching this run stands for
    /// ([`Self::normalize_annotation`]), minted at its first occurrence.
    undetermined: RefCell<HashMap<crate::ccl::InferVarId, Type>>,
    parameters: ParameterScope,
    /// Each instance's associated effect types, by the instance's parameter for each: what
    /// its functions cause beyond what their signatures list (`docs/chl-spec.md`, "Effects
    /// in traits"). Minted on first reference, at the top level, so every use of the instance
    /// shares it.
    instance_effects: Rc<RefCell<HashMap<crate::ccl::ty::TypeParamId, Rc<CapabilityVar>>>>,
    /// Each variable standing for an associated effect type at a call or a use, waiting on
    /// the obligation that decides which instance's, or which requirement's in scope, it is
    /// ([`InferCtx::settle_effect_links`]).
    effect_links: Vec<EffectLink>,
    /// Each function body's result: a function the body returns may name no variable the body
    /// binds ([`InferCtx::escaping_results`]).
    results: Vec<Returned>,
    /// What the last function body to finish declares ([`CapabilityFrame::declares`]).
    last_body_declares: Declared,
    /// Each variable a write or an append hands a value to, the value's type, the variables
    /// living as long as the target, and the write or append: a function the value holds may
    /// name no other variable
    /// ([`InferCtx::escaping_results`]).
    handed_out: Vec<HandedOut>,
    /// The generalized bindings whose schemes a module check reports, and the
    /// scheme each was bound at, written as an annotation would state it
    /// when its lexical scheme is formed.
    pub(super) reported: HashSet<Name>,
    /// The public members of the module under check, bound at its top level. A public feed
    /// is appended to by other modules, so no scope's end discharges an append to it
    /// (`docs/chl-spec.md`, "Discharging requirements and effects").
    pub(super) public: HashSet<Name>,
    pub(super) schemes_noted: super::NotedSchemes,
    /// Where the demand of the edges being drawn was stated, when it is not the node
    /// under emission: a type parameter's bound or a requirement, written in a `Poly`
    /// and checked at a use ([`Typing::with_demand_at`]).
    demand_at: Option<Origin>,
    value_at: Option<Origin>,
    /// The assumptions in scope at the current emission position: the `requires`
    /// clauses of the polymorphic annotations whose right-hand sides enclose it.
    /// Every obligation `require_trait` mints takes those about its trait
    /// (`src/ccl/design/type-parameters.md`, "Obligations under assumptions").
    pub(super) assumptions: Vec<Rc<TraitRequirement>>,
    /// Written comparisons waiting for the value parameters of this definition.
    argument_bounds: Vec<crate::ccl::ty::SubtypeRequirement>,
    /// The binders in lexical scope at the current emission position — what
    /// [`Typing::fresh`] stamps on each minted variable as its telescope.
    /// Extended and restored by `scoped` / `scoped_let` in lockstep with
    /// [`scopes`](Self::scopes).
    pub(super) telescope: Telescope,
    /// What each [opaque](crate::ccl::BindingTransparency::Opaque) binder was
    /// bound at, kept past the binder's scope.
    ///
    /// A type lifted past such a binder keeps the name (`close_let_type`), so a
    /// query about that type outside the scope needs the binder's own
    /// refinements to decide it — `{Int | __elem == a + x1}` entails
    /// `{Int | __elem >= 0}` only given `x1 >= 0`. Entries accumulate and are
    /// never removed: a uniquified name denotes one binding, so the fact it
    /// records stays true.
    opaque_binders: HashMap<Name, Type>,
    /// The facts in scope at the current emission position ([`Typing::assuming`]).
    facts: Vec<Expr>,
    /// The names whose reads are narrowed at the current emission position, each with the
    /// refinements a read adds ([`Typing::narrowing`]).
    pub(super) narrowed: Vec<(Name, Vec<Refinement>)>,
    /// The scope each generalized binding's definition stands in, which the coalesce walk's
    /// specializations of it stand in too ([`FreshenScope::Specialization`](super::solver::scheme::FreshenScope::Specialization)).
    pub(super) definition_telescopes: HashMap<Name, Telescope>,
    /// The errors emission recovered from ([`Typing::recover`]), in the order it
    /// raised them, which is source order.
    pub(super) errors: Vec<LocatedInferError>,
    /// How many uses of a poisoned binding emission has resolved
    /// ([`Self::note_use`]).
    poisoned_reads: usize,
    /// The [`DefGroup`](crate::ccl::TypedExprNode::DefGroup)s whose emission encloses the
    /// current position, innermost last.
    pub(super) groups: Vec<OpenGroup>,
    /// How many errors emission has recovered from ([`Typing::recoveries`]).
    recoveries: usize,
    /// Failure nodes, including suppressed cascades, whose statements a restart omits.
    failed_nodes: Vec<NodeId>,
    /// The innermost statement owning each emitted node, including annotation copies.
    statement_owners: HashMap<NodeId, NodeId>,
    current_statement: Option<NodeId>,
    /// How a type leaves the scope of each binder in scope ([`ScopeExit`]), read by
    /// [`Self::require_contribution`] and [`Typing::close_let_type`]: one per binder of the
    /// name, innermost last, pushed where the binder is entered and popped where its scope
    /// closes, a `let`'s at `close_let_type`.
    scope_exits: HashMap<Name, Vec<ScopeExit>>,
    /// The joined binders each `let` a contribution crossed varies with, for each such `let`
    /// whose definition reads one ([`Self::name_varying_binders`]).
    varies_with: HashMap<Name, Vec<Name>>,
    /// Each loop variable entered, with the source it ranges over and its element type
    /// ([`Typing::note_loop_source`]). A feed crossing one is keyed by the loop's position,
    /// so the variable is the source read at that position ([`Self::require_feed`]).
    loop_sources: HashMap<Name, Rc<LoopSource>>,
    /// The innermost lexical binder where each transaction block being emitted begins,
    /// outermost block first ([`Typing::in_transaction`]).
    open_transactions: Vec<Option<Name>>,
    /// The places feeding each feed channel ([`Typing::note_feed_places`]).
    feed_places: HashMap<Name, Vec<NodeId>>,
    /// Each loop variable a feed was joined over only because its channel is fed from another
    /// place as well, with that place ([`Self::require_feed`]). A coalesce error naming the
    /// variable names the place ([`Self::name_other_feed_places`]).
    fed_elsewhere: HashMap<Name, NodeId>,
    /// The method calls emission has deferred until their receivers' types are known, by
    /// the statement that encloses each, innermost last; the first holds the program's own
    /// (`src/ccl/design/nominal-types.md`, "Method calls").
    pub(super) method_calls: Vec<Vec<DeferredMethod>>,
    /// The method calls whose receivers' types selected a function of a block not emitted
    /// yet, which emission emits and instantiates
    /// ([`instantiate_selected_methods`](super::emit::instantiate_selected_methods)).
    pub(super) selected_methods: Rc<RefCell<Vec<Rc<TraitObligation>>>>,
}

/// A loop variable's source, as a feed crossing the variable reads it at the channel's key.
struct LoopSource {
    /// The loop's position, bound over its body ([`Typing::note_loop_source`]).
    position_binder: Name,
    source: Expr,
    /// The type of the source's positions, its domain.
    position: Type,
    /// The type of the variable, one of the source's values.
    item: Type,
}

/// A method call deferred until its receiver's type is known.
pub(super) struct DeferredMethod {
    /// The call's obligation, which selects the method once that type arrives.
    pub(super) obligation: Rc<TraitObligation>,
    /// The call's `Method` placeholder, which an unresolved call is blamed on.
    pub(super) node: NodeId,
}

impl DeferredMethod {
    /// Whether the call's receiver is related, through variable bounds, to a variable at or
    /// below `cutoff`: one of the enclosing scope's, which the program after the definition
    /// may still settle. A receiver only the definition's own variables reach, as an element
    /// of a member family under `forall` whose bound's holes the scheme does not carry, is
    /// settled by nothing but the definition's uses, so the call is the scheme's.
    fn receiver_reaches_below(&self, solver: &Solver, cutoff: Level) -> bool {
        let mut pending: Vec<Rc<InferVar>> = self
            .obligation
            .operands()
            .into_iter()
            .flatten()
            .filter_map(|t| match t {
                Type::Infer(v) => Some(v),
                _ => None,
            })
            .collect();
        let mut seen = HashSet::new();
        while let Some(v) = pending.pop() {
            if v.level(solver) <= cutoff {
                return true;
            }
            if !seen.insert(v.uid) {
                continue;
            }
            let bounds = v.bounds(solver);
            pending.extend(bounds.incoming_variables().iter().cloned());
            for bound in bounds.lower().iter().chain(bounds.upper().iter()) {
                if let Type::Infer(u) = &bound.ty {
                    pending.push(Rc::clone(u));
                }
            }
        }
        false
    }

    /// The error for a call whose receiver's type never arrived.
    pub(super) fn unresolved(&self) -> LocatedInferError {
        LocatedInferError::new(
            InferError::UnresolvedMethod {
                method: self.obligation.trait_.name().to_string(),
                receiver: None,
            },
            self.node,
        )
    }
}

/// A [`DefGroup`](crate::ccl::TypedExprNode::DefGroup) under emission: what its members are
/// emitted at, wherever a reference first needs one (`src/ccl/design/nominal-types.md`,
/// "Associated functions").
/// What a module's public functions do to the variables of its top level
/// ([`InferCtx::exported_capabilities`]).
#[derive(Default)]
pub(super) struct ExportedCapabilities {
    /// A public function naming an induction variable, with its `let` and the capability.
    pub(super) escaping: Vec<(NodeId, Name, LocatedCapability)>,
    /// An append to a private feed, which the top level then causes too.
    pub(super) appends: Vec<LocatedCapability>,
}

/// A function body, or the module's top level, under emission.
struct CapabilityFrame {
    /// The scope the function stands in, outside its parameters: what outlives a call of it.
    /// The module's top level stands in the root scope, which binds only run-owned variables
    /// ([`InferCtx::enter_run_owned`]).
    outer: Telescope,
    /// Ordering conditions the function's bounded `requires` clause states.
    ordering: Vec<Rc<OrderableIfRequiredBy>>,
    /// What the body declares that a top names: a function whose type holds a top holding
    /// writes or reads names every mutable variable, and one holding appends every feed, so it
    /// leaves no body declaring one ([`InferCtx::escaping_results`]). The top level's is what
    /// a public member leaves ([`InferCtx::exported_capabilities`]).
    declares: Declared,
}

/// Where emission bound a mutable variable or a feed ([`InferCtx::places`]).
#[derive(Debug, Clone)]
struct PlaceBinding {
    /// A root cell, or a parameter passed one: reading or writing it
    /// requires `Transaction`, and its capabilities are `ReadCell` and `WriteCell`.
    transaction_domain: Option<Type>,
    /// A feed, which a clause names in `Append(f)`; every other binder here is a mutable
    /// variable.
    feed: bool,
    /// A feed bound to a sink, whose contributions cause `AffectWorld` rather than `Append`
    /// (`docs/chl-spec.md`, "Output outside the program").
    sink: bool,
    /// The variables that live as long as it does: a value it holds may name no other
    /// ([`InferCtx::escaping_results`]). For a declared variable, the scope inside its binder; for
    /// a parameter, the scope its function stands in; for a run-owned one, the root scope.
    outlived_by: Telescope,
}

/// How what a node's children require and cause reaches the node's own capabilities.
#[derive(Clone, PartialEq, Eq)]
enum Inflow {
    /// All of it: what a child does, evaluating the node does.
    All,
    /// All but `Transaction`, which a `with begin():` block supplies to its body.
    DischargesTransaction(Requirement),
    /// None of it: making a function does nothing, and what its body does is latent in the
    /// function's type, which the body's variable flows into ([`Typing::function_body`]).
    Closed,
}

impl Inflow {
    fn of(node: &TypedExprNode) -> Inflow {
        match node {
            TypedExprNode::Lambda { .. } => Inflow::Closed,
            TypedExprNode::Begin { domain, .. } => {
                Inflow::DischargesTransaction(Requirement::transaction_of_domain(domain))
            }
            _ => Inflow::All,
        }
    }
}

/// A node under emission: its capability variables, how its children's capabilities reach it,
/// and, for a lambda, its body's variable.
struct NodeCapabilities {
    vars: NodeCapabilityVars,
    inflow: Inflow,
    body: Option<Rc<CapabilityVar>>,
    /// For a lambda, the variables of its parameters' refinement predicates, which reach the
    /// function's type beside its body's ([`Typing::function_body`]).
    predicates: Vec<Rc<CapabilityVar>>,
    /// The node, when it is the root of a written type's refinement predicate: what the
    /// predicate requires is required wherever the type stands, and it causes nothing.
    predicate: Option<NodeId>,
    /// The node a capability crossing into the parent's variable entered at, where it is not
    /// this one's own: a statement's, or a `with begin():` block's.
    at: Option<NodeId>,
    /// Whether it is a `with begin():` block's body.
    transaction: bool,
    /// The exceptions a `try` catches, for a `try`'s body: they do not reach the `try`.
    catches: Option<Rc<crate::ccl::capabilities::Catch>>,
}

/// A node's capability variables: `Pending` until the first time anything flows into the node,
/// then `Minted` together ([`NodeCapabilityVars::mint`]). A node that leaves emission pending
/// holds the empty set, which is what its variables would resolve to.
enum NodeCapabilityVars {
    /// Nothing has flowed into the node: the level and telescope its variables take.
    Pending { level: Level, telescope: Telescope },
    /// `var` collects what evaluating the node requires and causes, and `own` what the node does
    /// of its own, which `var` holds besides what its children do.
    Minted {
        var: Rc<CapabilityVar>,
        own: Rc<CapabilityVar>,
    },
}

impl NodeCapabilityVars {
    /// The node's variable, once something has flowed into the node.
    fn var(&self) -> Option<&Rc<CapabilityVar>> {
        match self {
            NodeCapabilityVars::Pending { .. } => None,
            NodeCapabilityVars::Minted { var, .. } => Some(var),
        }
    }

    /// The node's variable and its own, minted at the node's level and telescope the first time
    /// anything flows into the node: a capability it records, an edge a call or a collection
    /// draws into it, or a child holding a variable. Its own variable flows into its variable.
    fn mint(&mut self, solver: &mut Solver) -> (Rc<CapabilityVar>, Rc<CapabilityVar>) {
        match self {
            NodeCapabilityVars::Minted { var, own } => (Rc::clone(var), Rc::clone(own)),
            NodeCapabilityVars::Pending { level, telescope } => {
                let var = CapabilityVar::fresh(solver, *level, telescope);
                let own = CapabilityVar::fresh(solver, *level, telescope);
                var.flows_from(solver, &own, Filter::default());
                *self = NodeCapabilityVars::Minted {
                    var: Rc::clone(&var),
                    own: Rc::clone(&own),
                };
                (var, own)
            }
        }
    }
}

/// A `for` loop emitted ([`InferCtx::effect_loops`]).
struct EffectLoop {
    node: NodeId,
    var: Rc<CapabilityVar>,
    declared: HashSet<Name>,
    ordered: bool,
}

/// An ordered loop's source: the loop, the source's node, its type and its positions' type.
struct OrderedLoop {
    node: NodeId,
    source: NodeId,
    iter: Type,
    positions: Type,
}

/// Whether what `var` collects, a loop body's capabilities, makes its iterations interact: a write
/// to an induction variable not among `declared`, the ones the body declares, outlives the
/// iteration, and so does an exception, which a `try` in the body would have stopped before it
/// reached `var` (`docs/chl-spec.md`, "Ordered loops"). `WriteCell(x)` orders nothing:
/// the run's transactions commit in commit order, whatever position the iteration has.
fn iterations_interact(
    solver: &mut Solver,
    var: &Rc<CapabilityVar>,
    declared: &HashSet<Name>,
) -> bool {
    interacting(solver, var, declared).is_some()
}

/// What an unordered loop's refusal says of a source whose positions are keys of type `key`.
fn keys_detail(solver: &mut Solver, key: &Type) -> String {
    let key = crate::ccl::ccl_utils::strip_refinements_in(solver, key);
    format!(
        "keys of type `{}`, which have no order",
        crate::ccl::chl_print::chl_type_in_run(solver, &key)
    )
}

/// What an unordered loop's refusal says of a source whose positions have type `positions`,
/// as emission required `Orderable` of them: a concatenation's are a variant of its parts'.
pub(super) fn positions_detail(solver: &mut Solver, positions: &Type) -> String {
    match positions.lets_distributed().peel_refinements() {
        Type::Variant(..) => {
            "the positions of a concatenation, which puts neither part first".to_string()
        }
        other => {
            let ty = crate::ccl::ccl_utils::strip_refinements_in(solver, other);
            format!(
                "positions of type `{}`, which have no order",
                crate::ccl::chl_print::chl_type_in_run(solver, &ty)
            )
        }
    }
}

/// Read the possible keys of a collection under the witnesses its type binds.
fn with_collection_key_types<R>(collection: &Type, f: impl FnOnce(&[Type]) -> R) -> Option<R> {
    use crate::ccl::ty::{FunKind, WitnessContext};

    let collection = collection.lets_distributed();
    let Type::Fun {
        fun_kind: kind @ FunKind::Data(_),
        domain,
        ..
    } = collection.peel_refinements()
    else {
        return None;
    };
    let witnesses = WitnessContext::default().extended(kind.witnesses());
    let keys = super::solver::traits::comparison_key_types(domain, &witnesses)?;
    Some(f(&keys))
}

/// The types that must be orderable. A quantified operand reads its positions at
/// each value of its binders, and a projected key may carry several candidates.
fn ordering_key_types(
    solver: &mut Solver,
    positions: &Type,
    telescope: &mut Telescope,
) -> Option<Vec<Type>> {
    let positions = match positions {
        Type::Family { binders, body } => {
            for (name, _) in binders {
                if let Some(name) = name {
                    *telescope = telescope.extended(name.clone());
                }
            }
            crate::ccl::subst::opened_family_body(solver, binders, body, crate::ccl::Ids::Fresh)
                .unwrap_or_else(|| (**body).clone())
        }
        other => other.clone(),
    };
    // The family can expose an inference variable only after applying
    // its binders. Read it in that scope, as for an unquantified domain.
    let positions = if matches!(positions.former(), Type::Infer(_)) {
        super::solve::resolve_var_type(solver, &positions).ok()?
    } else {
        positions
    };
    let keys = match positions.peel_refinements() {
        Type::CollectionProjection(p) if p.part == crate::ccl::ty::CollectionPart::Keys => {
            let ty = super::solve::resolve_var_type(solver, &p.term.ty)
                .unwrap_or_else(|_| p.term.ty.clone());
            with_collection_key_types(&ty, <[Type]>::to_vec)?
        }
        _ => super::solver::traits::comparison_key_types(&positions, &Default::default())?
            .into_owned(),
    };
    resolved_ordering_keys(keys)
}

/// A function or variant cannot offer an order, even while positions
/// inside it are unresolved. The comparison can already reject its shape.
fn resolved_ordering_keys(keys: Vec<Type>) -> Option<Vec<Type>> {
    use super::solver::traits::{Offered, offered};

    keys.iter()
        .all(|key| {
            matches!(offered(key.former()), Offered::NotABase)
                || !key.holds_type(&|ty| {
                    matches!(
                        ty,
                        Type::Infer(_)
                            | Type::Hole
                            | Type::SharedHole(_)
                            | Type::WitnessRef(_)
                            | Type::CollectionProjection(_)
                    )
                })
        })
        .then_some(keys)
}

/// The capability that makes a loop's iterations interact, as [`iterations_interact`] reads it.
fn interacting(
    solver: &mut Solver,
    var: &Rc<CapabilityVar>,
    declared: &HashSet<Name>,
) -> Option<LocatedCapability> {
    // A write to a variable the iteration declares stays in it. `Effect` and `Write(*)` hold a
    // write to every variable, the accumulators outside the loop's too.
    var.resolved(solver).into_iter().find(|l| match &l.item {
        Capability::Causes(Effect::Write(x)) => !declared.contains(&x.root),
        // `Effect` and `Write(*)` hold a write to every variable, the accumulators outside the
        // loop's too, and `Raise(*)` an exception of every type.
        item => item.orders_a_loop(solver),
    })
}

/// A `try` emitted, for [`InferCtx::settle_catches`]: the variable collecting what its body
/// causes, and the type and position of each clause.
struct TryFrame {
    var: Rc<CapabilityVar>,
    catch: Rc<crate::ccl::capabilities::Catch>,
}

struct TransactionBody {
    node: NodeId,
    var: Rc<CapabilityVar>,
    valued: bool,
}

/// The capabilities of every function nested in `ty`, including functions reached through
/// inference variables' lower bounds, and not a collection's own. Scope checks read the whole value a scope hands outward.
fn type_capabilities(solver: &mut Solver, ty: &Type) -> Vec<LocatedCapability> {
    fn collect(
        solver: &mut Solver,
        ty: &Type,
        seen: &mut HashSet<*const InferVar>,
        out: &mut Vec<LocatedCapability>,
    ) {
        if let Type::Infer(v) = ty.peel_refinements() {
            if seen.insert(Rc::as_ptr(v)) {
                // A mirror's values reached `v` along the edge's near end.
                let lowers: Vec<Type> = v
                    .bounds(solver)
                    .lower()
                    .iter()
                    .map(|b| b.ty.clone())
                    .collect();
                for lower in lowers {
                    collect(solver, &lower, seen, out);
                }
            }
            return;
        }
        // A collection runs where it is built, so what it does is its builder's, done there: only
        // a function's capabilities are latent in its type. The functions a collection holds
        // are still read.
        if let Type::Fun {
            capabilities,
            fun_kind,
            ..
        } = ty
            && !fun_kind.resolved_in(solver).is_data()
        {
            out.extend(match capabilities.repr() {
                Repr::Var(v) | Repr::Split { provided: v, .. } => {
                    v.resolved(solver).into_iter().collect()
                }
                _ => Capabilities::capabilities_of(solver, capabilities),
            });
        }
        ty.walk_children(|child| collect(solver, child, seen, out));
    }
    let mut out = Vec::new();
    collect(solver, ty, &mut HashSet::new(), &mut out);
    out.sort();
    out.dedup();
    out
}

/// A variable standing for an associated effect type, `Writes`, at a call of a trait's
/// function or a use of a definition requiring the trait: it holds what the instance the
/// obligation selects does, or the requirement in scope that answers it.
struct EffectLink {
    obligation: Rc<TraitObligation>,
    /// The trait's parameter for the associated effect type.
    assoc: crate::ccl::ty::TypeParamId,
    target: Rc<CapabilityVar>,
}

/// A function body's result ([`InferCtx::escaping_results`]): its type, the scope the function
/// stands in, the function's lambda, the value it returns, and what the body declares.
struct Returned {
    ty: Type,
    outlived_by: Telescope,
    function: NodeId,
    returned: NodeId,
    declares: Declared,
}

/// A generalized `def` whose `requires` clause is an upper bound, which no trait requirement
/// inference adds may exceed (`docs/chl-spec.md`, "Writing requirements and effects").
struct BoundedRequires {
    ty: Type,
    level: Level,
    at: chl_parser::ast::Span,
    node: NodeId,
}

/// What a scope declares that a top names: a mutable variable, other than a transactional one,
/// and a feed.
#[derive(Debug, Clone, Copy, Default)]
struct Declared {
    variable: bool,
    feed: bool,
}

impl Declared {
    /// Whether `top` names something declared: it holds writes or reads and a mutable variable
    /// is declared, or appends and a feed is.
    fn named_by(self, solver: &mut Solver, top: &Every) -> bool {
        (self.variable && top.names_mutable_variables(solver))
            || (self.feed && top.names_feeds(solver))
    }
}

/// A variable a write or an append hands a value to ([`InferCtx::handed_out`]).
struct HandedOut {
    target: Name,
    ty: Type,
    /// The variables living as long as the target ([`PlaceBinding::outlived_by`]).
    outlived_by: Telescope,
    appends: bool,
    node: NodeId,
    /// What the body handing it out declares ([`CapabilityFrame::declares`]).
    declares: Declared,
}

pub(super) struct OpenGroup {
    /// The scope the group's members are bound in.
    pub(super) depth: usize,
    /// How many effect frames were open where the group stands.
    capability_frames: usize,
    /// How many nodes were under emission where the group stands.
    node_capabilities: usize,
    /// The emission position the group stands at: its level, its telescope, which has every
    /// member's name entered, the `Poly` parameters open there, and its assumptions.
    level: Level,
    telescope: Telescope,
    opened_params: usize,
    assumptions: Vec<Rc<TraitRequirement>>,
    /// The members, in source order.
    pub(super) members: Vec<GroupMember>,
    /// The members under emission, outermost first: a reference to one is a cycle.
    pub(super) in_progress: Vec<usize>,
    /// The members emitted, in the order their emission finished, which is the order of the
    /// `Let`s the group becomes.
    pub(super) done: Vec<usize>,
}

/// One member of an [`OpenGroup`].
pub(super) struct GroupMember {
    pub(super) binding: TypedBinding,
    /// The definition, `None` while it is under emission.
    pub(super) def: Option<Expr>,
}

/// How a type leaves a binder's scope: a contribution crossing the binder after its target
/// ([`InferCtx::require_contribution`]), and a `let` body's type lifted past its binding
/// ([`Typing::close_let_type`]). Recorded for every binder emission enters.
#[derive(Clone)]
enum ScopeExit {
    /// A transparent `let` whose definition typed: the definition is discharged.
    Discharge(Rc<LexicalDefinition>),
    /// One value over the scope, so the type keeps the name:
    ///
    /// - an opaque `let`, which carries no definiens, and whose meaning, the type it is bound
    ///   at, outlives the scope ([`InferCtx::opaque_binders`]);
    /// - a mutable variable's binder, and a `let` of a `:=` definiens: a mutable variable is
    ///   a history, the join over its seed and every write, so the definiens denotes no value
    ///   to substitute into a type, and both are erased before any consumer of the type runs;
    /// - a `let` whose definition did not type, or is poisoned ([`LetScheme::Poisoned`]):
    ///   the program is already rejected.
    Keep,
    /// A binder taking a value per iteration or call: a lambda's parameter, a loop's or a
    /// pattern's binder, a `letrec` group member, or a chain's intermediate. The type is
    /// joined over every value.
    Join,
}

/// The environment a solver query runs in: the lexical scope at the query,
/// plus every opaque binder recorded so far.
///
/// Both halves answer one question — what is known about a name a predicate
/// reads — and the scope stack answers it only while the binder is open, which
/// is not where an opaque binder's uses are decided. Built per query from
/// [`InferCtx`]'s two fields, so the borrow stays disjoint from the constraint
/// cache the same call mutates.
pub(super) struct SolverScope<'a> {
    scopes: &'a ScopeStack<Name, Binding>,
    opaque_binders: &'a HashMap<Name, Type>,
    /// What each transparent binder is defined as, read while it is in scope
    /// ([`defined_as`](crate::ccl::infer::solver::smt::defined_as)).
    scope_exits: &'a HashMap<Name, Vec<ScopeExit>>,
    /// The facts in scope at the query ([`Typing::assuming`]).
    facts: &'a [Expr],
}

impl ScopeEnv for SolverScope<'_> {
    fn binder_type(&self, solver: &mut Solver, name: &Name) -> Option<Type> {
        if let Some(ty) = self.scopes.binder_type(solver, name) {
            return Some(
                match self.scope_exits.get(name).and_then(|exits| exits.last()) {
                    Some(ScopeExit::Discharge(definition)) => {
                        crate::ccl::infer::solver::smt::defined_as(solver, ty, definition.held())
                    }
                    _ => ty,
                },
            );
        }
        self.opaque_binders
            .get(name)
            .and_then(|ty| value_type(solver, ty))
    }
    fn facts(&self) -> Vec<Expr> {
        self.facts.iter().map(Expr::clone_preserving_ids).collect()
    }
    fn is_skip_smt(&self) -> bool {
        false
    }
}

/// A written predicate whose recorded capabilities already exceed its purity bound.
pub(super) fn impure_annotation(solver: &mut Solver, ty: &Type) -> Option<LocatedInferError> {
    let mut impure = None;
    crate::ccl::ccl_utils::walk_refined_predicates(ty, &mut HashSet::new(), &mut |expr, _| {
        if impure.is_none()
            && let Repr::Var(var) = expr.capabilities.repr()
            && let Some(upper) = var
                .uppers(solver)
                .into_iter()
                .find(|upper| matches!(upper.blame, Blame::Predicate(_)))
            && let Some(cause) = var
                .resolved_causes(solver)
                .into_iter()
                .find(|cause| !upper.admits(solver, &cause.item))
        {
            let Blame::Predicate(site) = upper.blame else {
                unreachable!()
            };
            impure = Some(LocatedInferError::new(
                InferError::PredicateCauses {
                    item: cause.item.rendered(solver),
                },
                cause.at.unwrap_or(site),
            ));
        }
    });
    impure
}

impl InferCtx {
    /// Open the type parameters `params` of a module checked on its own, in
    /// declaration order, for the whole check (`docs/modules.md`, "Checking a
    /// module on its own"). An opaque one is an opened parameter, its bound
    /// normalized with the ones before it open. One with no kind written is a
    /// variable at the module's level, which its uses bound. Returns each such
    /// variable with its parameter, which a contract writes it as.
    pub(super) fn open_module_params(
        &mut self,
        params: &[super::ModuleCheckParam],
    ) -> Result<super::OpenedVars, LocatedInferError> {
        let mut variables = super::OpenedVars::new();
        for p in params {
            let opened = match p {
                super::ModuleCheckParam::Inferred(param) => {
                    let var = InferVar::fresh_in(&mut self.solver, self.level, &self.telescope);
                    variables.insert(var.uid, Rc::clone(param));
                    Type::Infer(var)
                }
                super::ModuleCheckParam::Opaque { param, bound } => {
                    let bound = match bound {
                        Some(bound) => {
                            let mut bound = bound.clone();
                            self.type_annotation_predicates(&mut bound)?;
                            Some(self.normalize_annotation(&bound))
                        }
                        None => None,
                    };
                    Type::Param(crate::ccl::ty::TypeParam::opened(
                        param.spelling.clone(),
                        self.level,
                        bound,
                        None,
                    ))
                }
            };
            self.parameters
                .enter(p.param().id, ParameterValue::of_type(opened));
        }
        Ok(variables)
    }

    /// `root` seeds [`current_node_id`](Self::current_node_id) so the context is
    /// never in a state where an error has no node to blame.
    pub(super) fn new(mut solver: Solver, sources: HashMap<String, Type>, root: NodeId) -> Self {
        let schemes = Rc::new(OperatorSchemes::new(&mut solver));
        Self::with_schemes(solver, Rc::new(sources), root, schemes)
    }

    fn with_schemes(
        solver: Solver,
        sources: Rc<HashMap<String, Type>>,
        root: NodeId,
        schemes: Rc<OperatorSchemes>,
    ) -> Self {
        let telescope = Telescope::empty();
        Self {
            solver,
            reemission: Reemission::new(),
            scopes: ScopeStack::default(),
            sources,
            cache: ConstrainCache::for_emission(),
            shared_call_capabilities: HashMap::new(),
            join_sites: Vec::new(),
            join_operands: HashMap::new(),
            non_returning_types: HashSet::new(),
            schemes,
            level: 0,
            pred_memo: Default::default(),
            lit_singletons: HashMap::new(),
            current_node_id: root,
            shared_holes: HashMap::new(),
            undetermined: RefCell::new(HashMap::new()),
            parameters: ParameterScope::default(),
            instance_effects: Default::default(),
            effect_links: Vec::new(),
            results: Vec::new(),
            last_body_declares: Declared::default(),
            handed_out: Vec::new(),
            reported: HashSet::new(),
            public: HashSet::new(),
            schemes_noted: Vec::new(),
            demand_at: None,
            value_at: None,
            assumptions: Vec::new(),
            argument_bounds: Vec::new(),
            capability_frames: vec![CapabilityFrame {
                outer: telescope.clone(),
                ordering: Vec::new(),
                declares: Declared::default(),
            }],
            telescope,
            opaque_binders: HashMap::new(),
            facts: Vec::new(),
            narrowed: Vec::new(),
            definition_telescopes: HashMap::new(),
            scope_exits: HashMap::new(),
            varies_with: HashMap::new(),
            loop_sources: HashMap::new(),
            open_transactions: Vec::new(),
            feed_places: HashMap::new(),
            fed_elsewhere: HashMap::new(),
            errors: Vec::new(),
            poisoned_reads: 0,
            instances: Rc::default(),
            groups: Vec::new(),
            recoveries: 0,
            failed_nodes: Vec::new(),
            statement_owners: HashMap::new(),
            current_statement: None,
            method_calls: vec![Vec::new()],
            selected_methods: Rc::default(),
            place_reads: HashMap::new(),
            node_capabilities: Vec::new(),
            root_capabilities: None,
            written_type_predicates: 0,
            predicate_lets: Vec::new(),
            predicate_root_next: false,
            places: HashMap::new(),
            capability_statements: Vec::new(),
            effect_loops: Vec::new(),
            ordered_loops: Vec::new(),
            capability_transactions: Vec::new(),
            relations_taken: 0,
            relation_nodes: HashSet::new(),
            relation_pairs: HashSet::new(),
            capability_tries: Vec::new(),
            effect_raises: Vec::new(),
            marks: Rc::default(),
            selector: Default::default(),
            selection: None,
            capability_public: Vec::new(),
            bounded_requires: Vec::new(),
        }
    }

    /// What the module's top level requires and causes, less what its scopes discharge
    /// (`docs/chl-spec.md`, "Shareable modules").
    pub(super) fn top_level_capabilities(&mut self) -> Vec<LocatedCapability> {
        // A root nothing reached holds no variable, and the top level does nothing.
        let Some(root) = self.root_capabilities.as_ref() else {
            return Vec::new();
        };
        // What names a variable the top level binds stops at the root, which stands outside
        // every top-level binder: what crossed an edge into it already has, and what it records
        // itself is kept to the variables it binds.
        root.resolved(&mut self.solver)
            .into_iter()
            .filter(|c| root.in_scope(&c.item))
            .collect()
    }

    /// An error at each `raise` whose value's type, once emission has resolved it, holds a
    /// function the compiler does not carry as an exception yet
    /// ([`crate::ccl::capabilities::uncompiled_exception_part`]).
    pub(super) fn uncompiled_exceptions(&mut self) -> Vec<LocatedInferError> {
        self.effect_raises
            .iter()
            .filter_map(|(site, ty)| Self::uncompiled_exception(&mut self.solver, *site, ty))
            .collect()
    }

    fn uncompiled_exception(
        solver: &mut Solver,
        site: NodeId,
        ty: &Type,
    ) -> Option<LocatedInferError> {
        let ty = crate::ccl::infer::solve::resolve_var_type(solver, ty).ok()?;
        crate::ccl::capabilities::uncompiled_exception_part(&ty)?;
        Some(LocatedInferError::new(
            InferError::ExceptionHoldsAFunction {
                ty: crate::ccl::chl_print::chl_type_in_run(solver, &ty),
            },
            site,
        ))
    }

    /// Answer an error at each `try` clause that catches none of the exceptions its body
    /// raises (`docs/chl-spec.md`, "Exceptions"), once emission has resolved their types.
    ///
    /// A `try` catches by type ([`crate::ccl::capabilities::Catch`]): an exception goes to the first
    /// clause whose type does not exclude its own, which must cover it
    /// ([`crate::ccl::capabilities::partly_caught`] reports one that does not). A clause names a
    /// type an exception may have. A resolution of a capability variable computed while a type was
    /// still open is stale, so this marks the types settled before anything reads the capabilities
    /// a `try` stops. The `try`s are taken innermost first, because what reaches an outer one's
    /// body is what its inner ones let through.
    pub(super) fn settle_catches(
        &mut self,
        validation: EmissionValidation,
    ) -> Vec<LocatedInferError> {
        crate::ccl::capabilities::capability_types_settled(&mut self.solver);
        let mut errors = Vec::new();
        for t in &self.capability_tries {
            let clauses = t.catch.resolved_clauses(&mut self.solver);
            // A clause catches a type the compiler carries as an exception.
            let uncompiled: Vec<&Type> = clauses
                .iter()
                .filter(|c| crate::ccl::capabilities::uncompiled_exception_part(c).is_some())
                .collect();
            for c in &uncompiled {
                errors.push(LocatedInferError::new(
                    InferError::ExceptionHoldsAFunction {
                        ty: crate::ccl::chl_print::chl_type_in_run(&mut self.solver, c),
                    },
                    t.catch.node,
                ));
            }
            if !uncompiled.is_empty() {
                continue;
            }
            // `Effect` and `Raise(*)` raise every type, so each clause would take part of one
            // (`docs/chl-spec.md`, "Exceptions").
            let raises_anything =
                t.var
                    .resolved(&mut self.solver)
                    .into_iter()
                    .find_map(|c| match c.item {
                        Capability::Every(every) if every.raises_anything(&mut self.solver) => {
                            Some(every)
                        }
                        _ => None,
                    });
            if let Some(top) = raises_anything {
                errors.push(LocatedInferError::new(
                    InferError::ExceptAroundEveryRaise {
                        clause: crate::ccl::chl_print::chl_type_in_run(
                            &mut self.solver,
                            &clauses[0],
                        ),
                        top: Capability::Every(top).rendered(&mut self.solver),
                        variable: false,
                    },
                    t.catch.node,
                ));
                continue;
            }
            // A clause that the generic definition can reach need not be reached at
            // every use. Instance validation checks the exceptions that actually reach
            // the clause (including partial catches), not whether any reaches it.
            if validation == EmissionValidation::Specialization {
                continue;
            }
            let mut hits = vec![0usize; clauses.len()];
            for capability in t.var.resolved(&mut self.solver) {
                let Capability::Causes(Effect::Raise(raised)) = &capability.item else {
                    continue;
                };
                // A type still holding a variable generalizes into a type parameter, which
                // reaches every clause (`covers`).
                let Some(ty) = raised.decided_type(&mut self.solver) else {
                    continue;
                };
                use crate::ccl::capabilities::Sent;
                if let Sent::To(i) | Sent::Partly(i) =
                    crate::ccl::capabilities::sent(&mut self.solver, &clauses, &ty)
                {
                    hits[i] += 1;
                }
            }
            // A clause variable whose bound holds `Raise(*)`, `E <: Effect`, may raise every type
            // at a use, so a clause the stated exceptions leave idle is one it would take part
            // of: the writer states what the call raises beside it.
            let mut has_catch_bound = false;
            let raising_variable = t
                .var
                .resolved(&mut self.solver)
                .into_iter()
                .find(|c| match &c.item {
                    Capability::Param(p) => {
                        if crate::ccl::capabilities::assumes_catchable(
                            &mut self.solver,
                            p,
                            &clauses,
                        ) {
                            has_catch_bound = true;
                            return false;
                        }
                        p.raises_anything(&mut self.solver)
                    }
                    _ => false,
                });
            for (catches, _) in clauses.iter().zip(&hits).filter(|(_, n)| **n == 0) {
                let raised = crate::ccl::capabilities::Raised::at(t.catch.node, catches.clone());
                if t.var.input_may_raise(&mut self.solver, raised) {
                    continue;
                }
                if has_catch_bound && raising_variable.is_none() {
                    continue;
                }
                let error = match &raising_variable {
                    Some(variable) => InferError::ExceptAroundEveryRaise {
                        clause: crate::ccl::chl_print::chl_type_in_run(&mut self.solver, catches),
                        top: variable.item.rendered(&mut self.solver),
                        variable: true,
                    },
                    None => InferError::ExceptCatchesNothing {
                        ty: crate::ccl::chl_print::chl_type_in_run(&mut self.solver, catches),
                    },
                };
                errors.push(LocatedInferError::new(error, t.catch.node));
            }
        }
        errors
    }

    fn capability_frame(&self) -> &CapabilityFrame {
        self.capability_frames
            .last()
            .expect("the top level's frame stays open through emission")
    }

    /// Enter into the root scope each root cell `tree`'s top level declares, whose history no scope ends (`docs/chl-spec.md`,
    /// "Discharging requirements and effects"). Every telescope of the run extends the root
    /// scope, so a capability naming one enters every capability variable. Run before
    /// anything is minted. Lowering refuses a cell declared anywhere but on
    /// the top-level chain, and a public member is bound on it.
    pub(super) fn enter_run_owned(&mut self, tree: &Expr) {
        for statement in tree.chain_statements() {
            let owned = match &statement.node {
                TypedExprNode::MutDecl {
                    binding, storage, ..
                } if storage.is_cell() => Some(&binding.name),
                _ => None,
            };
            if let Some(name) = owned {
                self.telescope = self.telescope.extended(name.clone());
            }
        }
        self.capability_frames[0].outer = self.telescope.clone();
    }

    /// Whether emission stands at the module's top level, inside no function body.
    fn at_top_level(&self) -> bool {
        self.capability_frames.len() == 1
    }

    /// Begin emitting a node (`src/ccl/design/type-inference.md`, "4.9 Capabilities"). Its
    /// variables are minted the first time anything flows into it ([`NodeCapabilityVars::mint`]).
    pub(super) fn enter_node_capabilities(&mut self, node: &TypedExprNode) {
        self.node_capabilities.push(NodeCapabilities {
            vars: NodeCapabilityVars::Pending {
                level: self.level,
                telescope: self.telescope.clone(),
            },
            inflow: Inflow::of(node),
            body: None,
            predicates: Vec::new(),
            predicate: std::mem::take(&mut self.predicate_root_next)
                .then_some(self.current_node_id),
            at: None,
            transaction: false,
            catches: None,
        });
    }

    /// Finish emitting the innermost node: its capabilities reach its parent's as the parent lets
    /// them in. Returns what its `capabilities` and `own_capabilities` slots hold, which coalesce
    /// resolves as it resolves `ty`.
    pub(super) fn leave_node_capabilities(&mut self) -> (Capabilities, Capabilities) {
        let node = self
            .node_capabilities
            .pop()
            .expect("a node under emission entered its effects");
        let (var, slots) = match node.vars {
            NodeCapabilityVars::Minted { var, own } => {
                let slots = (Capabilities::var(Rc::clone(&var)), Capabilities::var(own));
                (Some(var), slots)
            }
            NodeCapabilityVars::Pending { .. } => {
                (None, (Capabilities::none(), Capabilities::none()))
            }
        };
        // A type causes nothing, so a refinement predicate in one is refused at what it causes
        // (`src/ccl/design/type-inference.md`, "Capabilities on every expression").
        if let (Some(predicate), Some(var)) = (node.predicate, &var) {
            var.bound_above(
                &mut self.solver,
                Upper {
                    allowed: Capabilities::none(),
                    of_requires: false,
                    of_causes: true,
                    forbidden: std::collections::BTreeSet::new(),
                    blame: Blame::Predicate(predicate),
                },
            );
        }
        let Some(parent) = self.node_capabilities.last_mut() else {
            self.root_capabilities = var;
            return slots;
        };
        let filter = match &parent.inflow {
            Inflow::All => Filter {
                at: node.at,
                catches: node.catches,
                ..Filter::default()
            },
            Inflow::DischargesTransaction(requirement) => Filter {
                discharges: [requirement.clone()].into_iter().collect(),
                at: node.at,
                catches: node.catches,
                ..Filter::default()
            },
            // A lambda's children are its parameters' refinement predicates and its body, and
            // each reaches the function's type ([`Typing::function_body`]).
            Inflow::Closed => {
                match node.predicate {
                    Some(_) => parent.predicates.extend(var),
                    None => parent.body = var,
                }
                return slots;
            }
        };
        if let Some(var) = var {
            let parent = self.node_capability_var();
            parent.flows_from(&mut self.solver, &var, filter);
        }
        slots
    }

    /// The variable collecting what the node under emission does
    /// ([`NodeCapabilityVars::mint`]).
    fn node_capability_var(&mut self) -> Rc<CapabilityVar> {
        self.node_capabilities
            .last_mut()
            .expect("a node is under emission")
            .vars
            .mint(&mut self.solver)
            .0
    }

    /// The variable collecting what the node under emission does of its own
    /// ([`NodeCapabilityVars::mint`]).
    fn node_own_capability_var(&mut self) -> Rc<CapabilityVar> {
        self.node_capabilities
            .last_mut()
            .expect("a capability is recorded while a node is under emission")
            .vars
            .mint(&mut self.solver)
            .1
    }

    /// Record `item` on `var`, a node's own capability variable, located at the node under
    /// emission.
    pub(super) fn record_capability_on(&mut self, var: &Rc<CapabilityVar>, item: Capability) {
        if let Capability::Requires(r) = &item {
            r.record(&mut self.solver);
        }
        let capability = self.capability(self.of_family(item));
        var.record(&mut self.solver, capability);
    }

    /// Record where `name` is bound, at the innermost function body, when `ty` is a
    /// mutable variable's or a feed's. `declares` is false for a parameter, whose history
    /// is its argument's. `sink` marks a feed bound to a sink.
    fn bind_capability_name(
        &mut self,
        name: &Name,
        ty: &Type,
        declares: bool,
        storage: Option<crate::ccl::StorageKind>,
        sink: bool,
    ) {
        if let Some((domain, _, history_kind)) = ty.history_parts() {
            let run_owned = storage.is_some_and(crate::ccl::StorageKind::is_cell);
            let top_level = self.at_top_level();
            debug_assert!(
                !run_owned || top_level,
                "lowering refuses `{name}`, a cell declared below a module's \
                 top level"
            );
            // The root scope binds each run-owned cell before emission.
            assert!(
                !run_owned || self.capability_frames[0].outer.contains(name),
                "`{name}` is run-owned, so the root scope binds it before emission"
            );
            // What a scope declares that a top names: the run's state is in no scope.
            if declares && !run_owned {
                let declared = &mut self
                    .capability_frames
                    .last_mut()
                    .expect("the top level's frame stays open through emission")
                    .declares;
                match history_kind {
                    // A contribution to a sink's feed is `AffectWorld`, which no top's
                    // `Append(*)` names.
                    crate::ccl::ty::HistoryKind::Append if sink => {}
                    crate::ccl::ty::HistoryKind::Append => declared.feed = true,
                    crate::ccl::ty::HistoryKind::Overwrite => declared.variable = true,
                }
            }
            let outlived_by = if run_owned {
                self.capability_frames[0].outer.clone()
            } else if declares {
                self.telescope.clone()
            } else {
                self.capability_frame().outer.clone()
            };
            self.places.insert(
                name.clone(),
                PlaceBinding {
                    transaction_domain: run_owned.then(|| domain.clone()),
                    feed: matches!(history_kind, crate::ccl::ty::HistoryKind::Append),
                    sink,
                    outlived_by,
                },
            );
            // Declaring transactional state writes it; its capability outlives this scope.
            if run_owned {
                self.record_capability(Capability::Causes(Effect::Write(name.clone().into())));
            }
        }
    }

    /// Settle where a function body's capabilities go, by the kind of the function it is the body
    /// of. A collection runs where it is built, so its capabilities are the enclosing body's, as a
    /// call's are. A function's stay latent in its type. A kind still a variable decides
    /// once it resolves.
    fn settle_by_kind(&mut self, var: &Rc<CapabilityVar>, kind: Option<&crate::ccl::ty::FunKind>) {
        // Each capability crossing into the node entered at it: the lambda, or the composition
        // or cast, the function is.
        let at = Some(self.current_node_id);
        let filter = match kind {
            Some(crate::ccl::ty::FunKind::Data(_)) => Filter {
                at,
                ..Filter::default()
            },
            Some(crate::ccl::ty::FunKind::Var(kind)) => Filter {
                when_data: Some(Rc::clone(kind)),
                at,
                ..Filter::default()
            },
            Some(crate::ccl::ty::FunKind::Compute) | None => return,
        };
        let node = self.node_own_capability_var();
        node.flows_from(&mut self.solver, var, filter);
    }

    /// What functions nested in public members do to the module's top-level variables,
    /// which other modules then do by calling them (`docs/chl-spec.md`, "Discharging requirements and
    /// effects"): each one naming an induction variable, which `docs/chl-spec.md`, "9.10
    /// Induction variables stay in their module", keeps in its module, and each append to a
    /// private feed, which makes the feed the run's.
    pub(super) fn exported_capabilities(&mut self) -> ExportedCapabilities {
        let mut out = ExportedCapabilities::default();
        // A top naming every variable of a family names this module's own where its top level
        // binds one that stays in the module: `Effect`, `Context`, `Write(*)` and `Read(*)` an
        // induction variable, `Effect` and `Append(*)` a private feed.
        let root = &self.capability_frames[0];
        let own = root.declares;
        for (name, ty, node) in &self.capability_public {
            for capability in type_capabilities(&mut self.solver, ty) {
                let every = matches!(
                    &capability.item,
                    Capability::Every(every) if own.named_by(&mut self.solver, every)
                );
                // A public member's type stands at the top level, so a variable it names that the
                // root scope does not bind is one the top level binds.
                if !capability.item.names_outside(&root.outer) && !every {
                    continue;
                }
                match &capability.item {
                    Capability::Causes(Effect::Append(_)) => {
                        out.appends.push(LocatedCapability {
                            at: capability.at.or(Some(*node)),
                            ..capability
                        });
                    }
                    _ => out.escaping.push((*node, name.clone(), capability)),
                }
            }
        }
        out
    }

    /// An error at each function body whose result is a function requiring or causing
    /// something naming a variable the body binds, and at each write or append handing such a
    /// function to a variable bound outside that variable's scope: the function would outlive
    /// the variable (`docs/chl-spec.md`, "Discharging requirements and effects"). A write or an
    /// append handing out a function that acts on a place is an error whatever its scope: no
    /// place is inside a place (`docs/chl-spec.md`, "Places and values").
    pub(super) fn escaping_results(&mut self) -> Vec<LocatedInferError> {
        // The capability, and its spelling, read through the run's solver.
        let beyond = |solver: &mut Solver,
                      capabilities: Vec<LocatedCapability>,
                      outlived_by: &Telescope,
                      declares: Declared| {
            let capability = capabilities.into_iter().find(|l| {
                l.item.names_outside(outlived_by)
                    || matches!(
                        &l.item,
                        Capability::Every(every) if declares.named_by(solver, every)
                    )
            })?;
            let item = capability.item.rendered(solver);
            Some((capability, item))
        };
        let located = |error, node_id| LocatedInferError {
            error,
            node_id,
            also: Box::default(),
            related: crate::ccl::infer::api::RelatedPositions::default(),
        };
        // The error is at the value returned, with the function returning it beside it.
        let returned: Vec<LocatedInferError> = self
            .results
            .iter()
            .filter_map(|r| {
                let capabilities = type_capabilities(&mut self.solver, &r.ty);
                let (capability, item) =
                    beyond(&mut self.solver, capabilities, &r.outlived_by, r.declares)?;
                let mut error = located(
                    InferError::EscapesItsVariable {
                        item,
                        every: matches!(capability.item, Capability::Every(_)),
                    },
                    r.returned,
                );
                if r.returned != r.function {
                    error.related.set(crate::ccl::infer::api::Related {
                        origin: Origin::Node(r.function),
                        role: crate::ccl::infer::api::RelatedRole::Function,
                    });
                }
                Some(error)
            })
            .collect();
        let handed_out: Vec<LocatedInferError> = self
            .handed_out
            .iter()
            .filter_map(|h| {
                let capabilities = type_capabilities(&mut self.solver, &h.ty);
                // The place rule comes first: a writer is refused even where it would not outlive
                // what it writes, and reporting its scope would misstate why.
                if let Some(effect) = capabilities.iter().find_map(|l| l.item.effect_on_a_place()) {
                    return Some(located(
                        InferError::HandsOutAWriter {
                            effect: effect.to_string(),
                            target: h.target.to_string(),
                            appends: h.appends,
                        },
                        h.node,
                    ));
                }
                let (capability, item) =
                    beyond(&mut self.solver, capabilities, &h.outlived_by, h.declares)?;
                Some(located(
                    InferError::HandsOutItsVariable {
                        item,
                        every: matches!(capability.item, Capability::Every(_)),
                        target: h.target.to_string(),
                        appends: h.appends,
                    },
                    h.node,
                ))
            })
            .collect();
        returned.into_iter().chain(handed_out).collect()
    }

    /// `item`, which the bounded clause at `clause` does not list, as the definition's printed
    /// contract spells it: an ordering requirement over positions inference typed names them
    /// as the contract does, not as an inference variable.
    pub(super) fn item_beyond_clause(
        &mut self,
        item: &Capability,
        clause: chl_parser::ast::Span,
    ) -> String {
        let mut named = || {
            let Capability::Requires(r) = item else {
                return None;
            };
            let id = r.ordering()?.id;
            let bounded = self.bounded_requires.iter().find(|b| b.at == clause)?;
            let inferred = poly_for_display(&mut self.solver, &bounded.ty, bounded.level)?;
            fn find(solver: &mut Solver, ty: &Type, id: u32) -> Option<Requirement> {
                if let Type::Fun { capabilities, .. } = ty
                    && let Some(r) = capabilities
                        .set_in(solver)
                        .requires
                        .into_iter()
                        .find(|r| r.ordering().is_some_and(|o| o.id == id))
                {
                    return Some(r);
                }
                let mut found = None;
                ty.walk_children(|child| {
                    if found.is_none() {
                        found = find(solver, child, id);
                    }
                });
                found
            }
            let found = find(&mut self.solver, &inferred.body, id)?;
            Some(found.rendered(&mut self.solver))
        };
        let named = named();
        named.unwrap_or_else(|| item.rendered(&mut self.solver))
    }

    /// An error at each `def` whose bounded `requires` clause a trait requirement inference
    /// added exceeds, with the clause as the secondary label.
    pub(super) fn requirements_beyond_clauses(&mut self) -> Vec<LocatedInferError> {
        let mut out = Vec::new();
        for bounded in &self.bounded_requires {
            let beyond = super::solver::generalize::unanswered_requirements(
                &mut self.solver,
                &bounded.ty,
                bounded.level,
            );
            if beyond.is_empty() {
                continue;
            }
            let shown = super::solver::display::requirements_for_display(
                &mut self.solver,
                &bounded.ty,
                bounded.level,
                &beyond,
            );
            out.push(
                LocatedInferError {
                    error: InferError::CapabilityBeyondClause { item: shown },
                    node_id: bounded.node,
                    also: Box::default(),
                    related: crate::ccl::infer::api::RelatedPositions::default(),
                }
                .with_failure((None, Some(Origin::Written(bounded.at)))),
            );
        }
        out
    }

    /// Require `Orderable` of the keys of each ordered loop whose source's positions are a
    /// keyed collection's, `σ` of `Σ (σ : SubtypesOf(K))`, whose order is `K`'s
    /// (`docs/chl-spec.md`, "Ordered loops"). Emission requires it of `σ` itself, which no
    /// instance answers or refuses; the source's type is resolved only now.
    pub(super) fn order_keyed_loops(&mut self) -> Vec<LocatedInferError> {
        use crate::ccl::ty::TypeKind;
        let mut errors = Vec::new();
        for l in std::mem::take(&mut self.ordered_loops) {
            let positions =
                crate::ccl::infer::solve::resolve_var_type(&mut self.solver, &l.positions)
                    .unwrap_or(l.positions);
            let Type::WitnessRef(id) = positions.peel_refinements() else {
                continue;
            };
            let iter = crate::ccl::infer::solve::resolve_var_type(&mut self.solver, &l.iter)
                .unwrap_or(l.iter);
            // Resolving the source renames its binders, so a sum of one binder names the
            // positions by being one.
            let kind = match iter.lets_distributed().peel_refinements().sum() {
                Some([only]) => Some(only.type_kind()),
                Some(ws) => ws.iter().find(|w| w.id() == id).map(|w| w.type_kind()),
                None => None,
            };
            let detail = match kind {
                Some(TypeKind::SubtypesOf(key)) => {
                    if self
                        .require_trait(
                            self.std_trait(StdTrait::Orderable),
                            l.node,
                            &[&key, &key],
                            None,
                            &|| "the keys of an ordered loop's source".to_string(),
                        )
                        .is_ok()
                    {
                        continue;
                    }
                    keys_detail(&mut self.solver, &key)
                }
                Some(TypeKind::Type) => {
                    "the positions of a collection, which have no order".to_string()
                }
                _ => continue,
            };
            errors.extend(self.unordered_loop_error(l.node, l.source, detail));
        }
        errors
    }

    /// The error refusing the ordered loop `node` over the source at `source`, whose positions
    /// `detail` describes, naming what orders the loop.
    pub(super) fn unordered_loop_error(
        &mut self,
        node: NodeId,
        source: NodeId,
        detail: String,
    ) -> Option<LocatedInferError> {
        let l = self.effect_loops.iter().find(|l| l.node == node)?;
        let why = match interacting(&mut self.solver, &l.var, &l.declared)?.item {
            Capability::Causes(Effect::Write(x)) => {
                format!("its body writes `{x}`, a variable bound outside it")
            }
            // A polymorphic definition is refused where it stands, and there the exception's type
            // may be one its uses decide.
            Capability::Causes(Effect::Raise(raised)) => match raised.resolved(&mut self.solver) {
                Some(ty) => format!(
                    "an exception of type `{}` may escape its body",
                    crate::ccl::chl_print::chl_type_in_run(&mut self.solver, &ty)
                ),
                None => "an exception may escape its body".to_string(),
            },
            item => format!("its body causes `{}`", item.rendered(&mut self.solver)),
        };
        Some(LocatedInferError::new(
            InferError::UnorderedLoop {
                why,
                detail,
                at_use: false,
            },
            source,
        ))
    }

    /// Hold each loop's order to what its body was found to cause once emission is done. A loop
    /// is ordered, and requires `Orderable` of its positions, from what its body causes when it
    /// is emitted, which is when a requirement can enter the scheme of the function holding
    /// it. A body that interacts only through a function passed to it learns so later.
    pub(super) fn check_loop_orders(
        &mut self,
        from: crate::ccl::capabilities::CapabilityCheckpoint,
    ) -> Vec<LocatedInferError> {
        let mut errors = Vec::new();
        for requirement in crate::ccl::capabilities::order_requirements(&self.solver, from) {
            let Some(order) = requirement.ordering() else {
                continue;
            };
            if requirement.is_satisfied(&mut self.solver) {
                order.decide(&mut self.solver, true);
                continue;
            }
            let set = order.capabilities.set_in(&mut self.solver);
            let why = set
                .items()
                .find(|x| x.orders_a_loop(&mut self.solver))
                .map(|item| {
                    if matches!(&item, Capability::Every(top) if top == &crate::ccl::capabilities::Family::Write.top()) {
                        return if order.at_use {
                            "the loop may write a variable bound outside it"
                        } else {
                            "its body may write a variable bound outside it"
                        }
                        .to_owned();
                    }
                    let capability = item.rendered(&mut self.solver);
                    if order.at_use {
                        format!("the loop's body causes `{capability}`")
                    } else {
                        format!("its body causes `{capability}`")
                    }
                });
            let positions = match order.positions.peel_refinements() {
                Type::Family { .. } | Type::CollectionProjection(_) => order.positions.clone(),
                _ => order.position_type(&mut self.solver),
            };
            // Each specialized loop enumerates its actual source's data domain.
            let source_keys = order.iter.as_ref().and_then(|iter| {
                let ty = super::solve::resolve_var_type(&mut self.solver, iter).ok()?;
                resolved_ordering_keys(with_collection_key_types(&ty, <[Type]>::to_vec)?)
            });
            if source_keys.is_none() && matches!(positions.former(), Type::WitnessRef(_)) {
                if let Some(why) = why {
                    errors.push(LocatedInferError::new(
                        InferError::UnorderedLoop {
                            why,
                            detail: "the positions of a collection, which have no order".to_owned(),
                            at_use: order.at_use,
                        },
                        order.source,
                    ));
                    order.decide(&mut self.solver, false);
                }
                continue;
            }
            let mut telescope = self.telescope.clone();
            if let Type::Infer(v) = order.positions.peel_refinements() {
                telescope = v.telescope.clone();
            }
            let Some(keys) = source_keys
                .or_else(|| ordering_key_types(&mut self.solver, &positions, &mut telescope))
            else {
                continue;
            };
            let saved_level = self.level;
            let saved_telescope = std::mem::replace(&mut self.telescope, telescope);
            self.level = self.level.max(type_level(&self.solver, &order.positions));
            let assumptions = order.assumptions(&self.solver);
            let unordered = self.with_assumptions(&assumptions, |ctx| {
                keys.into_iter().find(|key| {
                    let key = crate::ccl::ccl_utils::strip_refinements_in(&mut ctx.solver, key);
                    ctx.require_trait(
                        ctx.std_trait(StdTrait::Orderable),
                        order.node,
                        &[&key, &key],
                        None,
                        &|| "the positions of an ordered loop".to_owned(),
                    )
                    .is_err()
                })
            });
            self.level = saved_level;
            self.telescope = saved_telescope;
            match unordered {
                None => order.decide(&mut self.solver, true),
                Some(key) => {
                    if let Some(why) = why {
                        let detail = positions_detail(&mut self.solver, &key);
                        errors.push(LocatedInferError::new(
                            InferError::UnorderedLoop {
                                why,
                                detail,
                                at_use: order.at_use,
                            },
                            order.source,
                        ));
                        order.decide(&mut self.solver, false);
                    }
                }
            }
        }
        // A use copies both the loop's requirement and the definition's written one, and each
        // fails at the use alike: one report each.
        let mut kept: Vec<LocatedInferError> = Vec::new();
        for e in errors {
            if !kept
                .iter()
                .any(|k| k.node_id == e.node_id && k.error == e.error)
            {
                kept.push(e);
            }
        }
        kept
    }

    /// What was emitted that causes nothing and so does nothing: each `with begin():` block in
    /// statement position whose body writes and feeds nothing (`docs/chl-spec.md`, "8.2
    /// Transactions: `with begin():`"), then each expression statement outside those blocks
    /// (`docs/chl-spec.md`, "4.9 Expression statement"). A block in value position produces a value.
    ///
    /// A statement in a polymorphic definition can call a function that only each use of the
    /// definition determines: a parameter's. What that call causes is an input each use supplies
    /// ([`CapabilityVar::supplied_only_by_uses`]), so a statement or a block reaching one may do
    /// something and is not reported.
    pub(super) fn does_nothing(&mut self) -> Vec<(NodeId, InferError)> {
        let mut idle = |var: &CapabilityVar| {
            var.resolved_set(&mut self.solver).causes_nothing()
                && !var.reaches_open_input(&mut self.solver)
        };
        let empty: Vec<_> = self
            .capability_transactions
            .iter()
            .filter(|body| !body.valued && idle(&body.var))
            .collect();
        let in_empty =
            |body: Option<CapabilityVarId>| empty.iter().any(|empty| Some(empty.var.uid) == body);
        empty
            .iter()
            .map(|body| (body.node, InferError::EmptyTransaction))
            .chain(
                self.capability_statements
                    .iter()
                    .filter(|(_, var, body)| idle(var) && !in_empty(*body))
                    .map(|(node, _, _)| (*node, InferError::InertStatement)),
            )
            .collect()
    }

    /// `item` as a capability recorded at the current node, bound where the variable it names
    /// binds.
    fn capability(&mut self, item: Capability) -> LocatedCapability {
        let item = item.map_keys(&|name| self.readable_access_key(name));
        LocatedCapability {
            at: Some(self.current_node_id),
            ..self.stated_capability(item)
        }
    }

    /// [`Self::access_key`], or `None` where the key names the value a read of a mutable
    /// variable or a cell gave: it is no immutable value outside the statement that reads it, so
    /// the access ranges over every entry.
    fn readable_access_key(&self, name: &Name) -> Option<crate::ccl::place::EvaluatedKey> {
        let reads_a_place = (name.is_anf_temp() || name.is_mut_read())
            && matches!(
                self.scope_exits.get(name).and_then(|exits| exits.last()),
                Some(ScopeExit::Keep)
            );
        (!reads_a_place).then(|| self.access_key(name))
    }

    /// A transparent binder of an atom denotes that atom wherever its key is read.
    /// In particular a compound write names its index before its read and replacement.
    fn access_key(&self, name: &Name) -> crate::ccl::place::EvaluatedKey {
        use crate::ccl::place::EvaluatedKey;
        let mut key = EvaluatedKey::Value(name.clone());
        while let EvaluatedKey::Value(name) = &key {
            let Some(ScopeExit::Discharge(definition)) =
                self.scope_exits.get(name).and_then(|exits| exits.last())
            else {
                break;
            };
            let Some(restated) = EvaluatedKey::of(definition.held()) else {
                break;
            };
            if restated == key {
                break;
            }
            key = restated;
        }
        key
    }

    /// `item`, a read or a write of a variable, as the capability of its family: `ReadCell(x)`
    /// and `WriteCell(x)` for a transactional `x`, whose history belongs to the run rather than
    /// to a scope (`docs/chl-spec.md`, "Discharging requirements and effects").
    fn of_family(&self, item: Capability) -> Capability {
        let transactional = item.variable().is_some_and(|x| self.is_root_cell(x));
        match item {
            Capability::Causes(Effect::Write(x)) if transactional => {
                Capability::Causes(Effect::WriteCell(x))
            }
            Capability::Requires(r) if transactional && *r.trait_() == Trait::read() => {
                Capability::Requires(Requirement::read_cell_region(
                    r.footprint().expect("a read names a region").clone(),
                ))
            }
            item => item,
        }
    }

    /// `item` as a capability a written clause states, bound where the variable it names binds,
    /// its type operands normalized as annotations are.
    fn stated_capability(&mut self, item: Capability) -> LocatedCapability {
        let item = match item {
            Capability::Causes(Effect::Raise(raised)) => {
                let ty = self.normalize_annotation(&raised.ty);
                Capability::Causes(Effect::Raise(crate::ccl::capabilities::Raised {
                    ty,
                    ..raised
                }))
            }
            Capability::Requires(r) if r.transaction_realm().is_some() => {
                let realm = self.normalize_annotation(r.transaction_realm().unwrap());
                Capability::Requires(Requirement::transaction_in(&realm))
            }
            Capability::Requires(r) if r.ordering().is_some() => {
                let order = r.ordering().unwrap();
                if let Some((written, _)) = order.capabilities.annotation_clause() {
                    let positions = self.normalize_annotation(&order.positions);
                    let scope = order.effect_scope(&self.telescope);
                    let outer = std::mem::replace(&mut self.telescope, scope);
                    let capabilities = if !written.open_causes
                        && written.set.params.is_empty()
                        && written.set.vars.is_empty()
                    {
                        Capabilities::known(self.normalize_written(written).set)
                    } else {
                        self.normalize_capabilities(&order.capabilities, Variance::Invariant)
                    };
                    self.telescope = outer;
                    let r = Requirement::orderable_if_required_by(
                        &mut self.solver,
                        positions,
                        capabilities,
                        self.current_node_id,
                        self.current_node_id,
                        order.iter.clone(),
                        self.assumptions.clone(),
                    );
                    r.record(&mut self.solver);
                    Capability::Requires(r)
                } else {
                    Capability::Requires(r)
                }
            }
            other => other,
        };
        LocatedCapability { item, at: None }
    }

    /// Relate the realms of the transaction requirements a `def`'s clause states, `written`
    /// normalized and written at `at`: a context supplies one transaction, so they name one
    /// realm (`docs/chl-spec.md`, "Inferred realms"). The clause's items entered nowhere, so
    /// where two disagree the error is reported at the clause, before the clause bounds anything.
    fn written_realms_agree(
        &mut self,
        written: &crate::ccl::capabilities::CapabilityClause,
        at: chl_parser::ast::Span,
    ) -> Result<(), LocatedInferError> {
        let realms: Vec<Type> = written
            .set
            .requires
            .iter()
            .filter_map(Requirement::transaction_realm)
            .cloned()
            .collect();
        let subject = || super::CLAUSE_REALMS_SUBJECT.to_string();
        // The clause is what disagrees, and no node of its own stands for it.
        let in_clause = |mut located: LocatedInferError| {
            located.error = InferError::WrittenClause {
                error: Box::new(located.error),
                at,
            };
            located
        };
        if let Some((first, rest)) = realms.split_first() {
            for realm in rest {
                self.require_sub(realm, first, &subject)
                    .map_err(in_clause)?;
                self.require_sub(first, realm, &subject)
                    .map_err(in_clause)?;
            }
        }
        Ok(())
    }

    /// The capability variable each parameter `set` names opened to.
    fn clause_param_vars(&mut self, set: &CapabilitySet) -> Vec<Rc<CapabilityVar>> {
        set.params
            .iter()
            .map(|p| {
                if let Some(var) = self.parameters.clause(p.param.id) {
                    return var;
                }
                assert!(
                    self.instances.is_instance_effect(p.param.id),
                    "clause parameter `{}` is named outside the definition opening it",
                    p.param.spelling
                );
                self.instance_effect(p)
            })
            .collect()
    }

    /// The variable an instance's associated effect type `param` collects on, bounded by what
    /// its bound in the trait takes away, `Writes <: Effect except RunTransaction`
    /// (`docs/chl-spec.md`, "Effects in traits").
    fn instance_effect(
        &mut self,
        param: &crate::ccl::capabilities::ClauseParam,
    ) -> Rc<CapabilityVar> {
        Rc::clone(
            self.instance_effects
                .borrow_mut()
                .entry(param.param.id)
                .or_insert_with(|| {
                    // An instance's associated effect is shared by all its uses. Only the
                    // run's state is in scope for that program-wide variable.
                    let var =
                        CapabilityVar::fresh(&mut self.solver, 0, &self.capability_frames[0].outer);
                    param.bound_variable(&mut self.solver, &var);
                    var
                }),
        )
    }

    /// Link `target` to the associated effect type `assoc` of whatever `obligation` selects,
    /// now if it has selected, and otherwise once emission is complete.
    pub(super) fn link_effect(
        &mut self,
        obligation: &Rc<TraitObligation>,
        assoc: crate::ccl::ty::TypeParamId,
        target: Rc<CapabilityVar>,
    ) {
        target.bind_trait_effect(&mut self.solver, obligation, assoc);
        let link = EffectLink {
            obligation: Rc::clone(obligation),
            assoc,
            target,
        };
        if !self.settle(&link) {
            self.effect_links.push(link);
        }
    }

    /// Normalize `ty`, a call's type of a function of `trait_`, whose clauses may name the
    /// trait's associated effect types: each stands for a fresh variable, linked to what
    /// `obligation` selects.
    pub(super) fn normalize_trait_call(
        &mut self,
        ty: &Type,
        trait_: &Trait,
        obligation: &Rc<TraitObligation>,
    ) -> Type {
        let vars: Vec<_> = trait_
            .effect_assocs
            .iter()
            .map(|p| {
                (
                    p.param.id,
                    CapabilityVar::fresh(&mut self.solver, self.level, &self.telescope),
                )
            })
            .collect();
        let normalized = self
            .with_clause_parameters(vars.iter().map(|(id, var)| (*id, var)), |ctx| {
                ctx.normalize_annotation(ty)
            });
        for (id, var) in vars {
            self.link_effect(obligation, id, var);
        }
        normalized
    }

    fn with_clause_parameters<'a, T>(
        &mut self,
        parameters: impl IntoIterator<Item = (crate::ccl::ty::TypeParamId, &'a Rc<CapabilityVar>)>,
        f: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let depth = self.parameters.active.len();
        for (id, variable) in parameters {
            self.parameters.enter(
                id,
                ParameterValue::Clause {
                    parameter: None,
                    variable: Rc::clone(variable),
                },
            );
        }
        let result = f(self);
        self.parameters.active.truncate(depth);
        result
    }

    pub(super) fn instance_capability_premises(
        &mut self,
        instance: &mut SchemeUse,
        argument: Option<&Expr>,
    ) -> crate::ccl::capabilities::CapabilityScheme {
        instance.capabilities(&mut self.solver, argument, |id| self.parameters.clause(id))
    }

    /// A trait operand and the lower endpoint of a comparison both supply
    /// values. A lookup in either position must receive the element type
    /// when the collection becomes known.
    pub(super) fn instance_operand(
        &mut self,
        ty: &Type,
        parameters: &HashMap<crate::ccl::ty::TypeParamId, Rc<CapabilityVar>>,
        premise: Option<(&Trait, &[u8])>,
        at: &dyn Fn() -> String,
    ) -> Result<Type, LocatedInferError> {
        let ty = self.normalize_instance_position(ty, parameters, Variance::Covariant);
        self.lookup_requirement_operand(ty, premise, at)
    }

    /// Elaborate the types in a scheme premise. A lower endpoint provides a
    /// type, and an upper endpoint receives it.
    pub(super) fn require_instance_relation(
        &mut self,
        mut relation: crate::ccl::ty::SubtypeRequirement,
        parameters: &HashMap<crate::ccl::ty::TypeParamId, Rc<CapabilityVar>>,
        at: &dyn Fn() -> String,
    ) -> Result<(), LocatedInferError> {
        let names = relation
            .context
            .iter()
            .flat_map(|context| context.binders.iter().map(|(name, _)| name.clone()))
            .collect::<Vec<_>>();
        self.under_binders(&names, |ctx| {
            relation.lower = ctx.instance_operand(&relation.lower, parameters, None, at)?;
            relation.upper = ctx.normalize_instance_position(
                &relation.upper,
                parameters,
                Variance::Contravariant,
            );
            ctx.require_relation(&relation, at)
        })
    }

    /// Check the premises of a function used as a value, in the scope
    /// of a fresh argument of its stated input type.
    pub(super) fn under_formal_input<R>(
        &mut self,
        binder: &crate::ccl::FunBinder,
        domain: &Type,
        f: impl FnOnce(&mut Self, &Expr) -> R,
    ) -> R {
        use crate::ccl::{FunBinder, Ids, subst};
        let _frame = crate::ccl::provenance::enter(
            self.current_node(),
            "infer.formal_arguments",
            crate::ccl::provenance::Nature::Machinery,
        );
        let binder = binder.map_names(Name::fresh_like);
        let mut parts: Vec<_> = subst::binder_scope(&mut self.solver, &binder, domain, Ids::Fresh)
            .into_iter()
            .map(|(name, ty)| Expr::var(name).with_ty(ty))
            .collect();
        let input = match binder {
            FunBinder::Whole(_) => parts.pop().expect("the whole input"),
            _ => Expr::tuple(parts).with_ty(domain.clone()),
        };
        let names = binder.names().cloned().collect::<Vec<_>>();
        let start = self.cache.scoped_binders.len();
        self.cache.scoped_binders.extend(names.iter().cloned());
        let result = self.under_binders(&names, |ctx| {
            ctx.with_argument_assumptions(&binder, || domain.clone(), |ctx| f(ctx, &input))
        });
        self.cache.scoped_binders.truncate(start);
        result
    }

    pub(super) fn normalize_instance_position(
        &mut self,
        ty: &Type,
        parameters: &HashMap<crate::ccl::ty::TypeParamId, Rc<CapabilityVar>>,
        variance: Variance,
    ) -> Type {
        if !ty.holds_type(&|ty| {
            matches!(ty, Type::Fun { fun_kind, domain, codomain, capabilities, .. }
            if matches!(&**domain, Type::Hole) || matches!(&**codomain, Type::Hole)
                || matches!(fun_kind, crate::ccl::ty::FunKind::Var(k) if k.is_hole())
                || capabilities.clause().is_some_and(|clause| !clause.is_materialized())
                || capabilities.known_set().is_some_and(|set|
                    set.params.iter().any(|p| parameters.contains_key(&p.param.id))))
        }) {
            return ty.clone();
        }
        self.with_clause_parameters(parameters.iter().map(|(&id, var)| (id, var)), |ctx| {
            let scope = ctx.telescope.clone();
            ctx.normalize_annotation_in(ty, &scope, variance)
        })
    }

    fn lookup_requirement_operand(
        &mut self,
        ty: Type,
        premise: Option<(&Trait, &[u8])>,
        at: &dyn Fn() -> String,
    ) -> Result<Type, LocatedInferError> {
        use crate::ccl::ty::HeldTerm;

        let app = match ty {
            Type::FamilyApp(app) => app,
            Type::Nominal(decl, args) => {
                let args = args
                    .into_iter()
                    .enumerate()
                    .map(|(i, ty)| {
                        if let Some((trait_, path)) = premise
                            && let Ok(i) = u8::try_from(i)
                        {
                            let mut path = path.to_vec();
                            path.push(i);
                            self.lookup_requirement_operand(ty, Some((trait_, &path)), at)
                        } else {
                            self.lookup_requirement_operand(ty, None, at)
                        }
                    })
                    .collect::<Result<_, _>>()?;
                return Ok(Type::Nominal(decl, args));
            }
            Type::Tuple(parts) => {
                let parts = parts
                    .into_iter()
                    .map(|ty| self.lookup_requirement_operand(ty, None, at))
                    .collect::<Result<_, _>>()?;
                return Ok(Type::Tuple(parts));
            }
            other => return Ok(other),
        };
        let Some((collection, key)) = app.lookup_arguments() else {
            return Ok(Type::FamilyApp(app));
        };
        if let Some(result) = app.known_lookup(&mut self.solver) {
            return Ok(result);
        }
        // A forwarded lookup at a formal input still has its exact
        // result family. Imposing a fresh data domain would lose it.
        if matches!(collection.ty.former(), Type::Infer(v) if v.bounds(&self.solver).lower().is_empty())
            && premise.is_none()
            && passed_variable(collection).is_some_and(|n| self.cache.scoped_binders.contains(n))
        {
            return Ok(Type::FamilyApp(app));
        }
        let exact_source = if premise.is_some()
            && let Type::Infer(source) = collection.ty.former()
        {
            source
                .bounds(&self.solver)
                .lower()
                .iter()
                .find_map(|bound| {
                    if !bound.same_scope()
                        || !matches!(bound.ty, Type::Param(_) | Type::FamilyApp(_))
                    {
                        return None;
                    }
                    collection
                        .ty
                        .find_same_scope_bound(&self.solver, false, |upper| {
                            crate::ccl::ty::cmp_type_for_term(&bound.ty, upper)
                                .is_eq()
                                .then_some(bound.ty.clone())
                        })
                })
        } else {
            None
        };
        if let Some((trait_, path)) = premise
            && let Some(exact) = exact_source
            && let Type::CollectionProjection(keys) = key.ty.former()
            && keys.part == crate::ccl::ty::CollectionPart::Keys
            && crate::ccl::ty::eq_term_modulo_ty_slots(&keys.term, collection)
        {
            // Preserve the application of a lookup whose collection is exactly a
            // declared type. The matching quantified premise reads that same type.
            let _frame = crate::ccl::provenance::enter(
                collection.node_id(),
                "infer.lookup_requirement",
                crate::ccl::provenance::Nature::Machinery,
            );
            let actual = HeldTerm::derived(collection.duplicate().with_ty(exact), collection);
            let keys = Type::CollectionProjection(keys.with_term(Rc::clone(&actual)));
            let index = HeldTerm::derived(key.duplicate().with_ty(keys), key);
            let lookup = crate::ccl::ty::FamilyApp::collection_lookup(actual, index);
            if self.solver.read(|solver| {
                self.assumptions.iter().any(|row| {
                    row.trait_ == *trait_ && row.at_application(solver, path, &lookup).is_some()
                })
            }) {
                return Ok(Type::FamilyApp(lookup));
            }
        }
        if matches!(collection.ty.former(), Type::Infer(_)) {
            let view = Subst::eliminating(Rc::clone(collection))
                .apply_type_in(&mut self.solver, &collection.ty);
            let kind = crate::ccl::FunKind::Data(None);
            if let Some(binder) = passed_variable(key)
                && self.telescope.contains(binder)
                && let Type::CollectionProjection(keys) = &key.ty
                && keys.part == crate::ccl::ty::CollectionPart::Keys
                && crate::ccl::ty::cmp_typed_scheme_terms(&keys.term, collection).is_eq()
            {
                // The clause's key already scopes over the result of this lookup.
                let scope = self.telescope.rescoped(|name| name == binder, []);
                let domain = Type::Infer(InferVar::fresh_in(&mut self.solver, self.level, &scope));
                let result = self.fresh_part(&kind);
                let expected = Type::pi_kinded_in(
                    &mut self.solver,
                    binder.clone(),
                    domain,
                    result.clone(),
                    kind,
                );
                self.require_sub(&view, &expected, at)?;
                return Ok(result);
            }
            let binder = Name::solver_arg(passed_variable(key));
            let domain = self.fresh_part(&kind);
            let result = self.scoped(&binder, &domain, |ctx| ctx.fresh_part(&kind));
            let expected = Type::pi_kinded_in(
                &mut self.solver,
                binder.clone(),
                domain,
                result.clone(),
                kind,
            );
            // The quantified binder supplies a key of this value. Let the actual
            // collection supply the demand's invariant domain and dependent result.
            self.require_sub(&view, &expected, at)?;
            let discharge = Subst::discharge(&binder, key.clone_preserving_ids());
            return Ok(self.application_result(result, discharge));
        }
        Ok(Type::FamilyApp(app))
    }

    /// The result at the argument. The result edge retains the discharge until the
    /// callee's result reaches it under the comparison's binder correspondence.
    fn application_result(&mut self, result: Type, discharge: Subst) -> Type {
        let applied = self.fresh();
        let Type::Infer(var) = &applied else {
            unreachable!("an application result has its own variable");
        };
        let bound = Bound::with_subst(&mut self.solver, result, discharge);
        enforce_bound_scope(&mut self.solver, var, "lower", &bound);
        var.bounds_mut(&mut self.solver).lower_mut().push(bound);
        applied
    }

    /// Bind each associated effect of a requirement to its instance parameter.
    pub(super) fn link_requirement_effects(
        &mut self,
        requirement: &TraitRequirement,
        obligation: &Rc<TraitObligation>,
        parameters: &HashMap<crate::ccl::ty::TypeParamId, Rc<CapabilityVar>>,
    ) {
        for (assoc, member) in &requirement.effect_assoc {
            if let Some(target) = parameters.get(&member.param.id) {
                self.link_effect(obligation, *assoc, Rc::clone(target));
            }
        }
    }

    /// Record the effects of judgments that have selected their evidence. Leave other links
    /// pending while types can still decide the evidence.
    pub(super) fn settle_ready_effect_links(&mut self) {
        let mut links = std::mem::take(&mut self.effect_links);
        links.retain(|link| !self.settle(link));
        self.effect_links = links;
    }

    /// Settle every link still waiting, once type choices are complete: its variable holds what every
    /// instance and requirement still answering its obligation does. A definition's obligation
    /// that its scheme carries was left to its uses when it generalized
    /// ([`TraitObligation::effects`]).
    pub(super) fn settle_effect_links(&mut self) {
        for link in std::mem::take(&mut self.effect_links) {
            self.settle_at_last(&link);
        }
    }

    /// Settle `link` whatever its obligation has decided: by what it selected, or by every
    /// instance and requirement still answering it.
    fn settle_at_last(&mut self, link: &EffectLink) {
        if self.settle(link) {
            return;
        }
        {
            for instance in link.obligation.candidates() {
                if let Some((_, own)) = instance
                    .effect_assocs
                    .iter()
                    .find(|(id, _)| *id == link.assoc)
                {
                    let effect = self.instance_effect(own);
                    link.target
                        .flows_from_trait_evidence(&mut self.solver, &effect);
                }
            }
            for assumption in link.obligation.assumptions() {
                if let Some((_, member)) = assumption
                    .effect_assoc
                    .iter()
                    .find(|(id, _)| *id == link.assoc)
                    && let Some(var) = self.parameters.clause(member.param.id)
                {
                    link.target
                        .flows_from_trait_evidence(&mut self.solver, &var);
                }
            }
        }
    }

    fn pending_links(&self) -> usize {
        self.effect_links.len()
    }

    fn settle_links_since(&mut self, start: usize, scheme: &Type) {
        let carried: HashSet<_> = scheme_obligations(&mut self.solver, scheme, self.level)
            .iter()
            .map(|o| o.uid)
            .collect();
        for link in self.effect_links.split_off(start) {
            if self.settle(&link) {
                continue;
            }
            if carried.contains(&link.obligation.uid) {
                // A local expression can create the call one level deeper than the
                // function whose requirement selects its effect. Its member belongs
                // at the function's level so every use can supply it.
                let level = (self.level + 1).min(link.target.level(&self.solver));
                let member = CapabilityVar::fresh(&mut self.solver, level, &link.target.telescope);
                let declared = link
                    .obligation
                    .trait_
                    .effect_assocs
                    .iter()
                    .find(|p| p.param.id == link.assoc)
                    .expect("an effect link names a member of its trait");
                member.set_open_input(&mut self.solver, declared.of_causes);
                declared.bound_variable(&mut self.solver, &member);
                link.target
                    .flows_from_trait_evidence(&mut self.solver, &member);
                link.obligation.add_effect(link.assoc, member);
                continue;
            }
            // The definition does not quantify this judgment. The enclosing run can
            // still select a row before it has to account for all remaining rows.
            self.effect_links.push(link);
        }
    }

    /// Give `link`'s target what answers its obligation: the selected instance's associated
    /// effect type, or the one a requirement in scope gives it. Whether it is settled.
    fn settle(&mut self, link: &EffectLink) -> bool {
        if let Some(instance) = link.obligation.selected_instance() {
            if let Some((_, own)) = instance
                .effect_assocs
                .iter()
                .find(|(id, _)| *id == link.assoc)
            {
                let effect = self.instance_effect(own);
                if link.obligation.effect_is_fixed() {
                    link.target.use_determined_trait_effect(
                        &mut self.solver,
                        &link.obligation,
                        link.assoc,
                        &effect,
                    );
                } else {
                    link.target
                        .flows_from_trait_evidence(&mut self.solver, &effect);
                }
            }
            return true;
        }
        if let [assumption] = link.obligation.assumptions().as_slice()
            && link.obligation.candidates().is_empty()
        {
            if let Some((_, member)) = assumption
                .effect_assoc
                .iter()
                .find(|(id, _)| *id == link.assoc)
                && let Some(var) = self.parameters.clause(member.param.id)
            {
                link.target.use_determined_trait_effect(
                    &mut self.solver,
                    &link.obligation,
                    link.assoc,
                    &var,
                );
            }
            return true;
        }
        false
    }

    /// Record on `var` the items `written` lists, and bound it by them where a clause is
    /// exact. A parameter in the bound is the opened one, which the variable it opened to
    /// names. `written` is normalized (`Self::normalize_written`).
    fn bound_written(
        &mut self,
        var: &Rc<CapabilityVar>,
        written: &crate::ccl::capabilities::CapabilityClause,
        blame: Blame,
    ) {
        self.bound_clause_set(
            var,
            &written.set,
            written.open_requires,
            written.open_causes,
            blame,
        );
    }

    fn bound_clause_set(
        &mut self,
        var: &Rc<CapabilityVar>,
        clauses: &CapabilitySet,
        open_requires: bool,
        open_causes: bool,
        blame: Blame,
    ) {
        let fixed = Self::fixed_clause(clauses);
        // A definition states the listed capabilities even if its body does
        // not contribute them. Its upper limit checks the inference variable.
        self.record_clause(var, &fixed, None);
        let needs_declared = clauses.params.iter().any(|p| {
            if p.of_causes {
                !open_causes
            } else {
                !open_requires
            }
        });
        let declared = needs_declared.then(|| {
            let level = var.level(&self.solver);
            let d = CapabilityVar::fresh(&mut self.solver, level, var.telescope());
            self.record_clause(&d, &fixed, None);
            self.link_declared_parameters(&d, clauses);
            if !open_requires {
                d.define_direction(&mut self.solver, false);
            }
            if !open_causes {
                d.define_direction(&mut self.solver, true);
            }
            d
        });
        self.bound_to_clause(
            var,
            clauses,
            &fixed,
            declared.as_ref(),
            (open_requires, open_causes),
            blame,
        );
    }

    /// The listed part of a clause; parameter occurrences are relations, not
    /// concrete capabilities of the instantiated clause.
    fn fixed_clause(clauses: &CapabilitySet) -> CapabilitySet {
        debug_assert!(
            clauses.requires.iter().all(|r| r
                .ordering()
                .is_none_or(|o| o.capabilities.annotation_clause().is_none())),
            "a normalized clause has no written ordering operands"
        );
        let mut fixed = clauses.clone();
        fixed.params.clear();
        fixed.vars.clear();
        fixed
    }

    fn record_clause(
        &mut self,
        var: &Rc<CapabilityVar>,
        fixed: &CapabilitySet,
        at: Option<NodeId>,
    ) {
        for item in fixed.items() {
            // A source-name diagnostic reports a name outside its scope.
            if !var.in_scope(&item) {
                continue;
            }
            var.record(&mut self.solver, LocatedCapability { item, at });
        }
    }

    /// Check each exact direction against the declaration of that direction.
    /// A fixed limit retains the typed raise constraint available at emission;
    /// a parameter-dependent limit names the provided variable itself.
    fn bound_to_clause(
        &mut self,
        actual: &Rc<CapabilityVar>,
        clauses: &CapabilitySet,
        fixed: &CapabilitySet,
        declared: Option<&Rc<CapabilityVar>>,
        open_directions: (bool, bool),
        blame: Blame,
    ) {
        let (open_requires, open_causes) = open_directions;
        let dynamic = |causes| clauses.params.iter().any(|p| p.of_causes == causes);
        let mut checks = Vec::new();
        for (causes, open) in [(false, open_requires), (true, open_causes)] {
            if open {
                continue;
            }
            let allowed = if dynamic(causes) {
                Capabilities::var(Rc::clone(
                    declared.expect("a parameter supplies a declared set"),
                ))
            } else {
                Capabilities::known(fixed.clone())
            };
            if let Some((_, requires, effects)) =
                checks.iter_mut().find(|(set, _, _)| *set == allowed)
            {
                if causes {
                    *effects = true;
                } else {
                    *requires = true;
                }
            } else {
                checks.push((allowed, !causes, causes));
            }
        }
        for (allowed, of_requires, of_causes) in checks {
            actual.bound_above(
                &mut self.solver,
                Upper {
                    allowed,
                    of_requires,
                    of_causes,
                    forbidden: Default::default(),
                    blame,
                },
            );
        }
    }

    /// Require `std::txn::Realm` of `realm` at `node`. `at` names what needs it, the subject of a
    /// failed obligation's "…, which {at} needs".
    fn require_realm_marker(
        &mut self,
        realm: &Type,
        node: NodeId,
        at: &dyn Fn() -> String,
    ) -> Result<(), LocatedInferError> {
        let trait_ = self.instances.realm_trait().ok_or_else(|| {
            self.raise(InferError::Unsupported(format!(
                "realm `{realm}` requires an instance of `std::txn::Realm`"
            )))
        })?;
        self.require_trait(trait_, node, &[realm], None, at)?;
        Ok(())
    }

    /// Normalize the operands of built-in requirements before recording and bounding a clause.
    fn normalize_written(
        &mut self,
        written: &crate::ccl::capabilities::CapabilityClause,
    ) -> crate::ccl::capabilities::CapabilityClause {
        let restated = Capabilities::from_clause(written.clone())
            .restate_keys(&|name| Some(self.access_key(name)));
        let written = restated
            .clause()
            .expect("key restatement preserves clauses");
        crate::ccl::capabilities::CapabilityClause {
            set: written
                .set
                .map_items(|item| self.normalize_clause_item(item)),
            ..written.clone()
        }
    }

    fn normalize_clause_item(
        &mut self,
        item: crate::ccl::capabilities::CapabilityRef<'_>,
    ) -> Capability {
        use crate::ccl::capabilities::CapabilityRef;
        match item {
            CapabilityRef::Requires(r) => {
                self.stated_capability(Capability::Requires(r.clone())).item
            }
            CapabilityRef::Causes(Effect::Raise(raised)) => {
                let mut raised = raised.clone();
                raised.ty = self.normalize_annotation(&raised.ty);
                Capability::Causes(Effect::Raise(
                    self.instantiation_site(self.current_node_id)
                        .stated_raise(raised),
                ))
            }
            CapabilityRef::Causes(e) => Capability::Causes(e.clone()),
            CapabilityRef::Every(top) => Capability::Every(Every {
                except: top
                    .except
                    .iter()
                    .map(|c| self.normalize_clause_item(c.as_ref()))
                    .collect(),
                ..top.clone()
            }),
            CapabilityRef::Param(p) => Capability::Param(crate::ccl::capabilities::ClauseParam {
                except: p
                    .except
                    .iter()
                    .map(|c| self.normalize_clause_item(c.as_ref()))
                    .collect(),
                ..p.clone()
            }),
        }
    }

    /// Normalize a written type at its accepted and provided positions. An
    /// open direction forwards incoming contributions; an exact direction
    /// provides only its declared set and checks the incoming one.
    fn normalize_capabilities(
        &mut self,
        capabilities: &Capabilities,
        variance: Variance,
    ) -> Capabilities {
        if let Some(set) = capabilities.known_set()
            && !set.params.is_empty()
            && set
                .params
                .iter()
                .all(|p| self.parameters.clause(p.param.id).is_some())
        {
            return self.capability_position(
                set,
                false,
                false,
                Blame::Signature(None),
                None,
                variance,
            );
        }
        let Some(clause) = capabilities
            .clause()
            .filter(|clause| !clause.is_materialized())
        else {
            return capabilities.clone();
        };
        if clause.of_def {
            return Capabilities::none();
        }
        let clause = self.normalize_written(clause);
        self.capability_position(
            &clause.set,
            clause.open_requires,
            clause.open_causes,
            clause.at.map_or(Blame::Signature(None), Blame::Written),
            clause.at,
            variance,
        )
    }

    fn capability_position(
        &mut self,
        clauses: &CapabilitySet,
        open_requires: bool,
        open_causes: bool,
        blame: Blame,
        hole_at: Option<chl_parser::ast::Span>,
        variance: Variance,
    ) -> Capabilities {
        let actual = CapabilityVar::fresh(&mut self.solver, self.level, &self.telescope);
        let declared = if open_requires && open_causes && hole_at.is_none() {
            Rc::clone(&actual)
        } else {
            CapabilityVar::fresh(&mut self.solver, self.level, &self.telescope)
        };
        let fixed = Self::fixed_clause(clauses);
        // The fixed items of an inferred function clause enter at the use.
        // Only a clause with its own source span can blame a written item.
        let at = hole_at.is_none().then_some(self.current_node_id);
        self.record_clause(&declared, &fixed, at);
        self.bound_to_clause(
            &actual,
            clauses,
            &fixed,
            Some(&declared),
            (open_requires, open_causes),
            blame,
        );
        self.link_declared_parameters(&declared, clauses);
        self.infer_clause_parameters(&actual, clauses, &fixed, variance);
        // An exact clause can still infer its effect parameter from the
        // callback that arrives here. Until a callback supplies evidence
        // this port is an open input, not a known-empty capability set.
        let supplies_effect_parameter = variance != Variance::Covariant
            && clauses.params.iter().any(|p| {
                p.of_causes
                    && p.catches.is_none()
                    && matches!(
                        self.parameters.get(p.param.id),
                        Some(ParameterValue::Clause { parameter: None, variable })
                            if variable.open_input(&self.solver)
                    )
            });
        actual.set_open_input(&mut self.solver, open_causes || supplies_effect_parameter);
        if actual.uid != declared.uid {
            if !open_requires {
                for filter in fixed.tops_of(false).filter_map(Filter::supplied_through) {
                    declared.flows_from(&mut self.solver, &actual, filter);
                }
            }
            for (direction, open) in [(false, open_requires), (true, open_causes)] {
                if open {
                    declared.flows_from(
                        &mut self.solver,
                        &actual,
                        Filter {
                            of_causes: Some(direction),
                            while_clause_open: hole_at.is_some(),
                            ..Default::default()
                        },
                    );
                }
            }
        }
        if !open_requires {
            declared.define_direction(&mut self.solver, false);
        }
        if !open_causes {
            declared.define_direction(&mut self.solver, true);
        }
        if let Some(at) = hole_at
            && (open_requires || open_causes)
        {
            declared.mark_hole(&mut self.solver, at, &actual, open_requires, open_causes);
        }
        Capabilities::split(actual, declared)
    }

    /// Each parameter occurrence contributes the set it declares at this
    /// position, through its exclusions and catches.
    fn link_declared_parameters(&mut self, provided: &Rc<CapabilityVar>, clauses: &CapabilitySet) {
        for (p, param) in clauses.params.iter().zip(self.clause_param_vars(clauses)) {
            let mut occurrence = std::borrow::Cow::Borrowed(p);
            if p.catches.is_some() {
                occurrence
                    .to_mut()
                    .map_catch_types(|ty| self.normalize_annotation(ty));
            }
            occurrence.link_to(&mut self.solver, &param, provided);
        }
    }

    /// Input positions determine their parameters from actual contributions
    /// not already in the fixed declaration. Outputs only read the parameters.
    fn infer_clause_parameters(
        &mut self,
        actual: &Rc<CapabilityVar>,
        clauses: &CapabilitySet,
        fixed: &CapabilitySet,
        variance: Variance,
    ) {
        if variance == Variance::Covariant {
            return;
        }
        #[expect(
            clippy::mutable_key_type,
            reason = "capability identities do not read solver state"
        )]
        let stated: std::collections::BTreeSet<_> = fixed.items().collect();
        for (p, param) in clauses.params.iter().zip(self.clause_param_vars(clauses)) {
            if p.catches.is_some() {
                continue;
            }
            let keys = p.argument_transport(true);
            if !p.arguments.is_empty() && keys.is_none() {
                continue;
            }
            param.flows_from(
                &mut self.solver,
                actual,
                Filter {
                    keys,
                    of_causes: Some(p.of_causes),
                    stated: stated.clone(),
                    ..Default::default()
                },
            );
        }
    }

    /// A lookup reads a collection that has already run at its construction.
    /// A compute call instead reads the capabilities latent in the function.
    fn call_capabilities(
        &mut self,
        function: &Type,
        expected: &crate::ccl::ty::FunKind,
        binder: &crate::ccl::FunBinder,
        domain: &Type,
        arguments: &[Expr],
    ) -> Capabilities {
        use crate::ccl::place::EvaluatedKey;
        // An unmarked application can still read a known collection. Its
        // effects run at construction, just as for an explicit lookup.
        if expected.resolved_in(&self.solver).is_data()
            || function
                .fun_kind_of()
                .is_some_and(|k| k.resolved_in(&self.solver).is_data())
            || matches!(function.former(), Type::Fun { capabilities, .. }
                if capabilities.known_set().is_some_and(CapabilitySet::is_empty))
        {
            return Capabilities::none();
        }
        // The expected function's capabilities stand where an unknown callee's type stands.
        // The call expression receives them through a separate variable in the caller's scope.
        let params = binder.parameter_refs();
        // A live clause can acquire a key even when the result type never
        // reads the parameter. Pair slots with actuals by position, including
        // the unnamed parameter of an arrow such as `Int => Int causes _`.
        debug_assert_eq!(params.len(), arguments.len());
        let keys: BTreeMap<_, _> = params
            .iter()
            .zip(arguments)
            .map(|((_, slot), actual)| {
                let key = EvaluatedKey::of(actual).map(|key| match key {
                    EvaluatedKey::Value(n) => self.access_key(&n),
                    key => key,
                });
                (EvaluatedKey::Value(slot.clone()), key)
            })
            .collect();
        let telescope = match function.peel_refinements() {
            Type::Infer(callee) => &callee.telescope,
            _ => &self.telescope,
        };
        let telescope = with_parameter_references(telescope, &params);
        let call = if matches!(expected, crate::ccl::ty::FunKind::Compute)
            && let Type::Infer(callee) = function.peel_refinements()
            && !callee.is_barrier()
        {
            let level = callee.level(&self.solver);
            let source = self
                .shared_call_capabilities
                .entry((callee.uid, binder.parameter_count(), domain.clone()))
                .or_insert_with(|| CapabilityVar::fresh(&mut self.solver, level, &telescope));
            Rc::clone(source)
        } else {
            CapabilityVar::fresh(&mut self.solver, self.level, &telescope)
        };
        let at = Some(self.current_node_id);
        let node = self.node_own_capability_var();
        node.flows_from(
            &mut self.solver,
            &call,
            Filter {
                at,
                keys: KeyTransport::from_keys(keys),
                ..Filter::default()
            },
        );
        Capabilities::var(call)
    }

    /// The term a dependent result reads. Retain the type lets its argument reads
    /// so a later constraint can use the term outside those bindings.
    fn call_argument_term(&mut self, argument: &Expr) -> Expr {
        let passed = crate::ccl::ccl_utils::predicate_term(&mut self.solver, argument);
        if self.predicate_lets.is_empty() {
            passed
        } else {
            let lets: Vec<_> = self.predicate_lets.iter().collect();
            let needed =
                crate::ccl::ty::TypeLet::read_by(&lets, crate::ccl::ccl_utils::free_names(&passed));
            crate::ccl::ty::TypeLet::term_under(&lets, &needed, passed)
        }
    }

    /// Open a scope for the members of a group about to be emitted, standing at the current
    /// position, and enter every member's name into the telescope: each is in lexical scope
    /// throughout the group. [`close_group`](Self::close_group) restores the telescope.
    pub(super) fn open_group(&mut self, members: Vec<GroupMember>) -> Telescope {
        let entry = self.telescope.clone();
        for m in &members {
            self.telescope = self.telescope.extended(m.binding.name.clone());
            // Until it is bound ([`Self::bind_group_member`]), a member's definition is
            // unknown, so a contribution crossing it joins over it.
            self.scope_exits
                .entry(m.binding.name.clone())
                .or_default()
                .push(ScopeExit::Join);
        }
        self.scopes.push_scope();
        self.groups.push(OpenGroup {
            depth: self.scopes.depth() - 1,
            capability_frames: self.capability_frames.len(),
            node_capabilities: self.node_capabilities.len(),
            level: self.level,
            telescope: self.telescope.clone(),
            opened_params: self.parameters.active.len(),
            assumptions: self.assumptions.clone(),
            members,
            in_progress: Vec::new(),
            done: Vec::new(),
        });
        entry
    }

    /// Close the innermost group [`open_group`](Self::open_group) opened, restoring the
    /// telescope it returned.
    pub(super) fn close_group(&mut self, entry: Telescope) -> OpenGroup {
        let group = self.groups.pop().expect("a group is open");
        self.scopes.pop_scope();
        self.telescope = entry;
        group
    }

    /// Run `f` at the position group `g` stands at, as if the emission under way inside it
    /// had not begun: the scopes it opened are set aside, and the level, telescope, open
    /// `Poly` parameters and assumptions are the group's. Everything is restored after.
    pub(super) fn at_group<R>(&mut self, g: usize, f: impl FnOnce(&mut Self) -> R) -> R {
        let group = &self.groups[g];
        let suspended = self.scopes.suspend_above(group.depth + 1);
        let frames = self.capability_frames.split_off(group.capability_frames);
        let nodes = self.node_capabilities.split_off(group.node_capabilities);
        let level = std::mem::replace(&mut self.level, group.level);
        let telescope = std::mem::replace(&mut self.telescope, group.telescope.clone());
        let params = self.parameters.active.split_off(group.opened_params);
        let assumptions = std::mem::replace(&mut self.assumptions, group.assumptions.clone());
        let demand_at = self.demand_at.take();
        let r = f(self);
        self.scopes.resume(suspended);
        self.capability_frames.extend(frames);
        self.node_capabilities.extend(nodes);
        self.level = level;
        self.telescope = telescope;
        self.parameters.active.extend(params);
        self.assumptions = assumptions;
        self.demand_at = demand_at;
        r
    }

    /// Bind a member of group `g` in the group's scope, as [`Typing::scoped_let`] binds a
    /// `let`. Run [`at_group`](Self::at_group), at the group's level.
    pub(super) fn bind_group_member(
        &mut self,
        g: usize,
        binding: &TypedBinding,
        definition: Option<&Expr>,
        let_scheme: LetScheme,
    ) {
        let (entry, exit) = self.let_scope_binding(binding, definition, let_scheme);
        self.solver
            .binder_domains
            .insert(binding.name.clone(), binding.ty.clone());
        *self
            .scope_exits
            .get_mut(&binding.name)
            .and_then(|exits| exits.last_mut())
            .expect("`open_group` records a member's exit") = exit;
        let depth = self.groups[g].depth;
        self.scopes.bind_at(depth, binding.name.clone(), entry);
        self.retain_group_member(&binding.name);
    }

    /// The scheme of a reference whose type is unchanged at this site.
    fn referenced_scheme(&self, rhs: &Expr) -> Option<&PolyScheme> {
        let TypedExprNode::Var(name) = &rhs.node else {
            return None;
        };
        let binding = self.scopes.lookup(name)?;
        (rhs.user_annotation.is_none()
            && binding.generalized
            && !binding.poisoned
            && !self.narrowed.iter().any(|(n, _)| n == name))
        .then_some(&binding.scheme)
    }

    /// The scope entry a `let` binding is bound at under `let_scheme`, at the current level,
    /// and how a type leaves its scope. Shared by [`Typing::scoped_let`] and
    /// [`bind_group_member`](Self::bind_group_member).
    fn let_scope_binding(
        &mut self,
        binding: &TypedBinding,
        definition: Option<&Expr>,
        let_scheme: LetScheme,
    ) -> (Binding, ScopeExit) {
        let (name, bound_ty) = (&binding.name, &binding.ty);
        // An opaque binder carries no definiens, so a type lifted past it keeps
        // the name (`close_let_type`), and what the name means there is the type
        // it is bound at, recorded here.
        let exit = if binding.transparency == BindingTransparency::Opaque {
            self.opaque_binders.insert(name.clone(), bound_ty.clone());
            ScopeExit::Keep
        } else {
            match definition {
                Some(definition)
                    if !matches!(let_scheme, LetScheme::Poisoned)
                        && !matches!(
                            definition.node,
                            TypedExprNode::MutDecl { .. } | TypedExprNode::MutWrite { .. }
                        ) =>
                {
                    // The collection rule has already identified `elements(xs)` with `xs`,
                    // so projecting the keys through either spelling reads the same witness.
                    let definition =
                        crate::ccl::infer::solve::collection_elements_argument(definition)
                            .unwrap_or(definition);
                    // Only a type that carries this definition needs its
                    // transparent local bindings discharged.
                    let definition = LexicalDefinition::source(definition.clone_preserving_ids());
                    self.solver
                        .lexical_definitions
                        .insert(name.clone(), Rc::clone(&definition));
                    ScopeExit::Discharge(definition)
                }
                _ => ScopeExit::Keep,
            }
        };

        let generalize = !matches!(let_scheme, LetScheme::Monomorphic);
        let poisoned = matches!(let_scheme, LetScheme::Poisoned);
        if !matches!(let_scheme, LetScheme::Generalized { .. }) {
            self.reemission.discard(name);
        }
        if generalize {
            self.definition_telescopes
                .insert(name.clone(), self.telescope.clone());
        }
        let declared = || {
            let scheme = match binding.annotation_ty() {
                Some(Type::Poly(poly)) => PolyScheme::from_poly(
                    self.level,
                    crate::ccl::ty::PolyType {
                        body: bound_ty.clone(),
                        ..(**poly).clone()
                    },
                ),
                _ => PolyScheme::poly(self.level, bound_ty.clone()),
            };
            scheme.defined_in(&self.telescope)
        };
        let scheme = match let_scheme {
            // Lower local variables before a generalized sibling can quantify them.
            LetScheme::Monomorphic => PolyScheme::poly(
                self.level + 1,
                crate::ccl::infer::solver::constrain::lower_levels(
                    &mut self.solver,
                    bound_ty,
                    self.level,
                ),
            ),
            LetScheme::Poisoned => declared(),
            LetScheme::Generalized {
                written,
                joins,
                subtypes,
            } => {
                let source = definition.map_or_else(|| self.current_node(), Expr::node_id);
                // A plain alias shares its definition's scheme. An ascription can
                // restrict the interface and always binds at the checked type.
                let alias = definition
                    .filter(|_| matches!(binding.annotation_ty(), None | Some(Type::Hole)))
                    .and_then(|rhs| self.referenced_scheme(rhs))
                    .cloned();
                let scheme = if let Some(scheme) =
                    written.or_else(|| alias.filter(|_| subtypes.is_empty()))
                {
                    debug_assert!(
                        subtypes.is_empty(),
                        "a complete contract must prove its obligations"
                    );
                    scheme
                } else {
                    let _frame = crate::ccl::provenance::enter(
                        source,
                        "infer.generalize_type",
                        crate::ccl::provenance::Nature::Machinery,
                    );
                    declared().generalize_in(
                        &mut self.solver,
                        &self.opaque_binders,
                        &joins,
                        subtypes,
                        &self.instances,
                    )
                };
                #[cfg(test)]
                super::test_helpers::note_kind_bound_count(
                    name,
                    scheme.polymorphic.function_kinds.bounds.len(),
                );
                // A recovered body can still establish its written signature. The module
                // interface filters declarations that recovery left incomplete.
                if self.reported.contains(name) {
                    self.schemes_noted.push(super::NotedScheme {
                        name: name.clone(),
                        source,
                        scope: scheme.reduction.clone(),
                        scheme: Type::Poly(Rc::clone(&scheme.polymorphic)),
                        callable: super::callable_capabilities(bound_ty),
                    });
                }
                scheme
            }
        };
        let entry = Binding {
            scheme,
            generalized: generalize,
            defined_at: self.current_node(),
            poisoned,
        };

        (entry, exit)
    }

    /// The type at the binding a feed, definition, or write names. Place operations check
    /// the shared binding itself, including when a non-place is named as the target.
    pub(super) fn place_binding_type(&mut self, name: &Name) -> Result<Type, LocatedInferError> {
        self.note_use(name);
        match self.scopes.lookup(name) {
            Some(binding) => Ok(binding.scheme.polymorphic.body.clone()),
            None => Err(self.raise(InferError::UnboundVariable(name.to_string()))),
        }
    }

    /// Count a use of `name` toward [`Typing::poisoned_reads`] when its binding is
    /// [poisoned](LetScheme::Poisoned).
    pub(super) fn note_use(&mut self, name: &Name) {
        if self.scopes.lookup(name).is_some_and(|b| b.poisoned) {
            self.poisoned_reads += 1;
        }
    }

    /// The type mismatch of each relation of a capability's type operands that failed since the
    /// last were taken, at the node the capability entered, or at `fallback` where it entered at
    /// none ([`crate::ccl::capabilities::FailedRelation`]). One conflict fails at each variable
    /// holding both sides, in each use's copy too, and each side can arrive second, so a node is
    /// reported once, and so is a pair of items that disagree.
    pub(super) fn take_relation_failures(&mut self, fallback: NodeId) -> Vec<LocatedInferError> {
        let failures = crate::ccl::capabilities::failed_relations(&self.solver);
        let new = failures[self.relations_taken..].to_vec();
        self.relations_taken = failures.len();
        let mut errors = Vec::new();
        for failure in new {
            let node = failure.capability.at.unwrap_or(fallback);
            if self.relation_nodes.contains(&node) {
                continue;
            }
            if let Blame::Agrees(Some(other)) = failure.blame
                && !self
                    .relation_pairs
                    .insert((node.min(other), node.max(other)))
            {
                continue;
            }
            self.relation_nodes.insert(node);
            errors.push(super::relation_error(&mut self.solver, failure, node));
        }
        errors
    }

    /// Enter `node`'s rule, returning the previous node for the caller to
    /// restore. Only [`emit_node`](super::emit::emit_node) calls this.
    pub(super) fn enter_node(&mut self, node: NodeId) -> NodeId {
        self.own_node(node);
        std::mem::replace(&mut self.current_node_id, node)
    }

    fn own_node(&mut self, node: NodeId) {
        if let Some(statement) = self.current_statement {
            self.statement_owners.insert(node, statement);
        }
    }

    /// Every pre-coalesce failure uses the ownership recorded during emission.
    pub(super) fn failure(&self, errors: Vec<LocatedInferError>) -> super::RunFailure {
        let mut seen = HashSet::new();
        let recovered = self
            .failed_nodes
            .iter()
            .copied()
            .chain(errors.iter().map(|e| e.node_id))
            .filter_map(|node| self.statement_owners.get(&node).copied())
            .filter(|statement| seen.insert(*statement))
            .collect();
        super::RunFailure {
            errors,
            recovered,
            coalesced: false,
        }
    }

    /// Restore the node whose rule is running, on both exit paths.
    pub(super) fn leave_node(&mut self, prev: NodeId) {
        self.current_node_id = prev;
    }

    /// Pass the method calls of a statement, still waiting, to the statement enclosing it.
    fn pass_method_calls(&mut self, calls: Vec<DeferredMethod>) {
        self.method_calls
            .last_mut()
            .expect("the program's own method calls are collected throughout")
            .extend(
                calls
                    .into_iter()
                    .filter(|call| call.obligation.is_waiting()),
            );
    }

    /// Place the obligation of the method call `name` on its receiver's type `receiver`,
    /// with a candidate for each of `rows`, and record it with the statement being emitted
    /// (`src/ccl/design/nominal-types.md`, "Method calls"). The selected method's type flows
    /// into `function`, the type of the call's placeholder, `node`.
    pub(super) fn require_method(
        &mut self,
        name: &str,
        rows: Vec<MethodRow>,
        function: &Type,
        receiver: &Type,
        node: NodeId,
    ) -> Result<Rc<TraitObligation>, LocatedInferError> {
        self.own_node(node);
        let call = MethodCall {
            at: RefCell::new((self.level, self.telescope.clone())),
            rows,
            selected: Rc::clone(&self.selected_methods),
        };
        let site = self.instantiation_site(node);
        let obligation = TraitObligation::new_method(
            &mut self.solver,
            &self.instances,
            name,
            call,
            function.clone(),
            site,
            self.demand_at.unwrap_or(Origin::Node(node)),
        );
        // The selected method's requirements are answered by the instances and by the
        // assumptions in scope here, as a call of it where it stands would be.
        obligation.assume(&self.assumptions);
        let position = self.fresh();
        obligation.watch(&mut self.solver, &position, 0);
        self.method_calls
            .last_mut()
            .expect("the program's own method calls are collected throughout")
            .push(DeferredMethod {
                obligation: Rc::clone(&obligation),
                node,
            });
        // The receiver's type reaches the obligation from below, as an operand's does, and a
        // nominal type bounding it from above reaches it too (`traits::notify_upper`).
        self.require_sub(receiver, &position, &|| {
            format!("the receiver of `.{name}(…)`")
        })?;
        Ok(obligation)
    }

    /// Give the pending function variable the selected method's checked instance.
    pub(super) fn deposit_method(
        &mut self,
        call: &TraitObligation,
        ty: Type,
    ) -> Result<(), LocatedInferError> {
        let at = || format!("the method `.{}(…)`", call.trait_.name());
        self.cache.at(
            self.value_at.or(self.here()),
            self.demand_at.or(self.here()),
        );
        let result = call.deposit_method(&mut self.solver, ty, &mut self.cache);
        self.cache
            .report_recorded(&mut self.solver, || EdgeReport::Labeled(at()));
        result.map_err(|e| {
            let failure = self.cache.take_failure();
            let error = map_constrain_err(&mut self.solver, e, &at());
            self.raise(error).with_failure(failure)
        })
    }

    /// Record an obligation of `trait_` over `operand_types`, with a variable back for each of
    /// the associated types `assoc` names, in that order, and the refinement the operator
    /// states of one associated type, if it states one; returns the obligation it placed too.
    /// A bare operand hole supplies no type: the obligation's own position is its inferred type.
    pub(super) fn require_trait_obligation(
        &mut self,
        trait_: Trait,
        operator_node_id: NodeId,
        operand_types: &[&Type],
        assoc: &[Assoc],
        refinement: Option<(Assoc, crate::ccl::RefinementTemplate, &[&Expr])>,
        at: &dyn Fn() -> String,
    ) -> Result<(Vec<Type>, Rc<TraitObligation>), LocatedInferError> {
        let demand = self.prepare_trait_obligation(trait_, operator_node_id, assoc, refinement);
        self.emit_trait_obligation(demand, operand_types, at)
    }

    pub(super) fn prepare_trait_obligation(
        &mut self,
        trait_: Trait,
        operator_node_id: NodeId,
        assoc: &[Assoc],
        refinement: Option<(Assoc, crate::ccl::RefinementTemplate, &[&Expr])>,
    ) -> Rc<TraitObligation> {
        let checks = trait_
            .assocs_in_bounds()
            .filter(|name| !assoc.contains(name));
        let wanted: Vec<(Assoc, Type)> = assoc
            .iter()
            .chain(checks)
            .map(|name| (name.clone(), self.fresh()))
            .collect();
        // The recording covers the operand expressions an output refinement clones, and the
        // nodes a deposit reached from here mints by building it, both at construction and
        // from the `require_sub` narrowing below. So it names the node being typed, as the
        // `Lit` rule's singleton recording does: a mint has nowhere to attach in a recording
        // that names nothing.
        let _f = crate::ccl::provenance::enter(
            self.current_node_id,
            "infer.require_trait",
            crate::ccl::provenance::Nature::Machinery,
        );
        let mut obligation = TraitObligation::new(
            &self.instances,
            trait_,
            wanted,
            operator_node_id,
            self.demand_at.unwrap_or(Origin::Node(operator_node_id)),
        );
        TraitObligation::set_requested_associations(&mut obligation, assoc.len());
        if let Some((assoc, template, operands)) = refinement {
            obligation.refine_output(crate::ccl::infer::solver::traits::OutputRefinement {
                assoc,
                template,
                operands: operands
                    .iter()
                    .map(|operand| {
                        crate::ccl::ty::HeldTerm::new(self.copy_refinement_operand(operand))
                    })
                    .collect(),
            });
        }
        obligation.assume(&self.assumptions);
        obligation
    }

    /// A deferred result refinement reads the value that reached this operand.
    /// Read atomic A-normalization temporaries as their definitions. Source bindings keep
    /// their names until the refinement leaves their scope, as ordinary value reads do.
    fn copy_refinement_operand(&mut self, operand: &Expr) -> Expr {
        use crate::ccl::free_names::{VALUE_READS, names};

        let mut operand = operand.duplicate();
        let mut reads = names(&operand, VALUE_READS);
        for name in self.telescope.iter() {
            if !name.is_anf_temp() || !reads.contains(name) {
                continue;
            }
            let Some(ScopeExit::Discharge(definition)) =
                self.scope_exits.get(name).and_then(|exits| exits.last())
            else {
                continue;
            };
            let definition = Rc::clone(definition.for_type(&mut self.solver));
            let exit = Subst::let_exit(name.clone(), definition);
            if !exit.has_lets() {
                operand = exit
                    .copying(crate::ccl::Ids::Fresh)
                    .apply_expr_in(&mut self.solver, &operand);
                reads = names(&operand, VALUE_READS);
            }
        }
        operand
    }

    pub(super) fn emit_trait_obligation(
        &mut self,
        obligation: Rc<TraitObligation>,
        operand_types: &[&Type],
        at: &dyn Fn() -> String,
    ) -> Result<(Vec<Type>, Rc<TraitObligation>), LocatedInferError> {
        let trait_ = obligation.trait_.clone();
        debug_assert_eq!(operand_types.len(), trait_.arity(), "operands of {trait_}");
        let _f = crate::ccl::provenance::enter(
            self.current_node_id,
            "infer.require_trait",
            crate::ccl::provenance::Nature::Machinery,
        );
        // An operand under a function's witnesses may name them. Give the
        // watched position the same witness placement before flowing in its type.
        let positions: Vec<_> = operand_types
            .iter()
            .enumerate()
            .map(|(i, operand)| {
                let position = self.fresh();
                if let (Type::Infer(copy), Type::Infer(original)) =
                    (&position, operand.peel_refinements())
                {
                    copy.inherit_witness_placement(&mut self.solver, original);
                }
                obligation.watch(&mut self.solver, &position, i as u8);
                position
            })
            .collect();
        // An associated type declared with a bound is below it at every obligation
        // (`docs/chl-spec.md`, "Declaring a trait"). The bound names the trait's operands and
        // associated types, which are this obligation's positions; an associated type this
        // obligation does not ask for is a hole there.
        if !trait_.assoc_bounds_empty() {
            let wanted: Vec<_> = obligation
                .associations()
                .map(|(name, ty)| (name.clone(), ty))
                .collect();
            let mut at_obligation = trait_.params_at(&positions, &wanted);
            for name in trait_.assocs() {
                if let Some(p) = trait_.assoc_param(&name) {
                    at_obligation.entry(p.id).or_insert(Type::Hole);
                }
            }
            for (name, ty) in &wanted {
                let Some(template) = trait_.assoc_bound(name) else {
                    continue;
                };
                // The declaration is a template. Its binders must name the domains of
                // this obligation, not the domains registered by an earlier obligation.
                // Copy before substituting, so the substituted types keep their identities.
                let mut bound = template.clone();
                crate::ccl::scope::freshen_type_binders(&mut bound, crate::ccl::Ids::Fresh);
                name_function_binders(&mut bound);
                let bound =
                    crate::ccl::infer::solver::traits::replace_params(&bound, &at_obligation);
                let bound = self.normalize_annotation(&bound);
                obligation.remember_declared_bound(&self.solver, name, template, &bound);
                self.require_sub(ty, &bound, at)?;
            }
        }
        // A trait whose instances already agree settles here, before any
        // operand is known — the ordinary "all candidates agree" rule reaching its
        // condition immediately, not a special case.
        self.cache.at(
            self.value_at.or(self.here()),
            self.demand_at.or(self.here()),
        );
        let deposited = obligation.try_deposit(&mut self.solver, &mut self.cache);
        self.cache
            .report_recorded(&mut self.solver, || EdgeReport::Labeled(at()));
        if let Err(e) = deposited {
            let failure = self.cache.take_failure();
            return Err({
                let error = map_constrain_err(&mut self.solver, e, &at());
                self.raise(error)
            }
            .with_failure(failure));
        }
        // Operands flow in as ordinary lower bounds, refinements and all. The
        // narrowing hook peels them where the base actually arrives. A hole
        // supplies no lower bound, so only the watched position stands for it.
        for (operand, position) in operand_types.iter().zip(&positions) {
            if !matches!(operand, Type::Hole) {
                self.require_sub(operand, position, at)?;
            }
        }
        let associated = obligation.settle_requested_associations(&mut self.solver, operand_types);
        Ok((associated, obligation))
    }

    /// Type each written bound at the parameters already entered. A family bound's holes
    /// stand under its index binders.
    fn written_parameter_bounds(
        &mut self,
        p: &crate::ccl::ty::PolyParam,
        failed: &mut Option<LocatedInferError>,
    ) -> ParameterBounds {
        // A family parameter's bound on its values is the family over its index types whose
        // every value is the bound, so a hole in it is minted under the binders and may read
        // them (`docs/chl-spec.md`, "Family parameters").
        let stated = match p.kind.family_bound() {
            Some(family) if ParameterValue::clause_direction(Some(family)).is_some() => {
                Some(family.clone())
            }
            Some(family) => {
                let Type::Family { binders, .. } = family else {
                    unreachable!("a family bound carries its typed indices");
                };
                let spelling = p.param.spelling.replace("::", "_").to_lowercase();
                let names: Vec<_> = binders
                    .iter()
                    .map(|_| Name::fresh(format!("__{spelling}_k")))
                    .collect();
                let formals = crate::ccl::subst::family_binders_at_names(
                    &mut self.solver,
                    binders,
                    &names,
                    crate::ccl::Ids::Fresh,
                );
                let body = crate::ccl::subst::family_at_names(&mut self.solver, family, &names);
                Some(Type::family(&mut self.solver, formals, body))
            }
            None => p.bound().cloned(),
        };
        let bound = stated.map(|mut b| {
            if let Err(e) = self.type_annotation_predicates(&mut b) {
                failed.get_or_insert(e);
            }
            self.normalize_annotation(&b)
        });
        // Each type the clause states below and above the parameter, typed and normalized as
        // its bound is. Each names only the parameters before this one, which are open.
        let mut stated = |types: &[(Type, Option<chl_parser::ast::Span>)]| {
            types
                .iter()
                .map(|(t, at)| {
                    let mut t = t.clone();
                    if let Err(e) = self.type_annotation_predicates(&mut t) {
                        failed.get_or_insert(e);
                    }
                    (self.normalize_annotation(&t), *at)
                })
                .collect::<Vec<_>>()
        };
        let lower = stated(&p.lower);
        let upper = stated(&p.upper);
        ParameterBounds {
            bound,
            lower,
            upper,
        }
    }

    /// Check both a function's formal arguments in a closed requirement and
    /// the terms just typed under the binders of a written type. Lowering
    /// records the declared type on a formal before closing its binder.
    fn check_family_indices(
        &mut self,
        app: &crate::ccl::ty::FamilyApp,
        param: &crate::ccl::ty::TypeParam,
    ) -> Result<(), LocatedInferError> {
        for (arg, domain) in app.args.iter().zip(param.index_domains()) {
            let formal;
            let ty = match &arg.term.node {
                TypedExprNode::Var(n) if n.pi_bound_index().is_some() => {
                    formal = self.normalize_annotation(&arg.term.ty);
                    &formal
                }
                _ => &arg.term.ty,
            };
            self.require_sub(ty, domain, &|| {
                let name = match &arg.term.node {
                    TypedExprNode::Var(name) => name.base(),
                    _ => "argument",
                };
                format!(
                    "`{name}` ranges over `{ty}`, and `{}` is a family over `{domain}`",
                    param.spelling
                )
            })?;
        }
        Ok(())
    }

    /// A trait premise can apply a family to a function argument or
    /// to one of its own indices. Only applications of declared families
    /// need checking. A lookup already binds its key in the collection.
    fn written_requirement(
        &mut self,
        poly: &crate::ccl::ty::PolyType,
        requirement: &TraitRequirement,
    ) -> Result<TraitRequirement, LocatedInferError> {
        fn applications<'a>(
            ctx: &InferCtx,
            poly: &crate::ccl::ty::PolyType,
            ty: &'a Type,
            out: &mut Vec<(&'a crate::ccl::ty::FamilyApp, Rc<crate::ccl::ty::TypeParam>)>,
        ) {
            if let Type::FamilyApp(app) = ty
                && !poly.is_member(&app.param)
                && let Some(ParameterValue::Rigid(p)) = ctx.opened_value(app.param.id)
            {
                out.push((app, Rc::clone(p)));
            }
            ty.walk_children(|child| applications(ctx, poly, child, out));
        }

        let mut apps = Vec::new();
        for arg in &requirement.args {
            applications(self, poly, arg, &mut apps);
        }
        if requirement.binders.is_empty() || apps.is_empty() {
            for (app, param) in apps {
                self.check_family_indices(app, &param)?;
            }
            return Ok(requirement.map_types(|t| self.normalize_annotation(t)));
        }

        // An omitted index type can inherit a family's domain, including
        // a still unknown one, when all the applications agree on it.
        let mut checked = requirement.clone();
        for (name, domain) in &mut checked.binders {
            if !matches!(domain, Type::Hole) {
                continue;
            }
            let mut domains = apps
                .iter()
                .flat_map(|(app, p)| app.args.iter().zip(p.index_domains()))
                .filter_map(|(arg, ty)| {
                    matches!(&arg.term.node, TypedExprNode::Var(n) if n == name).then_some(ty)
                });
            if let Some(first) = domains.next()
                && domains.all(|d| crate::ccl::ty::cmp_type_for_term(first, d).is_eq())
            {
                *domain = first.clone();
            }
        }
        let _origin = crate::ccl::provenance::enter(
            self.current_node_id,
            "infer.quantified_requirement",
            crate::ccl::provenance::Nature::Machinery,
        );
        let names: Vec<_> = checked
            .binders
            .iter()
            .map(|(n, _)| Name::fresh_like(n))
            .collect();
        let mut named = checked.with_binders_named(&mut self.solver, &names);
        self.under_written_binders(&mut named.binders, |ctx| {
            for arg in &mut named.args {
                ctx.type_annotation_predicates(arg)?;
            }
            Ok(())
        })?;
        // Nested requirements share the enclosing quantifiers.
        let source: Vec<_> = checked.binders.into_iter().map(|(n, _)| n).collect();
        let checked = named.with_binders_named(&mut self.solver, &source);
        Ok(checked.map_types(|t| self.normalize_annotation(t)))
    }

    /// Type a written telescope from left to right. Each domain sees exactly
    /// the preceding indices, including their declared refinements.
    fn under_written_binders<R>(
        &mut self,
        binders: &mut [(Name, Type)],
        f: impl FnOnce(&mut Self) -> Result<R, LocatedInferError>,
    ) -> Result<R, LocatedInferError> {
        let Some(((name, ty), rest)) = binders.split_first_mut() else {
            return f(self);
        };
        self.type_annotation_predicates(ty)?;
        *ty = self.normalize_annotation(ty);
        self.scoped(name, ty, |ctx| ctx.under_written_binders(rest, f))
    }

    /// A quantified comparison is typed with its own fresh binders, in order.
    /// The same operation substitutes a specialization's family for its parameter.
    fn written_comparison(
        &mut self,
        relation: &crate::ccl::ty::SubtypeRequirement,
    ) -> Result<crate::ccl::ty::SubtypeRequirement, LocatedInferError> {
        let Some(binders) = relation.family_bound_binders() else {
            return Ok(relation.map_types(|ty| self.normalize_annotation(ty)));
        };
        let names: Vec<_> = binders.iter().map(|(n, _)| Name::fresh_like(n)).collect();
        let mut relation = relation.with_binders_named(&names);
        let scope = &mut relation.context.as_mut().unwrap().binders;
        self.under_written_binders(scope, |ctx| {
            for ty in [&mut relation.lower, &mut relation.upper] {
                ctx.type_annotation_predicates(ty)?;
                *ty = ctx.normalize_annotation(ty);
            }
            Ok(())
        })?;
        Ok(relation)
    }

    /// Enter the instances of a retained declaration and emit its written bounds. They
    /// constrain the same replacement as the parameter in the body. No bound is copied
    /// from the graph of the definition checked under opaque parameters.
    pub(super) fn open_specialization_parameters(
        &mut self,
        declaration: Option<&crate::ccl::ty::PolyType>,
        values: Vec<ParameterValue>,
    ) -> Result<(), LocatedInferError> {
        let Some(poly) = declaration else {
            assert!(values.is_empty());
            return Ok(());
        };
        assert_eq!(
            poly.params.len(),
            values.len(),
            "each declared parameter has an instance"
        );
        for (p, value) in poly.params.iter().zip(values) {
            if value.capability().is_some() {
                let premises = value.clause_bounds(p, |id| self.parameters.clause(id));
                let at = self.current_node_id;
                crate::ccl::capabilities::CapabilityScheme {
                    premises,
                    ..Default::default()
                }
                .emit(&mut self.solver, at);
                self.parameters.enter(p.param.id, value);
                continue;
            }
            let mut failed = None;
            let bounds = self.written_parameter_bounds(p, &mut failed);
            if let Some(error) = failed {
                return Err(error);
            }
            let edges = value.bound_edges(bounds, p.bound_at);
            for relation in edges {
                self.require_relation(&relation, &|| {
                    format!("the bound of type parameter `{}`", p.param.spelling)
                })?;
            }
            self.parameters.enter(p.param.id, value);
        }
        for comparison in &poly.subtypes {
            // The call supplies the arguments of a dependent premise. The
            // parameters of the specialization alone cannot discharge it.
            if comparison.reads_function_argument() {
                continue;
            }
            let relation = self.written_comparison(comparison)?;
            self.require_relation(&relation, &|| "a quantified subtype requirement".into())?;
        }
        Ok(())
    }

    fn specialization_members(
        &mut self,
        poly: &Rc<crate::ccl::ty::PolyType>,
        clone: &Expr,
    ) -> Result<(), LocatedInferError> {
        if poly.requires.is_empty() {
            return Ok(());
        }
        let clauses = poly
            .params
            .iter()
            .filter_map(|p| Some((p.param.id, self.parameters.clause(p.param.id)?)))
            .collect();
        let mut requires = poly.requires.clone();
        super::solver::scheme::under_formal_arguments(&mut requires, &clone.ty, &mut self.solver);
        super::emit::require_specialization_members(
            poly,
            &requires,
            clone.node_id(),
            &clauses,
            self,
        )
    }

    fn opened_value(&self, id: crate::ccl::ty::TypeParamId) -> Option<&ParameterValue> {
        self.parameters.get(id)
    }

    /// The type the innermost open `Poly` declaring the type parameter `id` opened it at.
    pub(super) fn opened_param(&self, id: crate::ccl::ty::TypeParamId) -> Option<Type> {
        self.opened_value(id)
            .and_then(ParameterValue::ordinary_type)
    }

    /// What the innermost open `Poly` declaring `param` opened it at. Lowering scopes a
    /// parameter to the definition its `Poly` annotates, and that definition is emitted with
    /// the `Poly` open, so every declared occurrence normalized has one.
    fn declared_param(&self, param: &crate::ccl::ty::TypeParam) -> Type {
        self.opened_param(param.id).unwrap_or_else(|| {
            panic!(
                "type parameter `{}` was normalized outside the right-hand side whose `Poly` \
                 declares it",
                param.spelling
            )
        })
    }

    /// Normalize a user annotation / source type into a solver-ready
    /// `Type`: every `Hole` becomes a fresh inference variable and every
    /// `BarrierHole` a fresh barrier variable, both at the current level. Everything
    /// else — including existing `Infer` vars, the structural variants the
    /// solver operates on, and `Refinement` wrappers (refinements ride the
    /// lattice as refinements) — is kept, recursing to normalize nested holes.
    pub(super) fn normalize_annotation(&mut self, ty: &Type) -> Type {
        let telescope = self.telescope.without_parameter_references().clone();
        self.normalize_annotation_in(ty, &telescope, Variance::Invariant)
    }

    /// A function's kind as lowering wrote it, normalized at `telescope`. The witness binders
    /// riding a data kind normalize like the domain: their types are annotation content at the
    /// enclosing scope. A kind lowering minted, an annotation's hole or a consumer's data kind,
    /// holds nothing of a run, so this run takes a fresh data kind of its own in its place per
    /// occurrence, standing where the annotation does, as a `Hole` is a fresh type.
    fn normalize_fun_kind_in(
        &mut self,
        fun_kind: &crate::ccl::ty::FunKind,
        telescope: &Telescope,
    ) -> crate::ccl::ty::FunKind {
        match fun_kind {
            crate::ccl::ty::FunKind::Data(Some(ws)) => {
                crate::ccl::ty::FunKind::Data(Some(Rc::new(
                    ws.iter()
                        .map(|w| {
                            w.map_types(|t| {
                                self.normalize_annotation_in(t, telescope, Variance::Invariant)
                            })
                        })
                        .collect(),
                )))
            }
            crate::ccl::ty::FunKind::Var(v) if v.home().is_none() => {
                crate::ccl::ty::FunKind::fresh_data_at(&mut self.solver, self.level, telescope)
            }
            other => other.clone(),
        }
    }

    /// A function annotation's domain, normalized. A [`Type::SharedHole`] there names one
    /// data domain, so its variable is marked as one ([`InferVar::names_domain`]): a domain
    /// is the one position where the claim that two positions share a type is an equation
    /// rather than a common bound.
    fn normalize_domain(
        &mut self,
        domain: &Type,
        telescope: &Telescope,
        variance: Variance,
    ) -> Type {
        let normalized = self.normalize_annotation_in(domain, telescope, variance);
        if matches!(domain, Type::SharedHole(_))
            && let Type::Infer(v) = &normalized
        {
            v.mark_named_domain(&mut self.solver);
        }
        normalized
    }

    /// An index term carries the type of its quantified binder.
    fn normalize_index_term(
        &mut self,
        term: &Rc<crate::ccl::ty::HeldTerm>,
        telescope: &Telescope,
    ) -> Rc<crate::ccl::ty::HeldTerm> {
        let ty = match &term.node {
            TypedExprNode::Lit(lit) if matches!(term.ty, Type::Hole) => {
                let _frame = crate::ccl::provenance::enter(
                    term.node_id(),
                    "infer.lit_singleton",
                    crate::ccl::provenance::Nature::Machinery,
                );
                self.lit_singleton(lit)
            }
            _ => self.normalize_annotation_in(&term.ty, telescope, Variance::Invariant),
        };
        if ty == term.ty {
            return Rc::clone(term);
        }
        let expression = term.clone_preserving_ids().with_ty(ty);
        crate::ccl::ty::HeldTerm::derived(expression, term)
    }

    /// Normalize each annotation under its enclosing binders. A named function extends
    /// the telescope for its codomain, so a variable minted there can read the function's
    /// binder. Inside a complete scheme, variance also determines which clause positions
    /// supply evidence about a callback and which consume it ([`Self::infer_clause_parameters`]).
    fn normalize_annotation_in(
        &mut self,
        ty: &Type,
        telescope: &Telescope,
        variance: Variance,
    ) -> Type {
        match ty {
            // A `Hole` annotation means "infer this" → fresh variable, at
            // the current lexical position (it carries the live telescope).
            Type::Hole => Type::Infer(InferVar::fresh_in(&mut self.solver, self.level, telescope)),
            // A barrier is the same "infer this", standing under the opaque binders the body
            // binds, which its lower bounds name and its resolution drops.
            Type::BarrierHole(opaque) => Type::Infer(InferVar::barrier(
                &mut self.solver,
                self.level,
                telescope,
                Rc::clone(opaque),
            )),
            // A `SharedHole` means "infer this, and it is the same one as that":
            // the *first* occurrence of an id mints the variable and every later
            // one reuses it. That identity is the entire mechanism — it is how a
            // desugaring relates two positions whose common type only inference
            // will learn (see [`Type::SharedHole`]).
            Type::SharedHole(id) => self
                .shared_holes
                .entry(*id)
                .or_insert_with(|| {
                    Type::Infer(InferVar::fresh_in(&mut self.solver, self.level, telescope))
                })
                .clone(),
            // A type a finished run left undetermined, reaching this run through what it
            // imports, means "infer this", and is the same one at each occurrence of its id, as
            // a `SharedHole` is.
            Type::Undetermined(id) => self
                .undetermined
                .borrow_mut()
                .entry(*id)
                .or_insert_with(|| {
                    Type::Infer(InferVar::fresh_in(&mut self.solver, self.level, telescope))
                })
                .clone(),
            // An inferred contract can hold the checked definition of a refinement's
            // local name. A hole in its body opens under that name.
            Type::Let(l) => Type::Let(Rc::new(crate::ccl::ty::TypeLet::new(
                l.name.clone(),
                Rc::clone(&l.definition),
                self.normalize_annotation_in(&l.body, &telescope.extended(l.name.clone()), variance),
            ))),
            Type::FamilyApp(app) if app.param.generalized => {
                unreachable!("a generalized family is born after inference")
            }
            Type::FamilyApp(app) if app.lookup_arguments().is_some() => {
                let args = app.args.iter().map(|arg| self.normalize_index_term(&arg.term, telescope)).collect();
                Type::FamilyApp(crate::ccl::ty::FamilyApp::new(Rc::clone(&app.param), args))
            }
            Type::CollectionProjection(p) if p.part == crate::ccl::ty::CollectionPart::Keys => {
                Type::CollectionProjection(p.with_term(self.normalize_index_term(&p.term, telescope)))
            }
            // An abstract family remains an application of its opened parameter. An inferred
            // family's application is processed while the annotation's binders are open.
            Type::FamilyApp(app) if app.param.opened_at.is_none() => {
                let value = self.opened_value(app.param.id).expect("a declared family parameter is open").clone();
                debug_assert!(matches!(value, ParameterValue::Rigid(_))
                    || app.args.iter().all(|arg| matches!(&arg.term.node, TypedExprNode::Var(n) if n.pi_bound_index().is_none())),
                    "an inferred family is applied while its argument binders are open");
                let args = app.args.iter().map(|arg| Rc::clone(&arg.term)).collect();
                value.apply(&mut self.solver, args)
            }
            Type::FamilyApp(_) => ty.clone(),
            // A declared type parameter is the one the innermost open `Poly` declaring it
            // minted.
            Type::Param(param) if param.opened_at.is_none() => self.declared_param(param),
            // A bounded annotation `𝑥 <: 𝑇` means "infer this, subject to `<: 𝑇`"
            // → the same fresh variable, carrying `𝑇` as an upper bound. This is
            // the *only* place `BoundedHole` is consumed; every other pass either
            // rewrites through it structurally or treats it as unreachable.
            //
            // A bound never wraps a **history**, and there is nothing this arm could
            // do if one arrived: [`Type::History`] is invariant in both payloads, so
            // `<: Mut(V, D)` admits exactly `Mut(V, D)` and a variable bounded by it
            // would only lose the shape that `mut_value_type`, the deref coercion,
            // `mut_elim`, and `transact_phase` all dispatch on. Lowering rejects the
            // spelling outright (`lower::stmts::check_mut_decl_annotation`), so a
            // wrapper here means a `Mut` annotation reached a binder without passing
            // that check.
            Type::BoundedHole(bound) if bound.is_place() => {
                unreachable!(
                    "a bounded annotation wraps a history ({bound}); `<:` on a `Mut(…)` \
                     annotation is rejected at lowering"
                )
            }
            Type::BoundedHole(bound) => {
                let v = Type::Infer(InferVar::fresh_in(&mut self.solver, self.level, telescope));
                let bound = self.normalize_annotation_in(bound, telescope, Variance::Invariant);
                // A **local** cache, not `self.cache`: this method takes `&self`,
                // and the memo exists only to break recursion on cyclic bounds.
                // `v` is brand new, so the sole action is pushing one upper edge —
                // there are no lower bounds to close against and nothing to
                // recurse into, so a fresh memo is equivalent to the shared one.
                //
                // The result is discarded because a fresh variable cannot conflict
                // with its first upper bound; a genuine mismatch surfaces later,
                // when a value flows in and fails against this bound.
                let _ = constrain_subtype_in(
                    &mut self.solver,
                    &v,
                    &bound,
                    &mut ConstrainCache::new(),
                    &NoScope,
                );
                v
            }
            // Refinements ride the lattice: keep the wrapper, normalize the
            // inner (so a `Refinement(Hole, r)` source annotation becomes
            // `Refinement(?fresh, r)` rather than losing the refinement).
            Type::Refinement(inner, r) => {
                Type::refined(self.normalize_annotation_in(inner, telescope, variance), r.clone())
            }
            // Structural types are already solver-ready; recurse to
            // normalize any nested holes/refinements. A named function's binder
            // is in scope in its codomain — the annotation's own Pi
            // extends the telescope for the variables minted there.
            Type::Fun {
                binder,
                fun_kind,
                domain: d,
                codomain: c,
                capabilities,
            } => {
                let reads_binder = !binder.is_none()
                    && crate::ccl::subst::references_enclosing_function(c);
                let named;
                let binder = if reads_binder {
                    named = crate::ccl::subst::named_binder(binder);
                    &named
                } else {
                    binder
                };
                let cod_telescope = binder
                    .names()
                    .fold(telescope.clone(), |t, b| t.extended(b.clone()));
                let fun_kind = self.normalize_fun_kind_in(fun_kind, telescope);
                let domain_variance = match fun_kind.resolved_in(&self.solver) {
                    KindPin::Compute => variance.compose(Variance::Contravariant),
                    _ => Variance::Invariant,
                };
                let domain = self.normalize_domain(d, telescope, domain_variance);
                let codomain = if reads_binder {
                    // Bounds on variables minted by normalization refer to the enclosing
                    // binder by its lexical name. Keep the type itself in closed form.
                    let opened = crate::ccl::subst::open_at_binder_in(&mut self.solver, binder, d, c, crate::ccl::Ids::Fresh);
                    let normalized = self.normalize_annotation_in(&opened, &cod_telescope, variance);
                    crate::ccl::subst::close_at_binder(&mut self.solver, binder, &normalized, crate::ccl::Ids::Fresh)
                } else {
                    self.normalize_annotation_in(c, &cod_telescope, variance)
                };
                // The parts are minted for this function, so they sit under the witness
                // binders its kind may have, as an instantiated scheme's do.
                InferVar::place_parts_under(&mut self.solver, &domain, &fun_kind);
                InferVar::place_parts_under(&mut self.solver, &codomain, &fun_kind);
                Type::Fun {
                    binder: binder.clone(),
                    fun_kind,
                    domain: Box::new(domain),
                    codomain: Box::new(codomain),
                    capabilities: {
                        let telescope =
                            with_parameter_references(telescope, &binder.parameter_refs());
                        let previous = std::mem::replace(&mut self.telescope, telescope);
                        let normalized = self.normalize_capabilities(capabilities, variance);
                        self.telescope = previous;
                        normalized
                    },
                }
            }
            Type::Tuple(ts) => Type::Tuple(
                ts.iter()
                    .map(|t| self.normalize_annotation_in(t, telescope, variance))
                    .collect(),
            ),
            Type::OpenTuple(ts) => Type::OpenTuple(
                ts.iter()
                    .map(|t| self.normalize_annotation_in(t, telescope, variance))
                    .collect(),
            ),
            // A component stands under the components before it, as a codomain under its
            // function's binder: a variable minted for a hole there may read them.
            Type::DepTuple(cs) => {
                let names = crate::ccl::subst::tuple_component_names(cs);
                let opened = crate::ccl::subst::open_tuple_components(
                    &mut self.solver, cs, |i, _| crate::ccl::subst::Mapping::Rename(names[i].clone()),
                    crate::ccl::Ids::Fresh,
                );
                let mut inner = telescope.clone();
                let mut out = Vec::with_capacity(cs.len());
                for (name, component) in names.into_iter().zip(opened) {
                    let ty = self.normalize_annotation_in(&component, &inner, variance);
                    inner = inner.extended(name.clone());
                    out.push((Some(name), ty));
                }
                crate::ccl::subst::close_tuple_components(&mut self.solver, &mut out, crate::ccl::Ids::Fresh);
                Type::DepTuple(out)
            }
            // The body is under every binder, as a named function's codomain is under its
            // binder: a variable minted there may read them.
            Type::Family { binders, body } => {
                let mut inner = telescope.clone();
                let mut normalized = Vec::with_capacity(binders.len());
                for (name, domain) in binders {
                    normalized.push((name.clone(), self.normalize_annotation_in(domain, &inner, Variance::Invariant)));
                    if let Some(name) = name {
                        inner = inner.extended(name.clone());
                    }
                }
                let body = if let Some(opened) = crate::ccl::subst::opened_family_body(
                    &mut self.solver,
                    binders,
                    body,
                    crate::ccl::Ids::Fresh,
                ) {
                    let ty = self.normalize_annotation_in(&opened, &inner, variance);
                    let names: Vec<_> = binders.iter().map(|(name, _)| name.clone()).collect();
                    crate::ccl::subst::close_pi_binders(
                        &mut self.solver,
                        &names,
                        &ty,
                        crate::ccl::Ids::Fresh,
                    )
                } else {
                    self.normalize_annotation_in(body, &inner, variance)
                };
                Type::Family {
                    binders: normalized,
                    body: Box::new(body),
                }
            }
            // A family argument's domains are the index types at the other arguments, so they
            // take those arguments' variables rather than minting their own for a hole.
            Type::Nominal(decl, args) => {
                debug_assert!(args.len() <= decl.params().len());
                let mut out: Vec<Type> = decl
                    .params()
                    .iter()
                    .enumerate()
                    .zip(&decl.body().variances)
                    .map(|((i, _), v)| {
                        let t = args.get(i).unwrap_or(&Type::Hole);
                        // A split argument supplies its two sides at opposite polarities below.
                        let position = if *v == Variance::Bipolar && matches!(t, Type::Split { .. }) {
                            variance
                        } else {
                            variance.compose(*v)
                        };
                        self.normalize_annotation_in(t, telescope, position)
                    })
                    .collect();
                for i in 0..out.len() {
                    let domains = decl.family_domains_at(i, &out);
                    if let Type::Family { binders, body } = &mut out[i] {
                        for ((_, d), domain) in binders.iter_mut().zip(domains) {
                            *d = domain;
                        }
                        // A constant family's holes stand for one type at every value of its
                        // binders.
                        if binders.iter().all(|(n, _)| n.is_none()) {
                            mark_constant_family_holes(&mut self.solver,
                                body,
                                &decl.params()[i].spelling,
                            );
                        }
                    }
                }
                Type::Nominal(decl.clone(), out)
            }
            Type::Split { input, output } => Type::Split {
                input: Box::new(self.normalize_annotation_in(input, telescope, variance.compose(Variance::Contravariant))),
                output: Box::new(self.normalize_annotation_in(output, telescope, variance)),
            },
            Type::Record(fs) => Type::Record(
                fs.iter()
                    .map(|(n, t)| (n.clone(), self.normalize_annotation_in(t, telescope, variance)))
                    .collect(),
            ),
            Type::Variant(tags, openness) => Type::Variant(
                tags.iter()
                    .map(|(k, t)| (k.clone(), self.normalize_annotation_in(t, telescope, variance)))
                    .collect(),
                *openness,
            ),
            // Structural recursion like `Fun` — normalizing each child turns a
            // nested `Hole` into a fresh var. (No `Mut`-specific `Hole` logic
            // here; that belongs to a later increment.)
            Type::History {
                function,
                history_kind,
            } => Type::history_over(
                self.normalize_annotation_in(function, telescope, Variance::Invariant),
                *history_kind,
            ),
            // Leaves and existing inference vars pass through unchanged.
            Type::Base(_)
            | Type::UIntRange(_)
            | Type::DataSource(_)
            | Type::ChanDom(..)
            | Type::WitnessRef(_)
            | Type::CollectionProjection(_)
            | Type::Txn(_)
            // An opened type parameter stands for itself in its definition's body.
            | Type::Param(_)
            | Type::Infer(_) => ty.clone(),
            // `emit_let` opens a `Poly` annotation itself, normalizing its bounds
            // and body, and lowering admits a `Poly` only as a `let` annotation.
            Type::Poly(_) => unreachable!(
                "a polymorphic type reached `normalize_annotation`; lowering admits one only \
                 as a `let` annotation, which `emit_let` opens"
            ),
        }
    }
}

#[derive(Clone)]
struct JoinSite {
    variable: Rc<InferVar>,
    node: NodeId,
    /// The demand for this join, absent for a join introduced by a conditional.
    premise: Option<Origin>,
    awaits_operands: bool,
    output: Option<Type>,
    facts: Option<Rc<[Expr]>>,
    assumptions: Vec<Rc<TraitRequirement>>,
}

/// The recorded lexical environment of a constraint checked after emission.
struct TelescopeScope<'a> {
    telescope: &'a Telescope,
    facts: &'a [Expr],
}

impl ScopeEnv for TelescopeScope<'_> {
    fn binder_type(&self, solver: &mut Solver, name: &Name) -> Option<Type> {
        if !self.telescope.contains(name) {
            return None;
        }
        let domain = solver.binder_domains.get(name)?.clone();
        let ty = value_type(solver, &domain)?;
        match solver.lexical_definitions.get(name).cloned() {
            Some(definition) => Some(super::solver::smt::defined_as(
                solver,
                ty,
                definition.held(),
            )),
            None => Some(ty),
        }
    }

    fn facts(&self) -> Vec<Expr> {
        self.facts.iter().map(Expr::clone_preserving_ids).collect()
    }

    fn is_skip_smt(&self) -> bool {
        false
    }
}

impl InferCtx {
    fn record_join_site(
        &mut self,
        ty: &Type,
        node: NodeId,
        from_premise: bool,
        awaits_operands: bool,
        output: Option<Type>,
    ) {
        if let Type::Infer(var) = ty.peel_refinements() {
            let facts = (from_premise && output.is_some() && !self.facts.is_empty())
                .then(|| self.facts.iter().map(Expr::clone_preserving_ids).collect());
            let assumptions = if from_premise {
                self.assumptions
                    .iter()
                    .filter(|row| row.trait_.is_std(StdTrait::Join))
                    .cloned()
                    .collect()
            } else {
                Vec::new()
            };
            self.join_sites.push(JoinSite {
                variable: Rc::clone(var),
                node,
                premise: from_premise.then(|| self.demand_at.unwrap_or(Origin::Node(node))),
                awaits_operands,
                output,
                facts,
                assumptions,
            });
        }
    }

    pub(super) fn emit_join_requirement(
        &mut self,
        requirement: &TraitRequirement,
        args: &[Type],
        node: NodeId,
        at: &dyn Fn() -> String,
    ) -> Result<(), LocatedInferError> {
        let [Type::Tuple(operands)] = args else {
            unreachable!("a join has one tuple operand");
        };
        let output = requirement.assoc.first().map(|(_, ty)| ty.clone());
        if let Some(assumed) = Self::assumed_join(&mut self.solver, &self.assumptions, operands) {
            if output.is_none() {
                return Ok(());
            }
            if let (Some((_, assumed)), Some(output)) = (assumed.assoc.first(), &output) {
                self.require_sub(assumed, output, at)?;
                self.require_sub(output, assumed, at)?;
                return Ok(());
            }
        }
        // A premise under formal arguments can be proved by the expected signature.
        // Its argument edges may still be pending while the function value is read.
        let awaits_operands = !requirement.binders.is_empty()
            && self.assumptions.iter().any(|row| {
                row.join_alternatives()
                    .is_some_and(|known| known.len() == operands.len())
            });
        let result = self.fresh();
        for operand in operands {
            self.record_join_operand(&result, operand, false);
            if !awaits_operands {
                self.require_sub_at(operand, &result, at, requirement.at.or(self.here()))?;
            }
        }
        if !awaits_operands && let Some(output) = &output {
            self.require_sub(&result, output, at)?;
        }
        self.record_join_site(&result, node, true, awaits_operands, output);
        Ok(())
    }

    fn assumed_join(
        solver: &mut Solver,
        assumptions: &[Rc<TraitRequirement>],
        operands: &[Type],
    ) -> Option<Rc<TraitRequirement>> {
        use crate::ccl::ty::cmp_type_for_term;
        for assumption in assumptions.iter().rev() {
            let Some(expected) = assumption.join_alternatives() else {
                continue;
            };
            if !assumption.binders.is_empty() || expected.len() != operands.len() {
                continue;
            }
            let matches = solver.read(|solver| {
                operands.iter().zip(expected).all(|(actual, expected)| {
                    cmp_type_for_term(actual, expected).is_eq()
                        || value_type(solver, actual)
                            .is_some_and(|actual| cmp_type_for_term(&actual, expected).is_eq())
                })
            });
            if matches {
                return Some(Rc::clone(assumption));
            }
        }
        None
    }

    pub(super) fn check_joins_since(
        &mut self,
        checkpoint: usize,
        definition_level: Option<Level>,
    ) -> (Vec<TraitRequirement>, Vec<LocatedInferError>) {
        let mut joins = Vec::new();
        let mut errors = Vec::new();
        for site in self.join_sites.split_off(checkpoint) {
            let variable = &site.variable;
            let types = self.join_operands.remove(&variable.uid);
            let bounds = variable.bounds(&self.solver);
            if site.premise.is_none()
                && (definition_level.is_none()
                    || bounds.lower().len() + bounds.incoming_variables().len() < 2)
            {
                continue;
            }
            let closed = site.premise.is_none()
                && bounds.incoming_variables().is_empty()
                && bounds.lower().iter().all(|bound| {
                    bound.self_subst.is_id()
                        && bound.ty_subst.is_id()
                        && super::solver::generalize::closed_witness(&bound.ty)
                });
            if closed {
                continue;
            }
            if site.premise.is_none()
                && super::solver::generalize::has_identical_lower_terms(
                    &self.solver,
                    self.level,
                    variable,
                    &self.non_returning_types,
                )
            {
                continue;
            }
            let ty = Type::Infer(Rc::clone(variable));
            if let Some(demand) = site.premise {
                let assumed = types
                    .as_ref()
                    .and_then(Option::as_deref)
                    .and_then(|operands| {
                        Self::assumed_join(&mut self.solver, &site.assumptions, operands)
                    });
                if assumed.is_some() && site.output.is_none() {
                    continue;
                }
                let assumed_output = assumed.as_ref().and_then(|row| row.assoc.first());
                if site.awaits_operands {
                    let scope = TelescopeScope {
                        telescope: &variable.telescope,
                        facts: site.facts.as_deref().unwrap_or_default(),
                    };
                    let mut cache = ConstrainCache::new();
                    cache.at(Some(Origin::Node(site.node)), Some(demand));
                    let mut constrain = |lower, upper| {
                        constrain_subtype_in(&mut self.solver, lower, upper, &mut cache, &scope)
                    };
                    let checked = match (assumed_output, &site.output) {
                        (Some((_, assumed)), Some(output)) => {
                            constrain(assumed, output).and_then(|()| constrain(output, assumed))
                        }
                        _ => types
                            .as_ref()
                            .and_then(Option::as_deref)
                            .unwrap_or_default()
                            .iter()
                            .try_for_each(|operand| constrain(operand, &ty))
                            .and_then(|()| {
                                site.output
                                    .as_ref()
                                    .map_or(Ok(()), |output| constrain(&ty, output))
                            }),
                    };
                    if let Err(error) = checked {
                        errors.push(
                            LocatedInferError::new(
                                map_constrain_err(&mut self.solver, error, "the output of Join"),
                                site.node,
                            )
                            .with_failure(cache.take_failure()),
                        );
                        continue;
                    }
                    if assumed_output.is_some() {
                        continue;
                    }
                }
                let joined = match assumed_output {
                    Some((_, output)) => Ok(output.clone()),
                    None => self
                        .solver
                        .read(|solver| super::solve::resolve_join(solver, &ty)),
                };
                match joined {
                    Err(error) => {
                        let mut located = LocatedInferError::new(
                            super::map_coalesce_err(error, "this type"),
                            site.node,
                        )
                        .with_failure((None, Some(demand)));
                        self.solver.read(|solver| {
                            if let Some(position) = super::solve::failing_position(solver, &ty) {
                                for (origin, contribution) in position.origins.contributions() {
                                    located.related.add_contribution(
                                        origin,
                                        coalesce_for_error(solver, contribution),
                                    );
                                }
                            }
                        });
                        errors.push(located);
                        continue;
                    }
                    Ok(joined) => {
                        if let Some(output) = &site.output
                            && !crate::ccl::subst::type_contains_infer(&joined)
                        {
                            // An associated type is the join. An independent
                            // lower bound on Output must fit the computed type.
                            // Compare the contributions independently. Writing a
                            // snapshot of the join back onto its output would
                            // bound later contributions from the alternatives.
                            let answer = self
                                .solver
                                .read(|solver| super::solve::resolve_join(solver, output));
                            let answer = match answer {
                                Ok(ty) => ty,
                                Err(error) => {
                                    errors.push(LocatedInferError::new(
                                        super::map_coalesce_err(error, "the output of Join"),
                                        site.node,
                                    ));
                                    continue;
                                }
                            };
                            let scope = TelescopeScope {
                                telescope: &variable.telescope,
                                facts: site.facts.as_deref().unwrap_or_default(),
                            };
                            let mut cache = ConstrainCache::new();
                            cache.at(Some(Origin::Node(site.node)), Some(demand));
                            if let Err(error) = constrain_subtype_in(
                                &mut self.solver,
                                &answer,
                                &joined,
                                &mut cache,
                                &scope,
                            ) {
                                errors.push(LocatedInferError::new(
                                    map_constrain_err(
                                        &mut self.solver,
                                        error,
                                        "the output of Join",
                                    ),
                                    site.node,
                                ));
                                continue;
                            }
                        }
                    }
                }
                if assumed_output.is_some() {
                    continue;
                }
            }
            let (Some(level), Some(operands)) = (definition_level, types.flatten()) else {
                continue;
            };
            if operands.len() > 1 {
                if level > 0 && super::solver::generalize::reads_captures(&self.solver, level, &ty)
                {
                    self.join_sites.push(site.clone());
                    self.join_operands
                        .insert(variable.uid, Some(operands.clone()));
                }
                joins.push(TraitRequirement {
                    trait_: self.std_trait(StdTrait::Join),
                    args: vec![Type::Tuple(operands)],
                    assoc: site
                        .output
                        .clone()
                        .into_iter()
                        .map(|ty| (Assoc::output(), ty))
                        .collect(),
                    effect_assoc: Vec::new(),
                    terms: Vec::new(),
                    binders: Vec::new(),
                    output_refinement: None,
                    at: site.premise.or(Some(Origin::Node(site.node))),
                    obligation_source: None,
                });
            }
        }
        (joins, errors)
    }

    pub(super) fn require_membership(
        &mut self,
        ty: &Type,
        kind: &crate::ccl::ty::TypeKind,
        at: &dyn Fn() -> String,
    ) -> Result<(), LocatedInferError> {
        let scope = SolverScope {
            scopes: &self.scopes,
            opaque_binders: &self.opaque_binders,
            scope_exits: &self.scope_exits,
            facts: &self.facts,
        };
        self.cache.at(
            self.value_at.or(self.here()),
            self.demand_at.or(self.here()),
        );
        let result = super::solver::constrain::constrain_membership(
            &mut self.solver,
            ty,
            kind,
            &mut self.cache,
            &scope,
        );
        result.map_err(|e| self.located_failure(e, at))
    }

    pub(super) fn settle_bounds(
        &mut self,
        start: usize,
        generalize: Option<Level>,
    ) -> Result<Vec<crate::ccl::ty::SubtypeRequirement>, LocatedInferError> {
        if self.cache.pending_bounds() == start {
            return Ok(Vec::new());
        }
        let at = || "this call".to_string();
        self.cache.at(self.here(), self.here());
        let result = self
            .cache
            .settle_bounds(&mut self.solver, start, generalize);
        self.cache
            .report_recorded(&mut self.solver, || EdgeReport::Labeled(at()));
        result.map_err(|e| {
            // The walk has left the call that supplied the constraint.
            // Its enclosing node may even belong to another file.
            let failure = self.cache.take_failure();
            let node = match failure {
                (Some(Origin::Node(node)), _) | (_, Some(Origin::Node(node))) => node,
                _ => self.current_node_id,
            };
            self.failure_at(e, &at, node, failure)
        })
    }

    pub(super) fn require_relation(
        &mut self,
        relation: &crate::ccl::ty::SubtypeRequirement,
        at: &dyn Fn() -> String,
    ) -> Result<(), LocatedInferError> {
        self.with_demand_at(relation.origins.1, |ctx| {
            let scope = SolverScope {
                scopes: &ctx.scopes,
                opaque_binders: &ctx.opaque_binders,
                scope_exits: &ctx.scope_exits,
                facts: &ctx.facts,
            };
            ctx.cache.at(
                relation.origins.0.or(ctx.value_at).or(ctx.here()),
                ctx.demand_at.or(ctx.here()),
            );
            let result = super::solver::constrain::constrain_subtype_premise(
                &mut ctx.solver,
                relation,
                &mut ctx.cache,
                &scope,
            );
            ctx.cache
                .report_recorded(&mut ctx.solver, || EdgeReport::Labeled(at()));
            result.map_err(|e| ctx.located_failure(e, at))
        })
    }

    fn require_sub_at(
        &mut self,
        sub: &Type,
        sup: &Type,
        at: &dyn Fn() -> String,
        value_at: Option<Origin>,
    ) -> Result<(), LocatedInferError> {
        self.require_sub_under_at((sub, &Subst::id()), (sup, &Subst::id()), at, value_at)
    }

    fn require_sub_under_at(
        &mut self,
        sub: (&Type, &Subst),
        sup: (&Type, &Subst),
        at: &dyn Fn() -> String,
        value_at: Option<Origin>,
    ) -> Result<(), LocatedInferError> {
        let scope = SolverScope {
            scopes: &self.scopes,
            opaque_binders: &self.opaque_binders,
            scope_exits: &self.scope_exits,
            facts: &self.facts,
        };
        self.cache.at(value_at, self.demand_at.or(self.here()));
        let result =
            constrain_subtype_with_substs(&mut self.solver, sub, sup, &mut self.cache, &scope);
        self.cache
            .report_recorded(&mut self.solver, || EdgeReport::Labeled(at()));
        result.map_err(|e| self.located_failure(e, at))
    }

    /// The node under emission, as the origin of the edges its rule draws.
    fn here(&self) -> Option<Origin> {
        Some(Origin::Node(self.current_node_id))
    }

    /// [`Typing::bind_annotation`], raising `mismatch()` on a conflict.
    ///
    /// `mismatch` runs after an edge, in two cases: when the edge records an upper bound on a
    /// barrier variable, whose report it renders whether or not the edge holds, and when the
    /// edge fails. A failing edge that also recorded a barrier bound builds the error once, for
    /// both. Either way `mismatch` reads the bounds as they stood before the edge, which sets
    /// aside the bounds of each variable it writes (`Solver::set_aside_bounds`): a failing
    /// edge can record bounds before it fails, and the message shows the inferred type the
    /// annotation was compared with (`src/ccl/design/type-inference.md`, "An annotation
    /// mismatch shows the type before the edge"). Nearly every ascription holds and records no
    /// barrier bound, so nearly none resolves anything for its message.
    fn reconcile_annotation(
        &mut self,
        inferred: &Type,
        ann: &Type,
        variance: Variance,
        mismatch: impl Fn(&mut Solver) -> InferError,
    ) -> Result<Type, LocatedInferError> {
        // Shared by *binder* annotations (trait call sites in the emit rules)
        // and *node* annotations (`emit_node`'s `user_annotation` tail) — the
        // reconciliation is identical: annotation wins on success, conflict
        // surfaces as AnnotationMismatch.
        //
        // **One-way**: `inferred <: ann`. An ascription `x: T = e` needs exactly
        // that — the value must be usable where `T` is expected — and nothing more.
        //
        // The reverse edge (`ann <: inferred`) additionally rejects a value whose
        // inferred type is a *strict subtype* of its annotation, which is a sound
        // widening, not an error: `x: Int = 1` with `1 : {Int | __elem == 1}`, a
        // variant inferred as `{A}` annotated at the wider `{A | B}`, or `0..3⤇V`
        // ascribed at `List(V)`. It was harmless only while every source annotation
        // was a `Type::Base` leaf, where the two directions coincide; singleton
        // literals and source-reachable collection/`UIntRange` annotations both make
        // the over-restriction live. Worse for collections: a two-way `List`
        // annotation would demand `Σ <: 0..3⤇V` (consuming the sum *against the value*),
        // a coercion with no sound denotation. One-way leaves a collection annotation
        // to be met by the Σ rule, which is the only edge into a sum — a bare `0..3⤇V`
        // does not reach `List(V)` at all without a `box`
        // (`src/ccl/design/type-inference.md`, "Only a term builds a sum").
        //
        // Information still flows *from* the annotation, so "annotation wins" is
        // preserved: against a `Hole`-based annotation (`channelize`'s filter-feed
        // `Fun(Refinement(Hole, r), Hole)`) the forward edge demands the
        // annotation's refinement of an inferred variable, and the refinement rule
        // flows that deficit onto it rather than rejecting. What changes is *when* a
        // genuine conflict surfaces: at coalesce rather than immediately.
        //
        // This is for *ascriptions* only. A lambda **parameter** annotation is
        // not reconciled here at all: `emit_lambda` binds the param directly at
        // its annotation (bidirectional checking mode), so a conflicting body use
        // fails at the use site rather than through any annotation edge.
        // An unnamed annotation function over a *named* inferred one adopts the
        // inferred Pi binder before normalizing — the same preservation
        // `emit_cast` performs on a cast value's binder, for the same reason: a
        // dependent codomain flowing into the annotation's codomain slot
        // references the binder, and the adopted name is what gives that edge
        // its correspondence and puts the binder in the telescope of the
        // variables normalization mints inside the codomain (the group-by
        // lowering's `data_fun(key_ty, Hole)` annotation over `λ __gb_k → …`
        // is the exercising case). The adopted name is a spelling and an
        // opening address; the annotation states no claim of its own about the
        // binder.
        //
        // One layer: the outermost function only, so an annotation nested two
        // dependent functions deep adopts the outer binder and not the inner. No
        // shape reaching here carries two — a nested group-by resolves to
        // `(Int ⤇ (Int ⤇ Int))`, with the key binders discharged — and the
        // recursion would need the annotation and the inferred type to agree on
        // depth, which nothing establishes at this edge.
        //
        // A history's function adopts the same way: it is a `Fun` whose binder is named where
        // a position's value reads the position (`Type::History`), so a feed declared
        // `x: Feed(_)` over a channel keyed by its position keeps the key.
        fn function_layer(ty: &Type) -> &Type {
            debug_assert!(
                !matches!(ty.peel_refinements(), Type::Let(_))
                    || !matches!(ty.former(), Type::History { .. }),
                "a history under a type `let`: {ty}"
            );
            match ty.peel_refinements() {
                Type::History { function, .. } => function,
                other => other,
            }
        }
        fn function_layer_mut(ty: &mut Type) -> &mut Type {
            let mut cur = ty;
            while let Type::Refinement(inner, _) = cur {
                cur = inner;
            }
            match cur {
                Type::History { function, .. } => function,
                other => other,
            }
        }
        let adopted;
        let ann_to_normalize = match (function_layer(inferred), function_layer(ann)) {
            // A parameter list's binder is its length, a claim an annotation writing its domain
            // makes for itself, so a parameter list is adopted only by an annotation leaving
            // its domain to inference, as a `def`'s clauses do (`_ => _ causes E`).
            (
                Type::Fun { binder: b, .. },
                Type::Fun {
                    binder: crate::ccl::FunBinder::None,
                    domain: ann_domain,
                    ..
                },
            ) if !b.is_none()
                && (b.parameter_count().is_none() || matches!(**ann_domain, Type::Hole)) =>
            {
                let mut named = ann.clone();
                // Name the function layer `function_layer` matched; refinement wrappers
                // and a history stay outside it. The walk peels exactly what that match
                // peeled, so it lands on that same function.
                let Type::Fun { binder, .. } = function_layer_mut(&mut named) else {
                    unreachable!(
                        "`function_layer` matched a `Fun` on this annotation, and \
                         `function_layer_mut` peels the same layers, so it lands on it"
                    )
                };
                *binder = b.clone();
                adopted = named;
                &adopted
            }
            _ => ann,
        };
        let ann_simple =
            self.normalize_annotation_in(ann_to_normalize, &self.telescope.clone(), variance);
        let scope = SolverScope {
            scopes: &self.scopes,
            opaque_binders: &self.opaque_binders,
            scope_exits: &self.scope_exits,
            facts: &self.facts,
        };
        self.cache.at(self.here(), self.here());
        self.solver.set_aside_bounds();
        let result = constrain_subtype_in(
            &mut self.solver,
            inferred,
            &ann_simple,
            &mut self.cache,
            &scope,
        );
        let mut before = self.solver.bounds_before();
        let mut mismatch = |solver: &mut Solver| before.read(solver, &mismatch);
        let failed = result.is_err();
        // A value reaching a type chosen outside a binder it reads is refused for that, whatever
        // else the annotation states: the remedy is a family that names the binder. A shape the
        // solver does not compile is that gap, not a mismatch with the annotation.
        if let Err(
            err @ (crate::ccl::infer::solver::ConstrainError::ParamReadsBinder { .. }
            | crate::ccl::infer::solver::ConstrainError::NotCompiledYet(_)),
        ) = result
        {
            let refused = map_constrain_err(&mut self.solver, err, "annotation");
            self.settle_annotation_edge(true, |_| refused.clone())?;
        }
        // Report an invalid predicate in preference to a failed comparison against it.
        let impure = failed
            .then(|| impure_annotation(&mut self.solver, ann))
            .flatten();
        self.settle_annotation_edge(failed, |solver| {
            impure
                .as_ref()
                .map_or_else(|| mismatch(solver), |error| error.error.clone())
        })
        .map_err(|error| impure.unwrap_or(error))?;

        Ok(ann_simple)
    }

    /// After one of [`Self::reconcile_annotation`]'s edges: report any barrier bound it recorded,
    /// and raise on failure, rendering `mismatch()` once for both.
    fn settle_annotation_edge(
        &mut self,
        failed: bool,
        mut mismatch: impl FnMut(&mut Solver) -> InferError,
    ) -> Result<(), LocatedInferError> {
        if !failed {
            if self.cache.holds_unreported() {
                let error = mismatch(&mut self.solver);
                self.cache
                    .report_recorded(&mut self.solver, || EdgeReport::Fixed(error));
            }
            return Ok(());
        }
        let error = mismatch(&mut self.solver);
        self.cache
            .report_recorded(&mut self.solver, || EdgeReport::Fixed(error.clone()));
        let failure = self.cache.take_failure();
        Err(self.raise(error).with_failure(failure))
    }

    /// [`Typing::scoped`], recording how a type leaves the binder's scope.
    fn scoped_exiting<R>(
        &mut self,
        name: &Name,
        ty: &Type,
        exit: ScopeExit,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        self.solver.binder_domains.insert(name.clone(), ty.clone());
        self.scope_exits.entry(name.clone()).or_default().push(exit);
        self.scopes.push_scope();
        // Monomorphic binder: lambda params and pattern/loop binders are not
        // generalized. The scheme's cutoff is the *current* level, not 0:
        // these binders' variables are minted at `self.level` (a `let` RHS may
        // have bumped it), and a cutoff below that would wrongly quantify them,
        // freshening the binder on every use and severing it from its body
        // constraints. `poly(self.level, ty)` quantifies nothing at this level,
        // so `instantiate` returns the binder's variables verbatim.
        self.scopes.bind(
            name,
            Binding {
                scheme: PolyScheme::poly(self.level, ty.clone()),
                generalized: false,
                defined_at: self.current_node(),
                poisoned: false,
            },
        );
        self.bind_capability_name(name, ty, false, None, false);
        let r = self.under_binder(name, f);
        self.scopes.pop_scope();
        self.scope_exits.get_mut(name).and_then(Vec::pop);
        r
    }

    /// A place received through a joined binder contributes to its incoming contract,
    /// outside that binder. Its aliases do not introduce a new storage scope.
    fn contribution_crossing(
        &self,
        target: &Name,
        history: &Type,
    ) -> Option<(Telescope, Vec<Name>)> {
        let origin = target;
        if matches!(self.exit_of(origin), ScopeExit::Join) {
            let (scope, mut crossed) = self.telescope.split_at(origin)?;
            let parameter_group = |name: &Name| {
                self.solver
                    .parameter_groups
                    .get(name)
                    .map(|(group, _)| group)
            };
            let group = parameter_group(origin).unwrap_or(origin);
            let named = crate::ccl::subst::type_free_vars(history);
            let mut parameters = Vec::new();
            let mut reached_group = false;
            for name in scope.iter() {
                debug_assert!(
                    parameter_group(origin).is_none() || parameter_group(name) == Some(group),
                    "a source signature contains only parameters in its group",
                );
                if name == origin || !named.contains(name) {
                    parameters.push(name.clone());
                }
                if name == group {
                    reached_group = true;
                    break;
                }
            }
            debug_assert!(
                reached_group,
                "the first parameter of a source signature is in its telescope"
            );
            crossed.extend(parameters.iter().cloned());
            Some((
                scope.rescoped(|name| parameters.contains(name), []),
                crossed,
            ))
        } else {
            self.telescope.split_at(origin)
        }
    }

    /// Record `contribution <: history`: a feed, define or write into the history `target`
    /// binds, made at the current position.
    ///
    /// `history` stands where `target` is bound, and the write stands inside every binder
    /// entered since, so `contribution` can name binders `history` cannot. The edge carries
    /// each crossed binder's scope exit, innermost first ([`ScopeExit`]): a transparent `let`
    /// is discharged, and a binder taking several values is joined over, so the history's
    /// type is the join of the contribution over every value it takes
    /// (`src/ccl/design/type-inference.md`, "A contribution crosses the binders after its
    /// target"). A kept binder inside a joined one of the crossing is joined too: it holds one
    /// value per value of the binder around it.
    pub(super) fn require_contribution(
        &mut self,
        target: &Name,
        contribution: &Type,
        history: &Type,
        at: &dyn Fn() -> String,
    ) -> Result<(), LocatedInferError> {
        let Some((target_scope, crossed)) = self.contribution_crossing(target, history) else {
            return self.require_sub(contribution, history, at);
        };
        self.note_varying_binders(&crossed);
        let exits = self.exits(&crossed, &[]);
        if exits.is_id() {
            return self.require_sub(contribution, history, at);
        }
        // The contribution reaches `history` through a variable standing where `target` is
        // bound, whose lower edge carries the exits, as a `let`'s lifted type does
        // (`close_let_type`): the contribution is usually a variable whose refinements
        // arrive as bounds, so the exits apply when the solver forces the edge.
        //
        // A binder the exits keep stays in the contribution's type, erased before any consumer
        // of it runs ([`ScopeExit::Keep`]), so the variable's scope holds it, as a feed's row
        // does ([`Self::feed_row`]).
        let joined = self.joined_in_crossing(&crossed);
        let mut scope = target_scope;
        for (name, joined) in crossed.iter().zip(joined).rev() {
            if !joined && matches!(self.exit_of(name), ScopeExit::Keep) {
                scope = scope.extended(name.clone());
            }
        }
        let crossing = InferVar::fresh_in(&mut self.solver, self.level, &scope);
        let bound = Bound::with_subst(&mut self.solver, contribution.clone(), exits);
        enforce_bound_scope(&mut self.solver, &crossing, "lower", &bound);
        crossing
            .bounds_mut(&mut self.solver)
            .lower_mut()
            .push(bound);
        self.require_sub(&Type::Infer(crossing), history, at)
    }

    /// The type of the row a feed of a value of type `value` into `target` contributes,
    /// stated among the loops between `target` and the feed: `value` with every other binder
    /// of that crossing exited as [`Self::require_contribution`] exits it. A loop's variable
    /// and position stay, so the row reads the item a loop is at where `value` does. A read
    /// of a mutable variable is such a binder, so the row reads none
    /// (`src/ccl/design/mutability.md`, "A read is named while inference runs").
    ///
    /// The row is what a tap of the feed carries once mutability elimination folds the loops
    /// into recurrences (`mut_elim::FeedSite`). The channel's own row type is no substitute:
    /// a channel fed from one place reads the loops through its key, which the writer's
    /// parameter does not hold.
    ///
    /// A `target` bound by a joined binder, a `def`'s parameter or a pattern's binder, holds a
    /// channel that arrives through the binder. The row is then `channel`'s value type, the
    /// contract the call's argument edge carries to the caller
    /// (`src/ccl/design/type-inference.md`, "A contribution crosses the binders after its target").
    pub(super) fn feed_row(&mut self, target: &Name, value: &Type, channel: &Type) -> Type {
        if matches!(self.exit_of(target), ScopeExit::Join) {
            let channel = channel.lets_distributed();
            let Type::Fun { codomain, .. } = channel.peel_refinements() else {
                unreachable!(
                    "a feed's channel is the data function `domain ⤇ value`, got {channel}"
                )
            };
            return (**codomain).clone();
        }
        let Some((_, crossed)) = self.telescope.split_at(target) else {
            return value.clone();
        };
        let loops = &self.loop_sources;
        let is_loop =
            |n: &Name| loops.contains_key(n) || loops.values().any(|l| l.position_binder == *n);
        let exits = exits_but(&mut self.solver, &self.scope_exits, &crossed, &[], &is_loop);
        if exits.is_id() {
            return value.clone();
        }
        let joined = self.joined_in_crossing(&crossed);
        let left: HashSet<&Name> = crossed
            .iter()
            .zip(&joined)
            .filter(|(n, joined)| {
                !is_loop(n) && (**joined || matches!(self.exit_of(n), ScopeExit::Discharge(_)))
            })
            .map(|(n, _)| n)
            .collect();
        let scope = self.telescope.rescoped(|n| left.contains(n), []);
        let row = InferVar::fresh_in(&mut self.solver, self.level, &scope);
        let bound = Bound::with_subst(&mut self.solver, value.clone(), exits);
        enforce_bound_scope(&mut self.solver, &row, "lower", &bound);
        row.bounds_mut(&mut self.solver).lower_mut().push(bound);
        Type::Infer(row)
    }

    /// Record a feed of a value of type `value` into the channel `target`, whose read view
    /// is `channel`: one row of the channel's collection.
    ///
    /// A channel fed from one place, under loops entered after it, is keyed by those loops'
    /// positions, so the row at key `𝑘` was fed where each loop variable is its source read
    /// at its position in `𝑘`: `𝑘 ▷ source` under one loop, `𝑘.𝑖 ▷ sourceᵢ` under several
    /// (`src/ccl/design/type-inference.md`, "A history's value may depend on its
    /// position"). Each loop variable is then joined over with that term at the key, which
    /// answers a collection's domain that reads it. Anything else leaves the key unknown
    /// here: a `def`'s parameter or a pattern's binder between the channel and the feed, a
    /// transaction block, or a second place feeding the channel. The feed is then joined over as any contribution is
    /// ([`Self::require_contribution`]).
    pub(super) fn require_feed(
        &mut self,
        target: &Name,
        value: &Type,
        channel: &Type,
        at: &dyn Fn() -> String,
    ) -> Result<(), LocatedInferError> {
        let Some((target_scope, crossed)) = self.contribution_crossing(target, channel) else {
            let contribution = Type::data_fun(self.fresh(), value.clone());
            return self.require_sub(&contribution, channel, at);
        };
        let view = channel.lets_distributed();
        let Type::Fun { binder, domain, .. } = view.peel_refinements() else {
            unreachable!("the read view of a feed is a data function");
        };
        let keyed = match binder {
            crate::ccl::FunBinder::Whole(key) => Some(key),
            _ => None,
        };
        let loops: Vec<Name> = crossed
            .iter()
            .rev()
            .filter(|n| self.loop_sources.contains_key(*n))
            .cloned()
            .collect();
        let position_binders: Vec<&Name> = loops
            .iter()
            .map(|x| &self.loop_sources[x].position_binder)
            .collect();
        let in_transaction = self
            .open_transactions
            .iter()
            .flatten()
            .any(|begin| begin == target || crossed.contains(begin));
        let only_lets_and_loops = crossed.iter().all(|n| {
            let joined = self
                .scope_exits
                .get(n)
                .and_then(|exits| exits.last())
                .is_none_or(|exit| matches!(exit, ScopeExit::Join));
            !joined || self.loop_sources.contains_key(n) || position_binders.contains(&n)
        });
        let keyable =
            keyed.is_some() && !loops.is_empty() && !in_transaction && only_lets_and_loops;
        let places = self.feed_places.get(target).map_or(&[][..], Vec::as_slice);
        if keyable && let Some(&other) = places.iter().find(|&&p| p != self.current_node_id) {
            for x in &loops {
                self.fed_elsewhere.insert(x.clone(), other);
            }
        }
        let Some(key) = keyed.filter(|_| keyable && places == [self.current_node_id]) else {
            // The contribution adds a row to the channel. Its domain comes from
            // the channel, and the scope exits transport the row's value.
            self.note_varying_binders(&crossed);
            let exits = self.exits(&crossed, &[]);
            let contribution = Type::data_fun((**domain).clone(), value.clone());
            return self.require_sub_under_at(
                (&contribution, &exits),
                (channel, &exits),
                at,
                self.value_at.or(self.here()),
            );
        };
        let key = key.clone();
        let key_domain = (**domain).clone();
        // Each loop variable at its position in the key, outermost loop first, and a dependent
        // source's binder as the position itself. The terms are the feed's reading of its
        // position, built where the feed is.
        let _g = crate::ccl::provenance::enter(
            self.current_node_id,
            "infer.feed_key",
            crate::ccl::provenance::Nature::Machinery,
        );
        // Each projection out of the key binds a name of its own and reads its loop's position
        // type there: an inner loop's positions can depend on an outer one's, so `.𝑖` has the
        // type `(𝑝 : 𝐾) ⇒ 𝐷ᵢ(𝑝)`, the position type with the loops around it read at `𝑝`.
        // Those reads are known once the terms that make them are, so each codomain is a
        // variable bounded by the position type under them below.
        let projections: Vec<Option<(Name, Rc<InferVar>)>> = loops
            .iter()
            .map(|_| {
                (loops.len() > 1).then(|| {
                    let at = Name::fresh("__key");
                    self.solver
                        .binder_domains
                        .insert(at.clone(), key_domain.clone());
                    let read_at = InferVar::fresh_in(
                        &mut self.solver,
                        self.level,
                        &target_scope.extended(key.clone()).extended(at.clone()),
                    );
                    (at, read_at)
                })
            })
            .collect();
        // Each loop variable as its source read at its position in a key named `through`, and a
        // dependent source's binder as that position.
        self.note_varying_binders(&crossed);
        let loop_sources = &self.loop_sources;
        let reads_at = |solver: &mut Solver, through: &Name| -> Vec<(Name, Expr)> {
            let key_var = Expr::var(through).with_ty(key_domain.clone());
            loops
                .iter()
                .zip(&projections)
                .enumerate()
                .flat_map(|(i, (x, projection))| {
                    let LoopSource {
                        position_binder,
                        source,
                        position: position_ty,
                        item,
                        ..
                    } = loop_sources[x].as_ref();
                    let position = match projection {
                        None => key_var.clone_preserving_ids(),
                        Some((at, read_at)) => Expr::apply(
                            key_var.clone_preserving_ids(),
                            Expr::proj_index(i).with_ty(Type::pi_in(
                                solver,
                                at.clone(),
                                key_domain.clone(),
                                Type::Infer(Rc::clone(read_at)),
                            )),
                        )
                        .with_ty(position_ty.clone()),
                    };
                    let read = Expr::apply(
                        position.clone_preserving_ids(),
                        source.clone_preserving_ids(),
                    )
                    .with_ty(item.clone());
                    [
                        (x.clone(), read),
                        (position_binder.clone(), position.clone_preserving_ids()),
                    ]
                })
                .collect()
        };
        let scope_exits = &self.scope_exits;
        let exits_at = |solver: &mut Solver, through: &Name| {
            let reads = reads_at(solver, through);
            exits_but(solver, scope_exits, &crossed, &reads, &|_| false)
        };
        let exits = exits_at(&mut self.solver, &key);
        // A position type names which keys exist, so a crossed binder in it is discharged to its
        // term at the projection's binder ([`Subst::in_data_domain`]).
        for ((at, read_at), x) in projections
            .iter()
            .zip(&loops)
            .filter_map(|(p, x)| Some((p.as_ref()?, x)))
        {
            let position = loop_sources[x].position.clone();
            let exits = exits_at(&mut self.solver, at);
            let bound = Bound::with_subst(
                &mut self.solver,
                position,
                exits.in_data_domain().into_owned(),
            );
            enforce_bound_scope(&mut self.solver, read_at, "lower", &bound);
            enforce_bound_scope(&mut self.solver, read_at, "upper", &bound);
            let bounds = read_at.bounds_mut(&mut self.solver);
            bounds.lower_mut().push(bound.clone());
            bounds.upper_mut().push(bound);
        }
        // The row's value stands under the key, where the terms the exits put in it read it.
        let element = InferVar::fresh_in(
            &mut self.solver,
            self.level,
            &target_scope.extended(key.clone()),
        );
        let bound = Bound::with_subst(&mut self.solver, value.clone(), exits);
        enforce_bound_scope(&mut self.solver, &element, "lower", &bound);
        element.bounds_mut(&mut self.solver).lower_mut().push(bound);
        let contribution = Type::Fun {
            binder: crate::ccl::FunBinder::Whole(key),
            fun_kind: crate::ccl::ty::FunKind::Data(None),
            domain: Box::new(self.fresh()),
            codomain: Box::new(Type::Infer(element)),
            capabilities: Capabilities::none(),
        };
        self.require_sub(&contribution, channel, at)
    }

    /// Name, in each [`InferError::NoJoinOverBinder`] whose binders include a loop variable a
    /// feed was joined over only because its channel is fed from another place
    /// ([`Self::require_feed`]), that other place. A `match` arm's join is not a feed's, so its
    /// error is unchanged even where a feed crosses the same binder.
    pub(super) fn name_other_feed_places(&self, errors: &mut [LocatedInferError]) {
        for e in errors {
            if let InferError::NoJoinOverBinder {
                binders,
                site: crate::ccl::subst::JoinSite::Contribution,
                ..
            } = &e.error
                && let Some(&other) = binders.iter().find_map(|b| self.fed_elsewhere.get(b))
            {
                e.fed_elsewhere(other);
            }
        }
    }

    /// The exit of each binder in `crossed`, innermost first, composed into one
    /// substitution ([`ScopeExit`]): a transparent `let` is discharged, and a binder taking
    /// several values is joined over, with its term at the key where `at_key` gives one
    /// (`src/ccl/design/type-inference.md`, "A contribution crosses the binders after its
    /// target"). A kept binder inside a joined one of the crossing is joined too: it holds one
    /// value per value of the binder around it ([`Self::joined_in_crossing`]).
    fn exits(&mut self, crossed: &[Name], at_key: &[(Name, Expr)]) -> Subst {
        exits_but(
            &mut self.solver,
            &self.scope_exits,
            crossed,
            at_key,
            &|_| false,
        )
    }

    /// The exit recorded for the innermost binder `name` in scope.
    fn exit_of(&self, name: &Name) -> &ScopeExit {
        exit_of(&self.scope_exits, name)
    }

    /// Whether each binder of `crossed`, innermost first, is joined over in the crossing
    /// ([`joined_in_crossing`]).
    fn joined_in_crossing(&self, crossed: &[Name]) -> Vec<bool> {
        joined_in_crossing(&self.scope_exits, crossed)
    }

    /// Record the joined binders each `let` of `crossed`, innermost first, varies with
    /// ([`Self::name_varying_binders`]): a joined binder varies with itself, and a discharged
    /// `let` with those of the binders its definition reads.
    fn note_varying_binders(&mut self, crossed: &[Name]) {
        let joined = self.joined_in_crossing(crossed);
        let mut varying: HashMap<&Name, Vec<Name>> = HashMap::new();
        let mut lets = Vec::new();
        for (i, name) in crossed.iter().enumerate().rev() {
            let with: Vec<Name> = match exit_of(&self.scope_exits, name) {
                ScopeExit::Discharge(definition) => {
                    let definition = definition.for_type(&mut self.solver);
                    let with: Vec<Name> = crossed[i + 1..]
                        .iter()
                        .filter(|outer| crate::ccl::ccl_utils::is_free(outer, definition))
                        .flat_map(|outer| varying[outer].iter().cloned())
                        .collect();
                    if !with.is_empty() {
                        lets.push((name.clone(), with.clone()));
                    }
                    with
                }
                _ if joined[i] => vec![name.clone()],
                _ => Vec::new(),
            };
            varying.insert(name, with);
        }
        self.varies_with.extend(lets);
    }

    /// Name, in each [`InferError::NoJoinOverBinder`], the joined binders a crossed `let`
    /// varies with in place of the `let`. The exit composed over a `let` whose definition
    /// reads a joined binder joins over the `let` as well ([`Subst::then`]), so compaction
    /// reports the `let`, and the binders taking several values are the ones it reads.
    pub(super) fn name_varying_binders(&self, errors: &mut [LocatedInferError]) {
        for e in errors {
            if let InferError::NoJoinOverBinder { binders, .. } = &mut e.error {
                let mut named: Vec<Name> = Vec::new();
                for b in binders.drain(..) {
                    for v in self.varies_with.get(&b).cloned().unwrap_or_else(|| vec![b]) {
                        if !named.contains(&v) {
                            named.push(v);
                        }
                    }
                }
                *binders = named;
            }
        }
    }

    /// `lit`'s singleton type, with its predicate shared across every occurrence
    /// of the same literal value in this pass (see [`Self::lit_singletons`]).
    pub(super) fn lit_singleton(&mut self, lit: &Lit) -> Type {
        let base = super::lit_base(lit);
        let Some(predicate) = self.lit_singletons.get(lit).cloned().or_else(|| {
            let p = super::singleton_predicate(lit)?;
            self.lit_singletons.insert(lit.clone(), Rc::clone(&p));
            Some(p)
        }) else {
            // `unit`: a singleton adds nothing to a one-inhabitant base.
            return base;
        };
        Type::refined_one(base, Refinement::sharing(&predicate))
    }
}

/// Give every function layer of `ty` without a binder one of its own.
///
/// An associated type's bound is written over holes, and the type an obligation's position
/// takes may be a dependent collection, whose codomain reads its binder: a group-by's groups
/// read the key binder. A codomain variable minted under no binder would hold that reference
/// out of its scope, so the bound's functions bind a name the codomain edge renames the
/// collection's to.
fn name_function_binders(ty: &mut Type) {
    if let Type::Fun { binder, .. } = ty
        && binder.is_none()
    {
        *binder = crate::ccl::FunBinder::Whole(Name::solver_arg(None));
    }
    ty.walk_children_mut(name_function_binders);
}

/// The substitution for leaving the binders of `crossed`, innermost first, by their recorded
/// exits, without the exit of each binder `stays` names, which stays in scope. Such a binder
/// still joins the kept binders inside it.
fn exits_but(
    solver: &mut Solver,
    scope_exits: &HashMap<Name, Vec<ScopeExit>>,
    crossed: &[Name],
    at_key: &[(Name, Expr)],
    stays: &dyn Fn(&Name) -> bool,
) -> Subst {
    let joined = joined_in_crossing(scope_exits, crossed);
    // Composed from the outermost exit inward: `𝑒₀ ; (𝑒₁ ; (… ; 𝑒ₙ))`, which is the same
    // substitution as composing innermost first, since composition is associative. This
    // order applies each exit's term only to the finished exits outside it. Composing
    // innermost first applies every later exit to every term already composed, and a term
    // whose type slots hold unresolved variables suspends on each of those partial
    // composites ([`Subst::then`]), so the variables minted grew with the binders crossed
    // times the terms crossing them.
    crossed
        .iter()
        .enumerate()
        .rev()
        .fold(Subst::id(), |exits, (i, name)| {
            if stays(name) {
                return exits;
            }
            let exit = match exit_of(scope_exits, name) {
                ScopeExit::Discharge(definition) => {
                    Subst::let_exit(name.clone(), Rc::clone(definition.for_type(solver)))
                }
                _ if !joined[i] => return exits,
                _ => match at_key.iter().find(|(x, _)| x == name) {
                    Some((_, read)) => {
                        Subst::join_at_key(name.clone(), read.clone_preserving_ids())
                    }
                    None => Subst::join(name.clone()),
                },
            };
            Subst::then(solver, &exit, &exits)
        })
}

/// The exit recorded for the innermost binder `name` in scope.
fn exit_of<'a>(scope_exits: &'a HashMap<Name, Vec<ScopeExit>>, name: &Name) -> &'a ScopeExit {
    scope_exits
        .get(name)
        .and_then(|exits| exits.last())
        .unwrap_or_else(|| panic!("no scope exit recorded for the binder `{name}`"))
}

/// Whether each binder of `crossed`, innermost first, is joined over in the crossing: a
/// joined binder, and a kept one inside a joined one.
fn joined_in_crossing(scope_exits: &HashMap<Name, Vec<ScopeExit>>, crossed: &[Name]) -> Vec<bool> {
    // `crossed` is innermost first, so a binder is inside the outermost joined one when
    // that one comes later in it.
    let outermost_join = crossed
        .iter()
        .rposition(|name| matches!(exit_of(scope_exits, name), ScopeExit::Join));
    crossed
        .iter()
        .enumerate()
        .map(|(i, name)| match exit_of(scope_exits, name) {
            ScopeExit::Discharge(_) => false,
            ScopeExit::Keep => outermost_join.is_some_and(|j| j > i),
            ScopeExit::Join => true,
        })
        .collect()
}

impl TelescopeWalk for InferCtx {
    fn telescope_mut(&mut self) -> &mut Telescope {
        &mut self.telescope
    }
}

impl InferCtx {
    fn check_written_scoped(
        &mut self,
        capabilities: &Capabilities,
        references: &[(Option<&Name>, Name)],
        binders: &[(Option<Name>, Type)],
    ) -> Result<(), LocatedInferError> {
        let Some((written, at)) = capabilities.annotation_clause() else {
            return Ok(());
        };
        let mut items: Vec<Capability> = written.items().collect();
        items.reverse();
        while let Some(item) = items.pop() {
            match &item {
                Capability::Every(top) => items.extend(top.except.iter().rev().cloned()),
                Capability::Param(param) => {
                    self.check_clause_arguments(param, references, binders)?;
                    items.extend(param.except.iter().rev().cloned());
                }
                _ => {}
            }
            if let Capability::Requires(requirement) = &item {
                if let Some(order) = requirement.ordering() {
                    self.check_written_scoped(&order.capabilities, references, order.binders())?;
                }
                if let Some(realm) = requirement.transaction_realm() {
                    let realm = self.normalize_annotation(realm);
                    // A clause's realm may be a type parameter, which a failed obligation reports
                    // as "No requirement states that `R` is Realm, which a `Transaction(R)` clause
                    // needs".
                    let at = || format!("a `Transaction({realm})` clause");
                    self.require_realm_marker(&realm, self.current_node_id, &at)?;
                }
            }
            if let Capability::Causes(Effect::Raise(raised)) = &item
                && crate::ccl::capabilities::uncompiled_exception_part(&raised.ty).is_some()
            {
                return Err(self.raise(InferError::ExceptionHoldsAFunction {
                    ty: crate::ccl::chl_print::chl_type(&raised.ty),
                }));
            }
            let Some(name) = item.variable() else {
                continue;
            };
            let binder = self.places.get(name);
            let fits = match &item {
                Capability::Causes(Effect::Append(_)) => binder.is_some_and(|b| b.feed && !b.sink),
                Capability::Causes(Effect::WriteCell(_)) => {
                    binder.is_some_and(|b| b.transaction_domain.is_some())
                }
                Capability::Requires(r) if *r.trait_() == Trait::read_cell() => {
                    binder.is_some_and(|b| b.transaction_domain.is_some())
                }
                Capability::Causes(_) | Capability::Requires(_) => {
                    binder.is_some_and(|b| !b.feed && b.transaction_domain.is_none())
                }
                Capability::Param(_) | Capability::Every(_) => {
                    unreachable!("a parameter, `Effect` and `Context` name no variable")
                }
            };
            if !fits {
                return Err(self.raise(InferError::ClauseNamesNoVariable {
                    item: item.to_string(),
                    at,
                }));
            }
            if let Some(region) = item.footprint()
                && !region.path.is_empty()
            {
                self.check_clause_path(name, region, references, binders)
                    .map_err(|mut located| {
                        located.error = InferError::WrittenClause {
                            error: Box::new(located.error),
                            at,
                        };
                        located
                    })?;
            }
        }
        Ok(())
    }

    /// A written clause's path against the type of the cell it starts at, as a projected write
    /// is checked: each field exists, each key has the collection's key type and names an
    /// immutable value, and the last entry may be missing.
    fn check_clause_path(
        &mut self,
        name: &Name,
        region: &crate::ccl::place::Footprint,
        references: &[(Option<&Name>, Name)],
        binders: &[(Option<Name>, Type)],
    ) -> Result<(), LocatedInferError> {
        use crate::ccl::infer::emit::{
            PathAccess, check_projected_container, projected_entry_type, projected_field_type,
        };
        use crate::ccl::place::FootprintStep;
        let ty = self.place_binding_type(name)?;
        let mut content = ty
            .as_place()
            .expect("a checked clause has a place root")
            .value
            .clone();
        let at = self.current_node_id;
        for (i, step) in region.path.iter().enumerate() {
            check_projected_container(&content, at)?;
            content = match step {
                FootprintStep::Field(key) => projected_field_type(&content, name, key, at)?,
                FootprintStep::Index(Some(key)) => {
                    let ty = self.clause_key_type(key, references, binders)?;
                    projected_entry_type(
                        &content,
                        &ty,
                        name,
                        PathAccess::Capability,
                        i + 1 == region.path.len(),
                        at,
                        self,
                    )?
                }
                FootprintStep::Index(None) => {
                    return Err(self.raise(InferError::Unsupported(
                        "a written cell capability key must identify an exact entry".into(),
                    )));
                }
            };
        }
        Ok(())
    }

    fn clause_key_type(
        &mut self,
        key: &crate::ccl::place::EvaluatedKey,
        references: &[(Option<&Name>, Name)],
        binders: &[(Option<Name>, Type)],
    ) -> Result<Type, LocatedInferError> {
        use crate::ccl::place::EvaluatedKey;
        let at = self.current_node_id;
        Ok(match key {
            EvaluatedKey::Literal(lit) => {
                let _g = crate::ccl::provenance::enter(
                    at,
                    "infer.clause_key",
                    crate::ccl::provenance::Nature::Machinery,
                );
                self.lit_singleton(lit)
            }
            EvaluatedKey::Value(key) => {
                let (ty, name) = match key.pi_bound_index().map(|i| i as usize) {
                    Some(index) if index < binders.len() => {
                        let (_, domain) = &binders[binders.len() - 1 - index];
                        (self.normalize_annotation(domain), key)
                    }
                    Some(index) => {
                        let reference = key.at_pi_index((index - binders.len()) as u32);
                        let name = references
                            .iter()
                            .find_map(|(n, slot)| (slot == &reference).then_some(*n).flatten())
                            .ok_or_else(|| {
                                self.raise(InferError::Unsupported(
                                    "a written capability key names no parameter".into(),
                                ))
                            })?;
                        (self.place_binding_type(name)?, name)
                    }
                    None => (self.place_binding_type(key)?, key),
                };
                if self.places.contains_key(name) || ty.is_place() {
                    return Err(self.raise(InferError::Unsupported(format!(
                        "a written capability key must name an immutable value, got `{key}`"
                    ))));
                }
                ty
            }
        })
    }

    /// A collection's known orderable domain satisfies an ordering condition
    /// whatever its computation later causes.
    fn positions_are_orderable(&mut self, collection: &Type) -> bool {
        with_collection_key_types(collection, |keys| self.keys_are_orderable(keys)).unwrap_or(false)
    }

    fn keys_are_orderable(&mut self, keys: &[Type]) -> bool {
        use super::solver::traits::entails_value_comparison;

        let trait_ = self.instances.std_trait(StdTrait::Orderable);
        keys.iter().all(|ty| {
            entails_value_comparison(
                &mut self.solver,
                &trait_,
                ty,
                &self.assumptions,
                &self.instances,
            )
        })
    }

    /// A concrete bound fixes a plain collection's invariant domain. Reuse
    /// an open domain only at that very argument type. Other open domains
    /// must keep the comparison's substitution and binder scope.
    fn plain_collection_domain(&self, collection: &Type, key: &Type) -> Option<Type> {
        collection.find_same_scope_bound(&self.solver, true, |ty| {
            let Type::Fun {
                fun_kind: crate::ccl::ty::FunKind::Data(None),
                domain: known,
                ..
            } = ty.peel_refinements()
            else {
                return None;
            };
            (crate::ccl::ty::cmp_type_for_term(known, key).is_eq()
                || super::solver::generalize::closed_witness(known))
            .then(|| (**known).clone())
        })
    }

    /// The domain and codomain of `t`, demanded to be a function of `kind`: under the binders of
    /// the demand's kind, which the edge relates to `t`'s.
    fn as_function_of(
        &mut self,
        t: &Type,
        kind: crate::ccl::ty::FunKind,
        at: &dyn Fn() -> String,
    ) -> Result<(Type, Type), LocatedInferError> {
        let d = self.fresh_part(&kind);
        let c = self.fresh_part(&kind);
        let shape = Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: kind,
            domain: Box::new(d.clone()),
            codomain: Box::new(c.clone()),
            capabilities: Capabilities::none(),
        };
        self.require_sub(t, &shape, at)?;
        Ok((d, c))
    }

    /// The error an edge drawn at `at` failing with `e` raises: an ordered loop refusing the
    /// positions that arrived here, at a use of the definition holding it, is refused as the
    /// loop.
    fn located_failure(
        &mut self,
        e: crate::ccl::infer::solver::ConstrainError,
        at: &dyn Fn() -> String,
    ) -> LocatedInferError {
        let failure = self.cache.take_failure();
        self.failure_at(e, at, self.current_node_id, failure)
    }

    fn failure_at(
        &mut self,
        e: crate::ccl::infer::solver::ConstrainError,
        at: &dyn Fn() -> String,
        current: NodeId,
        failure: (Option<Origin>, Option<Origin>),
    ) -> LocatedInferError {
        if let crate::ccl::infer::solver::ConstrainError::NoTraitInstance {
            operator,
            found,
            trait_,
            ..
        } = &e
            && trait_.is_std(StdTrait::Orderable)
        {
            let found = coalesce_for_error(&mut self.solver, found);
            let detail = positions_detail(&mut self.solver, &found);
            let loop_node = match failure.1 {
                Some(Origin::Node(node)) if self.effect_loops.iter().any(|l| l.node == node) => {
                    node
                }
                _ => *operator,
            };
            if let Some(refusal) = self.unordered_loop_error(loop_node, current, detail) {
                return refusal.with_failure(failure);
            }
        }
        let error = map_constrain_err(&mut self.solver, e, &at());
        LocatedInferError::new(error, current).with_failure(failure)
    }

    /// Run `f` with each of `names` bound to its actual domain, or to a fresh part of a
    /// function of `kind`. The first is outermost: a newly inferred part can read the
    /// parameters before it. `parts` receives the newly inferred domains in order.
    fn scoped_parameters<R>(
        &mut self,
        names: &[Name],
        kind: &crate::ccl::ty::FunKind,
        actual: Option<&[Type]>,
        parts: &mut Vec<Type>,
        f: &mut dyn FnMut(&mut Self) -> R,
    ) -> R {
        match names.split_first() {
            Some((name, names)) => {
                let part = actual.map_or_else(|| self.fresh_part(kind), |types| types[0].clone());
                if actual.is_none() {
                    parts.push(part.clone());
                }
                self.scoped(name, &part, |ctx| {
                    ctx.scoped_parameters(names, kind, actual.map(|types| &types[1..]), parts, f)
                })
            }
            None => f(self),
        }
    }
}

impl Typing for InferCtx {
    fn require_realm(
        &mut self,
        realm: &Type,
        node: NodeId,
        at: &dyn Fn() -> String,
    ) -> Result<(), LocatedInferError> {
        fn open(ty: &Type) -> bool {
            match ty {
                Type::Param(_)
                | Type::FamilyApp(_)
                | Type::Infer(_)
                | Type::WitnessRef(_)
                | Type::CollectionProjection(_)
                | Type::BarrierHole(_)
                | Type::SharedHole(_)
                | Type::Hole
                | Type::BoundedHole(_) => true,
                Type::Nominal(decl, _) => {
                    decl.implicit_args().iter().any(|t| t.holds_type(&open))
                        || decl.const_args().iter().any(|arg| !arg.params().is_empty())
                }
                _ => false,
            }
        }
        if realm.holds_type(&open) || !crate::ccl::free_names::names_in_type(realm).is_empty() {
            return Err(self.raise(InferError::Unsupported(
                "a realm must name a concrete nominal type".into(),
            )));
        }
        self.require_realm_marker(realm, node, at)
    }

    fn std_trait(&self, named: StdTrait) -> Trait {
        self.instances.std_trait(named)
    }

    fn reads_argument_lists(&self) -> bool {
        true
    }

    fn unbox_at(&mut self, function: &mut Expr, argument: &Expr, ty: &Type) -> Option<Type> {
        use crate::ccl::ty::{HeldTerm, KindPin};

        let shape = ty.former();
        if matches!(shape, Type::Param(_) | Type::FamilyApp(_))
            && self.assumptions.iter().any(|row| {
                row.args.iter().any(|operand| operand.holds_type(&|operand| {
                    matches!(operand, Type::FamilyApp(app)
                        if app.lookup_arguments().is_some_and(|(collection, _)| &collection.ty == ty))
                }))
            })
        {
            let _frame = crate::ccl::provenance::enter(
                function.node_id(),
                "infer.unbox_lookup_family",
                crate::ccl::provenance::Nature::Machinery,
            );
            let binder = Name::fresh("__boxed");
            let abstract_value = HeldTerm::new(Expr::var(binder.clone()).with_ty(ty.clone()));
            let signature = crate::ccl::ty::collection_lookup_view_in(
                &mut self.solver, abstract_value,
            );
            let passed = self.call_argument_term(argument);
            let result = Subst::discharge(&binder, passed).apply_type_in(&mut self.solver, &signature);
            function.ty = Type::pi_in(&mut self.solver, binder, ty.clone(), signature);
            return Some(result);
        }
        let kind = match shape {
            // Keep all bounds of the actual argument when one proves its data shape.
            Type::Infer(var) if ty.has_collection_upper_bound(&self.solver) => {
                var.fun_kind().resolved_in(&self.solver)
            }
            _ => ty.fun_kind()?.resolved_in(&self.solver),
        };
        if kind == KindPin::Plain {
            function.ty = Type::fun(ty.clone(), ty.clone());
            return Some(ty.clone());
        }
        let project = match shape {
            Type::Infer(_) => true,
            Type::Fun {
                binder,
                codomain,
                fun_kind,
                ..
            } => {
                // A dependent codomain needs the key type after projecting the witnesses.
                matches!(fun_kind, crate::ccl::FunKind::Data(Some(_)))
                    || (kind.is_data()
                        && (crate::ccl::subst::references_enclosing_function(codomain)
                            || !crate::ccl::free_names::possible_among_in_type(
                                binder.names(),
                                codomain,
                            )
                            .is_empty()))
            }
            _ => false,
        };
        if !project {
            return None;
        }
        let _frame = crate::ccl::provenance::enter(
            function.node_id(),
            "infer.unbox",
            crate::ccl::provenance::Nature::Machinery,
        );
        function.ty = super::emit::unbox_signature(ty.clone(), self);
        let term = HeldTerm::new(self.call_argument_term(argument));
        Some(Subst::eliminating(term).apply_type_in(&mut self.solver, ty))
    }

    fn iterates_itself(&self, ty: &Type) -> bool {
        let shape = ty.former();
        let mut assumptions = self
            .assumptions
            .iter()
            .filter(|requirement| requirement.trait_.is_std(StdTrait::Iterable))
            .peekable();
        if assumptions.peek().is_some() {
            // A matching assumption can fix `Elements` more precisely. A
            // rigid operand can only use a clause at itself or a stated
            // supertype before it offers its structural bound.
            let may_use_assumption = match shape {
                Type::Param(parameter) => {
                    let supertypes = self.solver.stated_param_supertypes(parameter);
                    assumptions.any(|r| {
                        matches!(r.args.as_slice(), [Type::Param(p)] if supertypes.contains(&p.id))
                    })
                }
                // An abstract type in a clause does not answer a concrete
                // collection operand. The structural rule reads the collection.
                Type::Fun { .. } => assumptions.any(|r| {
                    matches!(r.args.as_slice(), [arg]
                        if !matches!(arg.former(), Type::Param(_) | Type::FamilyApp(_)))
                }),
                _ => true,
            };
            if may_use_assumption {
                return false;
            }
        }
        let shape = match shape {
            Type::Infer(_) => return ty.has_collection_upper_bound(&self.solver),
            Type::Param(parameter) => parameter.bound.as_ref().map(Type::former),
            Type::FamilyApp(application) => match application.param.bound.as_ref() {
                Some(Type::Family { body, .. }) => Some(body.former()),
                _ => None,
            },
            shape => Some(shape),
        };
        // Substituting the family's term arguments leaves the declared collection kind in place.
        matches!(shape, Some(Type::Fun { fun_kind, .. })
            if fun_kind.resolved_in(&self.solver).is_data())
    }

    fn read_value_type(&self, ty: &Type) -> Type {
        if let Type::Infer(variable) = ty
            && let Some(value) = self.place_reads.get(&variable.uid)
        {
            value.clone()
        } else {
            ty.read_value_type().clone()
        }
    }

    fn prepare_place_read(
        &mut self,
        parameter: &TypedBinding,
        ty: &Type,
    ) -> Result<(), LocatedInferError> {
        if parameter.parameter_mode == crate::ccl::place::ParameterMode::Borrow
            && let Type::Infer(variable) = ty
        {
            // A place read is no call, so its obligation is carried out by no node.
            let (value, _) = self.require_trait(
                Trait::place_value(),
                parameter.occurrence.id(),
                &[ty],
                Some(Assoc::output()),
                &|| "the value read from a borrowed place".to_string(),
            )?;
            let value = value.expect("PlaceValue associates its read type");
            self.place_reads.insert(variable.uid, value);
        }
        Ok(())
    }

    fn under_opaque_binders<R>(&mut self, names: &[Name], f: impl FnOnce(&mut Self) -> R) -> R {
        for name in names {
            self.scope_exits
                .entry(name.clone())
                .or_default()
                .push(ScopeExit::Keep);
        }
        let r = self.under_binders(names, f);
        for name in names {
            self.scope_exits.get_mut(name).and_then(Vec::pop);
        }
        r
    }

    fn solver(&mut self) -> &mut Solver {
        &mut self.solver
    }
    fn defer_method(
        &mut self,
        function: &mut Expr,
        receiver: &Type,
    ) -> Result<(), LocatedInferError> {
        super::emit::defer_method(function, receiver, self)
    }

    fn open_method_calls(&mut self) {
        self.method_calls.push(Vec::new());
    }

    fn close_method_calls(&mut self, end: MethodCallsEnd) -> Vec<LocatedInferError> {
        let calls = self
            .method_calls
            .pop()
            .expect("a definition closes the method calls it opened");
        match end {
            MethodCallsEnd::Failed => return Vec::new(),
            MethodCallsEnd::Monomorphic => {
                self.pass_method_calls(calls);
                return Vec::new();
            }
            MethodCallsEnd::Generalized => {}
        };
        // A selected call's method is instantiated before the definition is generalized.
        let mut errors: Vec<_> = super::emit::instantiate_selected_methods(self)
            .err()
            .into_iter()
            .collect();
        // A receiver related to a capture can be settled by the enclosing scope.
        // A proof reached from a held term's type in the scheme does not make that
        // receiver polymorphic. Only where no receiver relation reaches the enclosing
        // scope is choosing a method left to the use's own type.
        let mut passed = Vec::new();
        for call in calls {
            if !call.obligation.is_waiting() {
                continue;
            }
            if !call.receiver_reaches_below(&self.solver, self.level) {
                errors.push(call.unresolved());
                continue;
            }
            let function = self.fresh();
            let below = self.require_sub(&function, &call.obligation.method_function(), &|| {
                format!("the method `.{}(…)`", call.obligation.trait_.name())
            });
            match below {
                Ok(()) => {
                    call.obligation
                        .pass_method_call(self.level, self.telescope.clone(), function);
                    passed.push(call);
                }
                Err(error) => errors.push(error),
            }
        }
        self.pass_method_calls(passed);
        errors
    }

    fn bind_instance_function_called(&mut self, function: &Expr) -> Result<(), LocatedInferError> {
        let TypedExprNode::TraitFn {
            function,
            operands,
            obligation,
            ..
        } = &function.node
        else {
            return Ok(());
        };
        let obligation = obligation
            .get()
            .cloned()
            .expect("emission places a trait function's obligation before its call applies it");
        super::emit::bind_selected_instance_function(&obligation, function, operands, self)
    }

    fn pred_memo(&self) -> TermMemo {
        self.pred_memo.clone()
    }

    fn current_node(&self) -> NodeId {
        self.current_node_id
    }

    fn in_statement<R>(&mut self, statement: NodeId, f: impl FnOnce(&mut Self) -> R) -> R {
        let previous = self.current_statement.replace(statement);
        self.own_node(self.current_node_id);
        self.own_node(statement);
        let result = f(self);
        self.current_statement = previous;
        result
    }

    fn check_definition_requirements(
        &mut self,
        emit: impl FnOnce(&mut Self) -> Result<(LetScheme, bool), LocatedInferError>,
    ) -> Result<(LetScheme, bool), LocatedInferError> {
        let checkpoint = self.join_sites.len();
        let start = self.cache.pending_bounds();
        let reads = self.poisoned_reads();
        let conflicts = self.relation_nodes.len();
        let mut result = emit(self);
        // An inferred clause that already requires incompatible operands cannot
        // be instantiated. Its definition reported the conflict at the accesses.
        if self.relation_nodes.len() != conflicts
            && matches!(
                result,
                Ok((LetScheme::Generalized { written: None, .. }, _))
            )
        {
            result = Ok((LetScheme::Poisoned, false));
        }
        match &mut result {
            Ok((LetScheme::Monomorphic, _)) => {}
            Ok((
                LetScheme::Generalized {
                    written,
                    joins,
                    subtypes,
                    ..
                },
                _,
            )) => {
                let cutoff = written.is_none().then_some(self.level);
                // A delayed result can still contribute an operand of a join.
                let settled = self.settle_bounds(start, cutoff);
                let (checks, errors) = self.check_joins_since(checkpoint, Some(self.level));
                match settled {
                    Ok(premises) => *subtypes = premises,
                    Err(error) => {
                        self.recover(error, reads)?;
                        return Ok((LetScheme::Poisoned, false));
                    }
                }
                if let Some(error) = errors.into_iter().next() {
                    self.recover(error, reads)?;
                    return Ok((LetScheme::Poisoned, false));
                }
                *joins = checks;
            }
            _ => {
                self.cache.discard_bounds_since(start);
                for site in self.join_sites.drain(checkpoint..) {
                    self.join_operands.remove(&site.variable.uid);
                }
            }
        }
        result
    }

    fn recover(
        &mut self,
        error: LocatedInferError,
        reads_before: usize,
    ) -> Result<(), LocatedInferError> {
        self.recoveries += 1;
        let statement = self
            .current_statement
            .expect("recovery runs inside a statement definition");
        self.statement_owners
            .entry(error.node_id)
            .or_insert(statement);
        self.failed_nodes.push(error.node_id);
        if self.poisoned_reads == reads_before {
            self.errors.push(error);
        }
        Ok(())
    }

    fn stand_in(&mut self) {
        self.recoveries += 1;
    }

    fn poisoned_reads(&self) -> usize {
        self.poisoned_reads
    }

    fn binds(&self, name: &Name) -> bool {
        self.scopes.lookup(name).is_some()
    }

    fn is_root_cell(&self, name: &Name) -> bool {
        // A re-emitted definition has the captured binding, even though
        // the declaration of its storage is outside the definition.
        self.places
            .get(name)
            .is_some_and(|place| place.transaction_domain.is_some())
    }

    fn binds_place(&self, name: &Name) -> bool {
        self.places.contains_key(name)
    }

    fn recoveries(&self) -> usize {
        self.recoveries
    }

    fn subexpr(&mut self, child: &mut Expr) -> Result<Type, LocatedInferError> {
        emit_node(child, self)
    }

    fn subexpr_reading(
        &mut self,
        child: &mut Expr,
        reads: bool,
    ) -> Result<Type, LocatedInferError> {
        super::emit::emit_node_reading(child, reads, self)
    }

    fn subexpr_ascribed(
        &mut self,
        child: &mut Expr,
        reads: bool,
        annotation: &Type,
    ) -> Result<Type, LocatedInferError> {
        super::emit::emit_node_reading_at(child, reads, None, Some(annotation), self)
    }

    fn ascription_error(
        &self,
        rhs: &Expr,
        binding: &TypedBinding,
        mut error: LocatedInferError,
    ) -> LocatedInferError {
        if !error.error.is_undetermined()
            && let Some(source) = self.referenced_scheme(rhs)
            && let Some(written) = &binding.user_annotation
        {
            error.error = InferError::AnnotationMismatch {
                annotation: Box::new(written.ty.clone()),
                inferred: Box::new(Type::Poly(Rc::clone(&source.polymorphic))),
                cause: Some(Box::new(error.error)),
            };
            return error.at_annotation(Some(written));
        }
        error
    }

    fn requirements_read_argument(&self, function: &Expr) -> bool {
        let TypedExprNode::Var(name) = &function.node else {
            return false;
        };
        if let Some(binding) = self.scopes.lookup(name) {
            return binding.generalized && binding.scheme.polymorphic.requirements_read_argument();
        }
        // A forward reference can still read the declaration of an unemitted group member.
        self.groups
            .iter()
            .rev()
            .flat_map(|g| &g.members)
            .find(|member| member.binding.name == *name)
            .and_then(|member| member.binding.annotation_ty())
            .is_some_and(|ty| matches!(ty, Type::Poly(poly) if poly.requirements_read_argument()))
    }

    fn subexpr_callee(
        &mut self,
        function: &mut Expr,
        argument: &Expr,
    ) -> Result<Type, LocatedInferError> {
        // A direct trait operand already named by a written assumption can
        // supply the signature before the application checks its argument.
        if function.user_annotation.is_none()
            && let TypedExprNode::TraitFn {
                trait_,
                function,
                operands,
                ..
            } = &mut function.node
            && let [operand @ Type::Hole] = operands.as_mut_slice()
            && let [declared] = trait_.operands.as_slice()
            && let Some(member) = trait_.function(function)
            && matches!(member.signature.inputs.as_slice(), [Type::Param(p)] if p == declared)
            && self.assumptions.iter().any(|row| {
                row.trait_ == *trait_
                    && match &argument.ty {
                        ty @ Type::Param(_) => {
                            row.binders.is_empty()
                                && matches!(row.args.as_slice(), [expected] if expected == ty)
                        }
                        Type::FamilyApp(app) if app.param.bound.is_none() => {
                            self.solver.read(|solver| {
                                row.at_application(solver, &[0], app)
                                    .is_some_and(|at| at.binders.is_empty())
                            })
                        }
                        _ => false,
                    }
            })
        {
            *operand = argument.ty.clone();
        }
        let argument = self.requirements_read_argument(function).then(|| {
            if let TypedExprNode::Borrow(place) = &argument.node {
                let read = place.read_term(&argument.ty, crate::ccl::Ids::Fresh);
                self.call_argument_term(&read)
            } else {
                self.call_argument_term(argument)
            }
        });
        let ty = super::emit::emit_node_reading_at(function, true, argument.as_ref(), None, self)?;
        Ok(self.read_value_type(&ty))
    }

    fn fresh(&mut self) -> Type {
        Type::Infer(InferVar::fresh_in(
            &mut self.solver,
            self.level,
            &self.telescope,
        ))
    }

    fn fresh_join(&mut self) -> Type {
        let join = self.fresh();
        self.record_join_site(
            &join,
            self.current_node_id,
            false,
            false,
            Some(join.clone()),
        );
        join
    }

    fn record_join_operand(&mut self, join: &Type, operand: &Type, scoped: bool) {
        let Type::Infer(join) = join else {
            return;
        };
        let entry = self
            .join_operands
            .entry(join.uid)
            .or_insert_with(|| Some(Vec::new()));
        if scoped {
            *entry = None;
        } else if let Some(operands) = entry
            && !matches!(operand, Type::Infer(v) if self.non_returning_types.contains(&v.uid))
        {
            operands.push(operand.clone());
        }
    }

    fn join_result(&mut self, join: Type) -> Type {
        if self.assumptions.is_empty() {
            return join;
        }
        if let Type::Infer(var) = &join
            && let Some(Some(operands)) = self.join_operands.get(&var.uid).cloned()
            && let Some(assumed) =
                Self::assumed_join(&mut self.solver, &self.assumptions, &operands)
            && let Some((_, output)) = assumed.assoc.first()
        {
            self.join_operands.remove(&var.uid);
            self.join_sites.retain(|site| site.variable.uid != var.uid);
            return output.clone();
        }
        join
    }

    fn type_parameter_argument(&self, id: crate::ccl::ty::TypeParamId) -> Option<Type> {
        self.opened_param(id)
    }

    fn instantiate(&mut self, scheme: &PolyScheme) -> Type {
        // `Typing::instantiate` is the operator-scheme path: the template's
        // variables stand nowhere, so the instantiation takes this position's
        // telescope. (A let-generalized binding instantiates through
        // `PolyScheme::at_use`, at the use site's telescope with the
        // binders inside the definition entered after it.)
        scheme.instantiate_in(&mut self.solver, self.level, &self.telescope)
    }

    fn normalize(&mut self, ann: &Type) -> Type {
        self.normalize_annotation(ann)
    }

    fn normalize_fun_kind(
        &mut self,
        fun_kind: &crate::ccl::ty::FunKind,
    ) -> crate::ccl::ty::FunKind {
        let telescope = self.telescope.clone();
        self.normalize_fun_kind_in(fun_kind, &telescope)
    }

    fn require_trait(
        &mut self,
        trait_: Trait,
        operator_node_id: NodeId,
        operand_types: &[&Type],
        assoc: Option<Assoc>,
        at: &dyn Fn() -> String,
    ) -> Result<(Option<Type>, CallObligation), LocatedInferError> {
        let wanted: Vec<Assoc> = assoc.into_iter().collect();
        let (settled, obligation) = self.require_trait_obligation(
            trait_,
            operator_node_id,
            operand_types,
            &wanted,
            None,
            at,
        )?;
        Ok((
            settled.into_iter().next(),
            CallObligation::placed(obligation),
        ))
    }

    fn require_trait_refined(
        &mut self,
        trait_: Trait,
        operator_node_id: NodeId,
        operand_types: &[&Type],
        operand_exprs: &[&Expr],
        assoc: Assoc,
        refinement: crate::ccl::RefinementTemplate,
        at: &dyn Fn() -> String,
    ) -> Result<(Type, CallObligation), LocatedInferError> {
        let (settled, obligation) = self.require_trait_obligation(
            trait_,
            operator_node_id,
            operand_types,
            std::slice::from_ref(&assoc),
            Some((assoc.clone(), refinement, operand_exprs)),
            at,
        )?;
        let ty = settled
            .into_iter()
            .next()
            .expect("an operator asking for an association gets its position back");
        Ok((ty, CallObligation::placed(obligation)))
    }

    fn freshen_written_binders(&mut self, ty: &mut Type) {
        let _f = crate::ccl::provenance::copy_frame("infer.annotation_binders");
        crate::ccl::scope::freshen_type_binders(ty, crate::ccl::Ids::Fresh);
    }

    fn type_annotation_predicates(&mut self, ty: &mut Type) -> Result<(), LocatedInferError> {
        crate::ccl::infer::emit::emit_type_predicates(ty, self)
    }

    fn type_term(&mut self, term: &mut Expr) -> Result<Type, LocatedInferError> {
        let ty = self.subexpr(term)?;
        // An annotation inside a typed term can be checked again under fresh
        // binders. Retain the variable it shares with its other occurrences so
        // that substitutions on the term also act on that variable's scope.
        if !self.shared_holes.is_empty() {
            super::solver::held::rewrite_type_payloads(term, |ty| match ty {
                Type::SharedHole(id) => self.shared_holes.get(id).cloned(),
                _ => None,
            });
        }
        Ok(ty)
    }

    fn apply_written_family(
        &mut self,
        app: &crate::ccl::ty::FamilyApp,
    ) -> Result<Option<Type>, LocatedInferError> {
        if let Some((collection, _)) = app.lookup_arguments()
            && matches!(&collection.ty, Type::Infer(v) if !v.bounds(&self.solver).lower().is_empty())
        {
            return self
                .lookup_requirement_operand(Type::FamilyApp(app.clone()), None, &|| {
                    "the lookup result".into()
                })
                .map(Some);
        }
        let Some(value) = self.opened_value(app.param.id).cloned() else {
            return Ok(None);
        };
        if let ParameterValue::Rigid(param) = &value {
            self.check_family_indices(app, param)?;
            return Ok(None);
        }
        debug_assert!(app.args.iter().all(|arg| matches!(&arg.term.node, TypedExprNode::Var(n) if n.pi_bound_index().is_none())),
            "a written family is applied while its argument binders are open");
        let args = app.args.iter().map(|arg| Rc::clone(&arg.term)).collect();
        Ok(Some(value.apply(&mut self.solver, args)))
    }

    fn in_type_predicate<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        self.written_type_predicates += 1;
        self.predicate_root_next = true;
        let result = f(self);
        self.predicate_root_next = false;
        self.written_type_predicates -= 1;
        result
    }

    fn refinement_domain(&self, base: &Type) -> Type {
        fn open(ctx: &InferCtx, ty: &mut Type) {
            if let Type::Param(param) = ty
                && param.opened_at.is_none()
            {
                if let Some(opened) = ctx.opened_param(param.id) {
                    *ty = opened;
                }
                return;
            }
            ty.walk_children_mut(|child| open(ctx, child));
        }
        let mut base = base.clone();
        open(self, &mut base);
        base
    }

    fn with_assumptions<R>(
        &mut self,
        assumptions: &[Rc<TraitRequirement>],
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        let depth = self.assumptions.len();
        let rows = self
            .parameters
            .read_assumptions(&mut self.solver, assumptions);
        self.assumptions.extend(rows.into_iter().map(|mut row| {
            if row.trait_.is_std(StdTrait::Join)
                && row.assoc.is_empty()
                && row.binders.is_empty()
                && row
                    .args
                    .iter()
                    .any(|ty| ty.holds_type(&|t| matches!(t, Type::Param(_) | Type::FamilyApp(_))))
            {
                // An unnamed assumption proves the join exists. Its result has an
                // opaque type while checking the generic body.
                let output = crate::ccl::ty::TypeParam::opened_family(
                    "_::Output",
                    self.level,
                    None,
                    None,
                    Vec::new(),
                );
                Rc::make_mut(&mut row)
                    .assoc
                    .push((Assoc::output(), Type::Param(output)));
            }
            row
        }));
        let r = f(self);
        self.assumptions.truncate(depth);
        r
    }

    fn with_signature<R>(
        &mut self,
        poly: Option<&crate::ccl::ty::PolyType>,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        let depth = self.argument_bounds.len();
        if let Some(poly) = poly {
            self.argument_bounds.extend(
                poly.subtypes
                    .iter()
                    .filter(|r| r.reads_function_argument())
                    .cloned(),
            );
        }
        let result = self.with_assumptions(poly.map_or(&[][..], |p| &p.requires), f);
        self.argument_bounds.truncate(depth);
        result
    }

    fn with_argument_assumptions<R>(
        &mut self,
        binder: &crate::ccl::FunBinder,
        domain: impl FnOnce() -> Type,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        if self.argument_bounds.is_empty()
            && !self.assumptions.iter().any(|r| r.reads_function_argument())
        {
            return f(self);
        }
        let domain = domain();
        let bounds = std::mem::take(&mut self.argument_bounds);
        let mut installed = Vec::new();
        for bound in &bounds {
            let opened = bound.map_types(|ty| {
                crate::ccl::subst::open_at_binder_in(
                    &mut self.solver,
                    binder,
                    &domain,
                    ty,
                    crate::ccl::Ids::Fresh,
                )
            });
            if let Type::FamilyApp(app) = &opened.lower {
                installed.push(app.param.id);
                self.solver
                    .family_bounds
                    .entry(app.param.id)
                    .or_default()
                    .push(Rc::new(opened));
            }
        }
        let saved = std::mem::take(&mut self.assumptions);
        self.assumptions = saved
            .iter()
            .map(|r| {
                if r.reads_function_argument() {
                    Rc::new(r.map_types(|ty| {
                        crate::ccl::subst::open_at_binder_in(
                            &mut self.solver,
                            binder,
                            &domain,
                            ty,
                            crate::ccl::Ids::Fresh,
                        )
                    }))
                } else {
                    Rc::clone(r)
                }
            })
            .collect();
        let result = f(self);
        if self.cache.pending_bounds() != 0 {
            for (formal, opened) in saved.iter().zip(&self.assumptions) {
                if opened.binders.is_empty() && formal.reads_function_argument() {
                    for app in opened.args.iter().flat_map(Type::lookups) {
                        self.cache.assume_key(app);
                    }
                }
            }
        }
        self.assumptions = saved;
        for id in installed {
            self.solver.family_bounds.get_mut(&id).unwrap().pop();
        }
        self.argument_bounds = bounds;
        result
    }

    fn written_scheme(
        &mut self,
        poly: &mut crate::ccl::ty::PolyType,
        rhs: &Expr,
    ) -> Option<PolyScheme> {
        // A slot that the source scheme itself leaves anonymous carries no
        // information to infer. Every other hole needs its initializer. This
        // determines when to generalize, never whether to check the assignment.
        fn needs_inference(ty: &Type, source: Option<&Type>) -> bool {
            match ty {
                Type::Hole => return !matches!(source, Some(Type::Hole)),
                Type::SharedHole(_) | Type::BoundedHole(_) | Type::BarrierHole(_) => return true,
                Type::Fun { capabilities, .. }
                    if capabilities
                        .clause()
                        .is_some_and(|c| c.open_causes || c.open_requires) =>
                {
                    return true;
                }
                _ => {}
            }
            if let Some(paired) = source.and_then(|r| crate::ccl::pairing::paired_parts(ty, r))
                && paired.parts.len() == ty.fold_children(0, |n, _| n + 1)
            {
                return paired
                    .parts
                    .iter()
                    .any(|p| needs_inference(p.left, Some(p.right)));
            }
            ty.any_child(|child| needs_inference(child, None))
        }
        let source = self
            .referenced_scheme(rhs)
            .map(|scheme| &scheme.polymorphic.body);
        if matches!(poly.body, Type::Hole) || needs_inference(&poly.body, source) {
            return None;
        }
        let _frame = crate::ccl::provenance::enter(
            self.current_node(),
            "infer.generalize_type",
            crate::ccl::provenance::Nature::Machinery,
        );
        poly.body =
            self.normalize_annotation_in(&poly.body, &self.telescope.clone(), Variance::Covariant);
        let mut decl = poly.clone();
        super::solver::generalize::omit_inherited_bounds(&mut decl);
        Some(
            PolyScheme::from_poly(self.level - 1, decl)
                .defined_in(&self.telescope)
                .generalize_in(
                    &mut self.solver,
                    &self.opaque_binders,
                    &[],
                    Vec::new(),
                    &self.instances,
                ),
        )
    }

    fn open_poly(
        &mut self,
        poly: &crate::ccl::ty::PolyType,
    ) -> Result<crate::ccl::ty::PolyType, LocatedInferError> {
        // In declaration order: a bound names only the parameters before it, which are
        // open by the time it is typed and normalized.
        let mut failed = None;
        let mut params = Vec::with_capacity(poly.params.len());
        let inherited = super::solver::generalize::inherited_member_bounds(poly);
        for p in &poly.params {
            let ParameterBounds {
                bound,
                lower,
                upper,
            } = self.written_parameter_bounds(p, &mut failed);
            // Both the normalized bound and the declaration's index domains
            // form a telescope. Keep the names of whichever telescope supplies
            // those domains, so a later index's type can read an earlier one.
            let (domains, names): (Vec<Type>, Vec<Name>) = match &bound {
                Some(family @ Type::Family { binders, .. })
                    if ParameterValue::clause_direction(Some(family)).is_some() =>
                {
                    (
                        binders.iter().map(|(_, domain)| domain.clone()).collect(),
                        p.param.index_names().to_vec(),
                    )
                }
                Some(Type::Family { binders, .. }) if p.param.arity != 0 => (
                    binders.iter().map(|(_, domain)| domain.clone()).collect(),
                    binders
                        .iter()
                        .map(|(name, _)| {
                            name.clone()
                                .expect("a written family bound names its indices")
                        })
                        .collect(),
                ),
                _ => {
                    let names = p.param.index_names();
                    let mut scope = self.telescope.clone();
                    let domains = p
                        .kind
                        .family_domains()
                        .unwrap_or_default()
                        .iter()
                        .enumerate()
                        .map(|(i, domain)| {
                            let domain =
                                self.normalize_annotation_in(domain, &scope, Variance::Invariant);
                            if let Some(name) = names.get(i) {
                                scope = scope.entered(std::iter::once(name.clone()));
                            }
                            domain
                        })
                        .collect();
                    (domains, names.to_vec())
                }
            };
            assert_eq!(
                p.param.arity,
                domains.len(),
                "a family declaration preserves its index domains"
            );
            let mut opened = crate::ccl::ty::TypeParam::opened_family(
                p.param.spelling.clone(),
                self.level,
                bound.clone(),
                p.bound_at,
                domains,
            )
            .with_index_names(names)
            .with_clause_except(p.param.clause_except.clone());
            let metadata =
                Rc::get_mut(&mut opened).expect("the opened parameter has not been shared");
            metadata.anonymous = p.param.anonymous;
            metadata.bound_hole = p.param.bound_hole;
            if p.bound_at.is_none()
                && p.param.arity == 0
                && inherited.contains(&p.param.id)
                && let Some(bound) = &bound
                && let Some(proof) = super::solver::generalize::written_member_bound(
                    &mut self.solver,
                    &self.telescope,
                    &opened,
                    bound,
                )
            {
                self.solver
                    .written_associated_bounds
                    .insert(opened.id, proof);
            }
            // A type stated below the parameter is below each type above it, or no use could
            // satisfy both.
            for above in bound.iter().chain(upper.iter().map(|(u, _)| u)) {
                for (l, _) in &lower {
                    if let Err(e) = self.require_sub(l, above, &|| {
                        format!(
                            "a type the `requires` clause states below `{}`, which a type above \
                             it does not hold",
                            p.param.spelling
                        )
                    }) {
                        failed.get_or_insert(e);
                    }
                }
            }
            // A Join's named output admits each alternative. Expose that
            // consequence while checking the body against its rigid parameters.
            let mut stated_lower = lower.clone();
            for requirement in &poly.requires {
                let (Some(operands), [(_, output)], []) = (
                    requirement.join_alternatives(),
                    requirement.assoc.as_slice(),
                    requirement.binders.as_slice(),
                ) else {
                    continue;
                };
                match output {
                    Type::Param(out) if out.id == p.param.id => stated_lower.extend(
                        operands
                            .iter()
                            .map(|ty| (self.normalize_annotation(ty), None)),
                    ),
                    Type::FamilyApp(app) if app.param.id == p.param.id => {
                        if let Some((binder, indices)) =
                            name_member_arguments(app, opened.index_domains())
                        {
                            let scope = self
                                .telescope
                                .entered(indices.iter().map(|(name, _)| name.clone()));
                            for operand in operands {
                                let operand = crate::ccl::subst::open_at_binder_in(
                                    &mut self.solver,
                                    &binder,
                                    &Type::Hole,
                                    operand,
                                    crate::ccl::Ids::Fresh,
                                );
                                let operand = self.normalize_annotation_in(
                                    &operand,
                                    &scope,
                                    Variance::Covariant,
                                );
                                stated_lower.push((
                                    Type::family(&mut self.solver, indices.clone(), operand),
                                    None,
                                ));
                            }
                        }
                    }
                    _ => {}
                }
            }
            if !stated_lower.is_empty() || !upper.is_empty() {
                crate::ccl::ty::TypeParam::set_stated(&mut opened, stated_lower, upper.clone());
                self.solver.stated_params.push(Rc::clone(&opened));
            }
            let value =
                ParameterValue::opened(&mut self.solver, Rc::clone(&opened), &self.telescope);
            self.parameters.enter(p.param.id, value);
            let mut opened = match &p.kind {
                crate::ccl::ty::TypeKind::Family { .. } => crate::ccl::ty::PolyParam {
                    kind: crate::ccl::ty::TypeKind::family(opened.index_domains().to_vec(), bound),
                    param: opened,
                    bound_at: p.bound_at,
                    lower: Vec::new(),
                    upper: Vec::new(),
                },
                _ => crate::ccl::ty::PolyParam::with_bound(opened, bound, p.bound_at),
            };
            opened.lower = lower;
            opened.upper = upper;
            params.push(opened);
        }
        if let Some(e) = failed {
            return Err(e);
        }
        // A requirement's associated effect types are parameters of the `Poly`, so they open with
        // it.
        let opened: HashMap<crate::ccl::ty::TypeParamId, Rc<crate::ccl::ty::TypeParam>> = poly
            .params
            .iter()
            .zip(&params)
            .map(|(declared, open)| (declared.param.id, Rc::clone(&open.param)))
            .collect();
        let mut subtypes = Vec::with_capacity(poly.subtypes.len());
        for comparison in &poly.subtypes {
            let relation = self.written_comparison(comparison)?;
            if let Type::FamilyApp(app) = &relation.lower
                && relation.family_bound_binders().is_some()
            {
                self.solver
                    .family_bounds
                    .entry(app.param.id)
                    .or_default()
                    .push(Rc::new(relation.clone()));
            }
            subtypes.push(relation);
        }
        let requires = poly
            .requires
            .iter()
            .map(|r| {
                let mut r = self.written_requirement(poly, r)?;
                for (_, member) in &mut r.effect_assoc {
                    if let Some(open) = opened.get(&member.param.id) {
                        member.param = Rc::clone(open);
                    }
                }
                Ok(Rc::new(r))
            })
            .collect::<Result<_, LocatedInferError>>()?;
        let mut capability_scheme = poly.capability_scheme.clone();
        for premise in &mut capability_scheme.premises {
            use crate::ccl::capabilities::{CapabilityPremise, Catch};
            if let CapabilityPremise::Catchable { input, catch } = premise
                && let Some(p) = CapabilityPremise::catchable_parameter(input)
                && let Some(parameter) = opened.get(&p.param.id)
            {
                let mut clauses = catch.clauses().to_vec();
                for ty in &mut clauses {
                    self.type_annotation_predicates(ty)?;
                    *ty = self.normalize_annotation(ty);
                }
                let catch = Rc::new(Catch::new(catch.node, clauses));
                let mut p = p.clone();
                p.param = Rc::clone(parameter);
                *premise = CapabilityPremise::catchable_by(p, catch, &crate::ccl::FunBinder::None);
            }
        }
        Ok(crate::ccl::ty::PolyType {
            function_kinds: poly.map_function_kind_types(|t| self.normalize_annotation(t)),
            capability_scheme: capability_scheme.map_types(|t| self.normalize_annotation(t)),
            memberships: poly
                .memberships
                .iter()
                .map(|r| r.map_types(|t| self.normalize_annotation(t)))
                .collect(),
            subtypes,
            result_barriers: poly
                .result_barriers
                .iter()
                .map(|check| crate::ccl::ty::ResultBarrier {
                    parameter: opened[&check.parameter].id,
                    private: check.private.clone(),
                })
                .collect(),
            params,
            requires,
            body: poly.body.clone(),
        })
    }

    fn close_poly(
        &mut self,
        poly: &crate::ccl::ty::PolyType,
        complete: bool,
    ) -> Result<(), LocatedInferError> {
        let depth = self.parameters.active.len() - poly.params.len();
        debug_assert!(
            self.parameters.active[depth..]
                .iter()
                .zip(&poly.params)
                .all(|((id, _), p)| *id == p.param.id),
            "`close_poly` closes the innermost open `Poly`"
        );
        let opened: Vec<crate::ccl::ty::TypeParamId> = self.parameters.active[depth..]
            .iter()
            .filter_map(|(_, value)| value.rigid_parameter().map(|p| p.id))
            .collect();
        let result = if complete {
            self.cache.at(self.here(), self.demand_at.or(self.here()));
            let result = crate::ccl::infer::solver::traits::settle_held_answers(
                &mut self.solver,
                Some(&opened),
                &mut self.cache,
            );
            let at = || "a requirement under `forall`".to_string();
            self.cache
                .report_recorded(&mut self.solver, || EdgeReport::Labeled(at()));
            result.map_err(|e| {
                let failure = self.cache.take_failure();
                let error = map_constrain_err(&mut self.solver, e, &at());
                self.raise(error).with_failure(failure)
            })
        } else {
            crate::ccl::infer::solver::traits::discard_held_answers(&mut self.solver, &opened);
            Ok(())
        };
        self.parameters.active.truncate(depth);
        result
    }

    fn require_sub(
        &mut self,
        sub: &Type,
        sup: &Type,
        at: &dyn Fn() -> String,
    ) -> Result<(), LocatedInferError> {
        self.require_sub_at(sub, sup, at, self.value_at.or(self.here()))
    }

    fn with_value_at<R>(&mut self, origin: Origin, f: impl FnOnce(&mut Self) -> R) -> R {
        let saved = self.value_at.replace(origin);
        let out = f(self);
        self.value_at = saved;
        out
    }

    fn with_demand_at<R>(&mut self, origin: Option<Origin>, f: impl FnOnce(&mut Self) -> R) -> R {
        let Some(origin) = origin else {
            return f(self);
        };
        let saved = self.demand_at.replace(origin);
        let out = f(self);
        self.demand_at = saved;
        out
    }

    fn scoped_type_let<R>(
        &mut self,
        held: &crate::ccl::ty::TypeLet,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        self.predicate_lets.push(held.clone());
        let r = self.scoped_exiting(
            &held.name,
            &held.definition.ty,
            ScopeExit::Discharge(LexicalDefinition::prepared(Rc::clone(&held.definition))),
            f,
        );
        self.predicate_lets.pop();
        r
    }

    fn scoped_mut<R>(&mut self, name: &Name, ty: &Type, f: impl FnOnce(&mut Self) -> R) -> R {
        self.scoped_exiting(name, ty, ScopeExit::Keep, f)
    }

    fn scoped<R>(&mut self, name: &Name, ty: &Type, f: impl FnOnce(&mut Self) -> R) -> R {
        self.scoped_exiting(name, ty, ScopeExit::Join, f)
    }

    fn scoped_input<R>(&mut self, name: &Name, ty: &Type, f: impl FnOnce(&mut Self) -> R) -> R {
        self.cache.scoped_binders.push(name.clone());
        let result = self.scoped(name, ty, f);
        self.cache.scoped_binders.pop();
        result
    }

    fn assuming<R>(&mut self, facts: Vec<Expr>, f: impl FnOnce(&mut Self) -> R) -> R {
        let depth = self.facts.len();
        self.facts.extend(facts);
        let r = f(self);
        self.facts.truncate(depth);
        r
    }

    fn narrowing<R>(
        &mut self,
        name: &Name,
        refinements: Vec<Refinement>,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        self.narrowed.push((name.clone(), refinements));
        let r = f(self);
        self.narrowed.pop();
        r
    }

    fn refutes(&mut self, facts: Vec<Expr>, _recorded: bool) -> bool {
        let scope = SolverScope {
            scopes: &self.scopes,
            opaque_binders: &self.opaque_binders,
            scope_exits: &self.scope_exits,
            facts: &self.facts,
        };
        let scope = crate::ccl::infer::solver::smt::WithFacts {
            inner: &scope,
            facts: &facts,
        };
        crate::ccl::infer::solver::smt::refuted(&mut self.solver, &scope).proven()
    }

    fn function_body<R>(
        &mut self,
        recorded: &Type,
        binder: &crate::ccl::FunBinder,
        f: impl FnOnce(&mut Self) -> Result<R, LocatedInferError>,
    ) -> Result<(R, Capabilities), LocatedInferError> {
        let params = binder.parameter_refs();
        let keys: BTreeMap<_, _> = params
            .iter()
            .filter_map(|(name, slot)| {
                Some((
                    crate::ccl::place::EvaluatedKey::Value((*name)?.clone()),
                    Some(crate::ccl::place::EvaluatedKey::Value(slot.clone())),
                ))
            })
            .collect();
        let telescope = with_parameter_references(&self.telescope, &params);
        let var = CapabilityVar::fresh(&mut self.solver, self.level, &telescope);
        let mut ordering = Vec::new();
        // A `def`'s clauses, which lowering stamps on the lambda whose body is the `def`'s:
        // what they list is the function's whatever its body does, and a clause under `only`
        // bounds what the body may add (`docs/chl-spec.md`, "Writing requirements and
        // effects").
        if let Type::Fun { capabilities, .. } = recorded
            && let Some((written, at)) = capabilities.annotation_clause()
        {
            let outer = std::mem::replace(&mut self.telescope, var.telescope().clone());
            let written = self.normalize_written(written);
            self.telescope = outer;
            self.written_realms_agree(&written, at)?;
            // A parameter the clause names is what the body passes on, so it flows in; at an
            // instance's function it is the instance's associated effect type, which the body
            // defines beyond what the signature lists, so the body flows out to it instead,
            // less those items.
            #[expect(
                clippy::mutable_key_type,
                reason = "a `Capability` reaches a `Type` only through its requirement's trait \
                          declaration, and a trait hashes and orders by its module path and name"
            )]
            let stated: std::collections::BTreeSet<Capability> = written
                .items()
                .filter(|item| !matches!(item, Capability::Param(_)))
                .collect();
            for (p, param) in written
                .set
                .params
                .iter()
                .zip(self.clause_param_vars(&written.set))
            {
                if written.of_instance.is_some() {
                    param.flows_from(
                        &mut self.solver,
                        &var,
                        Filter {
                            of_causes: Some(p.of_causes),
                            stated: stated.clone(),
                            ..Filter::default()
                        },
                    );
                } else {
                    p.link_to(&mut self.solver, &param, &var);
                }
            }
            let blame = match written.of_instance {
                Some(crate::ccl::capabilities::Signature::Written) => Blame::Signature(Some(at)),
                Some(crate::ccl::capabilities::Signature::Compiler) => Blame::Signature(None),
                None => Blame::Clause(at),
            };
            self.bound_written(&var, &written, blame);
            if !written.open_requires {
                ordering.extend(
                    written
                        .set
                        .requires
                        .iter()
                        .filter_map(Requirement::ordering)
                        .cloned(),
                );
            }
        }
        self.capability_frames.push(CapabilityFrame {
            outer: self.telescope.clone(),
            ordering,
            declares: Declared::default(),
        });
        let r = f(self);
        let frame = self.capability_frames.pop().expect("this body's frame");
        self.last_body_declares = frame.declares;
        let r = r?;
        // The function type retains the parameter coordinates of its keys. Its
        // capabilities include those of the body and of the parameter predicates.
        let frame = self
            .node_capabilities
            .last_mut()
            .expect("a lambda's body is emitted inside its frame");
        let (body, predicates) = (frame.body.take(), std::mem::take(&mut frame.predicates));
        let keys = KeyTransport::from_keys(keys);
        for reached in body.into_iter().chain(predicates) {
            var.flows_from(
                &mut self.solver,
                &reached,
                Filter {
                    keys: keys.clone(),
                    ..Filter::default()
                },
            );
        }
        // A `_` in a parameter's type whose capabilities reach a bounded clause of the `def`
        // takes the bound, so a use passing more is refused at the call.
        var.bound_holes_reaching(&mut self.solver);
        self.settle_by_kind(&var, recorded.fun_kind());
        Ok((r, Capabilities::var(var)))
    }

    fn composed_capabilities(&mut self, recorded: &Type, parts: &[Type]) -> Capabilities {
        let var = CapabilityVar::fresh(&mut self.solver, self.level, &self.telescope);
        for part in parts {
            if let Type::Fun { capabilities, .. } = part.former() {
                match capabilities.repr() {
                    Repr::Var(v) | Repr::Split { provided: v, .. } => {
                        var.flows_from(&mut self.solver, v, Filter::default())
                    }
                    Repr::Clause(clause) => {
                        assert!(
                            clause.is_materialized(),
                            "the clause is normalized before composition"
                        );
                        for capability in
                            Capabilities::capabilities_of(&mut self.solver, capabilities)
                        {
                            var.record(&mut self.solver, capability);
                        }
                    }
                    Repr::Children(_) => {
                        unreachable!("a union of a node's children's capabilities is in no type")
                    }
                }
            }
        }
        self.settle_by_kind(&var, recorded.fun_kind());
        Capabilities::var(var)
    }

    fn note_definition(&mut self, ty: &Type, definition: &Expr) {
        self.cache
            .check_result_keys(&mut self.solver, &definition.ty);
        // The `def`'s clauses ride the lambda whose body is its body, the innermost of the
        // chain its parameters make.
        let mut node = definition;
        let mut clauses = None;
        while let TypedExprNode::Lambda { body, .. } = &node.node {
            if let Some(Type::Fun { capabilities, .. }) = &node.user_annotation
                && let Some((w, at)) = capabilities.annotation_clause()
                && w.of_def
            {
                clauses = Some((w, at));
                break;
            }
            node = body;
        }
        let Some((_, at)) = clauses.filter(|(w, _)| !w.open_requires) else {
            return;
        };
        self.bounded_requires.push(BoundedRequires {
            ty: ty.clone(),
            level: self.level,
            at,
            node: definition.node_id(),
        });
    }

    fn note_result(&mut self, ty: &Type, returned: NodeId) {
        // Called once the function's body is left: the walk stands where the function does.
        self.results.push(Returned {
            ty: ty.clone(),
            outlived_by: self.telescope.clone(),
            function: self.current_node_id,
            returned,
            declares: self.last_body_declares,
        });
    }

    fn note_handed_out(&mut self, target: &Name, ty: &Type, appends: bool) {
        let Some(binder) = self.places.get(target) else {
            return;
        };
        self.handed_out.push(HandedOut {
            target: target.clone(),
            ty: ty.clone(),
            outlived_by: binder.outlived_by.clone(),
            appends,
            node: self.current_node_id,
            // A write at the top level hands nothing past a scope the top level declares in.
            declares: if self.at_top_level() {
                Declared::default()
            } else {
                self.capability_frame().declares
            },
        });
    }

    fn pending_effect_links(&self) -> usize {
        self.pending_links()
    }

    fn settle_effect_links_since(&mut self, start: usize, scheme: &Type) {
        self.settle_links_since(start, scheme);
    }

    fn check_clause_arguments(
        &mut self,
        param: &crate::ccl::capabilities::ClauseParam,
        references: &[(Option<&Name>, Name)],
        binders: &[(Option<Name>, Type)],
    ) -> Result<(), LocatedInferError> {
        if param.arguments.is_empty() {
            return Ok(());
        }
        let family = match self.parameters.get(param.param.id) {
            Some(ParameterValue::Clause {
                parameter: Some(opened),
                ..
            }) => opened,
            _ => &param.param,
        };
        let domains = family.index_domains().to_vec();
        for (argument, domain) in param.arguments.iter().zip(domains) {
            if let Some(key) = argument {
                let ty = self.clause_key_type(key, references, binders)?;
                let domain = self.normalize_annotation(&domain);
                self.require_sub(&ty, &domain, &|| {
                    format!(
                        "an argument of the clause family `{}`",
                        param.param.spelling
                    )
                })?;
            }
        }
        Ok(())
    }

    fn check_written(
        &mut self,
        capabilities: &Capabilities,
        signature: &crate::ccl::FunBinder,
    ) -> Result<(), LocatedInferError> {
        self.check_written_scoped(capabilities, &signature.parameter_refs(), &[])
    }

    fn record_capability(&mut self, item: Capability) {
        // Recorded on the node, whatever binds the variable: a node's capabilities are what
        // evaluating it does. What names a variable stops at the first capability variable
        // minted outside its binder ([`CapabilityVar::in_scope`]).
        let node = self.node_own_capability_var();
        self.record_capability_on(&node, item);
    }

    fn record_cell_access(&mut self, name: &Name) {
        if let Some(domain) = self
            .places
            .get(name)
            .and_then(|b| b.transaction_domain.as_ref())
        {
            self.record_capability(Capability::Requires(Requirement::transaction_of_domain(
                domain,
            )));
        }
    }

    fn record_append(&mut self, name: &Name) {
        // The only producer of `AffectWorld`, which later passes read as a contribution to a
        // feed ([`Effect::contributes_to_a_feed`]).
        let effect = if self.places.get(name).is_some_and(|b| b.sink) {
            Effect::AffectWorld
        } else {
            Effect::Append(name.clone())
        };
        self.record_capability(Capability::Causes(effect));
    }

    fn record_read(&mut self, name: &Name) {
        // The mention reads the variable, whatever node reads through it: its own capabilities
        // state the read, so it stays where the mention does.
        let Some(place) = self.places.get(name) else {
            return;
        };
        // A written type's predicate reading a root cell makes the type one per
        // version, which needs a transaction to supply it and grants no access to the variable
        // (`src/ccl/design/mutability-model.md`, "Types that require a transaction").
        let version_only = place.transaction_domain.is_some() && self.written_type_predicates > 0;
        self.record_cell_access(name);
        if version_only {
            return;
        }
        // A written type's predicate reads its variables whole, where the type stands. Any
        // other read requires the parts its uses select.
        if self.written_type_predicates > 0 {
            self.record_capability(Capability::Requires(Requirement::read_region(
                name.clone().into(),
            )));
        } else {
            let var = self.node_own_capability_var();
            self.selection = Some(super::selection::Selection::of_variable(var, name));
        }
    }

    fn take_selection_from(&mut self, operand: NodeId) {
        Selecting::take_selection(self, operand);
    }

    fn taken_selection(&mut self) -> Option<super::selection::Selection> {
        Selecting::selection_taken(self)
    }

    fn with_read_copy<R>(
        &mut self,
        binding: &TypedBinding,
        selection: Option<super::selection::Selection>,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        Selecting::with_copy(self, binding, selection, f)
    }

    fn statement<R>(&mut self, node: NodeId, f: impl FnOnce(&mut Self) -> R) -> R {
        if self.marks.get(&node) != Some(&crate::ccl::lower::Mark::ExpressionStatement) {
            return f(self);
        }
        // The statement's own variable, which keeps everything it does, the enclosing
        // function's own variables included: a statement that writes one does something.
        let var = CapabilityVar::fresh(&mut self.solver, self.level, &self.telescope);
        self.node_capabilities.push(NodeCapabilities {
            // Not a node of its own: what it records is the statement's.
            vars: NodeCapabilityVars::Minted {
                var: Rc::clone(&var),
                own: Rc::clone(&var),
            },
            inflow: Inflow::All,
            body: None,
            predicates: Vec::new(),
            predicate: None,
            at: Some(node),
            transaction: false,
            catches: None,
        });
        let r = f(self);
        self.leave_node_capabilities();
        // The `with begin():` body the statement stands in directly, if it stands in one: a
        // statement of an empty block is reported as the block.
        let body = self
            .node_capabilities
            .iter()
            .rev()
            .find_map(|e| match e.inflow {
                Inflow::Closed => Some(None),
                _ if e.transaction => Some(Some(
                    e.vars
                        .var()
                        .expect("a block's body holds its variable from the start")
                        .uid,
                )),
                _ => None,
            });
        self.capability_statements.push((node, var, body.flatten()));
        r
    }

    fn loop_body<R>(
        &mut self,
        node: NodeId,
        declared: &HashSet<Name>,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        // A variable of its own around the body's, as a statement's, keeping what names the
        // enclosing function's own variables: an accumulator may be one.
        let var = CapabilityVar::fresh(&mut self.solver, self.level, &self.telescope);
        self.node_capabilities.push(NodeCapabilities {
            vars: NodeCapabilityVars::Minted {
                var: Rc::clone(&var),
                own: Rc::clone(&var),
            },
            inflow: Inflow::All,
            body: None,
            predicates: Vec::new(),
            predicate: None,
            at: Some(node),
            transaction: false,
            catches: None,
        });
        let r = f(self);
        self.leave_node_capabilities();
        let ordered = iterations_interact(&mut self.solver, &var, declared);
        self.effect_loops.push(EffectLoop {
            node,
            var,
            declared: declared.clone(),
            ordered,
        });
        r
    }

    fn note_data_loop(&mut self, node: NodeId, ty: &Type) {
        if self.positions_are_orderable(ty) {
            return;
        }
        let Type::Fun {
            domain,
            capabilities,
            ..
        } = ty
        else {
            return;
        };
        let requirement = Requirement::orderable_if_required_by(
            &mut self.solver,
            (**domain).clone(),
            capabilities.clone(),
            node,
            node,
            Some(ty.clone()),
            self.assumptions.clone(),
        );
        self.record_capability(Capability::Requires(requirement));
    }

    fn note_loop_order(
        &mut self,
        node: NodeId,
        source: NodeId,
        iter: &Type,
        positions: &Type,
    ) -> Result<(), LocatedInferError> {
        use super::solver::traits::exact_comparison_key_types;
        use crate::ccl::ty::WitnessContext;

        let body_index = self
            .effect_loops
            .iter()
            .position(|l| l.node == node)
            .expect("a loop's effects are recorded before its requirement");
        let ordered = self.effect_loops[body_index].ordered;
        let known = self.positions_are_orderable(iter) || {
            let witnesses = WitnessContext::default().extended(&iter.sum_binders());
            exact_comparison_key_types(&self.solver, positions, &witnesses)
                .is_some_and(|keys| self.keys_are_orderable(&keys))
        };
        let body = &self.effect_loops[body_index];
        let outer = &self.capability_frames.last().unwrap().outer;
        let private_write = if !known
            && ordered
            && !self.at_top_level()
            && let Some(LocatedCapability {
                item: Capability::Causes(Effect::Write(place)),
                ..
            }) = interacting(&mut self.solver, &body.var, &body.declared)
        {
            self.places.get(&place.root).is_some_and(|binding| {
                !outer.contains(&place.root) && !binding.outlived_by.iter().eq(outer.iter())
            })
        } else {
            false
        };
        let mut requirement = (!known).then(|| {
            let body = &self.effect_loops[body_index];
            let effects = if private_write {
                // This write already orders the loop. The predicate only tests for
                // ordering, so its witness can stand for the whole write family.
                Capabilities::known(CapabilitySet {
                    tops: [crate::ccl::capabilities::Family::Write.top()].into(),
                    ..CapabilitySet::default()
                })
            } else {
                let guard = CapabilityVar::fresh(&mut self.solver, self.level, &self.telescope);
                guard.flows_from(
                    &mut self.solver,
                    &body.var,
                    Filter {
                        except: body
                            .declared
                            .iter()
                            .map(|x| Capability::Causes(Effect::Write(x.clone().into())))
                            .collect(),
                        ..Filter::default()
                    },
                );
                Capabilities::var(guard)
            };
            Requirement::orderable_if_required_by(
                &mut self.solver,
                positions.clone(),
                effects,
                node,
                source,
                Some(iter.clone()),
                self.assumptions.clone(),
            )
        });
        if ordered {
            if let Some(order) = requirement.as_ref().and_then(Requirement::ordering) {
                let frame = self
                    .capability_frames
                    .last()
                    .expect("a loop belongs to an emitted body");
                if frame
                    .ordering
                    .iter()
                    .any(|stated| stated.supplies_order(&mut self.solver, order))
                {
                    requirement = None;
                } else {
                    let required = self.require_trait(
                        self.std_trait(StdTrait::Orderable),
                        node,
                        &[positions, positions],
                        None,
                        &|| "the positions of this ordered loop".to_string(),
                    );
                    if let Err(error) = required {
                        return Err(self
                            .unordered_loop(node, source, positions)
                            .unwrap_or(error));
                    }
                    order.decide(&mut self.solver, true);
                }
            }
            self.ordered_loops.push(OrderedLoop {
                node,
                source,
                iter: iter.clone(),
                positions: positions.clone(),
            });
        }
        if let Some(requirement) = requirement {
            self.record_capability(Capability::Requires(requirement));
        }
        Ok(())
    }

    fn unordered_loop(
        &mut self,
        node: NodeId,
        source: NodeId,
        positions: &Type,
    ) -> Option<LocatedInferError> {
        let positions = crate::ccl::infer::solve::resolve_var_type(&mut self.solver, positions)
            .unwrap_or_else(|_| positions.clone());
        let detail = positions_detail(&mut self.solver, &positions);
        self.unordered_loop_error(node, source, detail)
    }

    fn raise_type(&mut self, _recorded: &Type) -> Type {
        let ty = self.fresh();
        if let Type::Infer(var) = &ty {
            self.non_returning_types.insert(var.uid);
        }
        ty
    }

    fn record_raise(&mut self, site: NodeId, ty: &Type) {
        self.effect_raises.push((site, ty.clone()));
        let raised = self.instantiation_site(site).raised(ty.clone());
        self.record_capability(Capability::Causes(Effect::Raise(raised)));
    }

    fn try_body<R>(&mut self, node: NodeId, catches: &[Type], f: impl FnOnce(&mut Self) -> R) -> R {
        // A variable of its own around the body's, as a statement's: the body's capabilities,
        // the function's own variables included, stay on it, and only the edge out of it stops
        // what is caught.
        let var = CapabilityVar::fresh(&mut self.solver, self.level, &self.telescope);
        let catch = Rc::new(crate::ccl::capabilities::Catch::new(node, catches.to_vec()));
        self.node_capabilities.push(NodeCapabilities {
            vars: NodeCapabilityVars::Minted {
                var: Rc::clone(&var),
                own: Rc::clone(&var),
            },
            inflow: Inflow::All,
            body: None,
            predicates: Vec::new(),
            predicate: None,
            at: None,
            transaction: false,
            catches: Some(Rc::clone(&catch)),
        });
        let r = f(self);
        self.leave_node_capabilities();
        self.capability_tries.push(TryFrame { var, catch });
        r
    }

    fn note_binding(&mut self, name: &Name, ty: &Type, node: NodeId) {
        if self.at_top_level() && self.public.contains(name) {
            self.capability_public
                .push((name.clone(), ty.clone(), node));
        }
    }

    fn declare_mutable(
        &mut self,
        name: &Name,
        ty: &Type,
        storage: Option<crate::ccl::StorageKind>,
    ) {
        self.bind_capability_name(name, ty, true, storage, false);
    }

    fn declare_feed(&mut self, name: &Name, ty: &Type, defer: NodeId) {
        let sink = self.marks.get(&defer) == Some(&crate::ccl::lower::Mark::Sink);
        self.bind_capability_name(name, ty, true, None, sink);
    }

    fn transaction_body<R>(&mut self, valued: bool, f: impl FnOnce(&mut Self) -> R) -> R {
        // The body collects on a variable of its own, which no commit may reach, directly or
        // through a call: transactions do not nest (`docs/chl-spec.md`, "8.2 Transactions:
        // `with begin():`"). The bound is copied with the variable at each instantiation, so
        // a call through a polymorphic definition's parameter is checked at each use. The
        // `Begin` node lets it in less `Transaction`, which it supplies ([`Inflow`]).
        let node = self.current_node_id;
        let used_at = self.enclosing_use(node);
        let var = CapabilityVar::fresh(&mut self.solver, self.level, &self.telescope);
        var.bound_above(
            &mut self.solver,
            Upper {
                allowed: Capabilities::none(),
                of_requires: false,
                of_causes: false,
                forbidden: [Effect::RunTransaction].into_iter().collect(),
                blame: Blame::NestedTransaction {
                    block: node,
                    used_at,
                },
            },
        );
        self.node_capabilities.push(NodeCapabilities {
            vars: NodeCapabilityVars::Minted {
                own: Rc::clone(&var),
                var,
            },
            inflow: Inflow::All,
            body: None,
            predicates: Vec::new(),
            predicate: None,
            at: Some(node),
            transaction: true,
            catches: None,
        });
        let r = f(self);
        let var = self
            .node_capabilities
            .last()
            .expect("the body's entry")
            .vars
            .var()
            .map(Rc::clone)
            .expect("a block's body holds its variable from the start");
        self.leave_node_capabilities();
        self.capability_transactions
            .push(TransactionBody { node, var, valued });
        r
    }

    fn scoped_parameter<R>(
        &mut self,
        parameter: &TypedBinding,
        group: &Name,
        ty: &Type,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        self.solver.parameter_groups.insert(
            parameter.name.clone(),
            (group.clone(), parameter.parameter_mode),
        );
        if parameter.parameter_mode == crate::ccl::place::ParameterMode::Borrow
            && matches!(ty, Type::Infer(_))
        {
            self.places.insert(
                parameter.name.clone(),
                PlaceBinding {
                    transaction_domain: None,
                    feed: false,
                    sink: false,
                    outlived_by: self.capability_frame().outer.clone(),
                },
            );
        }
        self.scoped_input(&parameter.name, ty, f)
    }

    fn in_let_rhs<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        // Mint RHS-local variables one level deeper than the defining scope,
        // so generalization at the binding site (the outer level) quantifies
        // exactly those variables. Restore the level on the way out.
        self.level += 1;
        let r = f(self);
        // The right-hand side's scope closes, and its variables are generalized at the binding
        // ([`crate::ccl::infer::solver::proxies`]).
        self.solver.proxies.close_from(self.level);
        self.level -= 1;
        r
    }

    fn definition_alone_error(&mut self, name: &Name) -> Option<LocatedInferError> {
        let binding = self.scopes.lookup(name)?;
        if !binding.generalized {
            return None;
        }
        let defined_at = binding.defined_at;
        let checked = self.solver.binder_domains.get(name)?.clone();
        let ty = match crate::ccl::infer::solve::resolve_var_type(&mut self.solver, &checked) {
            Ok(ty) => ty,
            Err(error) => {
                return Some(LocatedInferError::new(
                    crate::ccl::infer::map_coalesce_err(error, name.base()),
                    defined_at,
                ));
            }
        };
        let Type::Fun { capabilities, .. } = &ty else {
            return None;
        };
        capabilities
            .set_in(&mut self.solver)
            .causes
            .into_iter()
            .find_map(|effect| {
                let Effect::Raise(raised) = effect else {
                    return None;
                };
                Self::uncompiled_exception(&mut self.solver, raised.site, &raised.ty)
            })
    }

    fn retain_definition(&mut self, binding: &TypedBinding, definition: &Expr) {
        self.remember_replay_body(binding, definition);
    }

    fn is_generalizable(&mut self, def: &Expr) -> bool {
        should_generalize(&mut self.solver, def, self.level, |name| {
            self.scopes.lookup(name).is_some_and(|b| b.generalized)
        })
    }

    fn note_loop_source(
        &mut self,
        binder: &Name,
        position_binder: &Name,
        source: &Expr,
        position: &Type,
        item: &Type,
    ) {
        self.loop_sources.insert(
            binder.clone(),
            Rc::new(LoopSource {
                position_binder: position_binder.clone(),
                source: source.clone_preserving_ids(),
                position: position.clone(),
                item: item.clone(),
            }),
        );
    }

    fn in_transaction<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        self.open_transactions
            .push(self.telescope.iter().next().cloned());
        let r = f(self);
        self.open_transactions.pop();
        r
    }

    fn channel_domain_name(&mut self, binding: &Name, at: NodeId) -> Name {
        self.declared_channel_name(binding, at)
    }

    fn note_feed_places(&mut self, defer: &Name, places: Vec<NodeId>) {
        self.feed_places.insert(defer.clone(), places);
    }

    fn scoped_let<R>(
        &mut self,
        binding: &TypedBinding,
        definition: Option<&Expr>,
        let_scheme: LetScheme,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        let (entry, exit) = self.let_scope_binding(binding, definition, let_scheme);
        self.solver
            .binder_domains
            .insert(binding.name.clone(), binding.ty.clone());
        self.scope_exits
            .entry(binding.name.clone())
            .or_default()
            .push(exit);
        self.scopes.push_scope();
        self.scopes.bind(binding.name.clone(), entry);
        if binding.parameter_mode == crate::ccl::place::ParameterMode::Borrow {
            self.bind_capability_name(&binding.name, &binding.ty, false, None, false);
        }
        let r = self.under_binder(&binding.name, f);
        self.scopes.pop_scope();
        r
    }

    fn close_let_type(
        &mut self,
        binding: &TypedBinding,
        _bound_expr: &Expr,
        body_ty: Type,
    ) -> Type {
        let name = &binding.name;
        // Lifting the body's type past the binder is an application: a `let`
        // telescope entry carries its definiens, so the lift discharges
        // `[name ↦ definition]` (`src/ccl/design/type-inference.md`, "`let`
        // binders and scope exit"). The body type is an inference variable here,
        // whose refinements accumulate as bounds rather than sitting in the
        // type, so the substitution cannot be applied to it directly. It rides
        // the lifted variable's lower edge instead, and β fires at coalesce.
        // `Typing::apply` suspends a dependent codomain's discharge the same way
        // ("Discharge is application").
        //
        // `scoped_let` restored the telescope before this runs, so the lifted
        // variable stands outside the binder and a bound naming `name` reaches
        // it only across this edge. Returning `body_ty` verbatim instead lets a
        // refinement over `name` flow into the enclosing lambda's codomain,
        // which is minted outside the binder and holds no discharge for it.
        //
        // The binding's scope has closed, so no contribution crosses it again and its exit is
        // popped. A kept binder lifts `body_ty` unchanged ([`ScopeExit::Keep`]).
        let definition = match self.scope_exits.get_mut(name).and_then(Vec::pop) {
            Some(ScopeExit::Discharge(definition)) => definition,
            Some(ScopeExit::Keep) => return body_ty,
            other => unreachable!(
                "a `let` binder `{name}` records a discharge or keeps its name, got {}",
                if other.is_some() { "a join" } else { "nothing" }
            ),
        };
        // A rigid parameter occurrence reads no term binder. Witness
        // elimination can still act on the parameter's instance.
        if body_ty.is_closed_atom() || matches!(body_ty, Type::Param(_)) {
            return body_ty;
        }
        let read_body = self.read_value_type(&body_ty);
        let same_read_type = read_body == body_ty;
        // A variable chosen before this binder opened cannot read its definition.
        // Returning it directly preserves the same unknown across the scope exit.
        if let Type::Infer(v) = &body_ty
            && !v.telescope.contains(name)
            && same_read_type
        {
            return body_ty;
        }
        let binder = crate::ccl::FunBinder::Whole(name.clone());
        // Channel names and definitions held by types can need scope transport.
        let independent = |ty: &Type| {
            !ty.holds_type(&|part| {
                matches!(part, Type::ChanDom(..) | Type::Poly(_))
                    || part.held_terms().next().is_some()
            }) && !super::solver::held::solver_state_can_read(&self.solver, ty, &binder)
                && !crate::ccl::free_names::names_in_type_with_capabilities(ty).contains(name)
        };
        if same_read_type && independent(&body_ty) {
            return body_ty;
        }
        // Keep separate result variables when a read yields a different type.
        // Fixed types independent of this binder can cross on identity edges.
        let identity_exit = !same_read_type
            && body_ty.names_no_variable()
            && read_body.names_no_variable()
            && independent(&body_ty)
            && independent(&read_body);
        let lifted = self.fresh();
        let Type::Infer(v) = &lifted else {
            unreachable!("fresh() yields a Type::Infer var");
        };
        let exit = if identity_exit {
            Subst::id()
        } else {
            Subst::let_exit(
                name.clone(),
                Rc::clone(definition.for_type(&mut self.solver)),
            )
        };
        if !same_read_type {
            let read_lifted = self.fresh();
            let Type::Infer(read_variable) = &read_lifted else {
                unreachable!()
            };
            let bound = Bound::with_subst(&mut self.solver, read_body, exit.clone());
            enforce_bound_scope(&mut self.solver, read_variable, "lower", &bound);
            read_variable
                .bounds_mut(&mut self.solver)
                .lower_mut()
                .push(bound);
            self.place_reads.insert(v.uid, read_lifted);
        }
        let bound = Bound::with_subst(&mut self.solver, body_ty, exit);
        enforce_bound_scope(&mut self.solver, v, "lower", &bound);
        v.bounds_mut(&mut self.solver).lower_mut().push(bound);
        lifted
    }

    fn close_pattern_type(&mut self, binder: &Name, body_ty: Type) -> Type {
        debug_assert!(
            !self.telescope.contains(binder),
            "a pattern binder `{binder}` is lifted past before its scope is restored"
        );
        let lifted = self.fresh();
        let Type::Infer(v) = &lifted else {
            unreachable!("fresh() yields a Type::Infer var");
        };
        let bound = Bound::with_subst(&mut self.solver, body_ty, Subst::join_arm(binder.clone()));
        enforce_bound_scope(&mut self.solver, v, "lower", &bound);
        v.bounds_mut(&mut self.solver).lower_mut().push(bound);
        lifted
    }

    fn bind_annotation(&mut self, inferred: &Type, ann: &Type) -> Result<Type, LocatedInferError> {
        let mismatch = |solver: &mut Solver| {
            let mut inferred = super::resolve_var_type(solver, inferred).unwrap_or(Type::Hole);
            super::resolve_predicate_types(solver, &mut inferred);
            InferError::AnnotationMismatch {
                annotation: Box::new(ann.clone()),
                inferred: Box::new(inferred),
                cause: None,
            }
        };
        self.reconcile_annotation(inferred, ann, Variance::Invariant, mismatch)
    }

    fn bind_poly_annotation(
        &mut self,
        rhs: &Expr,
        inferred: &Type,
        declared: &Type,
        annotation: &Type,
    ) -> Result<Type, LocatedInferError> {
        // Called at the right-hand side's level, one above the binding's, which is
        // where every variable the right-hand side minted sits.
        let level = self.level - 1;
        let reference = self
            .referenced_scheme(rhs)
            .map(|s| Rc::clone(&s.polymorphic));
        let mismatch = |solver: &mut Solver| {
            let inferred = if let Some(poly) = &reference {
                Type::Poly(Rc::clone(poly))
            } else if let Some(poly) = poly_for_display(solver, inferred, level) {
                let mut shown = Type::Poly(Rc::new(poly));
                super::resolve_predicate_types(solver, &mut shown);
                shown
            } else {
                coalesce_for_error(solver, inferred)
            };
            InferError::AnnotationMismatch {
                annotation: Box::new(annotation.clone()),
                inferred: Box::new(inferred),
                cause: None,
            }
        };
        // Only the annotation's negative positions determine its clause parameters.
        if !self.argument_bounds.is_empty()
            && let Type::Fun { binder, domain, .. } = declared.former()
        {
            let binder = crate::ccl::subst::named_binder(binder);
            return self.with_argument_assumptions(
                &binder,
                || (**domain).clone(),
                |ctx| {
                    let start = ctx.cache.pending_bounds();
                    let ty = ctx.reconcile_annotation(
                        inferred,
                        declared,
                        Variance::Covariant,
                        mismatch,
                    )?;
                    ctx.settle_bounds(start, None)?;
                    Ok(ty)
                },
            );
        }
        self.reconcile_annotation(inferred, declared, Variance::Covariant, mismatch)
    }

    fn seed_parameter(
        &mut self,
        param: &TypedBinding,
        ty: &mut Type,
    ) -> Result<(), LocatedInferError> {
        self.seed_reemitted_parameter(param, ty)
    }

    fn binding_slot(&mut self, slot: &mut Type) -> Type {
        let v = self.fresh();
        *slot = v.clone();
        v
    }

    fn as_function(
        &mut self,
        t: &Type,
        at: &dyn Fn() -> String,
    ) -> Result<(Type, Type), LocatedInferError> {
        // The parts of whatever function `t` is, a sum's included. Destructuring is
        // kind-agnostic: `Data` and `Compute` are incomparable, so the demand's kind stays a
        // fresh variable that `t`'s own kind pins through `require_sub`. Stamping the demand
        // `Compute` would make "what is this function's domain?" reject every collection.
        let kind =
            crate::ccl::ty::FunKind::fresh_var(&mut self.solver, self.level, &self.telescope);
        self.as_function_of(t, kind, at)
    }

    fn as_collection(
        &mut self,
        t: &Type,
        at: &dyn Fn() -> String,
    ) -> Result<(Option<crate::ccl::ty::FunKind>, Type, Type), LocatedInferError> {
        let kind =
            crate::ccl::ty::FunKind::fresh_data_at(&mut self.solver, self.level, &self.telescope);
        let (domain, codomain) = self.as_function_of(t, kind.clone(), at)?;
        Ok((Some(kind), domain, codomain))
    }

    fn kind_by_use(
        &mut self,
        input: Option<crate::ccl::lower::Mark>,
    ) -> Option<crate::ccl::ty::FunKind> {
        match input.or_else(|| self.marks.get(&self.current_node_id).copied())? {
            crate::ccl::lower::Mark::Call => Some(crate::ccl::ty::FunKind::Compute),
            crate::ccl::lower::Mark::Lookup => Some(crate::ccl::ty::FunKind::fresh_data_at(
                &mut self.solver,
                self.level,
                &self.telescope,
            )),
            crate::ccl::lower::Mark::ExpressionStatement | crate::ccl::lower::Mark::Sink => None,
        }
    }

    fn as_function_at(
        &mut self,
        t: &Type,
        source: &Expr,
        binder: &Name,
        at: &dyn Fn() -> String,
    ) -> Result<(Type, Type), LocatedInferError> {
        use crate::ccl::ty::{FunKind, HeldTerm};

        // `Iterable::elements` supplies a data function. Project the known data view
        // through the collection value so the domain and codomain read that value's witnesses.
        let from_assumption = || {
            // The iteration source can be named by its A-normalization binding.
            let value = match &source.node {
                TypedExprNode::Var(name) if name.is_anf_temp() => {
                    match self.scope_exits.get(name).and_then(|exits| exits.last()) {
                        Some(ScopeExit::Discharge(definition)) => definition.held().term(),
                        _ => source,
                    }
                }
                _ => source,
            };
            let TypedExprNode::Apply { function, .. } = &value.node else {
                return false;
            };
            function
                .node
                .call_obligation()
                .and_then(|proof| proof.get())
                .is_some_and(|proof| {
                    proof.trait_.is_std(StdTrait::Iterable) && !proof.assumptions().is_empty()
                })
        };
        let has_source_type = || {
            t.find_same_scope_bound(&self.solver, true, |view| match view.former() {
                Type::Param(_) | Type::FamilyApp(_) => Some(()),
                Type::Fun {
                    domain,
                    codomain,
                    fun_kind,
                    ..
                } if fun_kind.resolved_in(&self.solver).is_data()
                    && !domain.holds_type(&Type::is_unresolved)
                    && !codomain.holds_type(&Type::is_unresolved) =>
                {
                    Some(())
                }
                _ => None,
            })
            .is_some()
        };
        let abstract_source = match t.former() {
            Type::Infer(_) => true,
            Type::Fun {
                fun_kind: FunKind::Var(_),
                domain,
                ..
            } => domain.holds_type(&Type::is_unresolved),
            _ => false,
        };
        let projected = if abstract_source
            && t.has_collection_upper_bound(&self.solver)
            && !has_source_type()
            && !from_assumption()
        {
            let _frame = crate::ccl::provenance::enter(
                source.node_id(),
                "infer.iteration_view",
                crate::ccl::provenance::Nature::Machinery,
            );
            let term = HeldTerm::new(self.call_argument_term(source));
            Some(Subst::eliminating(term).apply_type_in(&mut self.solver, t))
        } else {
            None
        };
        let kind = if projected.is_some() {
            FunKind::Data(None)
        } else {
            FunKind::fresh_data_at(&mut self.solver, self.level, &self.telescope)
        };
        let d = self.fresh_part(&kind);
        let c = self.scoped(binder, &d, |ctx| ctx.fresh_part(&kind));
        let shape =
            Type::pi_kinded_in(&mut self.solver, binder.clone(), d.clone(), c.clone(), kind);
        self.require_sub(projected.as_ref().unwrap_or(t), &shape, at)?;
        Ok((d, c))
    }

    /// **A reference relates to another by identity**, never by what they range over
    /// (`src/ccl/design/type-inference.md`, "One rule for the solve and the check"), so this
    /// consults no context
    /// and the binders say nothing here. Taken all the same: the rule that cut the parts out
    /// owes them whichever derivation runs, and letting Emit omit them would make the
    /// obligation a property of the caller's mode.
    fn require_sub_under(
        &mut self,
        sub: &Type,
        _sub_binders: &[crate::ccl::ty::Witness],
        sup: &Type,
        _sup_binders: &[crate::ccl::ty::Witness],
        at: &dyn Fn() -> String,
    ) -> Result<(), LocatedInferError> {
        self.require_sub(sub, sup, at)
    }

    fn constrain_argument(
        &mut self,
        arg: &Type,
        function: &Type,
        at: &dyn Fn() -> String,
    ) -> Result<(), LocatedInferError> {
        // The expected Pi this rule minted, so its domain is the variable the edge lands
        // on. Emit needs no binders with it: a witness reaches a variable through the
        // constraint graph rather than through the judgment, which is why this impl's
        // `require_sub_under` ignores its binder lists.
        let Some(domain) = function.peel_refinements().domain() else {
            unreachable!("constrain_argument takes the applied function, got {function}")
        };
        // One-way: the sound subtyping rule `arg <: domain` (the argument must fit
        // the parameter). The contravariant domain var's shape — the record/tuple
        // actually flowing in — is recovered structurally in `coalesce_node` (its
        // `Apply` arm rebuilds a projection's domain from the resolved argument,
        // just as the `Compose` arm rebuilds a non-leading projection's domain from
        // the preceding morphism's codomain), rather than pre-deposited here by a
        // reverse `domain <: arg`. See the trait-method docs.
        self.require_sub(arg, &domain, at)
    }

    fn apply(
        &mut self,
        fn_ty: &Type,
        arg_ty: &Type,
        argument: &Expr,
        kind: Option<&crate::ccl::ty::FunKind>,
        list: Option<usize>,
        at: &dyn Fn() -> String,
    ) -> Result<Type, LocatedInferError> {
        use crate::ccl::ty::FunKind;
        // Use the call constraint if the result must read live bounds under
        // the argument. When no such bound can read the binder, the result can
        // be substituted directly without a forwarding constraint.
        if list.is_none()
            && let Type::Fun {
                binder,
                fun_kind,
                codomain,
                ..
            } = fn_ty
            && binder.parameter_count().is_none()
            && matches!(fun_kind, FunKind::Compute | FunKind::Data(None))
            && kind.is_none_or(|demanded| fun_kind == demanded)
            && !super::solver::held::solver_state_can_read(&self.solver, codomain, binder)
        {
            // This function already supplies the result's type and its binder.
            // Look up a key in the collection's actual domain. A compute
            // function checks its argument contravariantly and delivers effects
            // through the comparison with the call.
            let passed = self.call_argument_term(argument);
            if matches!(fun_kind, FunKind::Data(None)) {
                self.constrain_argument(arg_ty, fn_ty, at)?;
            } else {
                let expected = Type::Fun {
                    binder: binder.clone(),
                    fun_kind: FunKind::Compute,
                    domain: Box::new(arg_ty.clone()),
                    codomain: codomain.clone(),
                    capabilities: self.call_capabilities(
                        fn_ty,
                        &FunKind::Compute,
                        binder,
                        arg_ty,
                        std::slice::from_ref(&passed),
                    ),
                };
                self.require_sub(fn_ty, &expected, at)?;
            }
            if binder.is_none() {
                return Ok((**codomain).clone());
            }
            if matches!(fun_kind, FunKind::Data(None)) {
                return Ok(crate::ccl::ty::collection_result_at_in(
                    &mut self.solver,
                    fn_ty,
                    None,
                    &passed,
                )
                .expect("an unboxed collection at a checked key has a result type"));
            }
            return Ok(crate::ccl::subst::discharge_at_binder_in(
                &mut self.solver,
                binder,
                &passed,
                codomain,
            ));
        }

        // Expect a *named* Pi `(x: d) ⇒ result`, so the codomain edge derives the
        // binder correspondence when `fn_ty`'s real Pi flows in (constrain's
        // Fun/Fun arm). The shape edge is one-way (`fn_ty <: (x: d) ⇒ result`),
        // matching `constrain_argument`'s one-way rule — the contravariant
        // domain a morphism loses under one-way edges is recovered structurally
        // at coalesce (see `Typing::constrain_argument`); only the expected
        // shape gained a binder.
        //
        // No binder reuse: bounds are stored in their native two-sided form
        // (see `Bound`), so the discharge `[x ↦ arg]` composes through the
        // correspondence and reaches the predicate at *every* polarity and in
        // *every* constraint order — including the opaque/higher-order case
        // where `fn_ty` is still a variable here and its concrete Pi arrives
        // only later (design O3). The fresh binder also keeps the §3.6
        // global-freshness discipline (reusing a function's own binder as the
        // expected binder would violate it).
        // Prefer the kind required by the application. A known compute callee already
        // determines the kind when the application has no requirement of its own.
        let kind = kind.or_else(|| {
            fn_ty
                .fun_kind()
                .filter(|kind| matches!(kind, FunKind::Compute))
        });
        let demand_kind = match kind {
            Some(k @ (FunKind::Var(_) | FunKind::Data(None))) => k.clone(),
            // A call demands a compute function ([`Typing::kind_by_use`]).
            Some(FunKind::Compute) => FunKind::Compute,
            _ => FunKind::fresh_var(&mut self.solver, self.level, &self.telescope),
        };
        // A call of one argument expects a function of one parameter, its binder the whole
        // input; an argument list expects a parameter list as long, each parameter named
        // ([`crate::ccl::ty::FunBinder::Parameters`]), which no function of one parameter is.
        let passed = Rc::new(self.call_argument_term(argument));
        // For a compute argument, contravariance makes `arg <: D` and `f <: (D => R)`
        // equivalent to `f <: (arg => R)`. For a known parameter list with independent domains,
        // each argument's type witnesses its domain in the same way.
        // All lookups of a plain collection share its invariant domain. A
        // particular key may be narrower and is checked separately below.
        let compute = matches!(demand_kind, FunKind::Compute);
        let collection_domain = if list.is_none() && !compute {
            self.plain_collection_domain(fn_ty, arg_ty)
        } else {
            None
        };
        let dependent_parameters = list.is_some()
            && reads_earlier_parameters(fn_ty, crate::ccl::free_names::PARAMETER_READS);
        let argument_shape = list.map(|_| arg_ty.lets_distributed());
        let argument_parts: Option<&[Type]> =
            argument_shape
                .as_deref()
                .zip(list)
                .and_then(|(shape, count)| match shape.peel_refinements() {
                    Type::Tuple(parts) if parts.len() == count => Some(parts.as_slice()),
                    Type::Base(crate::ccl::BaseType::Unit) if count == 0 => Some(&[]),
                    _ => None,
                });
        let direct_domain = if let Some(count) = list {
            compute
                && !dependent_parameters
                && argument_parts.is_some()
                && matches!(fn_ty.former(), Type::Fun { binder, fun_kind: FunKind::Compute, .. }
                    if binder.parameter_count() == Some(count))
                && !reads_earlier_parameters(fn_ty, crate::ccl::free_names::POSSIBLE_READS)
        } else {
            // An argument that reads a caller-local binder needs a separate
            // parameter type in the unknown callee's scope.
            collection_domain
                .as_ref()
                .is_some_and(|d| crate::ccl::ty::cmp_type_for_term(d, arg_ty).is_eq())
                || compute
                    && match fn_ty.peel_refinements() {
                        Type::Infer(callee) if !arg_ty.is_closed_atom() => {
                            crate::ccl::free_names::among_in_type(
                                self.telescope
                                    .iter()
                                    .filter(|name| !callee.telescope.contains(name)),
                                arg_ty,
                                crate::ccl::free_names::POSSIBLE_READS,
                            )
                            .is_empty()
                        }
                        _ => true,
                    }
        };
        let independent_result = match fn_ty {
            Type::Fun {
                binder,
                fun_kind: FunKind::Compute,
                codomain,
                ..
            } if matches!(&**codomain, Type::Infer(result)
                if result.witness_scopes(&self.solver).is_empty()
                    && binder.names().all(|name| !result.telescope.contains(name))) =>
            {
                Some((**codomain).clone())
            }
            _ => None,
        };
        // A known function domain lets the result read the callee's scope and formal
        // parameters. At a plain collection's invariant key type, the actual key enters
        // the result only through the same discharge as for a compute call.
        let caller_scope = match fn_ty.peel_refinements() {
            Type::Infer(callee) if compute || direct_domain => {
                let caller = std::mem::replace(&mut self.telescope, callee.telescope.clone());
                let caller_level = self.level;
                // A compute demand becomes an upper bound of the callee. Create
                // its parts there directly if its domain fits. Otherwise the
                // comparison must extrude the domain and result together.
                let level = callee.level(&self.solver);
                if compute
                    && !callee.is_barrier()
                    && level < self.level
                    && (!direct_domain || type_level(&self.solver, arg_ty) <= level)
                {
                    self.level = level;
                }
                Some((caller, caller_level))
            }
            _ => None,
        };
        let components = list.map(|n| {
            (0..n)
                .map(|j| list_component(&passed, j))
                .collect::<Vec<_>>()
        });
        let arguments = components
            .as_deref()
            .unwrap_or_else(|| std::slice::from_ref(&passed));
        let (expected, result, discharge, parameters) = match list {
            None => {
                // The argument goes into the result's predicates in the spelling predicates are
                // compared in (`ccl_utils::predicate_term`).
                let x = Name::solver_arg(passed_variable(&passed));
                // Parts of the function applied, a sum's included.
                let d = if let Some(domain) = collection_domain {
                    domain
                } else if direct_domain {
                    arg_ty.clone()
                } else {
                    self.fresh_part(&demand_kind)
                };
                // A formal's domain must be readable before that formal enters.
                // The actual argument's type can read caller binders beyond the
                // callee's telescope on a data lookup. Include their earlier
                // domain dependencies.
                if direct_domain
                    && !compute
                    && !d.is_closed_atom()
                    && let Some((caller, _)) = &caller_scope
                {
                    let reads = |ty| {
                        crate::ccl::free_names::names_in_type_reading(
                            ty,
                            crate::ccl::free_names::POSSIBLE_READS,
                        )
                    };
                    let mut needed = reads(&d);
                    let mut additional = Vec::new();
                    for name in caller.iter() {
                        if needed.contains(name) && !self.telescope.contains(name) {
                            additional.push(name.clone());
                            if let Some(domain) = self.solver.binder_domains.get(name) {
                                needed.extend(reads(domain));
                            }
                        }
                    }
                    self.telescope = self.telescope.entered(additional.into_iter().rev());
                }
                // The codomain stands under the binder, so it is minted where the binder is in
                // scope.
                let result = independent_result
                    .clone()
                    .unwrap_or_else(|| self.scoped(&x, &d, |ctx| ctx.fresh_part(&demand_kind)));
                let expected =
                    Type::pi_kinded_in(&mut self.solver, x.clone(), d, result.clone(), demand_kind);
                let discharge = Subst::discharge(&x, Rc::clone(&passed));
                (expected, result, discharge, None)
            }
            Some(n) => {
                let names: Vec<Name> = arguments
                    .iter()
                    .map(|a| Name::solver_arg(passed_variable(a)))
                    .collect();
                // Each parameter's part is minted under the parameters before it, which a later
                // parameter's type may read, and the result under all of them. The domain names
                // each one, so a callee's parameters align with them by name on the domain edge,
                // as its result does on the codomain edge: a later parameter reading an earlier
                // one reads it here as `𝑥ᵢ`. Built directly: `Type::dep_tuple` would drop the
                // names nothing reads yet.
                let mut parts = Vec::with_capacity(n);
                let result = self.scoped_parameters(
                    &names,
                    &demand_kind,
                    argument_parts.filter(|_| direct_domain),
                    &mut parts,
                    &mut |ctx| {
                        independent_result
                            .clone()
                            .unwrap_or_else(|| ctx.fresh_part(&demand_kind))
                    },
                );
                let domain = if direct_domain {
                    arg_ty.clone()
                } else if n == 0 {
                    Type::Base(crate::ccl::BaseType::Unit)
                } else {
                    Type::DepTuple(names.iter().cloned().map(Some).zip(parts.clone()).collect())
                };
                let expected = Type::Fun {
                    binder: crate::ccl::FunBinder::Parameters(
                        names.iter().cloned().map(Some).collect(),
                    ),
                    fun_kind: demand_kind,
                    domain: Box::new(domain),
                    codomain: Box::new(result.clone()),
                    capabilities: Capabilities::none(),
                };
                // Each parameter is discharged to its argument, read off the list.
                // The discharge's terms are copies of the call's arguments, minted for it.
                let _mint = crate::ccl::provenance::enter(
                    argument.node_id(),
                    "infer.argument_list_discharge",
                    crate::ccl::provenance::Nature::Machinery,
                );
                (
                    expected,
                    result,
                    Subst::discharging(names.iter().zip(arguments), crate::ccl::Ids::Fresh),
                    Some(parts),
                )
            }
        };
        if let Some((caller, level)) = caller_scope {
            self.telescope = caller;
            self.level = level;
        }
        let Type::Fun {
            binder,
            domain,
            fun_kind,
            ..
        } = &expected
        else {
            unreachable!("a call demands a function")
        };
        let capabilities = self.call_capabilities(fn_ty, fun_kind, binder, domain, arguments);
        if let Type::Infer(callee) = fn_ty.peel_refinements()
            && let Some(call) = capabilities.provided_var()
        {
            let open = !callee.receives_a_value(&self.solver);
            call.set_open_input(&mut self.solver, open);
        }
        let expected = expected.with_capabilities(capabilities);
        self.require_sub(fn_ty, &expected, at)?;
        match &parameters {
            _ if direct_domain => {}
            None => self.constrain_argument(arg_ty, &expected, at)?,
            // A parameter list none of whose types reads an earlier parameter takes its
            // arguments whole: there is nothing to discharge.
            Some(_) if !dependent_parameters => self.constrain_argument(arg_ty, &expected, at)?,
            // **Each argument meets its own parameter, the earlier parameters discharged at the
            // earlier arguments**, as the result is: `f(𝑥, 𝑦)` of `(𝑎: A, 𝑏: B(𝑎)) ⇒ C(𝑎, 𝑏)`
            // takes `𝑦` at `B(𝑥)`, whatever `𝑥`'s type has resolved to by now. Meeting the
            // argument tuple's type instead would read `𝑎` as any value of `𝑥`'s type.
            Some(parts) => {
                let arguments = argument_parts.unwrap_or_else(|| {
                    unreachable!(
                        "a call's argument list is the tuple of its {} arguments, got {arg_ty}",
                        parts.len()
                    )
                });
                for (argument, part) in arguments.iter().zip(parts) {
                    self.require_sub_under_at(
                        (argument, &Subst::id()),
                        (part, &discharge),
                        at,
                        self.value_at.or(self.here()),
                    )?;
                }
            }
        }
        if let Some(result) = independent_result {
            return Ok(result);
        }
        if let Type::Fun {
            binder,
            fun_kind,
            codomain,
            ..
        } = fn_ty
            && match fun_kind {
                FunKind::Compute => {
                    codomain.is_closed_atom()
                        || (!codomain.former().is_unresolved()
                            && !super::solver::held::has_solver_handles(codomain)
                            && !crate::ccl::ty::has_free_witness_ref(codomain, &[]))
                }
                _ => false,
            }
        {
            return Ok(crate::ccl::subst::discharge_at_binder_in(
                &mut self.solver,
                binder,
                &passed,
                codomain,
            ));
        }
        if list.is_none()
            && matches!(
                fn_ty,
                Type::Fun {
                    fun_kind: FunKind::Data(None),
                    ..
                }
            )
        {
            return Ok(crate::ccl::ty::collection_result_at_in(
                &mut self.solver,
                fn_ty,
                None,
                &passed,
            )
            .expect("an unboxed collection at a checked key has a result type"));
        }
        Ok(self.application_result(result, discharge))
    }

    /// Emission computes the discharge; the operator's type is not stamped yet, so
    /// `stamped` says nothing here.
    fn keyed_value_at(
        &mut self,
        codomain: &Type,
        key_binder: Option<&Name>,
        key: &Expr,
        _stamped: &Type,
    ) -> Type {
        match key_binder {
            Some(binder) => {
                crate::ccl::subst::discharge_codomain_in(&mut self.solver, binder, key, codomain)
            }
            None => codomain.clone(),
        }
    }
}

/// `telescope` with a function's parameter references entered: a capability variable of the
/// function's type can name its own parameters' keys, as its body states them.
fn with_parameter_references(telescope: &Telescope, params: &[(Option<&Name>, Name)]) -> Telescope {
    params.iter().fold(telescope.clone(), |scope, (_, slot)| {
        scope.extended(slot.clone())
    })
}

/// Whether a parameter-list domain reads an earlier parameter, `(a: A, b: B(a)) => C`,
/// including through a clause that has yet to receive its contributions.
fn reads_earlier_parameters(fn_ty: &Type, reads: crate::ccl::free_names::Reads) -> bool {
    let fn_shape = fn_ty.lets_distributed();
    let function = match fn_shape.peel_refinements() {
        Type::Poly(poly) => &poly.body,
        other => other,
    };
    let function = function.lets_distributed();
    let Type::Fun { binder, domain, .. } = function.peel_refinements() else {
        return false;
    };
    let (Some(_), Type::DepTuple(components)) =
        (binder.parameter_count(), domain.peel_refinements())
    else {
        return false;
    };
    crate::ccl::subst::components_read_earlier(components, reads)
}

/// Component `j` of a call's argument list as a predicate reads it (the tuple
/// [`Expr::erase_argument_lists`] makes of it), under the `let`s A-normalization put around it.
/// The variable an argument is, which a message writes the parameter it is passed for as.
fn passed_variable(argument: &Expr) -> Option<&Name> {
    match &argument.node {
        TypedExprNode::Var(name) => Some(name),
        _ => None,
    }
}

pub(super) fn list_component(passed: &Expr, j: usize) -> Expr {
    match &passed.node {
        // A borrow's place is what a later parameter's type reads, as one argument's is.
        TypedExprNode::Tuple(parts) => match &parts[j].node {
            TypedExprNode::Borrow(place) => place.read_term(&parts[j].ty, crate::ccl::Ids::Kept),
            _ => parts[j].clone_preserving_ids(),
        },
        TypedExprNode::Let { body, .. } => {
            let mut out = passed.clone_preserving_ids();
            let TypedExprNode::Let { body: inner, .. } = &mut out.node else {
                unreachable!("a clone of a `let` is a `let`")
            };
            **inner = list_component(body, j);
            out.ty = inner.ty.clone();
            out
        }
        other => unreachable!(
            "a call's argument list is a tuple under the `let`s naming its operands, got {}",
            other.kind_name()
        ),
    }
}

/// Mark each variable in a constant family's normalized body as standing for a hole of the
/// family given for `param` ([`crate::ccl::infer_var::StandsFor::ConstantFamily`]).
fn mark_constant_family_holes(solver: &mut Solver, body: &Type, param: &smol_str::SmolStr) {
    if let Type::Infer(v) = body {
        v.mark_stands_for(
            solver,
            crate::ccl::infer_var::StandsFor::ConstantFamily(param.clone()),
        );
    }
    body.walk_children(|c| mark_constant_family_holes(solver, c, param));
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::Name;
    use crate::ccl::infer::typing::Typing;

    #[rstest::rstest]
    #[case::call(crate::ccl::FunKind::Compute)]
    #[case::lookup(crate::ccl::FunKind::Data(None))]
    fn a_known_unary_function_applies_its_result_family_directly(
        #[case] kind: crate::ccl::FunKind,
    ) {
        use crate::ccl::ty::{FamilyApp, HeldTerm, TypeParam};

        let mut ctx = InferCtx::new(Solver::new(), HashMap::new(), NodeId::fresh());
        let parameter = Name::fresh("parameter");
        let actual = Name::fresh("argument");
        let int = Type::Base(crate::ccl::BaseType::Int);
        let family = TypeParam::declared_family("Result", 1);
        let result_at = |name: &Name| {
            Type::FamilyApp(FamilyApp::new(
                Rc::clone(&family),
                vec![HeldTerm::new(Expr::var(name.clone()).with_ty(int.clone()))],
            ))
        };
        let function = Type::pi_kinded_in(
            &mut ctx.solver,
            parameter.clone(),
            int.clone(),
            result_at(&parameter),
            kind,
        );
        let before = ctx.solver.infer_vars().len();
        let result = ctx.scoped(&actual, &int, |ctx| {
            ctx.apply(
                &function,
                &int,
                &Expr::var(actual.clone()).with_ty(int.clone()),
                None,
                None,
                &|| "this call".into(),
            )
            .unwrap()
        });
        assert_eq!(result, result_at(&actual));
        assert_eq!(ctx.solver.infer_vars().len(), before);
    }

    #[rstest::rstest]
    #[case::whole_domain(3, false)]
    #[case::narrower_key(2, true)]
    fn a_lookup_at_the_invariant_domain_uses_the_collections_scope(
        #[case] key_size: u64,
        #[case] reads_caller: bool,
    ) {
        let mut ctx = InferCtx::new(Solver::new(), HashMap::new(), NodeId::fresh());
        let collection = ctx.fresh();
        let domain = Type::UIntRange(3);
        let key = Type::UIntRange(key_size);
        let int = Type::Base(crate::ccl::BaseType::Int);
        ctx.require_sub(&collection, &Type::data_fun(domain, int), &|| {
            "collection bound".into()
        })
        .unwrap();
        let actual = Name::fresh("lookup_key");
        let result = ctx.scoped(&actual, &key, |ctx| {
            ctx.apply(
                &collection,
                &key,
                &Expr::var(actual.clone()).with_ty(key.clone()),
                Some(&crate::ccl::FunKind::Data(None)),
                None,
                &|| "this lookup".into(),
            )
            .unwrap()
        });
        check_result_discharge(&ctx, &result, &actual, reads_caller);
    }

    fn check_result_discharge(ctx: &InferCtx, result: &Type, actual: &Name, reads_caller: bool) {
        let Type::Infer(result) = result else {
            panic!("the application holds the discharged result");
        };
        let part = &result.bounds(&ctx.solver).lower()[0];
        let formal = part.variable().expect("the function's result variable");
        assert_eq!(formal.telescope.contains(actual), reads_caller);
        assert!(part.ty_subst.parts().0.iter().any(|(name, mapping)| {
            formal.telescope.contains(name)
                && matches!(mapping, crate::ccl::subst::Mapping::Discharge(term)
                    if matches!(&term.node, TypedExprNode::Var(name) if name == actual))
        }));
    }

    #[rstest::rstest]
    #[case::undecided(false)]
    #[case::collection(true)]
    fn a_call_of_a_known_collection_has_no_latent_effect(#[case] collection: bool) {
        use crate::ccl::{FunBinder, FunKind};

        let mut ctx = InferCtx::new(Solver::new(), HashMap::new(), NodeId::fresh());
        let callee = ctx.fresh();
        if collection {
            let Some(FunKind::Var(kind)) = callee.fun_kind_of() else {
                panic!("expected an inference variable with a kind");
            };
            kind.stamp_data(&mut ctx.solver);
        }
        let domain = Type::Base(crate::ccl::BaseType::Int);
        let argument = Expr::var(Name::fresh("argument")).with_ty(domain.clone());
        ctx.enter_node_capabilities(&argument.node);
        let demand = FunKind::fresh_var(&mut ctx.solver, 0, &ctx.telescope);
        let capabilities = ctx.call_capabilities(
            &callee,
            &demand,
            &FunBinder::None,
            &domain,
            std::slice::from_ref(&argument),
        );
        ctx.leave_node_capabilities();
        assert_eq!(
            capabilities
                .known_set()
                .is_some_and(CapabilitySet::is_empty),
            collection,
        );
    }

    fn compute_call(ctx: &mut InferCtx, function: &Type, actual: &Name, domain: &Type) -> Type {
        let argument = Expr::var(actual).with_ty(domain.clone());
        ctx.enter_node_capabilities(&argument.node);
        let result = ctx
            .apply(
                function,
                domain,
                &argument,
                Some(&crate::ccl::FunKind::Compute),
                None,
                &|| "this call".into(),
            )
            .unwrap();
        ctx.leave_node_capabilities();
        result
    }

    #[rstest::rstest]
    #[case::closed_domain(false, false)]
    #[case::dependent_domain(true, false)]
    #[case::shared_binder(true, true)]
    fn a_compute_demand_keeps_the_scope_of_its_formals_domain(
        #[case] dependent: bool,
        #[case] shared: bool,
    ) {
        let mut ctx = InferCtx::new(Solver::new(), HashMap::new(), NodeId::fresh());
        let function = ctx.fresh();
        let actual = Name::fresh("argument");
        let int = Type::Base(crate::ccl::BaseType::Int);
        let (function, domain, result) = ctx.scoped(&actual, &int, |ctx| {
            let function = if shared { ctx.fresh() } else { function };
            let domain = if dependent { ctx.fresh() } else { int.clone() };
            let result = compute_call(ctx, &function, &actual, &domain);
            (function, domain, result)
        });
        check_result_discharge(&ctx, &result, &actual, shared);
        let Type::Infer(function) = function else {
            unreachable!()
        };
        let expected = &function.bounds(&ctx.solver).upper()[0].ty;
        let parameter = expected.domain().expect("the demanded domain");
        if dependent && !shared {
            let (Type::Infer(argument), Type::Infer(parameter)) = (domain, parameter) else {
                panic!("a caller-local argument needs a separate parameter");
            };
            assert!(argument.telescope.contains(&actual));
            assert!(!parameter.telescope.contains(&actual));
            assert_eq!(
                parameter.bounds(&ctx.solver).incoming_variables(),
                &[argument]
            );
        } else {
            assert_eq!(parameter, domain);
        }
    }

    #[rstest::rstest]
    #[case::closed(false)]
    #[case::local(true)]
    fn a_call_in_a_deeper_scope_keeps_its_own_result(#[case] local_domain: bool) {
        let mut ctx = InferCtx::new(Solver::new(), HashMap::new(), NodeId::fresh());
        let function = ctx.fresh();
        let actual = Name::fresh("argument");
        let applied = ctx.in_let_rhs(|ctx| {
            let domain = if local_domain {
                ctx.fresh()
            } else {
                Type::Base(crate::ccl::BaseType::Int)
            };
            ctx.scoped(&actual, &domain, |ctx| {
                compute_call(ctx, &function, &actual, &domain)
            })
        });
        check_result_discharge(&ctx, &applied, &actual, false);
        let (Type::Infer(call), Type::Infer(callee)) = (&applied, &function) else {
            unreachable!()
        };
        assert_eq!(call.level(&ctx.solver), 1);
        let formal = call.bounds(&ctx.solver).lower()[0].variable().unwrap();
        let demand = &callee.bounds(&ctx.solver).upper()[0].ty;
        let Some(Type::Infer(result)) = demand.codomain() else {
            panic!("the callee must supply a result")
        };
        assert_eq!(result.level(&ctx.solver), 0);
        // Only a domain from the deeper scope needs a proxy.
        assert_eq!(formal.uid != result.uid, local_domain);
    }

    #[test]
    fn a_known_independent_parameter_list_uses_the_actual_domains() {
        use crate::ccl::{BaseType, FunKind, Lit};
        let mut ctx = InferCtx::new(Solver::new(), HashMap::new(), NodeId::fresh());
        let first = ctx.fresh();
        let second = ctx.fresh();
        let int = Type::Base(BaseType::Int);
        let boolean = Type::Base(BaseType::Bool);
        let function = Type::fun_of_params(
            vec![
                (Name::fresh("first"), first),
                (Name::fresh("second"), second.clone()),
            ],
            int.clone(),
            FunKind::Compute,
        );
        let argument_ty = Type::Tuple(vec![boolean.clone(), int.clone()]);
        let argument = Expr::tuple(vec![
            Expr::lit(Lit::Bool(true)).with_ty(boolean),
            Expr::lit(Lit::int(4)).with_ty(int.clone()),
        ])
        .with_ty(argument_ty.clone());
        ctx.enter_node_capabilities(&argument.node);
        ctx.apply(
            &function,
            &argument_ty,
            &argument,
            Some(&FunKind::Compute),
            Some(2),
            &|| "this call".into(),
        )
        .unwrap();
        ctx.leave_node_capabilities();
        let Type::Infer(second) = second else {
            unreachable!()
        };
        let lower = second.bounds(&ctx.solver).lower();
        assert!(lower.iter().any(|bound| bound.ty == int));
        assert!(lower.iter().all(|bound| bound.variable().is_none()));
    }

    #[test]
    fn an_unresolved_parameter_can_read_an_earlier_formal() {
        use crate::ccl::{BaseType, FunBinder, FunKind};
        let mut ctx = InferCtx::new(Solver::new(), HashMap::new(), NodeId::fresh());
        let first = Name::fresh("first");
        let second = Name::fresh("second");
        let int = Type::Base(BaseType::Int);
        let domain = ctx.scoped(&first, &int, |ctx| ctx.fresh());
        let function = Type::Fun {
            binder: FunBinder::Parameters(vec![Some(first.clone()), Some(second.clone())]),
            domain: Box::new(Type::DepTuple(vec![
                (Some(first), int.clone()),
                (Some(second), domain),
            ])),
            codomain: Box::new(int),
            fun_kind: FunKind::Compute,
            capabilities: Capabilities::none(),
        };
        assert!(!reads_earlier_parameters(
            &function,
            crate::ccl::free_names::PARAMETER_READS
        ));
        assert!(reads_earlier_parameters(
            &function,
            crate::ccl::free_names::POSSIBLE_READS
        ));
    }

    /// A function type whose domain and codomain are concrete still generalizes when its
    /// capability variable stands above the binding level: one rule reads every solver variable
    /// a type holds, a capability variable as a type variable.
    #[test]
    fn clause_parameters_share_lexical_scope_and_keep_opened_identities() {
        let solver = &mut Solver::new();
        let mut scope = ParameterScope::default();
        let declared = crate::ccl::ty::TypeParam::declared("E");
        let opened = crate::ccl::ty::TypeParam::opened(
            "E",
            1,
            Some(Type::Nominal(crate::ccl::nominal::effect(), Vec::new())),
            None,
        );
        let value = ParameterValue::opened(solver, Rc::clone(&opened), &Telescope::empty());
        let original = Rc::clone(value.capability().expect("E has a clause value"));
        scope.enter(declared.id, value);
        let depth = scope.active.len();
        let temporary = CapabilityVar::fresh(solver, 1, &Telescope::empty());
        scope.enter(
            declared.id,
            ParameterValue::Clause {
                parameter: None,
                variable: Rc::clone(&temporary),
            },
        );
        assert!(Rc::ptr_eq(&scope.clause(declared.id).unwrap(), &temporary));
        assert!(Rc::ptr_eq(&scope.clause(opened.id).unwrap(), &original));
        scope.active.truncate(depth);
        assert!(Rc::ptr_eq(&scope.clause(declared.id).unwrap(), &original));
        scope.active.clear();
        assert!(scope.clause(declared.id).is_none());
        assert!(Rc::ptr_eq(&scope.clause(opened.id).unwrap(), &original));
    }

    #[test]
    fn a_concrete_interface_generalizes_only_for_its_capability() {
        use crate::ccl::TypedExpr;
        let solver = &mut Solver::new();
        let cap = CapabilityVar::fresh(solver, 1, &Telescope::empty());
        let base = Type::Base(crate::ccl::BaseType::Int);
        let mut def = TypedExpr::lambda(
            "x",
            crate::ccl::Occurrence::mint(),
            base.clone(),
            TypedExpr::var("x"),
        );
        def.ty = Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: crate::ccl::FunKind::Compute,
            domain: Box::new(base.clone()),
            codomain: Box::new(base),
            capabilities: Capabilities::var(cap),
        };
        assert!(should_generalize(solver, &def, 0, |_| false));
        let Type::Fun { capabilities, .. } = &mut def.ty else {
            unreachable!();
        };
        *capabilities = Capabilities::none();
        assert!(!should_generalize(solver, &def, 0, |_| false));
    }

    #[rstest::rstest]
    #[case(false)]
    #[case(true)]
    fn a_concrete_interface_generalizes_for_a_capability_payload(#[case] excluded: bool) {
        use crate::ccl::TypedExpr;
        use crate::ccl::capabilities::{Capability, CapabilitySet, Effect, Every, Raised};
        let solver = &mut Solver::new();
        let base = Type::Base(crate::ccl::BaseType::Int);
        let mut def = TypedExpr::lambda(
            "x",
            crate::ccl::Occurrence::mint(),
            base.clone(),
            TypedExpr::var("x"),
        );
        let raised = Raised::at(NodeId::fresh(), Type::Infer(InferVar::fresh(solver, 1)));
        let mut set = CapabilitySet::default();
        if excluded {
            set.tops.insert(Every {
                except: [Capability::Causes(Effect::Raise(raised))].into(),
                ..Every::of_direction(true)
            });
        } else {
            set.causes.insert(Effect::Raise(raised));
        }
        def.ty = Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: crate::ccl::FunKind::Compute,
            domain: Box::new(base.clone()),
            codomain: Box::new(base),
            capabilities: Capabilities::known(set),
        };
        assert!(should_generalize(solver, &def, 0, |_| false));
    }

    #[test]
    fn a_witness_projection_reads_a_structural_elements_call_through_its_answer() {
        use crate::ccl::expr::CallObligation;
        use crate::ccl::infer::solver::{
            compact::compact_type,
            traits::{ITERABLE_ELEMENTS, StdTrait},
        };
        use crate::ccl::ty::{CollectionProjection, HeldTerm};

        let mut ctx = InferCtx::new(Solver::new(), HashMap::new(), NodeId::fresh());
        ctx.instances = Rc::new(crate::ccl::lower::std_instances());
        let iterable = ctx.instances.std_trait(StdTrait::Iterable);
        let collection = Type::sum_over(
            crate::ccl::ty::TypeKind::UIntRanges,
            crate::ccl::FunBinder::None,
            Type::Base(crate::ccl::BaseType::Int),
        );
        let (_, obligation) = ctx
            .require_trait_obligation(
                iterable.clone(),
                NodeId::fresh(),
                &[&collection],
                &iterable.assocs(),
                None,
                &|| "elements".into(),
            )
            .unwrap();
        let c = Name::fresh("c");
        let other = Name::fresh("other");
        let value = |n: &Name| Expr::var(n.clone()).with_ty(collection.clone());
        let elements = |n: &Name, call| {
            let f = Expr::new(TypedExprNode::TraitFn {
                trait_: iterable.clone(),
                function: ITERABLE_ELEMENTS.into(),
                operands: vec![collection.clone()],
                assoc: Vec::new(),
                obligation: call,
            })
            .with_ty(Type::fun(collection.clone(), collection.clone()));
            Expr::apply(value(n), f).with_ty(collection.clone())
        };
        let keys = |e: Expr| {
            Type::CollectionProjection(CollectionProjection::witness_at(HeldTerm::new(e), 0))
        };
        let direct = keys(value(&c));
        let selected = || elements(&c, CallObligation::placed(Rc::clone(&obligation)));
        let different = keys(elements(
            &other,
            CallObligation::placed(Rc::clone(&obligation)),
        ));
        let unresolved = keys(elements(&c, CallObligation::default()));
        let alias = Name::fresh("selected");
        let through_let = crate::ccl::ty::TypeLet::wrap(
            alias.clone(),
            HeldTerm::new(selected()),
            keys(value(&alias)),
        );
        let solver = &mut ctx.solver;
        let mut cache = ConstrainCache::new();
        let compacted = compact_type(solver, &direct).term;
        for (other, same) in [
            (keys(selected()), true),
            (through_let, true),
            (different, false),
            (unresolved, false),
        ] {
            assert_eq!(
                compacted.atoms == compact_type(solver, &other).term.atoms,
                same
            );
            assert_eq!(
                super::super::solver::constrain::constrain_subtype(
                    solver, &direct, &other, &mut cache
                )
                .is_ok(),
                same
            );
        }
        let family = crate::ccl::ty::TypeParam::declared_family("K", 1);
        let at = |e| {
            Type::FamilyApp(crate::ccl::ty::FamilyApp::new(
                Rc::clone(&family),
                vec![HeldTerm::new(e)],
            ))
        };
        let key =
            |solver: &mut Solver, term| super::super::solver::spec_key::spec_key(solver, &at(term));
        assert_eq!(key(solver, selected()), key(solver, value(&c)));
        assert_ne!(key(solver, selected()), key(solver, value(&other)));
    }

    #[test]
    fn an_exact_empty_annotation_bounds_effects_at_its_source() {
        let mut ctx = InferCtx::new(Solver::new(), HashMap::new(), NodeId::fresh());
        let at = chl_parser::ast::Span::new(chl_parser::FileId::ROOT, 1, 9);
        let clause = Capabilities::from_clause(crate::ccl::capabilities::CapabilityClause {
            at: Some(at),
            ..Default::default()
        });
        assert_eq!(clause, Capabilities::none());

        let normalized = ctx.normalize_capabilities(&clause, Variance::Contravariant);
        let actual = normalized
            .accepted_var()
            .expect("the annotation checks incoming effects");
        assert!(actual.uppers(&ctx.solver).iter().any(|bound| {
            bound.of_causes && matches!(bound.blame, Blame::Written(span) if span == at)
        }));
    }

    #[rstest::rstest]
    #[case::input(Variance::Contravariant, true)]
    #[case::output(Variance::Covariant, false)]
    fn a_written_clause_checks_the_actual_value_against_its_declaration(
        #[case] variance: Variance,
        #[case] determines_parameter: bool,
    ) {
        use crate::ccl::capabilities::{CapabilityCheckpoint, ClauseParam, exceeded_uppers};
        let mut ctx = InferCtx::new(Solver::new(), HashMap::new(), NodeId::fresh());
        let declared = crate::ccl::ty::TypeParam::declared("E");
        let parameter = CapabilityVar::fresh(&mut ctx.solver, 0, &Telescope::empty());
        ctx.parameters.enter(
            declared.id,
            ParameterValue::Clause {
                parameter: None,
                variable: Rc::clone(&parameter),
            },
        );
        let checkpoint = CapabilityCheckpoint::of(&ctx.solver);
        let position = ctx.capability_position(
            &CapabilitySet {
                causes: [Effect::AffectWorld].into(),
                params: [ClauseParam::whole(declared, true)].into(),
                ..Default::default()
            },
            false,
            false,
            Blame::Signature(None),
            None,
            variance,
        );
        let actual = position.accepted_var().unwrap();
        let provided = position.provided_var().unwrap();
        assert_ne!(actual.uid, provided.uid);
        let fun = |caps| {
            let int = Type::Base(crate::ccl::BaseType::Int);
            Type::fun(int.clone(), int).with_capabilities(caps)
        };
        let value = fun(Capabilities::known(CapabilitySet {
            causes: [Effect::RunTransaction].into(),
            ..Default::default()
        }));
        super::super::solver::constrain::constrain_subtype(
            &mut ctx.solver,
            &value,
            &fun(position.clone()),
            &mut ConstrainCache::new(),
        )
        .unwrap();
        let items = |solver: &mut Solver, v: &CapabilityVar| {
            v.resolved(solver)
                .into_iter()
                .map(|c| c.item)
                .collect::<Vec<_>>()
        };
        let fixed = Capability::Causes(Effect::AffectWorld);
        let incoming = Capability::Causes(Effect::RunTransaction);
        assert_eq!(items(&mut ctx.solver, actual), vec![incoming.clone()]);
        let parameter_items = items(&mut ctx.solver, &parameter);
        assert_eq!(parameter_items.contains(&incoming), determines_parameter);
        assert!(!parameter_items.contains(&fixed));
        let provided_items = items(&mut ctx.solver, provided);
        assert!(provided_items.contains(&fixed));
        assert_eq!(provided_items.contains(&incoming), determines_parameter);
        let errors = exceeded_uppers(&mut ctx.solver, checkpoint);
        assert_eq!(errors.len(), usize::from(!determines_parameter));
    }

    #[rstest::rstest]
    #[case::handled(false)]
    #[case::also_escapes(true)]
    fn an_inferred_callback_contract_keeps_the_catch_on_each_path(#[case] uncaught: bool) {
        use crate::ccl::capabilities::{Catch, Effect, Raised};
        let mut ctx = InferCtx::new(Solver::new(), HashMap::new(), NodeId::fresh());
        let input = CapabilityVar::fresh(&mut ctx.solver, 1, &Telescope::empty());
        let output = CapabilityVar::fresh(&mut ctx.solver, 1, &Telescope::empty());
        let int = Type::Base(crate::ccl::BaseType::Int);
        let site = NodeId::fresh();
        let uint = Type::Base(crate::ccl::BaseType::UInt);
        let handler_raise = NodeId::fresh();
        let own = Effect::Raise(Raised::at(handler_raise, int.clone()));
        output.record(
            &mut ctx.solver,
            LocatedCapability {
                item: Capability::Causes(own.clone()),
                at: None,
            },
        );
        output.flows_from(
            &mut ctx.solver,
            &input,
            Filter {
                catches: Some(Rc::new(Catch::new(
                    site,
                    vec![Type::UIntRange(4), int.clone()],
                ))),
                ..Default::default()
            },
        );
        if uncaught {
            output.flows_from(&mut ctx.solver, &input, Filter::default());
        }
        let callback =
            Type::fun(int.clone(), int.clone()).with_capabilities(Capabilities::var(input));
        let ty = Type::fun(callback, int.clone()).with_capabilities(Capabilities::var(output));
        let scheme = PolyScheme::poly(0, ty).generalize(&mut ctx.solver);
        let checkpoint = crate::ccl::capabilities::CapabilityCheckpoint::of(&ctx.solver);
        let at = NodeId::fresh();
        let instance = scheme.instantiate_with_params(
            &mut ctx.solver,
            0,
            &Telescope::empty(),
            at.into(),
            &[],
            Default::default(),
        );
        instance.function_kinds.emit(&mut ctx.solver);
        assert!(
            instance
                .capability_scheme
                .emit(&mut ctx.solver, at)
                .is_empty()
        );
        let Type::Fun {
            domain,
            capabilities: output,
            ..
        } = instance.ty
        else {
            panic!()
        };
        let Type::Fun {
            capabilities: input,
            ..
        } = *domain
        else {
            panic!()
        };
        let Repr::Var(input) = input.repr() else {
            panic!()
        };
        let boolean = Type::Base(crate::ccl::BaseType::Bool);
        let raises =
            [int, boolean, uint.clone()].map(|ty| Effect::Raise(Raised::at(NodeId::fresh(), ty)));
        for effect in &raises {
            input.record(
                &mut ctx.solver,
                LocatedCapability {
                    item: Capability::Causes(effect.clone()),
                    at: None,
                },
            );
        }
        crate::ccl::capabilities::capability_types_settled(&mut ctx.solver);
        let Repr::Var(output) = output.repr() else {
            panic!()
        };
        let actual: Vec<_> = output
            .resolved(&mut ctx.solver)
            .into_iter()
            .filter_map(|c| match c.item {
                Capability::Causes(e) => Some(e),
                _ => None,
            })
            .collect();
        assert_eq!(actual.contains(&raises[0]), uncaught);
        assert!(actual.contains(&raises[1]));
        assert_eq!(actual.contains(&raises[2]), uncaught);
        assert!(
            actual
                .iter()
                .any(|e| matches!(e, Effect::Raise(r) if r.site == handler_raise))
        );
        let partial = crate::ccl::capabilities::partly_caught(&mut ctx.solver, checkpoint);
        assert_eq!(partial.len(), 1);
        assert_eq!(partial[0].node, site);
        assert_eq!(partial[0].raised, uint);
        assert_eq!(partial[0].clause, Type::UIntRange(4));
    }

    #[test]
    fn a_result_and_a_raised_value_each_keep_the_definition_their_refinement_reads() {
        use crate::ccl::capabilities::{CapabilitySet, Effect, Raised};
        use crate::ccl::ty::{HeldTerm, Refinement, TypeLet};

        let mut ctx = InferCtx::new(Solver::new(), HashMap::new(), NodeId::fresh());
        let input = super::super::solver::fresh_var(&mut ctx.solver, 1);
        let boolean = Type::Base(crate::ccl::BaseType::Bool);
        let captured = Name::fresh("enabled");
        let local = Name::fresh("flag");
        let read = |n: &Name| HeldTerm::new(Expr::var(n.clone()).with_ty(boolean.clone()));
        let refined = TypeLet::wrap(
            local.clone(),
            read(&captured),
            Type::refined_one(boolean.clone(), Refinement::born(read(&local))),
        );
        let result = Type::Tuple(vec![input.clone(), refined]);
        let mut ty = Type::fun(input, result.clone());
        let Type::Fun { capabilities, .. } = &mut ty else {
            unreachable!()
        };
        let mut effects = CapabilitySet::default();
        effects
            .causes
            .insert(Effect::Raise(Raised::at(NodeId::fresh(), result)));
        *capabilities = Capabilities::known(effects);

        let scheme = PolyScheme::poly(0, ty).generalize(&mut ctx.solver);
        let instance = scheme.instantiate(&mut ctx.solver, 0);
        let Type::Fun {
            domain,
            codomain,
            capabilities,
            ..
        } = instance
        else {
            panic!("compute function")
        };
        let effects = capabilities.set_in(&mut ctx.solver);
        let Effect::Raise(raised) = effects.causes.iter().next().unwrap() else {
            panic!("raised pair")
        };
        for part in [codomain.as_ref(), &raised.ty] {
            let Type::Tuple(items) = part else {
                panic!("pair")
            };
            assert_eq!(&items[0], domain.as_ref());
            assert_eq!(
                crate::ccl::subst::type_free_vars(&items[1]),
                [captured.clone()].into_iter().collect()
            );
        }
    }

    struct CheckedInstance {
        ty: Type,
        obligations: Vec<Rc<TraitObligation>>,
    }

    fn assert_native_instances(
        ctx: &mut InferCtx,
        ty: Type,
        minimum: usize,
    ) -> (CheckedInstance, CheckedInstance) {
        let scheme = PolyScheme::poly(ctx.level, ty)
            .defined_in(&ctx.telescope)
            .generalize(&mut ctx.solver);
        let expected = scheme.polymorphic.requires.len();
        assert!(expected >= minimum);
        let mut use_at = || {
            let node = NodeId::fresh();
            let instance = scheme.instantiate_with_params(
                &mut ctx.solver,
                ctx.level,
                &ctx.telescope,
                node.into(),
                &[],
                HashMap::new(),
            );
            for bound in &instance.bounds {
                ctx.require_relation(bound, &|| "scheme premise".to_owned())
                    .unwrap();
            }
            let obligations = instance
                .requires
                .iter()
                .map(|r| {
                    super::super::emit::require_stated(
                        r,
                        node,
                        &|| "scheme requirement".to_owned(),
                        ctx,
                    )
                    .unwrap()
                    .expect("an instance search is part of this scheme")
                })
                .collect();
            CheckedInstance {
                ty: instance.ty,
                obligations,
            }
        };
        let (first, second) = (use_at(), use_at());
        assert_eq!(first.obligations.len(), expected);
        assert_eq!(second.obligations.len(), expected);
        assert!(
            first
                .obligations
                .iter()
                .all(|a| second.obligations.iter().all(|b| a.uid != b.uid))
        );
        (first, second)
    }

    // Read a native value-flow relation without choosing a type for the operand.
    fn receives(solver: &Solver, start: &Type, source: &Type) -> bool {
        let mut pending = vec![start.clone()];
        let mut seen = HashSet::new();
        while let Some(ty) = pending.pop() {
            if ty == *source {
                return true;
            }
            if let Type::Infer(v) = ty
                && seen.insert(v.uid)
            {
                let bounds = v.bounds(solver);
                pending.extend(bounds.lower().iter().map(|b| b.ty.clone()));
                pending.extend(
                    bounds
                        .incoming_variables()
                        .iter()
                        .map(|v| Type::Infer(Rc::clone(v))),
                );
            }
        }
        false
    }

    fn function_domain(instance: &CheckedInstance) -> &Type {
        let Type::Fun { domain, .. } = &instance.ty else {
            panic!("function")
        };
        domain
    }

    #[test]
    fn a_predicate_reads_the_same_instantiation_as_the_argument() {
        use crate::ccl::{BinOpKind, CompareKind, Occurrence};
        let mut ctx = InferCtx::new(Solver::new(), HashMap::new(), NodeId::fresh());
        ctx.instances = Rc::new(crate::ccl::lower::std_instances());
        let n = Name::fresh("x");
        let mut def = Expr::lambda(
            n.clone(),
            Occurrence::mint(),
            Type::Hole,
            Expr::binop(
                Expr::var(n.clone()),
                BinOpKind::Compare(CompareKind::LessRefined),
                Expr::var(n),
            ),
        );
        let ty = ctx.in_let_rhs(|ctx| emit_node(&mut def, ctx)).unwrap();
        let (first, second) = assert_native_instances(&mut ctx, ty, 1);
        assert_ne!(function_domain(&first), function_domain(&second));
        for instance in [&first, &second] {
            let inputs = instance.obligations[0].operands();
            assert_eq!(inputs.len(), 2);
            assert!(inputs.iter().all(|input| receives(
                &ctx.solver,
                input.as_ref().unwrap(),
                function_domain(instance)
            )));
        }
    }

    #[test]
    fn an_operator_scheme_carries_one_requirement_for_its_operands() {
        use crate::ccl::{ArithmeticKind, BinOpKind, Occurrence};
        for repeated in [false, true] {
            let mut ctx = InferCtx::new(Solver::new(), HashMap::new(), NodeId::fresh());
            ctx.instances = Rc::new(crate::ccl::lower::std_instances());
            let x = Name::fresh("x");
            let y = if repeated {
                x.clone()
            } else {
                Name::fresh("y")
            };
            let mut bindings = vec![TypedBinding::new_unannotated(x.clone(), Occurrence::mint())];
            if !repeated {
                bindings.push(TypedBinding::new_unannotated(y.clone(), Occurrence::mint()));
            }
            let mut def = Expr::lambda_of(
                bindings,
                Expr::binop(
                    Expr::var(x),
                    BinOpKind::Arithmetic(ArithmeticKind::SubRefined),
                    Expr::var(y),
                ),
            );
            let ty = ctx.in_let_rhs(|ctx| emit_node(&mut def, ctx)).unwrap();
            assert_native_instances(&mut ctx, ty, 1);
        }
    }

    #[test]
    fn a_scheme_keeps_the_operations_of_a_repeated_intermediate() {
        use crate::ccl::{ArithmeticKind, BinOpKind, Occurrence};
        let mut ctx = InferCtx::new(Solver::new(), HashMap::new(), NodeId::fresh());
        ctx.instances = Rc::new(crate::ccl::lower::std_instances());
        let x = Name::fresh("x");
        let y = Name::fresh("y");
        let subtract = |a: &Name, b: &Name| {
            Expr::binop(
                Expr::var(a.clone()),
                BinOpKind::Arithmetic(ArithmeticKind::SubRefined),
                Expr::var(b.clone()),
            )
        };
        let locals: Vec<_> = (0..5).map(|_| Name::fresh("t")).collect();
        let mut body = Expr::tuple(vec![
            subtract(locals.last().unwrap(), &y),
            Expr::var(locals[0].clone()),
        ]);
        for (i, local) in locals.iter().enumerate().rev() {
            let value = if i == 0 {
                subtract(&x, &y)
            } else {
                subtract(&locals[i - 1], &locals[i - 1])
            };
            body = Expr::let_bind(local.clone(), Occurrence::mint(), value, body);
        }
        let mut def = Expr::lambda_of(
            [x, y]
                .into_iter()
                .map(|n| TypedBinding::new_unannotated(n, Occurrence::mint()))
                .collect(),
            body,
        );
        let ty = ctx.in_let_rhs(|ctx| emit_node(&mut def, ctx)).unwrap();
        assert_native_instances(&mut ctx, ty, 6);
    }

    #[test]
    fn a_returned_join_keeps_both_operators() {
        use crate::ccl::lower::test_helpers::{lower_stmts, parse_module, std_context};
        let source = parse_module(indoc::indoc! {"
            def f(x, y, z, c):
                t = x ^- y
                (t if c else 8, t ^- z)
            f
        "});
        let tree = lower_stmts(&source, &mut std_context())
            .into_result()
            .unwrap();
        let definition = tree
            .child_exprs()
            .into_iter()
            .find(|e| matches!(e.node, TypedExprNode::Lambda { .. }))
            .expect("the function definition");
        let mut def = crate::ccl::anf::run(definition.duplicate());
        let mut ctx = InferCtx::new(Solver::new(), HashMap::new(), NodeId::fresh());
        ctx.instances = Rc::new(crate::ccl::lower::std_instances());
        let ty = ctx.in_let_rhs(|ctx| emit_node(&mut def, ctx)).unwrap();
        assert_native_instances(&mut ctx, ty, 2);
    }

    #[rstest::rstest]
    #[case::tuple("z.0")]
    #[case::nested("z.1.0")]
    #[case::record("z.item")]
    fn a_scheme_keeps_an_operator_on_a_projected_operand(#[case] field: &str) {
        use crate::ccl::lower::test_helpers::{parse_expr, std_context};
        let expr = parse_expr(&format!(r"\z, y -> {field} ^- y"));
        let def = crate::ccl::lower::lower_expr(&expr, &mut std_context()).unwrap();
        let mut def = crate::ccl::anf::run(def);
        let mut ctx = InferCtx::new(Solver::new(), HashMap::new(), NodeId::fresh());
        ctx.instances = Rc::new(crate::ccl::lower::std_instances());
        let ty = ctx.in_let_rhs(|ctx| emit_node(&mut def, ctx)).unwrap();
        assert_native_instances(&mut ctx, ty, 1);
    }

    #[rstest::rstest]
    #[case::direct("x")]
    #[case::field("x.item")]
    fn a_scheme_keeps_the_inner_and_outer_operator(#[case] first: &str) {
        use crate::ccl::lower::test_helpers::{parse_expr, std_context};
        let expr = parse_expr(&format!(r"\x, y -> ({first} ^- y) ^- 2"));
        let mut def =
            crate::ccl::anf::run(crate::ccl::lower::lower_expr(&expr, &mut std_context()).unwrap());
        let mut ctx = InferCtx::new(Solver::new(), HashMap::new(), NodeId::fresh());
        ctx.instances = Rc::new(crate::ccl::lower::std_instances());
        let ty = ctx.in_let_rhs(|ctx| emit_node(&mut def, ctx)).unwrap();
        assert_native_instances(&mut ctx, ty, 2);
    }

    #[rstest::rstest]
    #[case::correct(3)]
    #[case::incorrect(4)]
    fn a_scheme_checks_a_result_refinement_through_a_local_alias(#[case] expected: i64) {
        use crate::ccl::lower::test_helpers::{lower_stmts, parse_module, std_context};

        let source = parse_module(&format!(
            "def difference(x, y):\n    record = x\n    (record.item ^- y) ^- y\n\
             result: {{Int where _ == {expected}}} = difference((item=7,), 2)\nresult",
        ));
        let tree = lower_stmts(&source, &mut std_context())
            .into_result()
            .unwrap();
        let mut tree = crate::ccl::anf::run(tree);
        let mut ctx = InferCtx::new(Solver::new(), HashMap::new(), tree.node_id());
        ctx.instances = Rc::new(crate::ccl::lower::std_instances());

        let result = emit_node(&mut tree, &mut ctx);
        let errors: Vec<_> = result.err().into_iter().chain(ctx.errors).collect();

        if expected == 3 {
            assert!(errors.is_empty(), "{errors:?}");
        } else {
            assert!(
                errors
                    .iter()
                    .any(|e| matches!(e.error, InferError::AnnotationMismatch { .. })),
                "{errors:?}",
            );
        }
    }

    #[rstest::rstest]
    #[case::whole("z")]
    #[case::projected("z.0")]
    fn a_returned_branch_keeps_its_operator(#[case] branch: &str) {
        use crate::ccl::lower::test_helpers::{parse_expr, std_context};
        let expr = parse_expr(&format!(r"\x, y, z, c -> (x ^- y) if c else {branch}"));
        let mut def = crate::ccl::lower::lower_expr(&expr, &mut std_context()).unwrap();
        let mut ctx = InferCtx::new(Solver::new(), HashMap::new(), NodeId::fresh());
        ctx.instances = Rc::new(crate::ccl::lower::std_instances());
        let ty = ctx.in_let_rhs(|ctx| emit_node(&mut def, ctx)).unwrap();
        assert_native_instances(&mut ctx, ty, 1);
    }

    #[test]
    fn a_product_keeps_independent_operator_obligations() {
        use crate::ccl::{ArithmeticKind, BinOpKind, Occurrence};
        let mut ctx = InferCtx::new(Solver::new(), HashMap::new(), NodeId::fresh());
        ctx.instances = Rc::new(crate::ccl::lower::std_instances());
        let x = Name::fresh("x");
        let y = Name::fresh("y");
        let subtract = |a: &Name, b: &Name| {
            Expr::binop(
                Expr::var(a.clone()),
                BinOpKind::Arithmetic(ArithmeticKind::SubRefined),
                Expr::var(b.clone()),
            )
        };
        let mut def = Expr::lambda_of(
            [&x, &y]
                .into_iter()
                .map(|n| TypedBinding::new_unannotated(n.clone(), Occurrence::mint()))
                .collect(),
            Expr::tuple(vec![subtract(&x, &y), subtract(&y, &x)]),
        );
        let ty = ctx.in_let_rhs(|ctx| emit_node(&mut def, ctx)).unwrap();
        assert_native_instances(&mut ctx, ty, 2);
    }

    #[test]
    fn an_operator_shares_only_the_type_of_its_lexical_capture() {
        use crate::ccl::{ArithmeticKind, BinOpKind, Occurrence};
        let mut ctx = InferCtx::new(Solver::new(), HashMap::new(), NodeId::fresh());
        ctx.instances = Rc::new(crate::ccl::lower::std_instances());
        let x = Name::fresh("x");
        let y = Name::fresh("y");
        let captured = ctx.fresh();
        ctx.scoped(&x, &captured, |ctx| {
            let mut def = Expr::lambda_of(
                vec![TypedBinding::new_unannotated(y.clone(), Occurrence::mint())],
                Expr::binop(
                    Expr::var(x.clone()),
                    BinOpKind::Arithmetic(ArithmeticKind::SubRefined),
                    Expr::var(y.clone()),
                ),
            );
            let ty = ctx.in_let_rhs(|ctx| emit_node(&mut def, ctx)).unwrap();
            let (first, second) = assert_native_instances(ctx, ty, 1);
            assert_ne!(function_domain(&first), function_domain(&second));
            for instance in [&first, &second] {
                let inputs = instance.obligations[0].operands();
                assert!(receives(
                    &ctx.solver,
                    inputs[0].as_ref().unwrap(),
                    &captured
                ));
                assert!(receives(
                    &ctx.solver,
                    inputs[1].as_ref().unwrap(),
                    function_domain(instance)
                ));
            }
        });
    }

    /// A variable minted inside `scoped` carries the binder in its telescope,
    /// and one minted outside does not. This is the threading end to end
    /// through the emission context.
    #[test]
    fn fresh_variables_carry_the_live_telescope() {
        let mut ctx = InferCtx::new(Solver::new(), HashMap::new(), NodeId::fresh());
        ctx.instances = Rc::new(crate::ccl::lower::std_instances());
        let k = Name::raw("k");
        let n = Name::raw("n");
        let inside = ctx.scoped(&k, &Type::Hole, |c| {
            c.scoped(&n, &Type::Hole, |c| c.fresh())
        });
        let outside = ctx.fresh();
        let (Type::Infer(iv), Type::Infer(ov)) = (&inside, &outside) else {
            panic!("fresh yields Type::Infer");
        };
        assert!(iv.telescope.contains(&k) && iv.telescope.contains(&n));
        assert!(
            !ov.telescope.contains(&k),
            "scoped restores the telescope on exit"
        );
    }

    /// An unnamed annotation function over a named inferred one adopts the
    /// inferred binder, and the variables normalization mints in the
    /// annotation's codomain carry it. Without the adoption those variables
    /// have no telescope entry for the binder, so a dependent refinement flowing
    /// into the codomain slot is an open bound at the moment it is recorded —
    /// the group-by lowering's `data_fun(key_ty, Hole)` annotation over
    /// `λ __gb_k → …` is the exercising case.
    #[test]
    fn an_unnamed_annotation_adopts_the_inferred_pi_binder() {
        let mut ctx = InferCtx::new(Solver::new(), HashMap::new(), NodeId::fresh());
        ctx.instances = Rc::new(crate::ccl::lower::std_instances());
        let k = Name::raw("__gb_k");
        let codomain = Type::infer(&mut ctx.solver);
        let inferred = Type::pi_kinded_in(
            &mut ctx.solver,
            k.clone(),
            Type::Base(crate::ccl::BaseType::Int),
            codomain,
            crate::ccl::FunKind::Data(None),
        );
        let ann = Type::data_fun(Type::Base(crate::ccl::BaseType::Int), Type::Hole);
        let bound = ctx
            .bind_annotation(&inferred, &ann)
            .expect("the annotation relates to the inferred function");
        let Type::Fun {
            binder, codomain, ..
        } = &bound
        else {
            panic!("expected a function, got {bound}");
        };
        assert_eq!(
            binder.whole(),
            Some(&k),
            "the annotation adopts the inferred binder"
        );
        let Type::Infer(cod) = &**codomain else {
            panic!("a `Hole` codomain normalizes to a variable, got {codomain}");
        };
        assert!(
            cod.telescope.contains(&k),
            "a variable minted in the adopted function's codomain carries the binder"
        );
    }
}
