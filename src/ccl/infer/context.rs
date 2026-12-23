// ---------------------------------------------------------------------------
// InferCtx
// ---------------------------------------------------------------------------

use crate::ccl::expr::CallObligation;
use crate::ccl::infer::solver::Solver;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};

use crate::ccl::capabilities::{
    Blame, Capabilities, Capability, CapabilitySet, CapabilityVar, CapabilityVarId, Effect, Every,
    Filter, KeyTransport, LocatedCapability, Repr, Requirement, Upper,
};
use crate::ccl::ccl_utils::TermMemo;
use crate::ccl::infer::solver::barrier::EdgeReport;
use crate::ccl::infer::solver::display::{poly_for_display, scheme_obligations};
use crate::ccl::infer::solver::smt::{NoScope, ScopeEnv};
use crate::ccl::infer::solver::{
    ConstrainCache, PolyScheme, constrain_subtype_in, fun, type_level,
};
use crate::ccl::infer_var::Origin;
use crate::ccl::infer_var::{Telescope, TelescopeWalk, enforce_bound_scope};
use crate::ccl::subst::Subst;
use std::rc::Rc;

use crate::ccl::infer::{InferError, LocatedInferError};
use crate::ccl::provenance::NodeId;
use crate::ccl::{
    BindingTransparency, Bound, Expr, InferVar, Level, Lit, Name, Refinement, Type, TypedBinding,
    TypedExpr, TypedExprNode,
};
use crate::util::ScopeStack;

use super::emit::emit_node;
use super::schemes::OperatorSchemes;
use super::solve::value_type;
use super::typing::{LetScheme, MethodCallsEnd, Typing};
use super::{coalesce_for_error, map_constrain_err};
use crate::ccl::Duplicate;
use crate::ccl::infer::solver::traits::{
    Assoc, InstanceTable, MethodCall, MethodRow, StdTrait, Trait, TraitInstance, TraitObligation,
};
use crate::ccl::mut_read::selections::Selecting;
use crate::ccl::ty::{KindPin, TraitRequirement};

/// A lexical-scope entry: the binder's polymorphic scheme.
///
/// The solver works directly on [`Type`]: each node's inferred type (and each
/// binder's `.ty`) is written into the AST during emission and resolved in
/// place during coalesce.
pub(super) struct Binding {
    /// The binder's scheme. Monomorphic binders quantify nothing (cutoff at
    /// their introduction level); a generalized `let` quantifies its RHS-local
    /// variables, so each `Var` use [`PolyScheme::instantiate`]s a fresh copy.
    /// Use-site *monomorphization* (turning each instantiation into concrete
    /// code) happens during the coalesce walk
    /// ([`specialize_use`](super::solve::specialize_use)).
    pub(super) scheme: PolyScheme,
    /// The path of the reference-valued access the binder copies, which a region keyed by the
    /// binder names, each dereference in it stamped with the point it reads at
    /// ([`crate::ccl::read_points`]).
    access_path: Option<crate::ccl::place::FootprintKey>,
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
        value_type(solver, &self.lookup(name)?.scheme.body)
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
    /// ([`Typing::in_written_type`]).
    written_type_predicates: u32,
    /// Whether the next node to enter emission is the root of a written type's refinement
    /// predicate.
    predicate_root_next: bool,
    /// Each mutable variable and feed emission has bound, keyed by its binder: what a read, a
    /// write or a written clause naming it records. Read only while the binder's own code is
    /// emitted; which capability variables a capability reaches is decided by their telescopes
    /// ([`CapabilityVar::in_scope`]).
    places: HashMap<Name, PlaceBinding>,
    root_cells: HashMap<Name, crate::ccl::place::RootCell>,
    /// Each statement emitted.
    capability_statements: Vec<JudgedStatement>,
    /// Each `for` loop emitted, for [`InferCtx::check_loop_orders`]: its node, the variable
    /// collecting what its body causes, the mutable variables the body declares, and whether
    /// its iterations interacted when its body was emitted.
    effect_loops: Vec<EffectLoop>,
    /// Each ordered loop's source, for [`InferCtx::order_keyed_loops`].
    ordered_loops: Vec<OrderedLoop>,
    /// The transaction blocks emitted and their body capabilities.
    capability_transactions: Vec<TransactionBody>,
    /// Each `try` emitted, innermost first: a `try` is recorded once its body is emitted.
    capability_tries: Vec<TryFrame>,
    /// Each `raise`'s node and the type of what it raises, which must be one the compiler carries
    /// as an exception ([`InferCtx::uncompiled_exceptions`]).
    effect_raises: Vec<(NodeId, Type)>,
    /// What lowering marks each marked node as: an expression statement, which an inert one
    /// is refused among, or a sink binding, whose contributions cause `AffectWorld`.
    pub(super) marks: HashMap<NodeId, crate::ccl::lower::Mark>,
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
    pub(super) sources: HashMap<String, Type>,
    /// Constraint cycle cache, shared across one full inference pass.
    cache: ConstrainCache,
    /// Operator/projection scheme registry.
    pub(super) schemes: OperatorSchemes,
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
    lit_singletons: HashMap<Lit, Rc<TypedExpr>>,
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
    /// A `RefCell` because [`normalize_annotation`](Self::normalize_annotation)
    /// takes `&self` and is called from a dozen places; threading `&mut` through
    /// all of them to memoize one map would be churn for no gain.
    ///
    /// **First occurrence fixes the level.** Ids are minted per lowered construct
    /// and every occurrence of one id sits in the same expression, so the level is
    /// the same at each — but nothing here enforces that, and a future desugaring
    /// that shared an id across a `let` RHS boundary would silently take the first
    /// level it saw.
    shared_holes: RefCell<HashMap<u32, Type>>,
    /// The variable each [`Type::Undetermined`] reaching this run stands for
    /// ([`Self::normalize_annotation`]), minted at its first occurrence.
    undetermined: RefCell<HashMap<crate::ccl::InferVarId, Type>>,
    /// The type parameters the `Poly`s open at the current emission position have
    /// minted, innermost last: each declared parameter's id with the opened
    /// [`Type::Param`] that [`normalize_annotation`](Self::normalize_annotation)
    /// replaces it with. Pushed by [`Typing::open_poly`] and popped by
    /// [`Typing::close_poly`], so a `Poly` an alias names, opened by each binding it
    /// annotates, maps to that binding's parameters alone.
    opened_params: Vec<(crate::ccl::ty::TypeParamId, Type)>,
    /// The capability variable each open parameter standing for a clause, `E <: Effect`, opened
    /// to, with the capability naming the opened parameter, by the declared parameter's id
    /// ([`Typing::open_poly`]). Identities are unique, so an entry outlives its `Poly`
    /// harmlessly.
    opened_clause_params: HashMap<crate::ccl::ty::TypeParamId, Rc<CapabilityVar>>,
    /// Each instance's associated effect types, by the instance's parameter for each: what
    /// its functions cause beyond what their signatures list (`docs/chl-spec.md`, "Effects
    /// in traits"). Minted on first reference, at the top level, so every use of the instance
    /// shares it.
    instance_effects: RefCell<HashMap<crate::ccl::ty::TypeParamId, Rc<CapabilityVar>>>,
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
    /// ([`Typing::note_scheme`]).
    pub(super) reported: HashSet<Name>,
    /// The public members of the module under check, bound at its top level. A public feed
    /// is appended to by other modules, so no scope's end discharges an append to it
    /// (`docs/chl-spec.md`, "Discharging requirements and effects").
    pub(super) public: HashSet<Name>,
    /// Each reported definition's type and the level it generalized at, written once inference
    /// settles what its body does ([`Self::written_schemes`]).
    schemes_noted: Vec<(Name, Type, Level)>,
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
    /// The generalized bindings bound at their exact annotation
    /// ([`LetScheme::Generalized`]), which the coalesce walk pins one way.
    pub(super) bound_at_annotation: HashSet<Name>,
    /// The scope each generalized binding's definition stands in, which the coalesce walk's
    /// specializations of it stand in too ([`FreshenCache::param_telescope`](super::solver::scheme::FreshenCache::param_telescope)).
    pub(super) definition_scopes: HashMap<Name, Telescope>,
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
    /// The first parameter of the lambda each parameter belongs to: its signature, which a
    /// contribution through any of its parameters crosses whole.
    parameter_groups: HashMap<Name, Name>,
    /// The joined binders each `let` a contribution crossed varies with, for each such `let`
    /// whose definition reads one ([`Self::name_varying_binders`]).
    varies_with: HashMap<Name, Vec<Name>>,
    /// Each loop variable entered, with the source it ranges over and its element type
    /// ([`Typing::note_loop_source`]). A feed crossing one is keyed by the loop's position,
    /// so the variable is the source read at that position ([`Self::require_feed`]).
    loop_sources: HashMap<Name, LoopSource>,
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
    /// What the body declares that a top names: a function whose type holds a top holding
    /// writes or reads names every mutable variable, and one holding appends every feed, so it
    /// leaves no body declaring one ([`InferCtx::escaping_results`]). The top level's is what
    /// a public member leaves ([`InferCtx::exported_capabilities`]).
    declares: Declared,
    /// A function body's reads through references, and the writes that may change what they
    /// select. The top level has none: no clause names what it reads.
    read_points: Option<crate::ccl::read_points::ReadPoints>,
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
    /// Whether it is a statement's or a `with begin():` block body's: a unit
    /// [`InferCtx::does_nothing`] judges.
    judged: bool,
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
    match positions.peel_refinements() {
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

/// The capability that makes a loop's iterations interact, as [`iterations_interact`] reads it.
fn interacting(
    solver: &mut Solver,
    var: &Rc<CapabilityVar>,
    declared: &HashSet<Name>,
) -> Option<LocatedCapability> {
    // A write to a variable the iteration declares stays in it. `Effect` and `Write(*)` hold a
    // write to every variable, the accumulators outside the loop's too.
    var.resolved(solver).into_iter().find(|l| match &l.item {
        Capability::Causes(Effect::Write(x)) => {
            x.binding().is_none_or(|name| !declared.contains(name))
        }
        // `Effect` and `Write(*)` hold a write to every variable, the accumulators outside the
        // loop's too, and `Raise(*)` an exception of every type.
        item => item.orders_a_loop(solver),
    })
}

/// A `try` emitted, for [`InferCtx::settle_catches`]: the variable collecting what its body
/// causes, and the type and position of each clause.
struct TryFrame {
    var: Rc<CapabilityVar>,
    clauses: Vec<Type>,
    node: NodeId,
}

struct TransactionBody {
    node: NodeId,
    var: Rc<CapabilityVar>,
    domain: Type,
    /// Whether a statement discards the block's value where the block stands
    /// ([`Typing::discarded_block`]).
    discarded: bool,
    /// The variable of the statement or block the block stands in
    /// ([`InferCtx::enclosing_judged`]).
    enclosing: Option<CapabilityVarId>,
}

/// A statement emitted, for [`InferCtx::does_nothing`]: the variable collecting what it causes,
/// and the variable of the statement or `with begin():` block body it stands in
/// ([`InferCtx::enclosing_judged`]).
struct JudgedStatement {
    node: NodeId,
    var: Rc<CapabilityVar>,
    enclosing: Option<CapabilityVarId>,
    /// Whether it is an expression statement, whose value is discarded, or a loop.
    expression: bool,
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
                Repr::Var(v) => v.resolved(solver).into_iter().collect(),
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

/// Whether a value other than an inference variable flows into `ty`, directly or through the
/// lower bounds of the variables flowing into it.
fn receives_a_value(solver: &mut Solver, ty: &Type) -> bool {
    let mut seen = HashSet::new();
    let mut stack = vec![ty.clone()];
    while let Some(ty) = stack.pop() {
        let Type::Infer(v) = ty.peel_refinements() else {
            return true;
        };
        if !seen.insert(Rc::as_ptr(v)) {
            continue;
        }
        stack.extend(v.bounds(solver).lower().iter().map(|b| b.ty.clone()));
    }
    false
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
    written: Vec<Rc<TraitRequirement>>,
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
    target: String,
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
enum ScopeExit {
    /// A transparent `let` discharges its definition or, for a failed ANF binding, its
    /// recovery placeholder.
    Discharge(Rc<Expr>),
    /// One value over the scope, so the type keeps the name:
    ///
    /// - an opaque `let`, which carries no definiens, and whose meaning, the type it is bound
    ///   at, outlives the scope ([`InferCtx::opaque_binders`]);
    /// - a failed source binding, which recovery retains in the tree;
    /// - a mutable variable's binder, and a `let` of a `:=` definiens: a mutable variable is
    ///   a history, the join over its seed and every write, so the definiens denotes no value
    ///   to substitute into a type, and both are erased before any consumer of the type runs.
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
                        crate::ccl::infer::solver::smt::defined_as(solver, ty, definition)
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
    fn literal_bindings(&self) -> super::solver::smt::LiteralBindings {
        self.scope_exits
            .iter()
            .filter_map(|(name, exits)| {
                let ScopeExit::Discharge(definition) = exits.last()? else {
                    return None;
                };
                (self.scopes.lookup(name).is_some()
                    && super::solver::smt::is_literal_binding(definition))
                .then(|| (name.clone(), Rc::clone(definition)))
            })
            .collect()
    }
    fn definition(&self, name: &Name) -> Option<Rc<Expr>> {
        self.scopes.lookup(name)?;
        let ScopeExit::Discharge(term) = self.scope_exits.get(name)?.last()? else {
            return None;
        };
        Some(Rc::clone(term))
    }
    fn is_skip_smt(&self) -> bool {
        false
    }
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
            self.opened_params.push((p.param().id, opened));
        }
        Ok(variables)
    }

    /// `root` seeds [`current_node_id`](Self::current_node_id) so the context is
    /// never in a state where an error has no node to blame.
    pub(super) fn new(mut solver: Solver, sources: HashMap<String, Type>, root: NodeId) -> Self {
        let telescope = Telescope::empty();
        let schemes = OperatorSchemes::new(&mut solver);
        Self {
            solver,
            scopes: ScopeStack::default(),
            sources,
            cache: ConstrainCache::new(),
            schemes,
            level: 0,
            pred_memo: Default::default(),
            lit_singletons: HashMap::new(),
            current_node_id: root,
            shared_holes: RefCell::new(HashMap::new()),
            undetermined: RefCell::new(HashMap::new()),
            opened_params: Vec::new(),
            opened_clause_params: HashMap::new(),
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
            capability_frames: vec![CapabilityFrame {
                outer: telescope.clone(),
                declares: Declared::default(),
                read_points: None,
            }],
            telescope,
            opaque_binders: HashMap::new(),
            facts: Vec::new(),
            narrowed: Vec::new(),
            bound_at_annotation: HashSet::new(),
            definition_scopes: HashMap::new(),
            scope_exits: HashMap::new(),
            parameter_groups: HashMap::new(),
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
            predicate_root_next: false,
            places: HashMap::new(),
            root_cells: HashMap::new(),
            capability_statements: Vec::new(),
            effect_loops: Vec::new(),
            ordered_loops: Vec::new(),
            capability_transactions: Vec::new(),
            capability_tries: Vec::new(),
            effect_raises: Vec::new(),
            marks: HashMap::new(),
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
            .filter_map(|(site, ty)| {
                let ty = crate::ccl::infer::solve::resolve_var_type(&mut self.solver, ty).ok()?;
                // A part still a variable is reported where its type is.
                let part = crate::ccl::capabilities::uncompiled_exception_part(&ty)?;
                if matches!(part, Type::Infer(_)) {
                    return None;
                }
                Some(LocatedInferError::new(
                    InferError::ExceptionHoldsAFunction {
                        ty: crate::ccl::chl_print::chl_type_in_run(&mut self.solver, &ty),
                    },
                    *site,
                ))
            })
            .collect()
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
    /// Each scheme [`Typing::note_scheme`] noted, as the polymorphic type an annotation would
    /// state. A key read through a reference names the cell it selects only once inference has
    /// settled what the body's calls write ([`crate::ccl::read_points`]), so this runs after
    /// [`Self::settle_catches`].
    pub(super) fn written_schemes(
        &mut self,
    ) -> Vec<(Name, crate::ccl::infer::solver::display::InferredPoly)> {
        std::mem::take(&mut self.schemes_noted)
            .into_iter()
            .filter_map(|(name, ty, level)| {
                // A polymorphic annotation's parameters and requirements are the
                // scheme's own, over the body the binding settled.
                let written = match &ty {
                    Type::Poly(annotated) => {
                        poly_for_display(&mut self.solver, &annotated.body, level).map(
                            |mut written| {
                                let mut params = annotated.params.clone();
                                params.append(&mut written.poly.params);
                                written.poly.params = params;
                                let mut requires = annotated.requires.clone();
                                requires.append(&mut written.poly.requires);
                                written.poly.requires = requires;
                                written
                            },
                        )
                    }
                    ty => poly_for_display(&mut self.solver, ty, level),
                };
                Some((name, written?))
            })
            .collect()
    }

    pub(super) fn settle_catches(&mut self) -> Vec<LocatedInferError> {
        crate::ccl::capabilities::capability_types_settled(&mut self.solver);
        // A call of a function no value of the definition's own flows into, such as a
        // parameter's, causes what each use passes (`CapabilityVar::open_to_each_use`). A
        // `try` reaching one may catch at any use, so none of its clauses is dead at the
        // definition.
        let mut errors = Vec::new();
        for t in &self.capability_tries {
            if t.var
                .reaches(&self.solver, &|solver, v| v.open_to_each_use(solver))
            {
                continue;
            }
            // A clause catches a type the compiler carries as an exception.
            let uncompiled: Vec<&Type> = t
                .clauses
                .iter()
                .filter(|c| crate::ccl::capabilities::uncompiled_exception_part(c).is_some())
                .collect();
            for c in &uncompiled {
                errors.push(LocatedInferError::new(
                    InferError::ExceptionHoldsAFunction {
                        ty: crate::ccl::chl_print::chl_type_in_run(&mut self.solver, c),
                    },
                    t.node,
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
                            &t.clauses[0],
                        ),
                        top: Capability::Every(top).rendered(&mut self.solver),
                        variable: false,
                    },
                    t.node,
                ));
                continue;
            }
            let mut hits = vec![0usize; t.clauses.len()];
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
                    crate::ccl::capabilities::sent(&mut self.solver, &t.clauses, &ty)
                {
                    hits[i] += 1;
                }
            }
            // A clause variable whose bound holds `Raise(*)`, `E <: Effect`, may raise every type
            // at a use, so a clause the stated exceptions leave idle is one it would take part
            // of: the writer states what the call raises beside it.
            let raising_variable = t
                .var
                .resolved(&mut self.solver)
                .into_iter()
                .find(|c| match &c.item {
                    Capability::Param(p) => {
                        p.of_causes
                            && Every::of_direction(true)
                                .less(
                                    &mut self.solver,
                                    p.except.iter().chain(&p.param.clause_except).cloned(),
                                )
                                .raises_anything(&mut self.solver)
                    }
                    _ => false,
                });
            for (catches, _) in t.clauses.iter().zip(&hits).filter(|(_, n)| **n == 0) {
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
                errors.push(LocatedInferError::new(error, t.node));
            }
        }
        errors
    }

    fn capability_frame(&self) -> &CapabilityFrame {
        self.capability_frames
            .last()
            .expect("the top level's frame stays open through emission")
    }

    /// The reads of the function body under emission; `None` at the top level.
    fn read_points(&mut self) -> Option<&mut crate::ccl::read_points::ReadPoints> {
        self.capability_frames
            .last_mut()
            .expect("the top level's frame stays open through emission")
            .read_points
            .as_mut()
    }

    /// The point a read through a reference standing here reads at; `None` at the top level.
    fn read_point(&mut self) -> Option<crate::ccl::place::ReadPoint> {
        self.read_points()
            .map(crate::ccl::read_points::ReadPoints::point)
    }

    /// Enter into the root scope each root cell `tree`'s top level declares, whose history no scope ends (`docs/chl-spec.md`,
    /// "Discharging requirements and effects"). Every telescope of the run extends the root
    /// scope, so a capability naming one enters every capability variable. Run before
    /// anything is minted. Lowering refuses a cell declared anywhere but on
    /// the top-level chain, and a public member is bound on it.
    pub(super) fn enter_run_owned(&mut self, tree: &Expr) {
        self.root_cells = crate::ccl::place::root_cells(tree);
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
            judged: false,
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
                    set: CapabilitySet::default(),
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
        let when_data = match kind {
            Some(crate::ccl::ty::FunKind::Data(_)) => None,
            Some(crate::ccl::ty::FunKind::Var(kind)) => Some(Rc::clone(kind)),
            Some(crate::ccl::ty::FunKind::Compute) | None => return,
        };
        // What building the collection does here, as a call's variable holds what the call
        // does: the body's capabilities once the kind is data, and nothing while it may not be.
        let built = CapabilityVar::fresh(&mut self.solver, self.level, var.telescope());
        built.flows_from(
            &mut self.solver,
            var,
            Filter {
                when_data,
                ..Filter::default()
            },
        );
        // A collection is evaluated where it is built, so what its body reads when it starts is
        // read here, and a read here after it sees what it writes.
        let read_at = self.read_point();
        if let Some(reads) = self.read_points() {
            reads.call(Rc::clone(&built));
        }
        // Each capability crossing into the node entered at it: the lambda, or the composition
        // or cast, the function is.
        let at = Some(self.current_node_id);
        let node = self.node_own_capability_var();
        node.flows_from(
            &mut self.solver,
            &built,
            Filter {
                at,
                read_at,
                ..Filter::default()
            },
        );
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
                    Capability::Causes(Effect::Append(_)) => out.appends.push(capability),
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
        // The error is at the value returned, with the function returning it beside it.
        let returned: Vec<LocatedInferError> = self
            .results
            .iter()
            .filter_map(|r| {
                let capabilities = type_capabilities(&mut self.solver, &r.ty);
                let (capability, item) =
                    beyond(&mut self.solver, capabilities, &r.outlived_by, r.declares)?;
                let mut error = LocatedInferError::new(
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
                    return Some(LocatedInferError::new(
                        InferError::HandsOutAWriter {
                            effect: effect.to_string(),
                            target: h.target.clone(),
                            appends: h.appends,
                        },
                        h.node,
                    ));
                }
                let (capability, item) =
                    beyond(&mut self.solver, capabilities, &h.outlived_by, h.declares)?;
                Some(LocatedInferError::new(
                    InferError::HandsOutItsVariable {
                        item,
                        every: matches!(capability.item, Capability::Every(_)),
                        target: h.target.clone(),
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
            let found = find(&mut self.solver, &inferred.poly.body, id)?;
            Some(found.rendered(&mut self.solver))
        };
        let named = named();
        named
            .or_else(|| self.realm_by_parameter(item, clause))
            .unwrap_or_else(|| item.rendered(&mut self.solver))
    }

    /// `Transaction(R)` for a realm `R` inference left open, as `Ref(V, _)` leaves it, named by
    /// the parameter whose reference holds it: `Transaction(‹the realm of r›)`. An open realm has
    /// no spelling a clause can write.
    fn realm_by_parameter(
        &mut self,
        item: &Capability,
        clause: chl_parser::ast::Span,
    ) -> Option<String> {
        let Capability::Requires(r) = item else {
            return None;
        };
        let realm = r
            .resolved_types(&mut self.solver)
            .transaction_realm()?
            .clone();
        let Type::Infer(open) = &realm else {
            return None;
        };
        let bounded = self.bounded_requires.iter().find(|b| b.at == clause)?;
        let Type::Fun { binder, domain, .. } = &bounded.ty else {
            return None;
        };
        let parameters: Vec<(Option<&Name>, &Type)> = match (binder, &**domain) {
            (crate::ccl::FunBinder::Whole(name), ty) => vec![(Some(name), ty)],
            (crate::ccl::FunBinder::Parameters(names), Type::Tuple(tys)) => {
                names.iter().map(Option::as_ref).zip(tys.iter()).collect()
            }
            _ => return None,
        };
        let holds = |ty: &Type| {
            matches!(ty.peel_refinements(), Type::Nominal(decl, args)
                if decl.is_reference()
                    && matches!(args.get(1), Some(Type::Infer(v)) if v.uid == open.uid))
        };
        let (name, _) = parameters
            .into_iter()
            .find(|(name, ty)| name.is_some() && holds(ty))?;
        Some(format!("Transaction(‹the realm of {}›)", name?.base()))
    }

    /// An error at each `def` whose bounded `requires` clause a trait requirement inference
    /// added exceeds, with the clause as the secondary label.
    pub(super) fn requirements_beyond_clauses(&mut self) -> Vec<LocatedInferError> {
        let mut out = Vec::new();
        for bounded in &self.bounded_requires {
            let Some(inferred) = poly_for_display(&mut self.solver, &bounded.ty, bounded.level)
            else {
                continue;
            };
            let beyond: Vec<_> = inferred
                .poly
                .requires
                .iter()
                .filter(|r| !bounded.written.iter().any(|w| w == *r))
                .cloned()
                .collect();
            if beyond.is_empty() {
                continue;
            }
            let shown = crate::ccl::ty::PolyType {
                requires: beyond,
                ..inferred.poly
            }
            .requires_text(crate::ccl::chl_print::chl_type);
            out.push(
                LocatedInferError::new(
                    InferError::CapabilityBeyondClause {
                        item: shown.join(", "),
                    },
                    bounded.node,
                )
                .with_failure((None, Some(Origin::Written(bounded.at)))),
            );
        }
        out
    }

    /// Require `Orderable` of the keys of each ordered loop whose source's positions are a
    /// keyed collection's, `σ` of `Σ (σ : LosslessSubtypesOf(K))`, whose order is `K`'s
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
            let kind = match iter.peel_refinements().sum() {
                Some([only]) => Some(only.type_kind()),
                Some(ws) => ws.iter().find(|w| w.id() == id).map(|w| w.type_kind()),
                None => None,
            };
            let detail = match kind {
                Some(TypeKind::LosslessSubtypesOf(key)) => {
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
            errors.extend(self.unordered_loop_error(l.node, l.source, detail, false));
        }
        errors
    }

    /// The error refusing the ordered loop `node` over the source at `source`, whose positions
    /// `detail` describes, naming what orders the loop. `at_use` where `source` is a call that
    /// gives the loop those positions rather than the loop's own source.
    pub(super) fn unordered_loop_error(
        &mut self,
        node: NodeId,
        source: NodeId,
        detail: String,
        at_use: bool,
    ) -> Option<LocatedInferError> {
        let l = self.effect_loops.iter().find(|l| l.node == node)?;
        let body = match at_use {
            true => "the loop's body",
            false => "its body",
        };
        let why = match interacting(&mut self.solver, &l.var, &l.declared)?.item {
            Capability::Causes(Effect::Write(x)) => {
                format!("{body} writes `{x}`, a variable bound outside it")
            }
            // A polymorphic definition is refused where it stands, and there the exception's type
            // may be one its uses decide.
            Capability::Causes(Effect::Raise(raised)) => match raised.resolved(&mut self.solver) {
                Some(ty) => format!(
                    "an exception of type `{}` may escape {body}",
                    crate::ccl::chl_print::chl_type_in_run(&mut self.solver, &ty)
                ),
                None => format!("an exception may escape {body}"),
            },
            item => format!("{body} causes `{}`", item.rendered(&mut self.solver)),
        };
        Some(LocatedInferError::new(
            InferError::UnorderedLoop {
                why,
                detail,
                at_use,
            },
            source,
        ))
    }

    /// Hold each loop's order to what its body was found to cause once emission is done. A loop
    /// is ordered, and requires `Orderable` of its positions, from what its body causes when it
    /// is emitted, which is when a requirement can enter the scheme of the function holding
    /// it. A body that interacts only through a function passed to it learns so later.
    pub(super) fn check_loop_orders(&mut self) -> Vec<LocatedInferError> {
        let mut errors = Vec::new();
        for requirement in crate::ccl::capabilities::order_requirements(&self.solver) {
            let Some(order) = requirement.ordering() else {
                continue;
            };
            if requirement.is_satisfied(&mut self.solver) {
                order.decide(&mut self.solver, true);
                continue;
            }
            let set = order.capabilities.set_in(&mut self.solver);
            let capability = set
                .items()
                .find(|x| x.orders_a_loop(&mut self.solver))
                .map(|x| x.rendered(&mut self.solver));
            let why = |capability: &str| match order.at_use {
                true => format!("the loop's body causes `{capability}`"),
                false => format!("its body causes `{capability}`"),
            };
            let positions = order.position_type(&mut self.solver);
            let detail = positions_detail(&mut self.solver, &positions);
            if matches!(positions.peel_refinements(), Type::WitnessRef(_)) {
                if let Some(capability) = capability {
                    errors.push(LocatedInferError::new(
                        InferError::UnorderedLoop {
                            why: why(&capability),
                            detail: "the positions of a collection, which have no order".to_owned(),
                            at_use: order.at_use,
                        },
                        order.source,
                    ));
                    order.decide(&mut self.solver, false);
                }
                continue;
            }
            if positions.holds_type(&|t| {
                matches!(
                    t,
                    Type::Infer(_)
                        | Type::Hole
                        | Type::SharedHole(_)
                        | Type::WitnessRef(_)
                        | Type::WitnessProjection(_)
                )
            }) {
                continue;
            }
            let positions =
                crate::ccl::ccl_utils::strip_refinements_in(&mut self.solver, &positions);
            let saved_level = self.level;
            let saved_telescope = self.telescope.clone();
            self.level = self.level.max(type_level(&self.solver, &order.positions));
            if let Type::Infer(v) = order.positions.peel_refinements() {
                self.telescope = v.telescope.clone();
            }
            let assumptions = order.assumptions(&self.solver);
            let result = self.with_assumptions(&assumptions, |ctx| {
                ctx.require_trait(
                    ctx.std_trait(StdTrait::Orderable),
                    order.node,
                    &[&positions, &positions],
                    None,
                    &|| "the positions of an ordered loop".to_owned(),
                )
            });
            self.level = saved_level;
            self.telescope = saved_telescope;
            match result {
                Ok(_) => order.decide(&mut self.solver, true),
                Err(_) => {
                    if let Some(capability) = capability {
                        errors.push(LocatedInferError::new(
                            InferError::UnorderedLoop {
                                why: why(&capability),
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

    pub(super) fn transaction_realm_errors(&mut self) -> Vec<LocatedInferError> {
        let mut errors = Vec::new();
        for body in &self.capability_transactions {
            let active = Requirement::transaction_of_domain(&body.domain);
            for located in body.var.resolved(&mut self.solver) {
                let Capability::Requires(requirement) = &located.item else {
                    continue;
                };
                // The block's filter discharges what `implied_by` accepts; this reports by the
                // same test, so a body's transaction requirement is either discharged or reported.
                if requirement.transaction_realm().is_none()
                    || requirement.implied_by(&mut self.solver, &active)
                {
                    continue;
                }
                errors.push(LocatedInferError::new(
                    InferError::WrongTransactionRealm {
                        active: active.to_string(),
                        required: requirement.resolved_types(&mut self.solver).to_string(),
                    },
                    located.at.unwrap_or(body.node),
                ));
            }
        }
        errors
    }

    /// What was emitted that causes nothing and so does nothing: each `with begin():` block whose
    /// value nothing reads and whose body writes and feeds nothing (`docs/chl-spec.md`, "8.2
    /// Transactions: `with begin():`"), then each expression statement and loop statement
    /// (`docs/chl-spec.md`, "4.8 Expression statement"). A block whose value is read produces a
    /// value. Only the outermost of nested idle statements and blocks is reported: the report of
    /// the one around covers each one inside it.
    ///
    /// A statement in a polymorphic definition can call a function that only each use of the
    /// definition determines: a parameter's. What that call causes is an input each use adds to
    /// ([`CapabilityVar::open_to_each_use`]), so a statement or a block reaching one may do
    /// something and is not reported.
    pub(super) fn does_nothing(&mut self) -> Vec<(NodeId, InferError)> {
        let undetermined = |solver: &Solver, v: &CapabilityVar| v.open_to_each_use(solver);
        let mut idle = |var: &CapabilityVar| {
            var.resolved_set(&mut self.solver).causes_nothing()
                && !var.reaches(&self.solver, &undetermined)
        };
        let mut around = HashMap::new();
        let mut idle_units = HashSet::new();
        let mut reported = Vec::new();
        for body in &self.capability_transactions {
            around.insert(body.var.uid, body.enclosing);
            if body.discarded && idle(&body.var) {
                idle_units.insert(body.var.uid);
                reported.push((body.node, body.enclosing, InferError::EmptyTransaction));
            }
        }
        for statement in &self.capability_statements {
            around.insert(statement.var.uid, statement.enclosing);
            if idle(&statement.var) {
                idle_units.insert(statement.var.uid);
                reported.push((
                    statement.node,
                    statement.enclosing,
                    InferError::InertStatement {
                        expression: statement.expression,
                    },
                ));
            }
        }
        let in_idle = |mut unit: Option<CapabilityVarId>| {
            while let Some(id) = unit {
                if idle_units.contains(&id) {
                    return true;
                }
                unit = *around
                    .get(&id)
                    .expect("a statement or a block is recorded when it is emitted");
            }
            false
        };
        reported
            .into_iter()
            .filter(|(_, enclosing, _)| !in_idle(*enclosing))
            .map(|(node, _, error)| (node, error))
            .collect()
    }

    /// The variable of the innermost statement or `with begin():` block body under emission.
    /// A function made inside one counts as inside it, a loop's body included: removing the
    /// statement or the block removes the function.
    fn enclosing_judged(&self) -> Option<CapabilityVarId> {
        self.node_capabilities
            .iter()
            .rev()
            .find(|e| e.judged)
            .map(|e| {
                e.vars
                    .var()
                    .expect("a statement or a block's body holds its variable from the start")
                    .uid
            })
    }

    /// `item` as a capability recorded at the current node, bound where the variable it names
    /// binds.
    fn capability(&mut self, item: Capability) -> LocatedCapability {
        // A reference's own key names the reference path it copies
        // ([`Self::reference_access_key`]), so a read of a place does not widen it.
        let root_key = match item.footprint().map(|region| &region.root) {
            Some(crate::ccl::place::FootprintRoot::Cell { key: Some(key), .. }) => {
                Some(key.clone())
            }
            _ => None,
        };
        let item = item.map_keys(&|name| self.readable_access_key(name));
        let item = if let Some(region) = item.footprint()
            && let Some(key) = &root_key
        {
            let mut region = region.clone();
            if let crate::ccl::place::FootprintRoot::Cell { key: slot, .. } = &mut region.root {
                *slot = key.mapped(&mut |name| Some(self.reference_access_key(name)));
            }
            item.with_region(region)
        } else {
            item
        };
        LocatedCapability {
            at: Some(self.current_node_id),
            ..self.stated_capability(item)
        }
    }

    /// [`Self::access_key`], or `None` where the key names the value a read of a mutable
    /// variable or a cell gave: it is no immutable value outside the statement that reads it, so
    /// the access ranges over every entry.
    fn readable_access_key(&self, name: &Name) -> Option<crate::ccl::place::FootprintKey> {
        let reads_a_place = (name.is_anf_temp() || name.is_mut_read())
            && matches!(
                self.scope_exits.get(name).and_then(|exits| exits.last()),
                Some(ScopeExit::Keep)
            );
        (!reads_a_place).then(|| self.access_key(name))
    }

    /// A transparent binder of an atom denotes that atom wherever its key is read.
    /// In particular a compound write names its index before its read and replacement.
    fn access_key(&self, name: &Name) -> crate::ccl::place::FootprintKey {
        use crate::ccl::place::FootprintKey;
        let mut key = FootprintKey::value(name.clone());
        while let FootprintKey::Evaluated(crate::ccl::place::EvaluatedKey::Value(name)) = &key {
            let Some(ScopeExit::Discharge(definition)) =
                self.scope_exits.get(name).and_then(|exits| exits.last())
            else {
                break;
            };
            let Some(restated) = FootprintKey::of(definition) else {
                break;
            };
            if restated == key {
                break;
            }
            key = restated;
        }
        key
    }

    fn reference_access_key(&self, name: &Name) -> crate::ccl::place::FootprintKey {
        if let Some(path) = self
            .scopes
            .lookup(name)
            .and_then(|binding| binding.access_path.as_ref())
        {
            return path.clone();
        }
        self.access_key(name)
    }

    /// `item`, a read or a write of a variable, as the capability of its family: `ReadCell(x)`
    /// and `WriteCell(x)` for a transactional `x`, whose history belongs to the run rather than
    /// to a scope (`docs/chl-spec.md`, "Discharging requirements and effects").
    fn of_family(&self, item: Capability) -> Capability {
        let transactional = item.footprint().is_some_and(|region| {
            matches!(region.root, crate::ccl::place::FootprintRoot::Cell { .. })
        }) || item
            .variable()
            .and_then(|x| self.places.get(x))
            .is_some_and(|b| b.transaction_domain.is_some());
        if transactional {
            let item = item.in_transactional_family();
            if let Some(region) = item.footprint()
                && let Some(site) = region
                    .binding()
                    .and_then(|name| self.root_cell(name))
                    .and_then(|cell| cell.site.as_ref())
            {
                item.with_region(region.at_cell_site(site))
            } else {
                item
            }
        } else {
            item
        }
    }

    /// `item` as a capability a written clause states, bound where the variable it names binds.
    fn stated_capability(&mut self, item: Capability) -> LocatedCapability {
        let item = match item {
            Capability::Requires(r) if r.transaction_realm().is_some() => {
                let realm = self.normalize_annotation(r.transaction_realm().unwrap());
                Capability::Requires(Requirement::transaction_in(&realm))
            }
            Capability::Requires(r) if r.ordering().is_some() => {
                let order = r.ordering().unwrap();
                if matches!(order.capabilities.repr(), Repr::Written(_)) {
                    let positions = self.normalize_annotation(&order.positions);
                    let telescope = self.telescope.clone();
                    let capabilities = self.normalize_capabilities(&order.capabilities, &telescope);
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
        LocatedCapability {
            item,
            at: None,
            entered: None,
        }
    }

    /// The capability variable each parameter `set` names opened to.
    fn clause_param_vars(&mut self, set: &CapabilitySet) -> Vec<Rc<CapabilityVar>> {
        set.params
            .iter()
            .map(|p| {
                if let Some(var) = self.opened_clause_params.get(&p.param.id) {
                    return Rc::clone(var);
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
                    if !param.param.clause_except.is_empty() {
                        let mut set = CapabilitySet::default();
                        let every = Every::of_direction(param.of_causes)
                            .less(&mut self.solver, param.param.clause_except.clone());
                        set.add_every_in(&mut self.solver, every);
                        var.bound_above(
                            &mut self.solver,
                            Upper {
                                set,
                                of_requires: !param.of_causes,
                                of_causes: param.of_causes,
                                forbidden: Default::default(),
                                blame: Blame::Bound(
                                    param
                                        .param
                                        .bound_at
                                        .expect("a bound taking `except` is written"),
                                ),
                            },
                        );
                    }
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
        for (id, var) in &vars {
            self.opened_clause_params.insert(*id, Rc::clone(var));
        }
        let normalized = self.normalize_annotation(ty);
        for (id, var) in vars {
            self.opened_clause_params.remove(&id);
            self.link_effect(obligation, id, var);
        }
        normalized
    }

    /// Link each associated effect type `requirement` gives a parameter at a use of a
    /// definition requiring it: the copy of the definition's variable for it, in
    /// `copies`, holds what the use's `obligation` selects.
    pub(super) fn link_requirement_effects(
        &mut self,
        requirement: &TraitRequirement,
        obligation: &Rc<TraitObligation>,
        copies: &HashMap<CapabilityVarId, Rc<CapabilityVar>>,
    ) {
        for (assoc, member) in &requirement.effect_assoc {
            let Some(var) = self.opened_clause_params.get(&member.param.id) else {
                continue;
            };
            if let Some(copy) = copies.get(&var.uid) {
                let copy = Rc::clone(copy);
                self.link_effect(obligation, *assoc, copy);
            }
        }
    }

    /// Settle every link still waiting, once emission is complete: its variable holds what every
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
        for instance in link.obligation.candidates() {
            if let Some(effect) = self.link_instance_effect(link, &instance) {
                link.target
                    .flows_from(&mut self.solver, &effect, Filter::default());
            }
        }
        for requirement in link.obligation.assumptions() {
            if let Some(effect) = self.link_requirement_effect(link, &requirement) {
                link.target
                    .flows_from(&mut self.solver, &effect, Filter::default());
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
                link.obligation.add_effect(link.assoc, link.target);
                continue;
            }
            self.settle_at_last(&link);
        }
    }

    /// Give `link`'s target what answers its obligation: the selected instance's associated
    /// effect type, or the one a requirement in scope gives it. Whether it is settled.
    fn settle(&mut self, link: &EffectLink) -> bool {
        if let Some(instance) = link.obligation.selected_instance() {
            if let Some(effect) = self.link_instance_effect(link, &instance) {
                link.target
                    .flows_from(&mut self.solver, &effect, Filter::default());
            }
            return true;
        }
        if let [assumption] = link.obligation.assumptions().as_slice()
            && link.obligation.candidates().is_empty()
        {
            if let Some(effect) = self.link_requirement_effect(link, assumption) {
                link.target
                    .flows_from(&mut self.solver, &effect, Filter::default());
            }
            return true;
        }
        false
    }

    /// The variable `instance`'s associated effect type for `link`'s member collects on, where
    /// the instance defines that member.
    fn link_instance_effect(
        &mut self,
        link: &EffectLink,
        instance: &TraitInstance,
    ) -> Option<Rc<CapabilityVar>> {
        let (_, own) = instance
            .effect_assocs
            .iter()
            .find(|(id, _)| *id == link.assoc)?;
        Some(self.instance_effect(own))
    }

    /// The opened parameter `requirement` gives `link`'s member, where the requirement is in
    /// scope.
    fn link_requirement_effect(
        &self,
        link: &EffectLink,
        requirement: &TraitRequirement,
    ) -> Option<Rc<CapabilityVar>> {
        let (_, member) = requirement
            .effect_assoc
            .iter()
            .find(|(id, _)| *id == link.assoc)?;
        self.opened_clause_params.get(&member.param.id).cloned()
    }

    /// Record on `var` the items `written` lists, and bound it by them where a clause is
    /// exact. A parameter in the bound is the opened one, which the variable it opened to
    /// names. `written` is normalized (`Self::normalize_written`).
    fn bound_written(
        &mut self,
        var: &Rc<CapabilityVar>,
        written: &crate::ccl::capabilities::Written,
        blame: Blame,
    ) {
        debug_assert!(
            written.set.requires.iter().all(|r| r
                .ordering()
                .is_none_or(|o| !matches!(o.capabilities.repr(), Repr::Written(_)))),
            "`bound_written` takes a clause `normalize_written` normalized: no ordering \
             requirement's capabilities are still written"
        );
        for item in written.items() {
            // check_written reports unknown source names. They enter no inference variable.
            if item
                .variable()
                .is_some_and(|name| !self.telescope.contains(name))
            {
                continue;
            }
            if !matches!(item, Capability::Param(_)) {
                let stated = self.stated_capability(item);
                var.record(&mut self.solver, stated);
            }
        }
        if written.open_requires && written.open_causes {
            return;
        }
        // A parameter standing rigidly, a definition's own, bounds its part by its capability,
        // less what the clause takes from it. Any other, an instance's associated effect type or
        // one a call stands for, is what flows there: anything its `except` does not take away,
        // the top of its direction less it, and its part is open without one. Its own bound
        // checks what the bound takes away.
        let mut set = written.set.clone();
        set.params.clear();
        let (mut open_requires, mut open_causes) = (written.open_requires, written.open_causes);
        for (param, var) in written
            .set
            .params
            .iter()
            .zip(self.clause_param_vars(&written.set))
        {
            let rigid: Vec<_> = var
                .own(&self.solver)
                .into_iter()
                .filter_map(|l| match l.item {
                    Capability::Param(p) => Some(crate::ccl::capabilities::ClauseParam {
                        except: param.except.clone(),
                        ..p
                    }),
                    _ => None,
                })
                .collect();
            if rigid.is_empty() {
                if !param.except.is_empty() {
                    let every = Every::of_direction(param.of_causes)
                        .less(&mut self.solver, param.except.iter().cloned());
                    set.add_every_in(&mut self.solver, every);
                } else if param.of_causes {
                    open_causes = true;
                } else {
                    open_requires = true;
                }
            }
            set.params.extend(rigid);
        }
        if open_requires && open_causes {
            return;
        }
        var.bound_above(
            &mut self.solver,
            Upper {
                set,
                of_requires: !open_requires,
                of_causes: !open_causes,
                forbidden: std::collections::BTreeSet::new(),
                blame,
            },
        );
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

    /// The type of an immutable value naming an entry in a written clause.
    fn written_key_type(
        &mut self,
        key: &crate::ccl::place::EvaluatedKey,
        lexical_name: &impl Fn(&Name) -> Result<Name, InferError>,
    ) -> Result<Type, LocatedInferError> {
        use crate::ccl::place::EvaluatedKey;
        match key {
            EvaluatedKey::Literal(lit) => {
                let _g = crate::ccl::provenance::enter(
                    self.current_node_id,
                    "infer.clause_key",
                    crate::ccl::provenance::Nature::Machinery,
                );
                Ok(self.lit_singleton(lit))
            }
            EvaluatedKey::Value(name) => {
                let name = lexical_name(name).map_err(|e| self.raise(e))?;
                let ty = self.instantiate_binding(&name)?;
                if self.places.contains_key(&name) || ty.is_place() {
                    return Err(self.raise(InferError::Unsupported(format!(
                        "a written capability key must name an immutable value, got `{name}`"
                    ))));
                }
                Ok(ty)
            }
        }
    }

    /// The value selected by a written reference path in the signature's scope.
    fn written_reference_key_type(
        &mut self,
        key: &crate::ccl::place::FootprintKey,
        lexical_name: &impl Fn(&Name) -> Result<Name, InferError>,
    ) -> Result<Type, LocatedInferError> {
        use crate::ccl::infer::emit::{
            PathAccess, check_projected_container, projected_entry_type, projected_field_type,
        };
        use crate::ccl::place::{EvaluatedKey, FootprintKey, FootprintStep};
        let at = self.current_node_id;
        match key {
            FootprintKey::Evaluated(k @ EvaluatedKey::Literal(_)) => {
                self.written_key_type(k, lexical_name)
            }
            FootprintKey::Evaluated(EvaluatedKey::Value(name)) => {
                let name = lexical_name(name).map_err(|e| self.raise(e))?;
                let ty = self.instantiate_binding(&name)?;
                Ok(self.read_value_type(&ty))
            }
            FootprintKey::Project(base, step) => {
                let ty = self.written_reference_key_type(base, lexical_name)?;
                check_projected_container(&ty, at)?;
                match step.as_ref() {
                    FootprintStep::Field(field) => projected_field_type(&ty, base, field, at),
                    FootprintStep::Index(Some(key)) => {
                        let key_ty = self.written_key_type(key, lexical_name)?;
                        projected_entry_type(
                            &ty,
                            &key_ty,
                            base,
                            PathAccess::Capability,
                            false,
                            at,
                            self,
                        )
                    }
                    FootprintStep::Index(None) => Err(self.raise(InferError::Unsupported(
                        "a written cell capability key must identify an exact entry".into(),
                    ))),
                }
            }
            FootprintKey::Deref(value, _) => {
                let ty = self.written_reference_key_type(value, lexical_name)?;
                let (content, _, _) = self.written_reference_parts(&ty, value, lexical_name)?;
                Ok(content)
            }
        }
    }

    /// The content, realm and addresses of `ty`, the type of `value`, a reference a written
    /// clause dereferences.
    fn written_reference_parts(
        &mut self,
        ty: &Type,
        value: &crate::ccl::place::FootprintKey,
        lexical_name: &impl Fn(&Name) -> Result<Name, InferError>,
    ) -> Result<(Type, Type, Type), LocatedInferError> {
        let resolved = super::emit::gathered_reference(&mut self.solver, ty).or_else(|| {
            if matches!(ty.peel_refinements(), Type::Infer(_)) {
                super::solve::resolve_var_type(&mut self.solver, ty).ok()
            } else {
                None
            }
        });
        let ty = resolved.as_ref().unwrap_or(ty);
        if let Some((value, realm, addresses)) = ty.reference_parts() {
            return Ok((value.clone(), realm.clone(), addresses.clone()));
        }
        let shown = value
            .mapped(&mut |name| {
                lexical_name(name)
                    .ok()
                    .map(crate::ccl::place::FootprintKey::value)
            })
            .unwrap_or_else(|| value.clone());
        // The clause is checked before the body, so a parameter with no annotation has no type
        // yet.
        let error = if matches!(ty.peel_refinements(), Type::Infer(_)) {
            format!(
                "`{shown}` needs a `Ref` annotation: a clause names the cell a reference names \
                 only through a reference type its signature writes"
            )
        } else {
            format!(
                "a reference capability requires a Ref value, and `{shown}` is `{}`",
                crate::ccl::chl_print::chl_type(ty)
            )
        };
        Err(self.raise(InferError::Unsupported(error)))
    }

    /// Normalize the operands of built-in requirements before recording and bounding a clause.
    fn normalize_written(
        &mut self,
        written: &crate::ccl::capabilities::Written,
    ) -> crate::ccl::capabilities::Written {
        let mut written = written.clone();
        written.set = written.set.map_types(&mut |ty| {
            if matches!(ty, Type::SharedHole(_)) {
                self.normalize_annotation(ty)
            } else {
                ty.clone()
            }
        });
        let restated =
            Capabilities::written(written).restate_keys(&|name| Some(self.access_key(name)));
        let Repr::Written(written) = restated.repr() else {
            unreachable!("key restatement preserves written clauses")
        };
        let mut written = written.clone();
        written.set.requires = written
            .set
            .requires
            .into_iter()
            .map(
                |r| match self.stated_capability(Capability::Requires(r)).item {
                    Capability::Requires(r) => r,
                    _ => unreachable!("normalizing a requirement preserves its direction"),
                },
            )
            .collect();
        written
    }

    /// A variable holding a written clause and bounded where that clause is exact.
    #[expect(
        clippy::mutable_key_type,
        reason = "an `Item` reaches a `Type` only through its requirement's trait declaration, \
                  and a trait hashes and orders by its module path and name"
    )]
    fn normalize_capabilities(
        &mut self,
        capabilities: &Capabilities,
        telescope: &Telescope,
    ) -> Capabilities {
        let Repr::Written(written) = capabilities.repr() else {
            return capabilities.clone();
        };
        if written.of_def {
            return Capabilities::none();
        }
        let written = self.normalize_written(written);
        let var = CapabilityVar::fresh(&mut self.solver, self.level, telescope);
        var.set_open_input(&mut self.solver, written.open_causes);
        // A parameter a clause names relates both ways with the position: what flows in is
        // what the parameter stands for, and the position holds what it stands for. The items
        // the clause lists beside it are the position's own, so they stay out of it.
        let stated: std::collections::BTreeSet<Capability> = written
            .items()
            .filter(|item| !matches!(item, Capability::Param(_)))
            .collect();
        // What a variable's `except` takes away stays out of the position: the parameter
        // stands for the rest.
        for (p, param) in written
            .set
            .params
            .iter()
            .zip(self.clause_param_vars(&written.set))
        {
            var.flows_from(
                &mut self.solver,
                &param,
                Filter {
                    of_causes: Some(p.of_causes),
                    except: p.except.clone(),
                    ..Filter::default()
                },
            );
            param.flows_from(
                &mut self.solver,
                &var,
                Filter {
                    of_causes: Some(p.of_causes),
                    stated: stated.clone(),
                    ..Filter::default()
                },
            );
        }
        self.bound_written(&var, &written, Blame::Written(written.at));
        if written.open_requires || written.open_causes {
            var.mark_hole(&mut self.solver, written.at);
        }
        Capabilities::var(var)
    }

    /// The capabilities a call site expects of its callee: a fresh variable whose capabilities flow
    /// into the enclosing function body's, through the body's filter.
    fn call_capabilities(
        &mut self,
        binder: &crate::ccl::FunBinder,
        discharge: &Subst,
    ) -> Capabilities {
        let params = binder.parameter_refs();
        let mut reference_arguments = BTreeMap::new();
        let keys: BTreeMap<_, _> = params
            .iter()
            .filter_map(|(name, slot)| {
                let n = name.as_ref()?;
                let key = discharge.footprint_key(n).map(|key| match key {
                    crate::ccl::place::FootprintKey::Evaluated(
                        crate::ccl::place::EvaluatedKey::Value(n),
                    ) => {
                        let ty = self
                            .scopes
                            .lookup(&n)
                            .map(|binding| self.read_value_type(&binding.scheme.body));
                        if let Some(ty) = ty
                            && super::emit::gathered_reference(&mut self.solver, &ty).is_some()
                        {
                            reference_arguments.insert(slot.clone(), ty);
                            self.reference_access_key(&n)
                        } else {
                            self.access_key(&n)
                        }
                    }
                    key => key,
                });
                Some((crate::ccl::place::FootprintKey::value(slot.clone()), key))
            })
            .collect();
        let telescope = with_parameter_references(&self.telescope, &params);
        let call = CapabilityVar::fresh(&mut self.solver, self.level, &telescope);
        // The callee reads what it reads at its start before it writes anything.
        let read_at = self.read_point();
        if let Some(reads) = self.read_points() {
            reads.call(Rc::clone(&call));
        }
        let at = Some(self.current_node_id);
        let node = self.node_own_capability_var();
        node.flows_from(
            &mut self.solver,
            &call,
            Filter {
                at,
                keys: (!keys.is_empty()).then(|| Rc::new(KeyTransport::Parameters(keys))),
                reference_arguments,
                read_at,
                ..Filter::default()
            },
        );
        Capabilities::var(call)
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
            opened_params: self.opened_params.len(),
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
        let params = self.opened_params.split_off(group.opened_params);
        let assumptions = std::mem::replace(&mut self.assumptions, group.assumptions.clone());
        let demand_at = self.demand_at.take();
        let r = f(self);
        self.scopes.resume(suspended);
        self.capability_frames.extend(frames);
        self.node_capabilities.extend(nodes);
        self.level = level;
        self.telescope = telescope;
        self.opened_params.extend(params);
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
        *self
            .scope_exits
            .get_mut(&binding.name)
            .and_then(|exits| exits.last_mut())
            .expect("`open_group` records a member's exit") = exit;
        let depth = self.groups[g].depth;
        self.scopes.bind_at(depth, binding.name.clone(), entry);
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
        } else if name.is_anf_temp() && (definition.is_none() || let_scheme == LetScheme::Poisoned)
        {
            // A dependent use during recovery can still carry the binder into its type.
            // Transport that type across the binding with the same stand-in as the definition.
            let _recording = crate::ccl::provenance::enter(
                self.current_node(),
                "infer.recovered_definition",
                crate::ccl::provenance::Nature::Machinery,
            );
            ScopeExit::Discharge(Rc::new(Expr::error().with_ty(bound_ty.clone())))
        } else {
            match definition {
                Some(definition)
                    if let_scheme != LetScheme::Poisoned
                        && !matches!(
                            definition.node,
                            TypedExprNode::MutDecl { .. } | TypedExprNode::MutWrite { .. }
                        ) =>
                {
                    // In the spelling a predicate takes it in, once for every reader.
                    ScopeExit::Discharge(Rc::new(crate::ccl::ccl_utils::predicate_term(
                        &mut self.solver,
                        definition,
                    )))
                }
                _ => ScopeExit::Keep,
            }
        };
        // Generalize at the current (outer) level: any variable in `bound_ty`
        // whose level exceeds `self.level` was minted inside the RHS and is
        // universally quantified; `instantiate` freshens it per use site.
        // Variables that escaped to an outer scope were already lowered to
        // `self.level` (or below) by `extrude` during constraint solving, so
        // they stay fixed. (Sound to generalize unconditionally because CCL is
        // a pure value language — no value-restriction hazard.)
        let generalize = let_scheme != LetScheme::Monomorphic;
        if let_scheme
            == (LetScheme::Generalized {
                at_annotation: true,
            })
        {
            self.bound_at_annotation.insert(name.clone());
        }
        let scheme = if generalize {
            // Polymorphic: generalize at the outer level. Each `Var` use
            // instantiates a fresh copy; the coalesce walk then specializes
            // the definition per distinct use instantiation
            // (`specialize_use`). A binding annotated with a polymorphic type, which
            // `emit_let` has opened in place, also states its `requires` clause, which
            // each use instantiates.
            let requires = match binding.annotation_ty() {
                Some(Type::Poly(poly)) => poly.requires.clone(),
                _ => Vec::new(),
            };
            let scheme = PolyScheme::poly(self.level, bound_ty.clone())
                .with_requires(requires)
                .defined_in(&self.telescope);
            scheme.mark_generalized(&mut self.solver);
            self.definition_scopes
                .insert(name.clone(), scheme.definition_scope().clone());
            scheme
        } else {
            // Monomorphic: one type, shared by every use, so `instantiate` freshens
            // nothing — uses stay as `Var` references and share the binding's
            // variables. Those sit one level up, where the right-hand side was
            // emitted, and a generalized sibling would quantify them there, giving each
            // of its uses a disconnected copy; they move down to the binding's level.
            PolyScheme::poly(
                self.level + 1,
                crate::ccl::infer::solver::constrain::lower_levels(
                    &mut self.solver,
                    bound_ty,
                    self.level,
                ),
            )
        };
        // A read through a reference names the point it reads at, which decides the cell it
        // selects (`crate::ccl::read_points`).
        let access_path = if crate::ccl::mut_read::selections::copies(binding) {
            definition
                .and_then(crate::ccl::place::FootprintKey::typed_path)
                .map(|key| match key.reads_through_reference() {
                    true => match self.read_point() {
                        Some(at) => key.read_at(at),
                        None => key,
                    },
                    false => key,
                })
                .and_then(|key| key.mapped(&mut |name| Some(self.reference_access_key(name))))
        } else {
            None
        };
        let entry = Binding {
            scheme,
            access_path,
            generalized: generalize,
            defined_at: self.current_node(),
            poisoned: let_scheme == LetScheme::Poisoned,
        };
        (entry, exit)
    }

    /// The type a use of `name` has: its binding's scheme instantiated at the
    /// current level. A name no scope binds is an `UnboundVariable` error raised at
    /// the current node. A use of a [poisoned](LetScheme::Poisoned) binding counts
    /// toward [`Typing::poisoned_reads`].
    pub(super) fn instantiate_binding(&mut self, name: &Name) -> Result<Type, LocatedInferError> {
        self.note_use(name);
        match self.scopes.lookup(name) {
            Some(binding) => Ok(binding.scheme.instantiate(&mut self.solver, self.level)),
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
            node,
            selected: Rc::clone(&self.selected_methods),
        };
        let obligation = TraitObligation::new_method(
            &mut self.solver,
            &self.instances,
            name,
            call,
            function.clone(),
            node,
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

    /// Instantiate `scheme`, the method the method call `call` selected, where the call
    /// stands ([`TraitObligation::instantiate_method`]).
    pub(super) fn instantiate_method(
        &mut self,
        call: &TraitObligation,
        scheme: &PolyScheme,
    ) -> Result<(), LocatedInferError> {
        let at = || format!("the method `.{}(…)`", call.trait_.name());
        self.cache.at(
            self.value_at.or(self.here()),
            self.demand_at.or(self.here()),
        );
        let result = call.instantiate_method(&mut self.solver, scheme, &mut self.cache);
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
    pub(super) fn require_trait_obligation(
        &mut self,
        trait_: Trait,
        operator_node_id: NodeId,
        operand_types: &[&Type],
        assoc: &[Assoc],
        refinement: Option<(Assoc, crate::ccl::RefinementTemplate, &[&Expr])>,
        at: &dyn Fn() -> String,
    ) -> Result<(Vec<Type>, Rc<TraitObligation>), LocatedInferError> {
        debug_assert_eq!(
            operand_types.len(),
            trait_.arity(),
            "{trait_} is over {} type(s); an operator wired to it must supply that many",
            trait_.arity(),
        );
        // Each operand's variable stands where the operand does: one placed under a
        // function's witness binders, a loop's positions over a sum among them, may name
        // those witnesses, and so may the variable the obligation watches for it.
        let positions: Vec<Type> = operand_types
            .iter()
            .map(|operand| {
                let position = self.fresh();
                if let (Type::Infer(copy), Type::Infer(original)) =
                    (&position, operand.peel_refinements())
                {
                    copy.inherit_witness_placement(&mut self.solver, original);
                }
                position
            })
            .collect();
        // Only a requested association gets a variable for the obligation to settle;
        // a pure requirement determines nothing and mints none.
        let wanted: Vec<(Assoc, Type)> = assoc
            .iter()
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
        let obligation = TraitObligation::new(
            &self.instances,
            trait_.clone(),
            wanted.clone(),
            operator_node_id,
            self.demand_at.unwrap_or(Origin::Node(operator_node_id)),
        );
        if let Some((assoc, template, operands)) = refinement {
            obligation.refine_output(crate::ccl::infer::solver::traits::OutputRefinement {
                assoc,
                template,
                operands: operands.iter().map(|e| (*e).duplicate()).collect(),
            });
        }
        obligation.assume(&self.assumptions);
        for (i, position) in positions.iter().enumerate() {
            obligation.watch(&mut self.solver, position, i as u8);
        }
        // An associated type declared with a bound is below it at every obligation
        // (`docs/chl-spec.md`, "Declaring a trait"). The bound names the trait's operands and
        // associated types, which are this obligation's positions; an associated type this
        // obligation does not ask for is a hole there.
        if !trait_.assoc_bounds_empty() {
            let mut at_obligation = trait_.params_at(&positions, &wanted);
            for name in trait_.assocs() {
                if let Some(p) = trait_.assoc_param(&name) {
                    at_obligation.entry(p.id).or_insert(Type::Hole);
                }
            }
            for (name, ty) in &wanted {
                let Some(bound) = trait_.assoc_bound(name) else {
                    continue;
                };
                let mut bound =
                    crate::ccl::infer::solver::traits::replace_params(bound, &at_obligation);
                name_function_binders(&mut bound);
                let bound = self.normalize_annotation(&bound);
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
        // narrowing hook peels them where the base actually arrives.
        for (operand, position) in operand_types.iter().zip(&positions) {
            self.require_sub(operand, position, at)?;
        }
        Ok((wanted.into_iter().map(|(_, ty)| ty).collect(), obligation))
    }

    /// The type the innermost open `Poly` declaring the type parameter `id` opened it at.
    pub(super) fn opened_param(&self, id: crate::ccl::ty::TypeParamId) -> Option<Type> {
        self.opened_params
            .iter()
            .rev()
            .find(|(p, _)| *p == id)
            .map(|(_, opened)| opened.clone())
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
        let telescope = self.telescope.clone();
        self.normalize_annotation_in(ty, &telescope)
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
                        .map(|w| w.map_types(|t| self.normalize_annotation_in(t, telescope)))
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
    fn normalize_domain(&mut self, domain: &Type, telescope: &Telescope) -> Type {
        let normalized = self.normalize_annotation_in(domain, telescope);
        if matches!(domain, Type::SharedHole(_))
            && let Type::Infer(v) = &normalized
        {
            v.mark_named_domain(&mut self.solver);
        }
        normalized
    }

    /// [`normalize_annotation`](Self::normalize_annotation)'s recursion, with
    /// the telescope threaded as a value: descending into a named function's
    /// codomain extends it with the Pi binder, so a variable minted inside a
    /// dependent annotation carries the binder in scope — the annotation's
    /// refinements reference it, and the bounds recording them close against the
    /// holder (`src/ccl/design/type-inference.md`, "Where the conversions
    /// run"). The method takes `&self`, so the extension rides the recursion
    /// rather than the context.
    fn normalize_annotation_in(&mut self, ty: &Type, telescope: &Telescope) -> Type {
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
                .borrow_mut()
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
            Type::FamilyApp(app) if app.param.generalized => {
                unreachable!("a generalized family is born after inference")
            }
            // A declared family parameter's application is the opened parameter's, at the
            // same terms, as a declared parameter is its opened one.
            Type::FamilyApp(app) if app.param.opened_at.is_none() => {
                let opened = self.declared_param(&app.param);
                let Type::Param(opened) = opened else {
                    unreachable!(
                        "family parameter `{}` opened as `{opened}`, which no term applies",
                        app.param.spelling
                    )
                };
                Type::FamilyApp(crate::ccl::ty::FamilyApp {
                    param: opened,
                    args: app.args.clone(),
                })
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
                let bound = self.normalize_annotation_in(bound, telescope);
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
                Type::refined(self.normalize_annotation_in(inner, telescope), r.clone())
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
                let domain = self.normalize_domain(d, telescope);
                let codomain = if reads_binder {
                    // Bounds on variables minted by normalization refer to the enclosing
                    // binder by its lexical name. Keep the type itself in closed form.
                    let opened = crate::ccl::subst::open_at_binder_in(&mut self.solver, binder, d, c, crate::ccl::Ids::Fresh);
                    let normalized = self.normalize_annotation_in(&opened, &cod_telescope);
                    crate::ccl::subst::close_at_binder(&mut self.solver, binder, &normalized, crate::ccl::Ids::Fresh)
                } else {
                    self.normalize_annotation_in(c, &cod_telescope)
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
                        self.normalize_capabilities(capabilities, &telescope)
                    },
                }
            }
            Type::Tuple(ts) => Type::Tuple(
                ts.iter()
                    .map(|t| self.normalize_annotation_in(t, telescope))
                    .collect(),
            ),
            Type::OpenTuple(ts) => Type::OpenTuple(
                ts.iter()
                    .map(|t| self.normalize_annotation_in(t, telescope))
                    .collect(),
            ),
            // A component stands under the components before it, as a codomain under its
            // function's binder: a variable minted for a hole there may read them.
            Type::DepTuple(cs) => {
                let mut inner = telescope.clone();
                let mut out = Vec::with_capacity(cs.len());
                for (n, t) in cs {
                    out.push((n.clone(), self.normalize_annotation_in(t, &inner)));
                    if let Some(n) = n {
                        inner = inner.extended(n.clone());
                    }
                }
                Type::DepTuple(out)
            }
            // The body is under every binder, as a named function's codomain is under its
            // binder: a variable minted there may read them.
            Type::Family { binders, body } => {
                let inner = binders
                    .iter()
                    .filter_map(|(n, _)| n.clone())
                    .fold(telescope.clone(), |t, n| t.extended(n));
                Type::Family {
                    binders: binders
                        .iter()
                        .map(|(n, t)| (n.clone(), self.normalize_annotation_in(t, telescope)))
                        .collect(),
                    body: Box::new(self.normalize_annotation_in(body, &inner)),
                }
            }
            // A family argument's domains are the index types at the other arguments, so they
            // take those arguments' variables rather than minting their own for a hole.
            Type::Nominal(decl, args) => {
                debug_assert!(args.len() <= decl.params().len());
                let mut out: Vec<Type> = decl.params().iter().enumerate()
                    .map(|(i, _)| self.normalize_annotation_in(args.get(i).unwrap_or(&Type::Hole), telescope))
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
                input: Box::new(self.normalize_annotation_in(input, telescope)),
                output: Box::new(self.normalize_annotation_in(output, telescope)),
            },
            Type::Record(fs) => Type::Record(
                fs.iter()
                    .map(|(n, t)| (n.clone(), self.normalize_annotation_in(t, telescope)))
                    .collect(),
            ),
            Type::Variant(tags, openness) => Type::Variant(
                tags.iter()
                    .map(|(k, t)| (k.clone(), self.normalize_annotation_in(t, telescope)))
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
                self.normalize_annotation_in(function, telescope),
                *history_kind,
            ),
            // Leaves and existing inference vars pass through unchanged.
            Type::Base(_)
            | Type::UIntRange(_)
            | Type::DataSource(_)
            | Type::ChanDom(..)
            | Type::WitnessRef(_)
            | Type::WitnessProjection(_)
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

impl InferCtx {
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
        let ann_simple = self.normalize_annotation(ann_to_normalize);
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
        self.settle_annotation_edge(failed, &mut mismatch)?;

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
                access_path: None,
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

    /// The inferred contract at a place's storage binding, when that binding is known.
    pub(super) fn feed_contract(&mut self, target: &Name) -> Option<Type> {
        let binding = self.scopes.lookup(target)?;
        binding.scheme.body.as_feed()?;
        Some(binding.scheme.instantiate(&mut self.solver, self.level))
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
            let group = self.parameter_groups.get(origin).unwrap_or(origin);
            let named = crate::ccl::subst::type_free_vars(history);
            let mut parameters = Vec::new();
            let mut reached_group = false;
            for name in scope.iter() {
                debug_assert!(
                    !self.parameter_groups.contains_key(origin)
                        || self.parameter_groups.get(name) == Some(group),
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
        let row = |ctx: &mut Self| Type::data_fun(ctx.fresh(), value.clone());
        let Some((target_scope, crossed)) = self.contribution_crossing(target, channel) else {
            let contribution = row(self);
            return self.require_sub(&contribution, channel, at);
        };
        let keyed = match channel.peel_refinements() {
            Type::Fun {
                binder: crate::ccl::FunBinder::Whole(key),
                domain,
                ..
            } => Some((key.clone(), (**domain).clone())),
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
        let Some((key, key_domain)) = keyed.filter(|_| keyable && places == [self.current_node_id])
        else {
            let contribution = row(self);
            return self.require_contribution(target, &contribution, channel, at);
        };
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
                    } = &loop_sources[x];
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
            let with: Vec<Name> = match self.exit_of(name) {
                ScopeExit::Discharge(definition) => {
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
                    Subst::discharge(name.clone(), Rc::clone(definition))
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
    /// A written clause's path against the type `content` of the cell it starts at, as a
    /// projected write is checked: each field exists, each key has the collection's key type
    /// and names an immutable value, and the last entry may be missing.
    fn check_clause_path(
        &mut self,
        name: &str,
        region: &crate::ccl::place::Footprint,
        content: Type,
        lexical_name: &impl Fn(&Name) -> Result<Name, InferError>,
    ) -> Result<(), LocatedInferError> {
        use crate::ccl::infer::emit::{
            PathAccess, check_projected_container, projected_entry_type, projected_field_type,
        };
        use crate::ccl::place::FootprintStep;
        let mut content = content;
        let at = self.current_node_id;
        for (i, step) in region.path.iter().enumerate() {
            check_projected_container(&content, at)?;
            content = match step {
                FootprintStep::Field(key) => projected_field_type(&content, &name, key, at)?,
                FootprintStep::Index(Some(key)) => {
                    let ty = self.written_key_type(key, lexical_name)?;
                    projected_entry_type(
                        &content,
                        &ty,
                        &name,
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

    /// `sub <: sup`, with `sup` read under `discharge`: an argument against its parameter, the
    /// parameters before it discharged at their arguments ([`Typing::apply`]).
    fn require_sub_discharged(
        &mut self,
        sub: &Type,
        sup: &Type,
        discharge: &Subst,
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
        let result = crate::ccl::infer::solver::constrain::constrain_subtype_discharged_in(
            &mut self.solver,
            sub,
            sup,
            discharge,
            &mut self.cache,
            &scope,
        );
        self.cache
            .report_recorded(&mut self.solver, || EdgeReport::Labeled(at()));
        result.map_err(|e| self.located_failure(e, at))
    }

    /// The error an edge drawn at `at` failing with `e` raises. An ordered loop refusing the
    /// positions that arrived here is refused as a use running the loop: the loop's own source
    /// is checked where the loop is emitted ([`Typing::unordered_loop`]), so positions arriving
    /// at a later edge arrive through a call.
    fn located_failure(
        &mut self,
        e: crate::ccl::infer::solver::ConstrainError,
        at: &dyn Fn() -> String,
    ) -> LocatedInferError {
        let failure = self.cache.take_failure();
        if let crate::ccl::infer::solver::ConstrainError::NoTraitInstance {
            operator, found, ..
        } = &e
        {
            let current = self.current_node_id;
            let found = coalesce_for_error(&mut self.solver, found);
            let detail = positions_detail(&mut self.solver, &found);
            if let Some(refusal) = self.unordered_loop_error(*operator, current, detail, true) {
                return refusal.with_failure(failure);
            }
        }
        let error = map_constrain_err(&mut self.solver, e, &at());
        self.raise(error).with_failure(failure)
    }

    /// Run `f` with each of `names` bound to a part of a function of `kind` minted for it, the
    /// first outermost, each minted under the names before it: a parameter's type may read the
    /// parameters before it ([`Typing::scoped`] for a parameter list). `parts` receives the
    /// parts in order.
    fn scoped_parameters<R>(
        &mut self,
        names: &[Name],
        kind: &crate::ccl::ty::FunKind,
        parts: &mut Vec<Type>,
        f: &mut dyn FnMut(&mut Self) -> R,
    ) -> R {
        match names.split_first() {
            Some((name, names)) => {
                let part = self.fresh_part(kind);
                parts.push(part.clone());
                self.scoped(name, &part, |ctx| {
                    ctx.scoped_parameters(names, kind, parts, f)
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
                | Type::WitnessProjection(_)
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

    fn term_mint(&self) -> crate::ccl::infer::solver::smt::Mint {
        crate::ccl::infer::solver::smt::Mint::Recorded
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
        let ty = match end {
            MethodCallsEnd::Failed => return Vec::new(),
            MethodCallsEnd::Monomorphic => {
                self.pass_method_calls(calls);
                return Vec::new();
            }
            MethodCallsEnd::Generalized(ty) => ty,
        };
        // A selected call's method is instantiated before the definition is generalized.
        let mut errors: Vec<_> = super::emit::instantiate_selected_methods(self)
            .err()
            .into_iter()
            .collect();
        // A call the scheme carries would be selected by each use on its own, which is
        // polymorphism over every type declaring the method. One it does not carry waits with
        // the enclosing definition's calls. Its method's type then flows into a variable of
        // the enclosing level below the call's function variable, which no use copies, so
        // every use's copy of the definition receives it.
        let carried: HashSet<_> = scheme_obligations(&mut self.solver, &ty, self.level)
            .iter()
            .map(|o| o.uid)
            .collect();
        let mut passed = Vec::new();
        for call in calls {
            if !call.obligation.is_waiting() {
                continue;
            }
            if carried.contains(&call.obligation.uid)
                || !call.receiver_reaches_below(&self.solver, self.level)
            {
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

    fn root_cell(&self, name: &Name) -> Option<&crate::ccl::place::RootCell> {
        self.root_cells.get(name)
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

    fn fresh(&mut self) -> Type {
        Type::Infer(InferVar::fresh_in(
            &mut self.solver,
            self.level,
            &self.telescope,
        ))
    }

    fn instantiate(&mut self, scheme: &PolyScheme) -> Type {
        // `Typing::instantiate` is the operator-scheme path: the template's
        // variables stand nowhere, so the instantiation takes this position's
        // telescope. (A let-generalized binding instantiates through
        // `PolyScheme::instantiate_with_params`, at the use site's telescope with the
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

    fn type_annotation_predicates(&mut self, ty: &mut Type) -> Result<(), LocatedInferError> {
        crate::ccl::infer::emit::emit_annotation_predicates(ty, self)
    }

    fn materialize_literal_image(&mut self, predicate: &mut Expr) {
        let scope = SolverScope {
            scopes: &self.scopes,
            opaque_binders: &self.opaque_binders,
            scope_exits: &self.scope_exits,
            facts: &self.facts,
        };
        super::solver::smt::materialize_literal_image(&mut self.solver, predicate, || {
            scope.literal_bindings()
        });
    }

    fn in_written_type<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        self.written_type_predicates += 1;
        self.predicate_root_next = true;
        let r = f(self);
        self.predicate_root_next = false;
        self.written_type_predicates -= 1;
        r
    }

    fn refinement_domain(&self, base: &Type) -> Type {
        fn open(ctx: &InferCtx, ty: &mut Type) {
            if let Type::Param(param) = ty
                && param.opened_at.is_none()
            {
                if let Some((_, opened)) = ctx
                    .opened_params
                    .iter()
                    .rev()
                    .find(|(id, _)| *id == param.id)
                {
                    *ty = opened.clone();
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
        self.assumptions.extend(assumptions.iter().cloned());
        let r = f(self);
        self.assumptions.truncate(depth);
        r
    }

    fn open_poly(
        &mut self,
        poly: &crate::ccl::ty::PolyType,
    ) -> Result<crate::ccl::ty::PolyType, LocatedInferError> {
        // In declaration order: a bound names only the parameters before it, which are
        // open by the time it is typed and normalized.
        let mut failed = None;
        let mut params = Vec::with_capacity(poly.params.len());
        for p in &poly.params {
            // A family parameter's bound on its values is the family over its index types whose
            // every value is the bound, so a hole in it is minted under the binders and may read
            // them (`docs/chl-spec.md`, "Family parameters").
            let stated = match p.kind.family_bound() {
                Some(family) => {
                    let binders: Vec<(Name, Type)> = p
                        .kind
                        .family_domains()
                        .unwrap_or_default()
                        .iter()
                        .map(|d| {
                            let spelling = p.param.spelling.replace("::", "_").to_lowercase();
                            (Name::fresh(format!("__{spelling}_k")), d.clone())
                        })
                        .collect();
                    let names: Vec<Name> = binders.iter().map(|(n, _)| n.clone()).collect();
                    let body = crate::ccl::subst::family_at_names(&mut self.solver, family, &names);
                    Some(Type::family(&mut self.solver, binders, body))
                }
                None => p.bound().cloned(),
            };
            let bound = stated.map(|mut b| {
                if let Err(e) = self.type_annotation_predicates(&mut b) {
                    failed.get_or_insert(e);
                }
                self.normalize_annotation(&b)
            });
            use crate::ccl::ty::{TypeKind, TypeParamKind};
            let kind = match &p.kind {
                TypeParamKind::Type(TypeKind::SubtypesOf(_)) => {
                    TypeKind::SubtypesOf(Box::new(bound.as_ref().unwrap().clone())).into()
                }
                TypeParamKind::Type(TypeKind::LosslessSubtypesOf(_)) => {
                    TypeKind::LosslessSubtypesOf(Box::new(bound.as_ref().unwrap().clone())).into()
                }
                kind => kind.map_children(|ty| self.normalize_annotation(ty)),
            };
            let opened = crate::ccl::ty::TypeParam::opened_family(
                p.param.spelling.clone(),
                self.level,
                bound.clone(),
                p.bound_at,
                p.param.arity,
            )
            .with_clause_except(p.param.clause_except.clone())
            .with_type_kind(kind.type_kind().cloned());
            // A parameter standing for a clause opens to a capability variable holding a capability
            // that names it rigidly, as an opened type parameter stands for itself: the body
            // is checked against what any use passes. Instantiation drops the capability, so a
            // use's copy holds what its arguments bring (`copy_var`).
            if let Some(Type::Nominal(decl, _)) = &bound
                && (*decl == crate::ccl::nominal::effect()
                    || *decl == crate::ccl::nominal::context())
            {
                let of_causes = *decl == crate::ccl::nominal::effect();
                let var = CapabilityVar::fresh(&mut self.solver, self.level, &self.telescope);
                var.set_open_input(&mut self.solver, of_causes);
                var.record(
                    &mut self.solver,
                    LocatedCapability {
                        item: Capability::Param(crate::ccl::capabilities::ClauseParam::whole(
                            Rc::clone(&opened),
                            of_causes,
                        )),
                        at: None,
                        entered: None,
                    },
                );
                // `E <: Effect except RunTransaction`: what each use passes for the
                // parameter holds none of what the bound takes away, and each use's copy of
                // the variable keeps the bound (`copy_var`).
                if !opened.clause_except.is_empty() {
                    let mut set = CapabilitySet::default();
                    let every = Every::of_direction(of_causes)
                        .less(&mut self.solver, opened.clause_except.clone());
                    set.add_every_in(&mut self.solver, every);
                    var.bound_above(
                        &mut self.solver,
                        Upper {
                            set,
                            of_requires: !of_causes,
                            of_causes,
                            forbidden: Default::default(),
                            blame: Blame::Bound(
                                p.bound_at.expect("a bound taking `except` is written"),
                            ),
                        },
                    );
                }
                // Keyed by the opened parameter too, which the opened requirements' associated
                // effect types name.
                self.opened_clause_params.insert(opened.id, Rc::clone(&var));
                self.opened_clause_params.insert(p.param.id, var);
            }
            self.opened_params
                .push((p.param.id, Type::Param(Rc::clone(&opened))));
            params.push(crate::ccl::ty::PolyParam {
                param: opened,
                kind,
                bound_at: p.bound_at,
            });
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
        let requires = poly
            .requires
            .iter()
            .map(|r| {
                let mut r = r.map_types(|t| self.normalize_annotation(t));
                for (_, member) in &mut r.effect_assoc {
                    if let Some(open) = opened.get(&member.param.id) {
                        member.param = Rc::clone(open);
                    }
                }
                Rc::new(r)
            })
            .collect();
        Ok(crate::ccl::ty::PolyType {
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
        let depth = self.opened_params.len() - poly.params.len();
        debug_assert!(
            self.opened_params[depth..]
                .iter()
                .zip(&poly.params)
                .all(|((id, _), p)| *id == p.param.id),
            "`close_poly` closes the innermost open `Poly`"
        );
        let opened: Vec<crate::ccl::ty::TypeParamId> = self.opened_params[depth..]
            .iter()
            .filter_map(|(_, t)| match t {
                Type::Param(p) => Some(p.id),
                _ => None,
            })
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
        self.opened_params.truncate(depth);
        result
    }

    fn require_sub(
        &mut self,
        sub: &Type,
        sup: &Type,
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
        let result = constrain_subtype_in(&mut self.solver, sub, sup, &mut self.cache, &scope);
        self.cache
            .report_recorded(&mut self.solver, || EdgeReport::Labeled(at()));
        result.map_err(|e| self.located_failure(e, at))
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

    fn scoped_mut<R>(&mut self, name: &Name, ty: &Type, f: impl FnOnce(&mut Self) -> R) -> R {
        self.scoped_exiting(name, ty, ScopeExit::Keep, f)
    }

    fn scoped<R>(&mut self, name: &Name, ty: &Type, f: impl FnOnce(&mut Self) -> R) -> R {
        self.scoped_exiting(name, ty, ScopeExit::Join, f)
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
        f: impl FnOnce(&mut Self, &mut Capabilities) -> Result<R, LocatedInferError>,
    ) -> Result<(R, Capabilities), LocatedInferError> {
        let params = binder.parameter_refs();
        let keys: BTreeMap<_, _> = params
            .iter()
            .filter_map(|(name, slot)| {
                Some((
                    crate::ccl::place::FootprintKey::value((*name)?.clone()),
                    Some(crate::ccl::place::FootprintKey::value(slot.clone())),
                ))
            })
            .collect();
        let telescope = with_parameter_references(&self.telescope, &params);
        let var = CapabilityVar::fresh(&mut self.solver, self.level, &telescope);
        let mut capabilities = match recorded {
            Type::Fun { capabilities, .. } => capabilities.clone(),
            _ => Capabilities::none(),
        };
        self.capability_frames.push(CapabilityFrame {
            outer: self.telescope.clone(),
            declares: Declared::default(),
            read_points: Some(crate::ccl::read_points::ReadPoints::new(
                self.current_node_id,
            )),
        });
        let r = f(self, &mut capabilities);
        let frame = self.capability_frames.pop().expect("this body's frame");
        self.last_body_declares = frame.declares;
        let reads = frame.read_points.map(Rc::new);
        let r = r?;
        // A `def`'s clauses, which lowering stamps on the lambda whose body is the `def`'s:
        // what they list is the function's whatever its body does, and a clause under `only`
        // bounds what the body may add (`docs/chl-spec.md`, "Writing requirements and
        // effects").
        if let Repr::Written(written) = capabilities.repr() {
            let written = self.normalize_written(written);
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
                    var.flows_from(
                        &mut self.solver,
                        &param,
                        Filter {
                            of_causes: Some(p.of_causes),
                            except: p.except.clone(),
                            ..Filter::default()
                        },
                    );
                }
            }
            let blame = match written.of_instance {
                Some(crate::ccl::capabilities::Signature::Written) => {
                    Blame::Signature(Some(written.at))
                }
                Some(crate::ccl::capabilities::Signature::Compiler) => Blame::Signature(None),
                None => Blame::Clause(written.at),
            };
            self.bound_written(&var, &written, blame);
        }
        // The function type retains the parameter coordinates of its keys. Its
        // capabilities include those of the body and of the parameter predicates.
        let frame = self
            .node_capabilities
            .last_mut()
            .expect("a lambda's body is emitted inside its frame");
        let (body, predicates) = (frame.body.take(), std::mem::take(&mut frame.predicates));
        let keys = (!keys.is_empty()).then(|| Rc::new(KeyTransport::Parameters(keys)));
        for reached in body.into_iter().chain(predicates) {
            var.flows_from(
                &mut self.solver,
                &reached,
                Filter {
                    keys: keys.clone(),
                    read_points: reads.clone(),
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
            if let Type::Fun { capabilities, .. } = part.peel_refinements() {
                match capabilities.repr() {
                    Repr::Var(v) => var.flows_from(&mut self.solver, v, Filter::default()),
                    Repr::Known(_) => {
                        for capability in
                            Capabilities::capabilities_of(&mut self.solver, capabilities)
                        {
                            var.record(&mut self.solver, capability);
                        }
                    }
                    Repr::Written(_) => unreachable!(
                        "a part's written clauses are normalized before its composition is typed"
                    ),
                    Repr::Children(_) => {
                        unreachable!("a union of a node's children's capabilities is in no type")
                    }
                }
            }
        }
        self.settle_by_kind(&var, recorded.fun_kind());
        Capabilities::var(var)
    }

    fn note_definition(&mut self, ty: &Type, written: Option<&Type>, definition: &Expr) {
        // The `def`'s clauses ride the lambda whose body is its body, the innermost of the
        // chain its parameters make.
        let mut node = definition;
        let mut clauses = None;
        while let TypedExprNode::Lambda { body, .. } = &node.node {
            if let Some(Type::Fun { capabilities, .. }) = &node.user_annotation
                && let Repr::Written(w) = capabilities.repr()
                && w.of_def
            {
                clauses = Some(w.clone());
                break;
            }
            node = body;
        }
        let Some(clauses) = clauses.filter(|w| !w.open_requires) else {
            return;
        };
        self.bounded_requires.push(BoundedRequires {
            ty: ty.clone(),
            level: self.level,
            written: match written {
                Some(Type::Poly(poly)) => poly.requires.clone(),
                _ => Vec::new(),
            },
            at: clauses.at,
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

    fn note_handed_out(&mut self, target: &crate::ccl::place::Footprint, ty: &Type, appends: bool) {
        let (target, outlived_by) = if let Some(name) = target.binding() {
            let Some(binder) = self.places.get(name) else {
                return;
            };
            (name.to_string(), binder.outlived_by.clone())
        } else {
            // A reference addresses run-owned storage, whatever site or key it names.
            (target.to_string(), self.capability_frames[0].outer.clone())
        };
        self.handed_out.push(HandedOut {
            target,
            ty: ty.clone(),
            outlived_by,
            appends,
            node: self.current_node_id,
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

    fn check_written(
        &mut self,
        capabilities: &mut Capabilities,
        signature: &crate::ccl::FunBinder,
    ) -> Result<(), LocatedInferError> {
        let Repr::Written(written) = capabilities.repr() else {
            return Ok(());
        };
        let mut items: Vec<Capability> = written.items().collect();
        items.reverse();
        use crate::ccl::place::FootprintRoot;
        let references = signature.parameter_refs();
        let lexical_name = |name: &Name| -> Result<Name, InferError> {
            if name.pi_bound_index() == Some(0) {
                references
                    .iter()
                    .find_map(|(n, reference)| (reference == name).then_some(*n).flatten().cloned())
                    .ok_or_else(|| {
                        InferError::Unsupported(
                            "a written capability key names no parameter".into(),
                        )
                    })
            } else {
                Ok(name.clone())
            }
        };
        let mut resolved = Vec::new();
        while let Some(item) = items.pop() {
            match &item {
                Capability::Every(top) => items.extend(top.except.iter().rev().cloned()),
                Capability::Param(param) => items.extend(param.except.iter().rev().cloned()),
                _ => {}
            }
            if let Capability::Requires(requirement) = &item
                && let Some(realm) = requirement.transaction_realm()
            {
                let realm = self.normalize_annotation(realm);
                // A clause's realm may be a type parameter, which a failed obligation reports as
                // "No requirement states that `R` is Realm, which a `Transaction(R)` clause needs".
                let at = || format!("a `Transaction({realm})` clause");
                self.require_realm_marker(&realm, self.current_node_id, &at)?;
            }
            if let Capability::Causes(Effect::Raise(raised)) = &item
                && crate::ccl::capabilities::uncompiled_exception_part(&raised.ty).is_some()
            {
                return Err(self.raise(InferError::ExceptionHoldsAFunction {
                    ty: crate::ccl::chl_print::chl_type(&raised.ty),
                }));
            }
            let region = item.footprint();
            let (name, content) = if let Some(region) = region
                && let FootprintRoot::Cell {
                    binding: None, key, ..
                } = &region.root
            {
                let Some(key) = key else {
                    return Err(self.raise(InferError::Unsupported(
                        "a written reference capability must name a reference value".into(),
                    )));
                };
                let ty = self.written_reference_key_type(key, &lexical_name)?;
                let (value, _, addresses) =
                    self.written_reference_parts(&ty, key, &lexical_name)?;
                let addresses = if written.of_def {
                    addresses
                } else {
                    // A written annotation still carries its source types until normalization.
                    self.shared_holes
                        .borrow()
                        .iter()
                        .find_map(|(id, ty)| (ty == &addresses).then_some(Type::SharedHole(*id)))
                        .unwrap_or(addresses)
                };
                let mut typed = region.clone();
                typed.root = FootprintRoot::Cell {
                    binding: None,
                    addresses: Box::new(addresses),
                    key: Some(key.clone()),
                };
                resolved.push((region.clone(), typed));
                (key.to_string(), value)
            } else {
                let Some(name) = item.variable() else {
                    continue;
                };
                let binder = self.places.get(name);
                let fits = match &item {
                    Capability::Causes(Effect::Append(_)) => {
                        binder.is_some_and(|b| b.feed && !b.sink)
                    }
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
                        at: written.at,
                    }));
                }
                if let Some(region) = region
                    && let Some(site) = self.root_cell(name).and_then(|cell| cell.site.as_ref())
                {
                    resolved.push((region.clone(), region.at_cell_site(site)));
                }
                if !region.is_some_and(|p| !p.path.is_empty()) {
                    continue;
                }
                let ty = self.instantiate_binding(name)?;
                let content = ty
                    .as_place()
                    .expect("a checked clause has a place root")
                    .value
                    .clone();
                (name.to_string(), content)
            };
            if let Some(region) = region {
                self.check_clause_path(&name, region, content, &lexical_name)
                    .map_err(|mut located| {
                        located.error = InferError::WrittenClause {
                            error: Box::new(located.error),
                            at: written.at,
                        };
                        located
                    })?;
            }
        }
        if !resolved.is_empty() {
            *capabilities = capabilities.map_regions(&|region, _| {
                vec![
                    resolved
                        .iter()
                        .find(|(from, _)| from == region)
                        .map(|(_, to)| to)
                        .unwrap_or(region)
                        .clone(),
                ]
            });
        }
        Ok(())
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
        // (`src/ccl/design/mutability.md`, "Types that require a transaction").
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

    fn record_reference_read(&mut self, region: crate::ccl::place::Footprint, realm: &Type) {
        self.record_capability(Capability::Requires(Requirement::transaction_in(realm)));
        // The reference's key is the path it was read from, which only its binder's scope
        // knows; the selection may be demanded after that scope ends, as when the read is the
        // body's result.
        let mut region = region;
        if let crate::ccl::place::FootprintRoot::Cell { key: Some(key), .. } = &mut region.root
            && let Some(path) = key.mapped(&mut |name| Some(self.reference_access_key(name)))
        {
            *key = path;
        }
        if self.written_type_predicates == 0 {
            let var = self.node_own_capability_var();
            self.selection = Some(super::selection::Selection::of_reference(var, region));
        }
    }

    fn record_cell_write(&mut self, region: crate::ccl::place::Footprint, value: Option<&Expr>) {
        if self.read_points().is_none() {
            return;
        }
        // A mutable variable's own write changes no cell a reference names.
        let item = self.of_family(Capability::Causes(Effect::Write(region)));
        if !matches!(item, Capability::Causes(Effect::WriteCell(_))) {
            return;
        }
        let Some(region) = self.capability(item).item.footprint().cloned() else {
            return;
        };
        let value = value
            .and_then(crate::ccl::place::FootprintKey::of)
            .and_then(|key| key.mapped(&mut |name| Some(self.reference_access_key(name))));
        if let Some(reads) = self.read_points() {
            reads.write(region, value);
        }
    }

    fn branching(&mut self) -> u32 {
        self.read_points()
            .map_or(0, crate::ccl::read_points::ReadPoints::case)
    }

    fn in_arm<R>(&mut self, case: u32, arm: usize, f: impl FnOnce(&mut Self) -> R) -> R {
        let arm = u32::try_from(arm).expect("a case's arms fit a u32");
        if let Some(reads) = self.read_points() {
            reads.enter_arm(case, arm);
        }
        let r = f(self);
        if let Some(reads) = self.read_points() {
            reads.leave();
        }
        r
    }

    fn take_selection_from(&mut self, operand: NodeId) {
        Selecting::take_selection(self, operand);
    }

    fn taken_selection(&mut self) -> Option<super::selection::Selection> {
        Selecting::selection_taken(self)
    }

    fn payload_selection(
        &mut self,
        scrutinee: Option<super::selection::Selection>,
        branches: &[crate::ccl::Branch],
    ) -> Option<super::selection::Selection> {
        Selecting::match_payload(self, scrutinee, branches)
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
        let expression = match self.marks.get(&node) {
            Some(crate::ccl::lower::Mark::ExpressionStatement) => true,
            Some(crate::ccl::lower::Mark::LoopStatement) => false,
            _ => return f(self),
        };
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
            judged: true,
            catches: None,
        });
        let r = f(self);
        self.leave_node_capabilities();
        let enclosing = self.enclosing_judged();
        self.capability_statements.push(JudgedStatement {
            node,
            var,
            enclosing,
            expression,
        });
        r
    }

    fn loop_body<R>(
        &mut self,
        node: NodeId,
        declared: &HashSet<Name>,
        f: impl FnOnce(&mut Self) -> R,
    ) -> (R, bool) {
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
            judged: false,
            catches: None,
        });
        if let Some(reads) = self.read_points() {
            reads.enter_loop();
        }
        let r = f(self);
        if let Some(reads) = self.read_points() {
            reads.leave();
        }
        self.leave_node_capabilities();
        let ordered = iterations_interact(&mut self.solver, &var, declared);
        self.effect_loops.push(EffectLoop {
            node,
            var,
            declared: declared.clone(),
            ordered,
        });
        (r, ordered)
    }

    fn note_data_loop(&mut self, node: NodeId, ty: &Type) {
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

    fn note_loop_order(&mut self, node: NodeId, source: NodeId, iter: &Type, positions: &Type) {
        let body = self
            .effect_loops
            .iter()
            .find(|l| l.node == node)
            .expect("a loop's effects are recorded before its requirement");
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
        let requirement = Requirement::orderable_if_required_by(
            &mut self.solver,
            positions.clone(),
            Capabilities::var(guard),
            node,
            source,
            Some(iter.clone()),
            self.assumptions.clone(),
        );
        let ordered = body.ordered;
        if ordered {
            requirement
                .ordering()
                .unwrap()
                .decide(&mut self.solver, true);
        }
        self.record_capability(Capability::Requires(requirement));
        if !ordered {
            return;
        }
        self.ordered_loops.push(OrderedLoop {
            node,
            source,
            iter: iter.clone(),
            positions: positions.clone(),
        });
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
        self.unordered_loop_error(node, source, detail, false)
    }

    fn raise_type(&mut self, _recorded: &Type) -> Type {
        self.fresh()
    }

    fn record_raise(&mut self, site: NodeId, ty: &Type) {
        self.effect_raises.push((site, ty.clone()));
        self.record_capability(Capability::Causes(Effect::Raise(
            crate::ccl::capabilities::Raised::at(site, ty.clone()),
        )));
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
            judged: false,
            catches: Some(catch),
        });
        let r = f(self);
        self.leave_node_capabilities();
        self.capability_tries.push(TryFrame {
            var,
            clauses: catches.to_vec(),
            node,
        });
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

    fn active_transaction_realm(&self) -> Option<&Type> {
        for frame in self.node_capabilities.iter().rev() {
            match &frame.inflow {
                Inflow::DischargesTransaction(requirement) => {
                    return requirement.transaction_realm();
                }
                Inflow::Closed => return None,
                _ => {}
            }
        }
        None
    }

    fn transaction_body<R>(&mut self, domain: &Type, f: impl FnOnce(&mut Self) -> R) -> R {
        // The body collects on a variable of its own, which no commit may reach, directly or
        // through a call: transactions do not nest (`docs/chl-spec.md`, "8.2 Transactions:
        // `with begin():`"). The bound is copied with the variable at each instantiation, so
        // a call through a polymorphic definition's parameter is checked at each use. The
        // `Begin` node lets it in less `Transaction`, which it supplies ([`Inflow`]).
        let node = self.current_node_id;
        let var = CapabilityVar::fresh(&mut self.solver, self.level, &self.telescope);
        var.bound_above(
            &mut self.solver,
            Upper {
                set: CapabilitySet::default(),
                of_requires: false,
                of_causes: false,
                forbidden: [Effect::RunTransaction].into_iter().collect(),
                blame: Blame::NestedTransaction {
                    block: node,
                    used_at: None,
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
            judged: true,
            catches: None,
        });
        if let Some(reads) = self.read_points() {
            reads.enter_transaction();
        }
        let r = f(self);
        if let Some(reads) = self.read_points() {
            reads.leave();
        }
        let var = self
            .node_capabilities
            .last()
            .expect("the body's entry")
            .vars
            .var()
            .map(Rc::clone)
            .expect("a block's body holds its variable from the start");
        self.leave_node_capabilities();
        let enclosing = self.enclosing_judged();
        self.capability_transactions.push(TransactionBody {
            node,
            var,
            domain: domain.clone(),
            discarded: false,
            enclosing,
        });
        r
    }

    fn discarded_block(&mut self, node: NodeId) {
        // The block's own record is the last one at its node: a block nests no other.
        if let Some(body) = self
            .capability_transactions
            .iter_mut()
            .rev()
            .find(|body| body.node == node)
        {
            body.discarded = true;
        }
    }

    fn scoped_parameter<R>(
        &mut self,
        parameter: &TypedBinding,
        group: &Name,
        ty: &Type,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        self.parameter_groups
            .insert(parameter.name.clone(), group.clone());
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
        self.scoped(&parameter.name, ty, f)
    }

    fn in_let_rhs<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        // Mint RHS-local variables one level deeper than the defining scope,
        // so generalization at the binding site (the outer level) quantifies
        // exactly those variables. Restore the level on the way out.
        self.level += 1;
        let r = f(self);
        self.level -= 1;
        r
    }

    fn definition_alone_error(&mut self, name: &Name) -> Option<LocatedInferError> {
        let binding = self.scopes.lookup(name)?;
        if !binding.generalized {
            return None;
        }
        let err =
            crate::ccl::infer::solve::resolve_var_type(&mut self.solver, &binding.scheme.body)
                .err()?;
        Some(LocatedInferError::new(
            crate::ccl::infer::map_coalesce_err(err, name.base()),
            binding.defined_at,
        ))
    }

    fn is_generalizable(&mut self, def: &Expr) -> bool {
        should_generalize(&mut self.solver, def, self.level, |name| {
            self.scopes.lookup(name).is_some_and(|b| b.generalized)
        })
    }

    fn note_scheme(&mut self, name: &Name, ty: &Type) {
        if self.reported.contains(name) {
            self.schemes_noted
                .push((name.clone(), ty.clone(), self.level));
        }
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
            LoopSource {
                position_binder: position_binder.clone(),
                source: source.clone_preserving_ids(),
                position: position.clone(),
                item: item.clone(),
            },
        );
    }

    fn in_transaction<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        self.open_transactions
            .push(self.telescope.iter().next().cloned());
        let r = f(self);
        self.open_transactions.pop();
        r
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
        let lifted = self.fresh();
        let Type::Infer(v) = &lifted else {
            unreachable!("fresh() yields a Type::Infer var");
        };
        let read_body = self.read_value_type(&body_ty);
        let discharge = Subst::discharge(name.clone(), definition);
        if read_body != body_ty {
            let read_lifted = self.fresh();
            let Type::Infer(read_variable) = &read_lifted else {
                unreachable!()
            };
            let bound = Bound::with_subst(&mut self.solver, read_body, discharge.clone());
            enforce_bound_scope(&mut self.solver, read_variable, "lower", &bound);
            read_variable
                .bounds_mut(&mut self.solver)
                .lower_mut()
                .push(bound);
            self.place_reads.insert(v.uid, read_lifted);
        }
        let bound = Bound::with_subst(&mut self.solver, body_ty, discharge);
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
            }
        };
        self.reconcile_annotation(inferred, ann, mismatch)
    }

    fn bind_poly_annotation(
        &mut self,
        inferred: &Type,
        declared: &Type,
        annotation: &Type,
    ) -> Result<Type, LocatedInferError> {
        // Called at the right-hand side's level, one above the binding's, which is
        // where every variable the right-hand side minted sits.
        let level = self.level - 1;
        let mismatch = |solver: &mut Solver| match poly_for_display(solver, inferred, level) {
            Some(mut shown) => InferError::PolyAnnotationMismatch {
                inferred: Box::new({
                    shown.map_types(&mut |t| super::resolve_predicate_types(solver, t));
                    shown
                }),
                annotation: Box::new(annotation.clone()),
            },
            None => InferError::AnnotationMismatch {
                annotation: Box::new(annotation.clone()),
                inferred: Box::new(coalesce_for_error(solver, inferred)),
            },
        };
        self.reconcile_annotation(inferred, declared, mismatch)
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
        // The parts of whatever function `t` is, a sum's included: under the binders of the
        // demand's kind, which the edge relates to `t`'s.
        let kind =
            crate::ccl::ty::FunKind::fresh_var(&mut self.solver, self.level, &self.telescope);
        let d = self.fresh_part(&kind);
        let c = self.fresh_part(&kind);
        // Destructuring is kind-agnostic: `Data` and `Compute` are incomparable, so the
        // demand's kind stays a fresh variable that `t`'s own kind pins through
        // `require_sub`. Stamping the demand `Compute` would make "what is this function's
        // domain?" reject every collection.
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

    fn as_function_at(
        &mut self,
        t: &Type,
        binder: &Name,
        at: &dyn Fn() -> String,
    ) -> Result<(Type, Type), LocatedInferError> {
        // A named demand, as `apply`'s: the codomain edge relates `t`'s binder to `binder`,
        // and the codomain is minted where `binder` is in scope.
        let kind =
            crate::ccl::ty::FunKind::fresh_var(&mut self.solver, self.level, &self.telescope);
        let d = self.fresh_part(&kind);
        let c = self.scoped(binder, &d, |ctx| ctx.fresh_part(&kind));
        let shape =
            Type::pi_kinded_in(&mut self.solver, binder.clone(), d.clone(), c.clone(), kind);
        self.require_sub(t, &shape, at)?;
        Ok((d, c))
    }

    fn as_data_function_at(
        &mut self,
        t: &Type,
        binder: &Name,
        at: &dyn Fn() -> String,
    ) -> Result<(Type, Type), LocatedInferError> {
        let kind =
            crate::ccl::ty::FunKind::fresh_data_at(&mut self.solver, self.level, &self.telescope);
        let d = self.fresh_part(&kind);
        let c = self.scoped(binder, &d, |ctx| ctx.fresh_part(&kind));
        let shape =
            Type::pi_kinded_in(&mut self.solver, binder.clone(), d.clone(), c.clone(), kind);
        self.require_sub(t, &shape, at)?;
        Ok((d, c))
    }

    fn provide_function(
        &mut self,
        t: &Type,
        at: &dyn Fn() -> String,
    ) -> Result<(Type, Type), LocatedInferError> {
        let d = self.fresh();
        let c = self.fresh();
        // One-way `domain ⇒ codomain <: t`: the node supplies the function
        // shape as a lower bound on its own seed; nothing flows back into
        // `d`/`c` from `t`'s other bounds. Concretely `Compute`, unlike
        // `as_function`'s demand: the node *providing* a shape here is a `Proj`,
        // and a projection is a compute function.
        //
        // A dependent node type's binder rides the shape: the codomain it supplies reads the
        // binder, and an unnamed function would leave that reference with nothing to bind it.
        let shape = match t.peel_refinements() {
            Type::Fun {
                binder: crate::ccl::FunBinder::Whole(b),
                ..
            } => Type::pi_in(&mut self.solver, b.clone(), d.clone(), c.clone()),
            _ => fun(d.clone(), c.clone()),
        };
        self.require_sub(&shape, t, at)?;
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
        // Expect a *named* Pi `(x: d) ⇒ result`, so the codomain edge derives the
        // binder correspondence when `fn_ty`'s real Pi flows in (constrain's
        // Fun/Fun arm). The shape edge is one-way (`fn_ty <: (x: d) ⇒ result`),
        // matching `constrain_argument`'s one-way rule — the contravariant
        // domain a morphism loses under one-way edges is recovered structurally
        // at coalesce (see `Typing::constrain_argument`); only the expected
        // shape gained a binder.        //
        // No binder reuse: bounds are stored in their native two-sided form
        // (see `Bound`), so the discharge `[x ↦ arg]` composes through the
        // correspondence and reaches the predicate at *every* polarity and in
        // *every* constraint order — including the opaque/higher-order case
        // where `fn_ty` is still a variable here and its concrete Pi arrives
        // only later (design O3). The fresh binder also keeps the §3.6
        // global-freshness discipline (reusing a function's own binder as the
        // expected binder would violate it).
        // **The demand adopts the kind the node declared**, where there is one. Minting a
        // second variable describes one consumption twice; see [`Typing::apply`].
        let demand_kind = match kind {
            Some(k @ crate::ccl::ty::FunKind::Var(_)) => k.clone(),
            _ => crate::ccl::ty::FunKind::fresh_var(&mut self.solver, self.level, &self.telescope),
        };
        // A call of one argument expects a function of one parameter, its binder the whole
        // input; an argument list expects a parameter list as long, each parameter named
        // ([`crate::ccl::ty::FunBinder::Parameters`]), which no function of one parameter is.
        let (expected, result, discharge, parameters) = match list {
            None => {
                // The argument goes into the result's predicates in the spelling predicates are
                // compared in (`ccl_utils::predicate_term`).
                let passed = crate::ccl::ccl_utils::predicate_term(&mut self.solver, argument);
                let x = Name::solver_arg(passed_variable(&passed));
                // Parts of the function applied, a sum's included.
                let d = self.fresh_part(&demand_kind);
                // The codomain stands under the binder, so it is minted where the binder is in
                // scope.
                let result = self.scoped(&x, &d, |ctx| ctx.fresh_part(&demand_kind));
                let expected =
                    Type::pi_kinded_in(&mut self.solver, x.clone(), d, result.clone(), demand_kind);
                let discharge = Subst::discharge(&x, passed);
                (expected, result, discharge, None)
            }
            Some(n) => {
                let passed = crate::ccl::ccl_utils::predicate_term(&mut self.solver, argument);
                let arguments: Vec<Expr> = (0..n).map(|j| list_component(&passed, j)).collect();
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
                let result = self.scoped_parameters(&names, &demand_kind, &mut parts, &mut |ctx| {
                    ctx.fresh_part(&demand_kind)
                });
                let domain = if n == 0 {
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
                let env = names.into_iter().zip(arguments).collect();
                // The discharge's terms are copies of the call's arguments, minted for it.
                let _mint = crate::ccl::provenance::enter(
                    argument.node_id(),
                    "infer.argument_list_discharge",
                    crate::ccl::provenance::Nature::Machinery,
                );
                (
                    expected,
                    result,
                    Subst::discharging(&env, crate::ccl::Ids::Fresh),
                    Some(parts),
                )
            }
        };
        let Type::Fun { binder, .. } = &expected else {
            unreachable!("a call demands a function")
        };
        let capabilities = self.call_capabilities(binder, &discharge);
        if let Type::Infer(_) = fn_ty.peel_refinements()
            && let Repr::Var(call) = capabilities.repr()
        {
            let open = !receives_a_value(&mut self.solver, fn_ty)
                && !kind.is_some_and(|k| k.resolved_in(&self.solver).is_data());
            call.set_open_input(&mut self.solver, open);
        }
        let expected = expected.with_capabilities(capabilities);
        self.require_sub(fn_ty, &expected, at)?;
        match &parameters {
            None => self.constrain_argument(arg_ty, &expected, at)?,
            // A parameter list none of whose types reads an earlier parameter takes its
            // arguments whole: there is nothing to discharge.
            Some(_) if !reads_earlier_parameters(fn_ty) => {
                self.constrain_argument(arg_ty, &expected, at)?
            }
            // **Each argument meets its own parameter, the earlier parameters discharged at the
            // earlier arguments**, as the result is: `f(𝑥, 𝑦)` of `(𝑎: A, 𝑏: B(𝑎)) ⇒ C(𝑎, 𝑏)`
            // takes `𝑦` at `B(𝑥)`, whatever `𝑥`'s type has resolved to by now. Meeting the
            // argument tuple's type instead would read `𝑎` as any value of `𝑥`'s type.
            Some(parts) => {
                let arguments: &[Type] = match arg_ty.peel_refinements() {
                    Type::Tuple(ts) if ts.len() == parts.len() => ts,
                    Type::Base(crate::ccl::BaseType::Unit) if parts.is_empty() => &[],
                    other => unreachable!(
                        "a call's argument list is the tuple of its {} arguments, got {other}",
                        parts.len()
                    ),
                };
                for (argument, part) in arguments.iter().zip(parts) {
                    self.require_sub_discharged(argument, part, &discharge, at)?;
                }
            }
        }
        // The application's type is `result` with the binder discharged to the
        // argument. The discharge rides a fresh var's lower edge and fires at
        // coalesce, composing with the correspondence rename `[k ↦ x]` to the
        // effective `[k ↦ argument]` (design §5.2). For a non-dependent codomain
        // `result` does not mention `x`, so the discharge is vacuous.
        let applied = self.fresh();
        // `fresh()` always yields an `Infer` var; the discharge *must* be
        // recorded on its edge or the dependent application silently loses its
        // substitution, so state the invariant rather than guarding it away.
        let Type::Infer(v) = &applied else {
            unreachable!("fresh() yields a Type::Infer var");
        };
        let bound = Bound::with_subst(&mut self.solver, result, discharge);
        enforce_bound_scope(&mut self.solver, v, "lower", &bound);
        v.bounds_mut(&mut self.solver).lower_mut().push(bound);
        Ok(applied)
    }

    fn lookup_operand_term(&mut self, operand: &Expr, ty: &Type) -> Expr {
        // The ANF operands name terms inside the lookup, whereas its answer can
        // flow into a collection element, whose join stands outside those
        // binders. Transport the operand through their recorded transparent
        // discharges, not through a read of any type bounds.
        let mut term =
            crate::ccl::ccl_utils::predicate_term(&mut self.solver, operand).with_ty(ty.clone());
        for name in self.telescope.iter() {
            if !name.is_anf_temp() || !crate::ccl::ccl_utils::is_free(name, &term) {
                continue;
            }
            if let Some(ScopeExit::Discharge(discharged)) =
                self.scope_exits.get(name).and_then(|e| e.last())
            {
                let subst = Subst::discharge(name.clone(), discharged.clone())
                    .copying(crate::ccl::Ids::Kept);
                let ty = subst.apply_type_in(&mut self.solver, &term.ty);
                term = subst.apply_expr_in(&mut self.solver, &term).with_ty(ty);
            }
        }
        term.duplicate()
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
                let passed = crate::ccl::ccl_utils::predicate_term(&mut self.solver, key);
                let result = self.fresh();
                let Type::Infer(v) = &result else {
                    unreachable!("fresh() yields an inference variable");
                };
                let bound = Bound::with_subst(
                    &mut self.solver,
                    codomain.clone(),
                    Subst::discharge(binder, passed),
                );
                enforce_bound_scope(&mut self.solver, v, "lower", &bound);
                v.bounds_mut(&mut self.solver).lower_mut().push(bound);
                result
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

/// Whether `fn_ty` is a function of a parameter list some of whose types read an earlier
/// parameter, `(a: A, b: B(a)) => C`, which its arguments meet one by one, each at its parameter
/// with the earlier ones at their arguments. A function known only once inference solves it
/// states none yet.
fn reads_earlier_parameters(fn_ty: &Type) -> bool {
    let function = match fn_ty.peel_refinements() {
        Type::Poly(poly) => &poly.body,
        other => other,
    };
    let Type::Fun { binder, domain, .. } = function.peel_refinements() else {
        return false;
    };
    let (Some(_), Type::DepTuple(components)) =
        (binder.parameter_count(), domain.peel_refinements())
    else {
        return false;
    };
    components.iter().enumerate().any(|(k, (_, t))| {
        let earlier: Vec<_> = components[..k]
            .iter()
            .filter_map(|(name, _)| name.as_ref())
            .collect();
        // A live capability variable may still acquire requirements in its telescope.
        // It keeps those names until the type settles, unlike a closed written key.
        let capability_depends = t.holds_type(&|ty| {
            matches!(ty, Type::Fun { capabilities, .. }
                if matches!(capabilities.repr(), Repr::Var(v)
                    if earlier.iter().any(|name| v.telescope().contains(name))))
        });
        capability_depends
            || crate::ccl::subst::references_binder_within(t, k as u32)
            || crate::ccl::subst::type_free_vars(t)
                .iter()
                .any(|v| earlier.contains(&v))
    })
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

    /// A function type whose domain and codomain are concrete still generalizes when its
    /// capability variable stands above the binding level: one rule reads every solver variable
    /// a type holds, a capability variable as a type variable.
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
