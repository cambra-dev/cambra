//! The state of one typing run: what each variable has recorded, and the run's other facts.
//!
//! A variable is a handle carrying only what is fixed when it is minted: its identity, its
//! scope, its kind's handle. Everything a run learns about it lives in the [`Solver`] the run
//! owns, reached through the handle. Reading takes `&Solver`, writing `&mut Solver`, and
//! dropping the solver releases every fact at once: no variable holds another, so a bound
//! cycle is a cycle of handles inside the solver's tables rather than of `Rc`s.
//!
//! A handle the solver did not mint is **foreign**: a variable lowering minted before any run,
//! or one a finished run left in the tree. It reads as freshly minted until this run records
//! on it, and what this run records stays with this run. See
//! `src/ccl/design/type-inference.md`, "3.2 The solver: who owns inference variables".

use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::ccl::Type;
use crate::ccl::capabilities::{
    Capabilities, CapabilityRun, CapabilityState, CapabilityVar, OrderableIfRequiredBy,
    OrderingIdentity, OrderingState,
};
use crate::ccl::infer::solver::var::{Recorded, Solved, SolverVar, VarState, VarTable};
use crate::ccl::infer_var::{InferBounds, InferState, InferVar, InferVarId, SuspendedMemberships};
use crate::ccl::provenance::NodeId;
use crate::ccl::ty::{FunKind, FunKindState, FunKindVar, RenderCtx, TypeParam, TypeParamId};

/// Identity of a [`Solver`], so a handle can tell the solver that minted it from any other.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct SolverId(u64);

/// Never wraps in practice: a process that made one solver per nanosecond would take 584 years.
/// A wrapped counter would let a new solver read a finished run's handles as its own.
static SOLVER_COUNTER: AtomicU64 = AtomicU64::new(0);

/// Inference variables allocated by one operation, including variables its substitutions mint.
#[derive(Clone, Default)]
pub(crate) struct InferenceAllocations(Rc<std::cell::RefCell<HashSet<InferVarId>>>);

impl InferenceAllocations {
    pub(crate) fn contains(&self, variable: &InferVar) -> bool {
        self.0.borrow().contains(&variable.uid)
    }

    fn record(&self, variable: InferVarId) {
        self.0.borrow_mut().insert(variable);
    }
}

/// How many facts a run has recorded, counted by what holds them: each kind of state some
/// cached answer reads, and the run's own record of capabilities ([`CapabilityRun`]).
///
/// Every write to such state goes through an accessor on [`Solver`] that moves its count: a
/// solver variable's [`Solver::var_state_mut`], through its sort's [`Recorded::note_write`],
/// [`Solver::kind_classes_mut`] for kind agreement and binder names, and
/// [`Solver::capability_run_mut`]. A cached answer
/// records the counts of everything it reads ([`Solver::capability_revision`]) and is reused only while they stand, so no write it reads
/// can outlive it, while a write to state it does not read leaves it standing. Caches live
/// apart from the facts ([`Stamped`]), since storing an answer records nothing.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub(crate) struct Revisions {
    infer: u64,
    funkind: u64,
    funkind_names: u64,
    capability: u64,
    ordering: u64,
    capability_run: u64,
}

/// A cached answer, and the revision it was computed at ([`Revisions`]): the answer while the
/// solver is still at that revision. A cell read through `&Solver`, since storing an answer
/// records nothing. A caller takes the revision before it reads anything, and stores the
/// answer at that revision, so an answer whose computation recorded a fact is not served.
pub(crate) struct Stamped<R, T>(std::cell::RefCell<Option<(R, T)>>);

/// A cache prints as nothing: what it holds is not part of the value that holds it.
impl<R, T> std::fmt::Debug for Stamped<R, T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Stamped")
    }
}

impl<R, T> Default for Stamped<R, T> {
    fn default() -> Self {
        Stamped(std::cell::RefCell::new(None))
    }
}

impl<R: PartialEq, T: Clone> Stamped<R, T> {
    /// The answer cached at `at`, if it is still the one cached.
    pub(crate) fn at(&self, at: &R) -> Option<T> {
        match &*self.0.borrow() {
            Some((r, answer)) if r == at => Some(answer.clone()),
            _ => None,
        }
    }

    /// Cache `answer`, computed at `at`.
    pub(crate) fn store(&self, at: R, answer: T) {
        *self.0.borrow_mut() = Some((at, answer));
    }
}

/// The counts a capability variable's resolution reads at ([`Solver::capability_revision`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct CapabilityRevision {
    infer: u64,
    capability: u64,
    ordering: u64,
    funkind: u64,
    capability_run: u64,
}

/// Where a variable's state lives: the solver that minted it and its slot in that solver's
/// table. `None` on a handle minted outside every solver.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Home {
    pub(crate) solver: SolverId,
    pub(crate) slot: u32,
}

/// A variable handle whose recorded state a [`Table`] holds.
pub(crate) trait Handle {
    /// The handle's globally unique identity, the key of its state when this solver did not
    /// mint it.
    fn key(&self) -> u32;
    /// The solver slot holding its state, where a solver minted it.
    fn home(&self) -> Option<Home>;
}

/// The state of one kind of variable: a slot per handle this solver minted, and an entry per
/// foreign handle this run recorded on.
pub(crate) struct Table<H, S> {
    handles: Vec<Rc<H>>,
    owned: Vec<S>,
    foreign: HashMap<u32, S>,
    /// What a foreign handle nothing recorded on reads as.
    unrecorded: S,
}

impl<H: Handle, S: Default> Default for Table<H, S> {
    fn default() -> Self {
        Table {
            handles: Vec::new(),
            owned: Vec::new(),
            foreign: HashMap::new(),
            unrecorded: S::default(),
        }
    }
}

impl<H: Handle, S: Default> Table<H, S> {
    pub(crate) fn next_home(&self, solver: SolverId) -> Home {
        Home {
            solver,
            slot: u32::try_from(self.owned.len()).expect("fewer than 2^32 variables per run"),
        }
    }

    pub(crate) fn adopt(&mut self, solver: SolverId, handle: &Rc<H>, state: S) {
        debug_assert_eq!(handle.home(), Some(self.next_home(solver)));
        self.handles.push(Rc::clone(handle));
        self.owned.push(state);
    }

    fn get(&self, solver: SolverId, handle: &H) -> &S {
        match handle.home() {
            Some(home) if home.solver == solver => &self.owned[home.slot as usize],
            _ => self.foreign.get(&handle.key()).unwrap_or(&self.unrecorded),
        }
    }

    fn get_mut(&mut self, solver: SolverId, handle: &H) -> &mut S {
        match handle.home() {
            Some(home) if home.solver == solver => &mut self.owned[home.slot as usize],
            _ => self.foreign.entry(handle.key()).or_default(),
        }
    }

    /// Where `handle`'s state is held.
    fn slot(&self, solver: SolverId, handle: &H) -> Slot {
        match handle.home() {
            Some(home) if home.solver == solver => Slot::Owned(home.slot),
            _ => Slot::Foreign(handle.key()),
        }
    }

    fn at_slot_mut(&mut self, slot: Slot) -> &mut S {
        match slot {
            Slot::Owned(slot) => &mut self.owned[slot as usize],
            Slot::Foreign(key) => self.foreign.entry(key).or_default(),
        }
    }
}

/// Where a [`Table`] holds a handle's state: an owned slot, or a foreign handle's key.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Slot {
    Owned(u32),
    Foreign(u32),
}

/// The bounds each inference variable an edge wrote held before the edge
/// ([`Solver::set_aside_bounds`]): what a message about the edge reads, where a failed edge
/// leaves bounds it recorded before failing (`src/ccl/design/type-inference.md`, "An
/// annotation mismatch shows the type before the edge").
pub(crate) struct BoundsBefore(HashMap<Slot, SavedBounds>);

struct SavedBounds {
    bounds: InferBounds,
    suspension_count: usize,
}

impl BoundsBefore {
    /// `read` run with each variable's bounds as they stood before the edge; the bounds recorded
    /// since are back in place when it returns.
    pub(crate) fn read<R>(
        &mut self,
        solver: &mut Solver,
        read: impl FnOnce(&mut Solver) -> R,
    ) -> R {
        if self.0.is_empty() {
            return solver.read(read);
        }
        // Validate the whole view before changing the first slot.
        for slot in self.0.keys() {
            solver.check_infer_write(*slot);
        }
        let mut tails = Vec::new();
        for (&slot, saved) in &mut self.0 {
            let state = solver.infer.at_slot_mut(slot);
            std::mem::swap(&mut state.own.bounds, &mut saved.bounds);
            if state.own.suspensions.len() > saved.suspension_count {
                tails.push((
                    slot,
                    state.own.suspensions.split_off(saved.suspension_count),
                ));
            }
        }
        #[cfg(debug_assertions)]
        let outer = {
            let outer = solver.reading_saved_slots.clone();
            solver.reading_saved_slots.extend(self.0.keys().copied());
            outer
        };
        solver.revisions.infer += 1;
        solver.with_cleanup(
            |solver| {
                #[cfg(debug_assertions)]
                {
                    solver.reading_saved_slots = outer;
                }
                for (&slot, saved) in &mut self.0 {
                    std::mem::swap(
                        &mut solver.infer.at_slot_mut(slot).own.bounds,
                        &mut saved.bounds,
                    );
                }
                for (slot, mut tail) in tails {
                    solver
                        .infer
                        .at_slot_mut(slot)
                        .own
                        .suspensions
                        .append(&mut tail);
                }
                solver.revisions.infer += 1;
            },
            |solver| solver.read(read),
        )
    }
}

/// One typing run's state: every variable's recorded facts, and the facts that belong to the
/// run rather than to a variable.
pub struct Solver {
    id: SolverId,
    /// Whether this is [`Solver::detached`], which records nothing.
    detached: bool,
    /// What is recorded on each inference variable.
    infer: VarTable<Type>,
    /// The slot of each inference variable this solver minted, by identity ([`Self::lookup`]).
    infer_slots: HashMap<InferVarId, usize>,
    /// The operation receiving inference allocations made inside its current invocation.
    inference_allocations: Option<InferenceAllocations>,
    /// What is recorded on each funkind variable.
    funkinds: VarTable<FunKind>,
    /// What is recorded on each capability variable.
    capabilities: VarTable<Capabilities>,
    /// What is recorded on each ordering requirement the run made.
    orderings: Table<OrderingIdentity, OrderingState>,
    /// How many reads are in progress ([`Self::read`]).
    reading: u32,
    /// The suspensions the reads in progress have minted, by the variable each suspends on
    /// ([`Self::read`]).
    pub(crate) read_suspensions: HashMap<InferVarId, Vec<(crate::ccl::subst::Subst, Rc<InferVar>)>>,
    /// What the reads in progress have computed under substitutions
    /// ([`crate::ccl::subst::ReadMemo`]).
    pub(crate) read_memo: crate::ccl::subst::ReadMemo,
    /// The name each definition the run's compactions hold is held under
    /// ([`super::compact::TypeLetNames`]).
    pub(crate) type_let_names: super::compact::TypeLetNames,
    /// What the run records about capabilities beyond each variable's state.
    capability_run: CapabilityRun,
    /// Partial catches already reported by [`crate::ccl::capabilities::partly_caught`].
    pub(crate) partly_reported: HashSet<(NodeId, String, String)>,
    /// The classes of funkind variables sharing what they resolve to and which binder each
    /// position is ([`crate::ccl::ty::KindClasses`]).
    kind_classes: crate::ccl::ty::KindClasses,
    /// Each deeper variable's proxies at shallower levels, and the scopes they stand in
    /// ([`super::proxies::Proxies`]).
    pub(crate) proxies: super::proxies::Proxies,
    /// Range deliveries requested while a scheme copy is still installing its bounds.
    pub(super) deferred_kind_deliveries: Option<Vec<super::constrain::KindRangeDelivery>>,
    /// How many facts the run has recorded, by what holds them ([`Revisions`]).
    revisions: Revisions,
    /// Changes to the introduction levels visible to transport.
    level_revision: u64,
    /// The memberships recorded on suspensions ([`crate::ccl::infer_var::SuspendedMembership`]).
    pub(crate) suspended_memberships: SuspendedMemberships,
    /// One list per materialization in progress, innermost last
    /// ([`crate::ccl::infer::solver::coalesce::collecting_memberships`]).
    pub(crate) pending_memberships:
        Vec<Vec<crate::ccl::infer::solver::coalesce::PendingMembership>>,
    /// The first parameter of each lambda groups its parameters for a contribution
    /// crossing the signature. Their modes distinguish values from places even
    /// when the parameter types are still unknown.
    pub(in crate::ccl::infer) parameter_groups:
        HashMap<crate::ccl::Name, (crate::ccl::Name, crate::ccl::place::ParameterMode)>,
    /// Types of lexical indices, keyed by their uniquified binder names.
    pub(crate) binder_domains: HashMap<crate::ccl::Name, Type>,
    /// The definitions of transparent lexical binders, keyed by their uniquified names.
    pub(crate) lexical_definitions: HashMap<crate::ccl::Name, Rc<super::held::LexicalDefinition>>,
    /// The variables being read to establish a dense range. A cycle cannot establish one.
    pub(crate) reading_ranges: HashSet<InferVarId>,
    /// The distinct closed atoms met with each hash, in the order met, each with the definitions
    /// it reads, which tells apart two unequal atoms whose hashes collide
    /// ([`crate::ccl::infer::solver::compact::ClosedAtom`]).
    pub(crate) closed_atoms:
        HashMap<u64, Vec<(Type, crate::ccl::infer::solver::compact::AtomReads)>>,
    /// The predicates the transport application in progress has rewritten
    /// ([`crate::ccl::subst::with_transport_memo`]).
    pub(crate) transport_memo: Option<crate::ccl::subst::TransportMemo>,
    /// The compactions of the graph the stamp pass reads, shared by every compaction it runs
    /// ([`crate::ccl::infer::solver::compact::reading_fixed_graph`]). `None` outside that read,
    /// and while one compaction holds it.
    pub(crate) fixed_graph: Option<Box<crate::ccl::infer::solver::compact::FixedGraph>>,
    /// How many inference variables there were when the fixed graph's read began: no write
    /// reaches one of them until it ends.
    #[cfg(debug_assertions)]
    fixed_below: Option<u32>,
    /// Every watch the run has established, the audit trail
    /// [`crate::ccl::infer::solver::traits::verify_narrowing_is_complete`] checks.
    #[cfg(debug_assertions)]
    pub(crate) watch_log: Vec<(
        Rc<crate::ccl::infer::solver::traits::TraitObligation>,
        u8,
        Type,
    )>,
    /// The obligation-counter high-water mark when the requirement sweep finished, or `None`
    /// before it runs ([`crate::ccl::infer::solver::traits::seal_emission`]).
    #[cfg(debug_assertions)]
    pub(crate) emission_mark: Option<u32>,
    /// The substitution entries dropped on reaching a variable, checked when the run ends
    /// ([`crate::ccl::subst::check_dropped_entries`]).
    #[cfg(debug_assertions)]
    pub(crate) dropped: crate::ccl::subst::Dropped,
    /// Obligations waiting for all operand contributions before choosing a family
    /// application or a proof at a stated supertype.
    /// [`crate::ccl::infer::solver::traits::settle_held_answers`] deposits their answers.
    pub(crate) held_answers: Vec<Rc<crate::ccl::infer::solver::traits::TraitObligation>>,
    /// While an edge sets bounds aside ([`Self::set_aside_bounds`]), each variable's bounds as
    /// they stood before the edge first wrote them.
    bounds_before: Option<HashMap<Slot, SavedBounds>>,
    #[cfg(debug_assertions)]
    reading_saved_slots: HashSet<Slot>,
    /// The state the run's SMT queries share (`smt::with_smt`): `None` until the run's first
    /// query. Boxed because its s-expression context is about 1KB.
    pub(crate) smt: Option<Box<crate::ccl::infer::solver::smt::Smt>>,
    /// Each type parameter the run opened or re-minted whose `requires` clause states a type
    /// below or above it ([`crate::ccl::ty::TypeParam::lower`],
    /// [`crate::ccl::ty::TypeParam::upper`]): the parameters a join or meet with no other answer
    /// may be (`coalesce`'s `relate_params_by_bounds`).
    pub(crate) stated_params: Vec<Rc<TypeParam>>,
    /// Written upper bounds quantified over a subdomain. The opened
    /// family id identifies the declaration even after checking its body.
    pub(in crate::ccl::infer) family_bounds:
        HashMap<TypeParamId, Vec<Rc<crate::ccl::ty::SubtypeRequirement>>>,
    /// The bounds brought into a rigid checking scope by named trait members.
    /// Generalization consumes the evidence when it exports those declarations.
    pub(in crate::ccl::infer) written_associated_bounds: HashMap<TypeParamId, Type>,
}

/// The only code that makes a detached solver, so a rendering is the only reader of one: no
/// [`RenderCtx`] hands its solver out.
impl RenderCtx<'static> {
    /// A context rendering outside every run, through a detached solver it owns
    /// ([`Solver::detached`]).
    pub(crate) fn detached() -> Self {
        RenderCtx::owning(Solver::detached())
    }
}

/// Where a type operation reads the solver variables its types hold: a typing run's [`Solver`],
/// or [`Closed`] for types outside every run. Each operation that inference shares with the
/// passes around it takes `&dyn Vars` or `&mut dyn Vars`.
pub trait Vars {
    /// The typing run whose variables the types hold, or `None` for closed types.
    fn run(&self) -> Option<&Solver>;
    /// [`Self::run`], for recording.
    fn run_mut(&mut self) -> Option<&mut Solver>;
    /// What has been recorded on the kind `var` ([`Solver::funkind_state`]).
    fn funkind_state(&self, var: &FunKindVar) -> &FunKindState;
    /// [`Solver::kind_classes`].
    fn kind_classes(&self) -> &crate::ccl::ty::KindClasses;
    /// The transport memo of the application in progress ([`crate::ccl::subst::with_transport_memo`]).
    fn transport_memo(&self) -> Option<&crate::ccl::subst::TransportMemo>;
    /// [`Self::transport_memo`], for opening, closing and recording.
    fn transport_memo_mut(&mut self) -> &mut Option<crate::ccl::subst::TransportMemo>;
    /// Whether a read is in progress ([`Solver::read`]); never for closed types.
    fn is_reading(&self) -> bool;
    /// The definition copies the types share ([`Solver::type_let_names`]).
    fn type_let_names_mut(&mut self) -> &mut crate::ccl::infer::solver::compact::TypeLetNames;
}

impl dyn Vars + '_ {
    /// The typing run's solver, for an operation that reaches an inference or barrier variable or
    /// a kind a solver minted. Closed types hold none of these.
    #[track_caller]
    pub(crate) fn solver(&self) -> &Solver {
        self.run().expect(REACHED_FROM_CLOSED)
    }

    /// [`Self::solver`], for recording.
    #[track_caller]
    pub(crate) fn solver_mut(&mut self) -> &mut Solver {
        self.run_mut().expect(REACHED_FROM_CLOSED)
    }

    /// `f` run in the typing run's solver, or for closed types in a solver of its own. A check
    /// that solves, such as a subtype check, reaches no variable of closed types, and what it
    /// mints there is its own.
    pub(crate) fn solving<R>(&mut self, f: impl FnOnce(&mut Solver) -> R) -> R {
        match self.run_mut() {
            Some(solver) => f(solver),
            None => f(&mut Solver::new()),
        }
    }
}

const REACHED_FROM_CLOSED: &str = "an operation on closed types reached a solver variable, which only a typing run's solver holds";

impl Vars for Solver {
    fn run(&self) -> Option<&Solver> {
        Some(self)
    }
    fn run_mut(&mut self) -> Option<&mut Solver> {
        Some(self)
    }
    fn funkind_state(&self, var: &FunKindVar) -> &FunKindState {
        Solver::funkind_state(self, var)
    }
    fn kind_classes(&self) -> &crate::ccl::ty::KindClasses {
        Solver::kind_classes(self)
    }
    fn transport_memo(&self) -> Option<&crate::ccl::subst::TransportMemo> {
        self.transport_memo.as_ref()
    }
    fn transport_memo_mut(&mut self) -> &mut Option<crate::ccl::subst::TransportMemo> {
        &mut self.transport_memo
    }
    fn is_reading(&self) -> bool {
        Solver::is_reading(self)
    }
    fn type_let_names_mut(&mut self) -> &mut crate::ccl::infer::solver::compact::TypeLetNames {
        &mut self.type_let_names
    }
}

/// The variables of closed types: a type outside every typing run holds no inference or barrier
/// variable, and only kinds no solver minted (`FunKindVar::unowned_data`, and the kinds a run
/// closes as it ends). Such a kind reads as unrecorded, as it does through any solver.
#[derive(Default)]
pub struct Closed {
    unrecorded_kind: FunKindState,
    kind_classes: crate::ccl::ty::KindClasses,
    transport_memo: Option<crate::ccl::subst::TransportMemo>,
    type_let_names: crate::ccl::infer::solver::compact::TypeLetNames,
}

impl Vars for Closed {
    fn run(&self) -> Option<&Solver> {
        None
    }
    fn run_mut(&mut self) -> Option<&mut Solver> {
        None
    }
    #[track_caller]
    fn funkind_state(&self, var: &FunKindVar) -> &FunKindState {
        assert!(var.home().is_none(), "{REACHED_FROM_CLOSED}: {var:?}");
        &self.unrecorded_kind
    }
    fn kind_classes(&self) -> &crate::ccl::ty::KindClasses {
        &self.kind_classes
    }
    fn transport_memo(&self) -> Option<&crate::ccl::subst::TransportMemo> {
        self.transport_memo.as_ref()
    }
    fn transport_memo_mut(&mut self) -> &mut Option<crate::ccl::subst::TransportMemo> {
        &mut self.transport_memo
    }
    fn is_reading(&self) -> bool {
        false
    }
    fn type_let_names_mut(&mut self) -> &mut crate::ccl::infer::solver::compact::TypeLetNames {
        &mut self.type_let_names
    }
}

impl Default for Solver {
    fn default() -> Self {
        Self::new()
    }
}

impl Solver {
    /// Parameters above `start` under the stated subtyping bounds. A clause can store either
    /// end of `A <: B` on its declaration, so the walk reads upper and reverse lower edges.
    pub(crate) fn stated_param_supertypes(&self, start: &Rc<TypeParam>) -> HashSet<TypeParamId> {
        self.stated_param_supertypes_in(start, |_| true)
    }

    /// Traverse stated bounds only through the parameters of the proof's scope.
    pub(super) fn stated_param_supertypes_in(
        &self,
        start: &Rc<TypeParam>,
        in_scope: impl Fn(TypeParamId) -> bool,
    ) -> HashSet<TypeParamId> {
        self.stated_supertypes_in(&Type::Param(Rc::clone(start)), in_scope)
    }

    /// Follow a declared chain even when the middle type is concrete, as
    /// in `r::Output <: Int, Int <: T`. A refined value can use a bound on
    /// its base. A bound on a refinement requires the refinement itself.
    pub(super) fn stated_supertypes_in(
        &self,
        start: &Type,
        in_scope: impl Fn(TypeParamId) -> bool,
    ) -> HashSet<TypeParamId> {
        let mut reached = HashSet::new();
        let mut pending = vec![start.clone()];
        while let Some(ty) = pending.pop() {
            if let Type::Param(p) = &ty {
                if !in_scope(p.id) || !reached.insert(p.id) {
                    continue;
                }
                pending.extend(
                    p.bound
                        .iter()
                        .chain(p.upper.iter().map(|(t, _)| t))
                        .cloned(),
                );
            }
            let base = ty.peel_refinements();
            for upper in &self.stated_params {
                if !reached.contains(&upper.id)
                    && upper
                        .lower
                        .iter()
                        .any(|(lower, _)| lower == &ty || lower == base)
                {
                    pending.push(Type::Param(Rc::clone(upper)));
                }
            }
        }
        reached
    }

    /// A solver with nothing recorded.
    pub fn new() -> Self {
        Solver {
            id: SolverId(SOLVER_COUNTER.fetch_add(1, Ordering::Relaxed)),
            detached: false,
            infer: Table::default(),
            infer_slots: HashMap::new(),
            inference_allocations: None,
            funkinds: Table::default(),
            capabilities: Table::default(),
            orderings: Table::default(),
            reading: 0,
            read_suspensions: HashMap::new(),
            read_memo: Default::default(),
            type_let_names: Default::default(),
            capability_run: CapabilityRun::default(),
            partly_reported: Default::default(),
            kind_classes: Default::default(),
            proxies: Default::default(),
            deferred_kind_deliveries: None,
            revisions: Revisions::default(),
            level_revision: 0,
            suspended_memberships: SuspendedMemberships::default(),
            pending_memberships: Vec::new(),
            parameter_groups: Default::default(),
            binder_domains: Default::default(),
            lexical_definitions: Default::default(),
            reading_ranges: Default::default(),
            closed_atoms: HashMap::new(),
            transport_memo: None,
            fixed_graph: None,
            #[cfg(debug_assertions)]
            fixed_below: None,
            #[cfg(debug_assertions)]
            watch_log: Vec::new(),
            #[cfg(debug_assertions)]
            emission_mark: None,
            #[cfg(debug_assertions)]
            dropped: Default::default(),
            held_answers: Vec::new(),
            bounds_before: None,
            #[cfg(debug_assertions)]
            reading_saved_slots: HashSet::new(),
            smt: None,
            stated_params: Vec::new(),
            family_bounds: HashMap::new(),
            written_associated_bounds: HashMap::new(),
        }
    }

    /// Record each inference variable minted by `f` in `allocations`. A nested operation
    /// receives its own allocations, not its enclosing operation's.
    pub(crate) fn with_inference_allocations<R>(
        &mut self,
        allocations: InferenceAllocations,
        f: impl FnOnce(&mut Solver) -> R,
    ) -> R {
        let previous = self.inference_allocations.replace(allocations);
        let out = f(self);
        self.inference_allocations = previous;
        out
    }

    /// Keep each inference variable's bounds as they stand now, for the variables written until
    /// [`bounds_before`](Self::bounds_before) hands them back.
    pub(crate) fn set_aside_bounds(&mut self) {
        assert!(
            self.bounds_before.replace(HashMap::new()).is_none(),
            "one edge at a time sets bounds aside"
        );
    }

    /// The bounds kept since [`set_aside_bounds`](Self::set_aside_bounds), which stops keeping
    /// them.
    pub(crate) fn bounds_before(&mut self) -> BoundsBefore {
        BoundsBefore(
            self.bounds_before
                .take()
                .expect("bounds are handed back only after they were set aside"),
        )
    }

    fn check_infer_write(&self, slot: Slot) {
        let home = match slot {
            Slot::Owned(slot) => Some(Home {
                solver: self.id,
                slot,
            }),
            Slot::Foreign(_) => None,
        };
        self.record(home, format_args!("inference slot {slot:?}"));
        #[cfg(debug_assertions)]
        if let (Some(below), Slot::Owned(index)) = (self.fixed_below, slot) {
            assert!(
                index >= below,
                "inference slot {index} is recorded on while the stamp pass reads the graph"
            );
        }
    }

    /// Save the first bounds and suspension count the annotation edge writes at this slot.
    pub(crate) fn note_bounds_write(&mut self, var: &InferVar) {
        let slot = self.infer.slot(self.id, var);
        #[cfg(debug_assertions)]
        debug_assert!(
            !self.reading_saved_slots.contains(&slot),
            "a reader wrote to a saved annotation slot"
        );
        if let Some(kept) = &mut self.bounds_before {
            kept.entry(slot).or_insert_with(|| {
                let state = self.infer.get(self.id, var);
                SavedBounds {
                    bounds: state.own.bounds.clone(),
                    suspension_count: state.own.suspensions.len(),
                }
            });
        }
    }

    pub(crate) fn level_revision(&self) -> u64 {
        self.level_revision
    }

    pub(crate) fn note_level_lowered(&mut self) {
        self.level_revision += 1;
    }

    /// The revision a capability variable's resolution reads at: the facts recorded on
    /// capability variables; on funkind variables, since an edge's filter can hold only while
    /// a kind is data ([`crate::ccl::capabilities::Filter`]); on inference variables, since a
    /// bound compares the types of the exceptions it takes away and of an ordering
    /// requirement's positions; on ordering requirements, since a bound admits a requirement
    /// that is satisfied; and on the run's record of capabilities, whether its exceptions'
    /// types are settled say ([`crate::ccl::capabilities::exceptions_settled`]).
    pub(crate) fn capability_revision(&self) -> CapabilityRevision {
        CapabilityRevision {
            infer: self.revisions.infer,
            capability: self.revisions.capability,
            ordering: self.revisions.ordering,
            funkind: self.revisions.funkind,
            capability_run: self.revisions.capability_run,
        }
    }

    /// What the run has recorded about capabilities beyond each variable's state.
    pub(crate) fn capability_run(&self) -> &CapabilityRun {
        &self.capability_run
    }

    /// The classes of funkind variables ([`crate::ccl::ty::KindClasses`]).
    pub(crate) fn kind_classes(&self) -> &crate::ccl::ty::KindClasses {
        &self.kind_classes
    }

    /// The classes of funkind variables, for recording more: a funkind fact, so the funkind
    /// revision moves ([`Revisions`]).
    pub(crate) fn kind_classes_mut(&mut self) -> &mut crate::ccl::ty::KindClasses {
        self.revisions.funkind += 1;
        self.revisions.funkind_names += 1;
        &mut self.kind_classes
    }

    /// What the run has recorded about capabilities, for recording more ([`Revisions`]).
    pub(crate) fn capability_run_mut(&mut self) -> &mut CapabilityRun {
        self.revisions.capability_run += 1;
        &mut self.capability_run
    }

    /// Restore a scoped change to this solver when `f` returns or unwinds.
    pub(super) fn with_cleanup<R>(
        &mut self,
        restore: impl FnOnce(&mut Solver),
        f: impl FnOnce(&mut Solver) -> R,
    ) -> R {
        struct Restore<'a, F: FnOnce(&mut Solver)> {
            solver: &'a mut Solver,
            action: Option<F>,
        }
        impl<F: FnOnce(&mut Solver)> Drop for Restore<'_, F> {
            fn drop(&mut self) {
                self.action.take().expect("the guard drops once")(self.solver);
            }
        }
        let guard = Restore {
            solver: self,
            action: Some(restore),
        };
        f(guard.solver)
    }

    /// Run `f` as a read of the graph: a compaction or a materialization. A read may apply a
    /// substitution to a variable, and so suspend on it ([`crate::ccl::subst::Subst`]'s
    /// `suspended`). A suspension a read mints serves the rest of the outermost read, so a walk
    /// that meets it again reuses it, which is what ends a walk through a cycle; when that
    /// read ends it is forgotten. No later reader or writer finds it on the variable, so what
    /// a read leaves behind does not depend on which reads came before it.
    pub(crate) fn read<R>(&mut self, f: impl FnOnce(&mut Solver) -> R) -> R {
        self.reading += 1;
        self.with_cleanup(
            |solver| {
                solver.reading -= 1;
                if solver.reading == 0 {
                    solver.read_suspensions.clear();
                    solver.read_memo.clear();
                }
            },
            f,
        )
    }

    /// Materialize the type of a use during specialization planning. The instantiations in
    /// its held terms can receive constraints, so their suspensions remain available to writes
    /// and to the stamp pass.
    pub(crate) fn read_for_specialization<E>(
        &mut self,
        f: impl FnOnce(&mut Solver) -> Result<Type, E>,
    ) -> Result<Type, E> {
        assert!(
            !self.is_reading(),
            "specialization planning runs in the write pass"
        );
        let (result, suspensions) = self.read(|solver| {
            let result = f(solver);
            (result, std::mem::take(&mut solver.read_suspensions))
        });
        if let Ok(ty) = &result {
            let mut has_held_terms = false;
            ty.walk_held_terms(&mut |_| has_held_terms = true);
            if !has_held_terms {
                return result;
            }
            for (id, suspensions) in suspensions {
                let var = self
                    .lookup(&id)
                    .expect("the solver owns suspended variables");
                var.suspensions_mut(self).extend(suspensions);
            }
        }
        result
    }

    /// Draw an edge even when called by a read. The read's private suspensions are not
    /// available to the write, which records its own suspensions on their variables.
    pub(crate) fn write<R>(&mut self, f: impl FnOnce(&mut Solver) -> R) -> R {
        if !self.is_reading() {
            return f(self);
        }
        let reading = std::mem::take(&mut self.reading);
        let suspensions = std::mem::take(&mut self.read_suspensions);
        let mut memo = std::mem::take(&mut self.read_memo);
        // A write can add constraints to a view created by the outer read. Those views
        // continue to exist, but subsequent reads cannot compose through them as pure views.
        memo.forget_suspension_sources();
        self.with_cleanup(
            |solver| {
                solver.reading = reading;
                solver.read_suspensions = suspensions;
                solver.read_memo = memo;
            },
            |solver| {
                let result = f(solver);
                assert_eq!(solver.reading, 0, "nested reads end before their write");
                assert!(
                    solver.read_suspensions.is_empty(),
                    "nested read suspensions are discarded"
                );
                result
            },
        )
    }

    /// Mark every inference variable minted so far as fixed: until [`Self::unfix_graph`], none
    /// is recorded on, which debug builds check.
    pub(crate) fn fix_graph(&mut self) {
        #[cfg(debug_assertions)]
        {
            self.fixed_below =
                Some(u32::try_from(self.infer.handles.len()).expect("a slot fits in a `u32`"));
        }
    }

    /// End [`Self::fix_graph`].
    pub(crate) fn unfix_graph(&mut self) {
        #[cfg(debug_assertions)]
        {
            self.fixed_below = None;
        }
    }

    /// Whether a read is in progress ([`Self::read`]).
    pub(crate) fn is_reading(&self) -> bool {
        self.reading > 0
    }

    /// This solver's identity.
    pub(crate) fn id(&self) -> SolverId {
        self.id
    }

    /// The solver a rendering outside its run reads through ([`RenderCtx::detached`], the only
    /// code that makes one): each variable reads as minted, with nothing recorded on it. A
    /// rendering shows what a type holds, and what a run recorded on its variables only through
    /// that run's solver. It may mint variables of its own, as resolving a type does, and record
    /// on those; recording on any other variable through it panics.
    fn detached() -> Self {
        let mut solver = Self::new();
        solver.detached = true;
        solver
    }

    /// Check that an operation through this solver may record on `what`, minted at `home`.
    fn record(&self, home: Option<Home>, what: std::fmt::Arguments<'_>) {
        assert!(
            !self.detached || home.is_some_and(|home| home.solver == self.id),
            "a rendering recorded on {what}, which it did not mint"
        );
    }

    /// What has been recorded on the solver variable `var`: nothing, for a foreign handle this
    /// run has not recorded on.
    pub(crate) fn var_state<V: Recorded>(&self, var: &SolverVar<V>) -> &VarState<V> {
        V::check_read(self, var);
        V::table(self).get(self.id, var)
    }

    /// What has been recorded on the solver variable `var`, for recording more ([`Revisions`]).
    pub(crate) fn var_state_mut<V: Recorded>(&mut self, var: &SolverVar<V>) -> &mut VarState<V> {
        V::note_write(self, var);
        let id = self.id;
        V::table_mut(self).get_mut(id, var)
    }

    /// A copied let can supply an index to a family in the caller's
    /// scheme. Record its checked domain even when no premise binds it.
    pub(super) fn declare_type_let(
        &mut self,
        name: crate::ccl::Name,
        definition: Rc<crate::ccl::ty::HeldTerm>,
    ) {
        self.binder_domains
            .entry(name.clone())
            .or_insert_with(|| definition.ty.clone());
        self.lexical_definitions
            .entry(name)
            .or_insert_with(|| super::held::LexicalDefinition::prepared(definition));
    }

    /// Every inference variable this solver minted, in minting order.
    pub(crate) fn infer_vars(&self) -> &[Rc<InferVar>] {
        &self.infer.handles
    }

    /// The variable this solver minted under `uid`.
    pub(crate) fn lookup(&self, uid: &InferVarId) -> Option<Rc<InferVar>> {
        self.infer_slots
            .get(uid)
            .map(|slot| Rc::clone(&self.infer.handles[*slot]))
    }

    /// What has been recorded on `var`: nothing, for a foreign handle this run has not
    /// recorded on.
    pub(crate) fn infer_state(&self, var: &InferVar) -> &InferState {
        &self.var_state(var).own
    }

    /// What has been recorded on `var`, for recording more ([`Revisions`]).
    /// Write bounds and append suspensions through their handle accessors, which save the
    /// pre-edge state for an annotation diagnostic.
    pub(crate) fn infer_state_mut(&mut self, var: &InferVar) -> &mut InferState {
        &mut self.var_state_mut(var).own
    }

    /// Every barrier variable this solver minted ([`InferVar::opaque`]), in minting order.
    pub(crate) fn barrier_vars(&self) -> Vec<Rc<InferVar>> {
        self.infer
            .handles
            .iter()
            .filter(|v| v.is_barrier())
            .cloned()
            .collect()
    }

    /// What has been recorded on the capability `var`. Only the solver that minted it reads
    /// it: a capability variable never leaves the run that minted it.
    pub(crate) fn capability_state(&self, var: &CapabilityVar) -> &CapabilityState {
        &self.var_state(var).own
    }

    /// What has been recorded on the capability `var`, for recording more ([`Revisions`]).
    pub(crate) fn capability_state_mut(&mut self, var: &CapabilityVar) -> &mut CapabilityState {
        &mut self.var_state_mut(var).own
    }

    /// The home the ordering requirement this solver makes next gets.
    pub(crate) fn next_ordering_home(&self) -> Home {
        self.orderings.next_home(self.id)
    }

    /// Take ownership of a requirement made at [`Self::next_ordering_home`].
    pub(crate) fn adopt_ordering(&mut self, order: &Rc<OrderableIfRequiredBy>) {
        self.adopt_ordering_identity(&order.identity);
    }

    pub(crate) fn adopt_ordering_identity(&mut self, identity: &Rc<OrderingIdentity>) {
        self.orderings
            .adopt(self.id, identity, OrderingState::default());
    }

    /// What has been recorded on the ordering requirement `order`. A run's requirement leaves
    /// it only closed, carrying its answer, so another run's is read here only if lowering
    /// wrote it, and then as unrecorded.
    pub(crate) fn ordering_state(&self, order: &OrderableIfRequiredBy) -> &OrderingState {
        self.own_ordering(order);
        self.orderings.get(self.id, &order.identity)
    }

    /// What has been recorded on the ordering requirement `order`, for recording more
    /// ([`Revisions`]).
    pub(crate) fn ordering_state_mut(
        &mut self,
        order: &OrderableIfRequiredBy,
    ) -> &mut OrderingState {
        self.own_ordering(order);
        self.revisions.ordering += 1;
        self.orderings.get_mut(self.id, &order.identity)
    }

    fn own_ordering(&self, order: &OrderableIfRequiredBy) {
        if let Some(home) = order.home {
            assert_eq!(
                home.solver, self.id,
                "an ordering requirement is read open outside the run that made it"
            );
        }
    }

    /// Every funkind variable this solver minted, in minting order, which only a diagnostic dump
    /// reads.
    #[cfg(debug_assertions)]
    pub(crate) fn funkind_vars(&self) -> &[Rc<FunKindVar>] {
        &self.funkinds.handles
    }

    /// What has been recorded on the kind `var`. A kind no solver minted, as lowering mints
    /// one, reads as unrecorded even here: no run's facts are at stake.
    pub(crate) fn funkind_state(&self, var: &FunKindVar) -> &FunKindState {
        &self.var_state(var).own
    }

    /// The binder names the kind `var` has settled on, for settling more: a name is no fact
    /// [`FunKindVar::resolved`] reads, so only the names' count moves ([`Revisions`]).
    pub(crate) fn funkind_names_mut(
        &mut self,
        var: &FunKindVar,
    ) -> &mut Vec<crate::ccl::infer_var::WitnessBinderId> {
        assert_records_on_a_run_kind(var);
        self.revisions.funkind_names += 1;
        self.funkinds.get_mut(self.id, var).own.names_mut()
    }

    /// What has been recorded on the kind `var`, for recording more ([`Revisions`]).
    pub(crate) fn funkind_state_mut(&mut self, var: &FunKindVar) -> &mut FunKindState {
        &mut self.var_state_mut(var).own
    }
}

impl<V: Solved> Handle for SolverVar<V> {
    fn key(&self) -> u32 {
        V::key(self.uid)
    }
    fn home(&self) -> Option<Home> {
        SolverVar::home(self)
    }
}

impl Recorded for Type {
    type State = InferState;
    fn table(solver: &Solver) -> &VarTable<Self> {
        &solver.infer
    }
    fn table_mut(solver: &mut Solver) -> &mut VarTable<Self> {
        &mut solver.infer
    }
    fn note_write(solver: &mut Solver, var: &InferVar) {
        solver.check_infer_write(solver.infer.slot(solver.id, var));
        solver.revisions.infer += 1;
    }
    fn lowered(solver: &mut Solver, var: &InferVar, level: crate::ccl::Level) {
        if var.fun_kind().home().is_some() {
            var.fun_kind().lower_level(solver, level);
        }
    }
    fn adopt(solver: &mut Solver, var: &Rc<InferVar>, state: VarState<Self>) {
        if let Some(allocations) = &solver.inference_allocations {
            allocations.record(var.uid);
        }
        solver
            .infer_slots
            .insert(var.uid, solver.infer.handles.len());
        let id = solver.id;
        solver.infer.adopt(id, var, state);
    }
}

impl Recorded for FunKind {
    type State = FunKindState;
    fn table(solver: &Solver) -> &VarTable<Self> {
        &solver.funkinds
    }
    fn table_mut(solver: &mut Solver) -> &mut VarTable<Self> {
        &mut solver.funkinds
    }
    fn note_write(solver: &mut Solver, var: &FunKindVar) {
        solver.record(var.home(), format_args!("{var:?}"));
        assert_records_on_a_run_kind(var);
        solver.revisions.funkind += 1;
    }
    fn adopt(solver: &mut Solver, var: &Rc<FunKindVar>, state: VarState<Self>) {
        let id = solver.id;
        solver.funkinds.adopt(id, var, state);
    }
}

impl Recorded for Capabilities {
    type State = CapabilityState;
    fn table(solver: &Solver) -> &VarTable<Self> {
        &solver.capabilities
    }
    fn table_mut(solver: &mut Solver) -> &mut VarTable<Self> {
        &mut solver.capabilities
    }
    fn check_read(solver: &Solver, var: &CapabilityVar) {
        own_capability(solver, var);
    }
    fn note_write(solver: &mut Solver, var: &CapabilityVar) {
        solver.record(var.home(), format_args!("{var:?}"));
        own_capability(solver, var);
        solver.revisions.capability += 1;
    }
    fn adopt(solver: &mut Solver, var: &Rc<CapabilityVar>, state: VarState<Self>) {
        let id = solver.id;
        solver.capabilities.adopt(id, var, state);
    }
}

/// A capability variable never leaves the run that minted it, so only that run's solver reads
/// or records on it.
fn own_capability(solver: &Solver, var: &CapabilityVar) {
    assert_eq!(
        var.home().map(|h| h.solver),
        Some(solver.id),
        "{var:?} is read outside the run that minted it"
    );
}

impl Handle for OrderingIdentity {
    fn key(&self) -> u32 {
        self.id
    }
    fn home(&self) -> Option<Home> {
        self.home
    }
}

/// A run records only on kinds some run minted: a kind lowering minted is the program's, and
/// normalization gives the run a kind of its own in its place
/// (`src/ccl/design/type-inference.md`, "Funkind variables are copied by level").
fn assert_records_on_a_run_kind(var: &FunKindVar) {
    assert!(
        var.home().is_some(),
        "a run records nothing on {var:?}, a kind lowering minted"
    );
}

impl Drop for Solver {
    /// The run has ended: every scope [`crate::ccl::subst::Subst::acting_on`] read has reached
    /// its final size, so an entry it dropped must not act on its variable now. A panicking
    /// run may have stopped mid-solve, with scopes still to grow.
    fn drop(&mut self) {
        #[cfg(debug_assertions)]
        if !std::thread::panicking() {
            crate::ccl::subst::check_dropped_entries(self);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_annotation_read_restores_bounds_and_suspensions() {
        use crate::ccl::infer_var::{Bound, Telescope};
        use crate::ccl::subst::Subst;
        use crate::ccl::{BaseType, Name};

        let solver = &mut Solver::new();
        let x = Name::raw("x");
        let telescope = Telescope::empty().extended(x.clone());
        let v = InferVar::fresh_in(solver, 0, &telescope);
        let ty = Type::Infer(Rc::clone(&v));
        let rename = Subst::rename(x, Name::raw("y"));
        solver.set_aside_bounds();
        let held = rename.apply_type_in(solver, &ty);
        v.bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(Type::Base(BaseType::Int)));
        let after = solver.capability_revision();
        let mut before = solver.bounds_before();
        before.read(solver, |solver| {
            assert_ne!(solver.capability_revision(), after);
            assert!(v.bounds(solver).lower().is_empty());
            assert!(v.suspensions(solver).is_empty());
            assert_ne!(rename.apply_type_in(solver, &ty), held);
        });
        assert_ne!(solver.capability_revision(), after);
        assert_eq!(v.bounds(solver).lower().len(), 1);
        assert_eq!(rename.apply_type_in(solver, &ty), held);

        #[cfg(debug_assertions)]
        {
            let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                before.read(solver, |solver| {
                    let _ = v.bounds_mut(solver);
                });
            }));
            assert!(result.is_err());
            assert_eq!(v.bounds(solver).lower().len(), 1);
            assert_eq!(rename.apply_type_in(solver, &ty), held);
        }
    }

    /// A write to the run's record of capabilities is counted by its accessor, so a
    /// capability variable's resolution read before it is not served after.
    #[test]
    fn a_write_to_the_run_record_moves_the_capability_revision() {
        let solver = &mut Solver::new();
        let before = solver.capability_revision();
        crate::ccl::capabilities::capability_types_settled(solver);
        assert_ne!(solver.capability_revision(), before);
        let read = solver.capability_revision();
        let _ = solver.capability_run();
        assert_eq!(solver.capability_revision(), read, "a read moves nothing");
    }

    /// A cached answer is served only at the revision it was stored at.
    #[test]
    fn a_stamped_answer_is_served_only_at_its_revision() {
        let cache: Stamped<u64, &str> = Stamped::default();
        assert_eq!(cache.at(&0), None);
        cache.store(3, "answer");
        assert_eq!(cache.at(&3), Some("answer"));
        assert_eq!(cache.at(&4), None);
    }
}
