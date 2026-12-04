//! The constraint solver: `constrain_subtype` and its recursive engine.
//!
//! `constrain_subtype` records directional subtyping facts on inference
//! variables' bound lists, propagating transitively (`constrain_go`),
//! bridging two-sided edge substitutions (`bridge_holder_gap`), and recovering
//! from level mismatches by `extrude`. Refinement layers are peeled/wrapped
//! (`peel_refinements` / `Type::refined`) so a refinement deficit can flow onto
//! a variable base.

// The `constrain` cycle cache (`ConstrainCache`) keys on `(Type, Type)`. `Type`
// has interior mutability (an `Infer` var's `RefCell` bounds), but its
// `Hash`/`Eq` are identity-by-`uid` and never inspect the bounds — so mutating
// a variable's bounds during solving cannot change a key's hash. The lint's
// hazard therefore doesn't apply here.
#![allow(clippy::mutable_key_type)]

use crate::ccl::capabilities::{Capabilities, Filter, KeyTransport, LocatedCapability, Repr};
use crate::ccl::infer::solver::Solver;
use crate::ccl::nominal::{Variance, sides};
use std::collections::HashMap;
use std::rc::Rc;

use crate::ccl::Duplicate;
use crate::ccl::ccl_utils::normal_refinement_in;
use crate::ccl::infer_var::{GuardedBound, Origin};
use crate::ccl::subst::Subst;
use crate::ccl::ty::{FunBinder, FunKind, KindPin, TypeKind};
use crate::ccl::{
    BarrierUpper, BaseType, Bound, HistoryKind, InferVar, InferVarId, Level, Name, Refinement,
    RefinementSet, Type, TypedExpr,
};

use super::barrier::EdgeReport;
use super::smt::{Entailment, NoScope, ScopeEnv, Undecided};
use super::traits::{
    Trait, link_barrier_watches, link_watches, notify_barrier_lower, notify_lower, notify_upper,
};
use super::type_level;
use crate::ccl::FieldKey;

// ---------------------------------------------------------------------------
// Constraint solver
// ---------------------------------------------------------------------------

/// Errors raised by [`constrain_subtype`].
///
/// Mapped onto [`crate::ccl::infer::InferError`] by the constraint emitter
/// at use sites.
#[derive(Debug, Clone)]
pub enum ConstrainError {
    /// A type parameter would reach a variable of an enclosing scope, where no use
    /// substitutes for it (`docs/chl-spec.md`, "Type parameters").
    TypeParamEscapes {
        /// The escaping parameter.
        param: Rc<crate::ccl::ty::TypeParam>,
    },
    /// A value whose type reads a binder reached a type chosen outside the binder, a declared
    /// type parameter or a constant family's hole: it is one type for every value of the
    /// binder, and the value's type differs with it.
    ParamReadsBinder {
        /// What the variable the value reached stands for.
        chosen: crate::ccl::infer_var::StandsFor,
        /// The binder the value's type reads.
        binder: Name,
    },
    /// An operator was applied to a value of a type parameter's type, and no
    /// requirement states the trait the operator needs of it.
    MissingRequirement {
        /// The trait the operator requires.
        trait_: Trait,
        /// The operand position the parameter stands at.
        position: u8,
        /// The parameter.
        param: Rc<crate::ccl::ty::TypeParam>,
    },
    /// `lhs` and `rhs` cannot be related by the subtyping rules of
    /// [`Type`] — e.g. two distinct primitives, a function compared
    /// to a record, etc.
    ///
    /// Boxed so that a `Result` carrying the error stays small: two inline
    /// [`Type`]s would make every constraint result as large as both.
    Mismatch {
        /// The offending lhs type.
        lhs: Box<Type>,
        /// The offending rhs type.
        rhs: Box<Type>,
    },
    /// A record/tuple-on-record/tuple constraint required a field/position
    /// that lhs did not have. Width-subtyping says rhs's keys must be a
    /// subset of lhs's; this is the violation.
    MissingField {
        /// The key rhs demands and lhs does not carry. For a **positional** key
        /// this is the *widest* position demanded rather than the first absent one
        /// — see the tuple arm of [`constrain_go`] for why.
        key: FieldKey,
        /// The lhs record/tuple that should have contained the key.
        in_type: Type,
    },
    /// A variant-on-variant constraint had a tag in lhs that rhs did
    /// not accept. The dual of [`Self::MissingField`]: variant width-
    /// subtyping inverts records, so rhs's tag set must be a *super*set
    /// of lhs's, and the violation is an *extra* tag on lhs rather than a
    /// missing field.
    ExtraTag {
        /// The tag present in lhs but not accepted by rhs.
        tag: FieldKey,
        /// The rhs variant that should have accepted the tag.
        in_type: Type,
    },
    /// A non-feed type flowed into a [`Type::History`] requirement — e.g.
    /// a plain value or a collection passed to a function that feeds its parameter.
    /// Value-position typing reads a feed explicitly; subtyping cannot grant
    /// write capability to an ordinary value.
    NotAFeed {
        /// The non-feed type that was required to be a feed place.
        found: Box<Type>,
        /// The feed type demanded.
        required: Box<Type>,
    },
    /// Two function types met whose kinds disagree: a compute function (`⇒`) where a
    /// data collection (`⤇`) is demanded, or the
    /// reverse. The kinds are incomparable, so neither direction is a legal
    /// coercion — a compute function used as a collection would iterate a *declared*
    /// domain the value does not actually cover, and a collection used as a
    /// compute function would lose the invariance its domain is typed under.
    KindMismatch {
        /// The supplied function.
        lhs: Box<Type>,
        /// The function demanded at the position.
        rhs: Box<Type>,
    },
    /// A type met a kind that does not admit it — the `𝑇 :: 𝐾` edge failing. Raised
    /// where the type side becomes known, which is the first moment the question has an
    /// answer: a `List(Int)` annotation demands `UIntRanges`, and a data source's domain
    /// is not a range.
    NotOfKind {
        /// The type that arrived.
        found: Type,
        /// The type kind the position requires it to inhabit.
        type_kind: TypeKind,
    },
    /// Two collections over domains that are not the same domain met at one
    /// position. A data domain is invariant (see
    /// `src/ccl/design/type-inference.md`, "Data domains are invariant"), so
    /// neither collection stands in for the other; their join is a Σ over the two
    /// candidate domains, which is not yet representable. The coalesce-time face
    /// of the same fact — reached when no edge forces the question earlier — is
    /// [`super::coalesce::CoalesceError::DomainJoinConflict`].
    DataDomainMismatch {
        /// The supplied collection's domain.
        lhs: Box<Type>,
        /// The domain demanded at the position.
        rhs: Box<Type>,
        /// The comparison that found them unequal.
        ///
        /// Carried because the two domains can render alike: what separates them is a
        /// binder identity a domain holds and does not print, and an inequality between
        /// two identical-looking types names nothing. Only the reporting layer knows how
        /// the pair will render, so it chooses which of the two to show
        /// ([`crate::ccl::infer::map_constrain_err`]).
        cause: Box<ConstrainError>,
    },
    /// A collection's keys name a binder the edge joins over with no term at the key, where
    /// the keys meet another collection's: the constraint-time face of compaction's
    /// [`JoinViolation`](super::compact::JoinViolation) at a collection's keys, reached when an
    /// edge compares the domain before compaction reads it. Reported ahead of the
    /// [`DataDomainMismatch`](Self::DataDomainMismatch) the comparison finds, which is a
    /// consequence: the joined keys have no answer to compare.
    NoJoinOverBinder {
        /// The joined binders the refinement names.
        binders: Vec<Name>,
        /// The refinement, as written.
        refinement: Refinement,
        /// The construct whose values the join is of.
        site: crate::ccl::subst::JoinSite,
    },
    /// A shape the solver does not compile yet, which the message names. Reported as
    /// [`InferError::Unsupported`](crate::ccl::infer::InferError::Unsupported) rather than
    /// left to an invariant failure further on.
    NotCompiledYet(String),
    /// Collections over distinct domains met as **lower bounds** of one variable — the
    /// arms of a conditional flowing into one join.
    ///
    /// Distinct from [`DataDomainMismatch`](Self::DataDomainMismatch), which is a *demand*:
    /// there `rhs` is the domain a declaration or parameter requires and `lhs` is what was
    /// supplied, so "expected/found" is the sentence. Lower bounds are peers — no arm
    /// required anything of another — and reporting them as a demand picks one arbitrarily
    /// and calls it the requirement.
    ///
    /// The same fact reached at coalesce, when no edge forced the question first, is
    /// [`super::coalesce::CoalesceError::DomainJoinConflict`]. Both convert to one
    /// [`InferError`](crate::ccl::infer::InferError), so which phase noticed does not
    /// change what the user reads — it depends on an arm count and a domain shape, neither
    /// of which is visible in the source.
    DomainJoinConflict {
        /// The domains that have no common answer.
        domains: Vec<Type>,
    },
    /// Types met as lower bounds of one variable that have no join: a family parameter
    /// applied at two different terms, which relate as two type parameters do
    /// (`docs/chl-spec.md`, "Kinds and bounds"). The constraint-time face of coalesce's
    /// [`IncompatibleBounds`](super::coalesce::CoalesceError::IncompatibleBounds), reached where
    /// a trait obligation is offered both.
    NoJoin {
        /// The types with no common type, in the order they arrived.
        types: Vec<Type>,
    },
    /// An operand's type ruled out the last instance of a trait an operator
    /// requires — `1 > "a"`, or `\x -> x + 1` applied to a string.
    ///
    /// Raised from the bound-recording arm that delivered the offending type, so it
    /// fires the moment the program states the conflict rather than at a later phase
    /// that goes looking for it.
    NoTraitInstance {
        /// The trait with no instance left.
        trait_: Trait,
        /// The operand position whose type ruled the last one out.
        position: u8,
        /// The type that arrived there — a base no instance accepts, or a
        /// shape that is not a base at all.
        found: Type,
        /// What that position could still have accepted, given everything already
        /// known about the other operand: the surviving rows' bases, or the product this
        /// trait has already been answered at ([`Trait::is_structural`]).
        accepted: Vec<Type>,
        /// The node whose obligation refused it: an operator, or an ordered loop requiring
        /// `Orderable` of its positions.
        operator: crate::ccl::provenance::NodeId,
    },
    /// A method call failed once its receiver's type arrived: the type's method is one the
    /// call cannot reach (its binding is not in scope at the call, is still being emitted,
    /// or declares another number of parameters, [`super::traits::MethodRow`]), or a second
    /// nominal type reached a receiver the first had selected a method for. The error is
    /// the one the call would have raised had the types been known where the call stands.
    MethodCall(Box<crate::ccl::infer::InferError>),
    /// The SMT solver answered `unknown` for a refinement edge, so the entailment is
    /// neither proven nor refuted ([`Entailment::NotProven`]).
    NotProven {
        /// The supplied type, refinements included.
        lhs: Box<Type>,
        /// The type demanded at the position.
        rhs: Box<Type>,
        /// Boxed to keep this variant off `clippy::result_large_err`'s
        /// threshold: `constrain` returns `Result<(), ConstrainError>` on every
        /// edge it walks, so the enum's size is on the hot path and the payload
        /// is not.
        why: Box<Undecided>,
    },
}

/// Cache of in-progress subtyping checks. Breaks cycles introduced through
/// variable bounds.
///
/// Keyed by the `(lhs, rhs)` pair *by value*. Identity at [`Type::Infer`] is
/// by `uid` (see [`InferVar`]), so this is cycle-safe (a recursive type's
/// graph re-enters through a shared `Infer`, whose hash/eq stop at the uid)
/// and de-dups structurally-equal constraints. Only var-involving pairs are
/// inserted; purely-structural constraints are finite trees that bottom out.
/// σ-aware: each visited `(lhs, rhs)` pair keeps the list of side-morphism
/// pairs it has been constrained under. The same pair under a *different*
/// morphism is a genuinely different constraint (e.g. two discharges of one
/// dependent codomain, `[k ↦ 0]` vs `[k ↦ 1]`) and must not be conflated;
/// the same pair under the *same* morphisms is the recursive/cyclic revisit
/// the cache exists to terminate. Termination: morphisms arising on cyclic
/// (var⇄var) edges are renames over the episode's finite binder set, whose
/// composites saturate; discharges ride acyclic content edges only (their
/// composites grow along lexical nesting depth, not around cycles).
pub struct ConstrainCache {
    edges: HashMap<(Type, Type), Vec<(Subst, Subst)>>,
    /// The binders of the functions whose codomain edges the descent is inside, innermost
    /// last. A bound that would put one of them outside its scope on a variable is a meet or a
    /// join over the binder, which the solver does not compute ([`codomain_binder_gap`]).
    codomain_binders: Vec<Name>,
    /// Which derivation this cache serves: the live solve and a pass-boundary
    /// re-derivation answer `opens_unconditionally` differently
    /// (`src/ccl/design/type-inference.md`, "Where the conversions run").
    derivation: Derivation,
    /// **Γ for each side of the judgment** — what the witnesses in scope range over
    /// (`src/ccl/design/type-inference.md`, "The witness context").
    ///
    /// Two of them because the sides are two types with their own binders: a reference in
    /// `lhs` is classified by the Σs of `lhs`. Carried here rather than as parameters for the
    /// reason `compact_go` carries its refinement scope on the walk's state — the descent is
    /// already threading this, and every arm that does not bind pays nothing.
    ///
    /// **Swapped wherever the descent swaps the sides.** The domain edge relates `d1` to
    /// `d0`, so the contexts trade places with the substitutions.
    lctx: crate::ccl::ty::WitnessContext,
    rctx: crate::ccl::ty::WitnessContext,
    /// **Where each side of the edge being walked came from**: the value on the left and
    /// the demand on the right (`src/ccl/design/diagnostics.md`, "Secondary labels").
    /// A recorded bound takes the origin of its bounding side, and closing an edge over
    /// a stored bound walks on with that bound's origin on its side. Swapped wherever
    /// the descent swaps the sides, as the contexts are.
    origins: (Option<Origin>, Option<Origin>),
    /// Whether the descent has swapped the sides an odd number of times, so that the value is
    /// on the right of the edge being walked and the demand on the left
    /// ([`origins`](Self::origins)). Every walk starts with the value on the left, and every
    /// edge that relates the two sides the other way round runs under
    /// [`swapped`](Self::swapped), so the flag holds on every edge.
    value_on_right: bool,
    /// Whether the edge being walked lies inside the domain edge of two data functions, or
    /// inside the kind premise between their Σ binders. Under
    /// [`Derivation::RefinementBlind`] only such an edge compares refinements.
    in_data_domains: bool,
    /// The origins of the innermost edge that failed, set by the first error to unwind
    /// and read by the caller with [`take_failure`](Self::take_failure).
    failure: Option<(Option<Origin>, Option<Origin>)>,
    /// The barrier variable upper bounds recorded since [`at`](Self::at), each as its
    /// variable and its index among its upper bounds ([`InferVar::barrier_uppers`]), awaiting
    /// the report the edge's
    /// caller gives them ([`report_recorded`](Self::report_recorded)).
    unreported: Vec<(Rc<InferVar>, usize)>,
    /// The proxies extrusion has made in the current constraint walk, per target level.
    ///
    /// A proxy is linked to its original by a bound, so a bound the original gains later
    /// in the walk still reaches it: one proxy per variable, polarity and level serves
    /// every edge of the walk that crosses that level. A cache per extrusion instead
    /// copies a variable once per edge that reaches it, and a specialization's pin
    /// reaches the clones of earlier specializations along many edges. Cleared at each
    /// walk's entry: this cache lives across walks, and a proxy minted inside a `let` that
    /// has since been generalized must not stand in for its original anywhere else.
    extruded: HashMap<Level, ExtrudeCache>,
    /// Whether a `Fun`/`Fun` edge relates the two sides' capabilities. A specialization pin does
    /// not: uses that differ only in what they cause share one clone, and relating their
    /// capabilities through it would give each the others' ([`Self::without_capabilities`]).
    relates_capabilities: bool,
    /// Whether a lower bound arriving at a variable is checked against its guarded bounds. A
    /// pin's is not ([`Self::without_guarded_checks`]).
    checks_guarded: bool,
    /// Whether the edge being walked is a position, a field or a refinement's base inside an edge
    /// between two products, whose root decides every refinement the walk passes over
    /// ([`constrain_product_root`]).
    within_product: bool,
    /// Set by a product edge just before it walks one of its positions, fields or refinement
    /// bases ([`constrain_within_product`]), and taken by the next [`constrain_go`]. Every other
    /// edge, a function's domain and codomain and a variable's closure included, finds it unset
    /// and is decided where it is drawn.
    next_within_product: bool,
    /// The value side of the product edge being walked, bound once under a fresh name, with its
    /// type as the root reads it: each dependent tuple's components read through that name
    /// ([`constrain_product_root`]). A dependent tuple's component is bound at its path from it,
    /// so a function or variant inside a later component reads every fact the whole value
    /// states ([`ComponentScope`]).
    product_value: Option<(Name, Type)>,
    /// The path from the product edge's root to the part being walked.
    product_path: Vec<FieldKey>,
    /// The context the edge being walked is judged in, innermost last, which each entailment
    /// question records ([`EntailmentAsked::context`]).
    #[cfg(any(test, feature = "test-helpers"))]
    asked_context: Vec<AskedBinder>,
}

/// The derivation a [`ConstrainCache`] serves: what the solver is doing when it
/// draws an edge, which is what that question is answered against.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Derivation {
    /// Emission and its specialization pins — where a recorded bound becomes
    /// solved output.
    LiveSolve,
    /// A pass-boundary re-derivation over a whole tree: it reconciles types two
    /// passes spelled in different coordinates, but every binder the tree's
    /// refinements reference is a binder the walk itself can enter.
    PostPass,
    /// A [`PostPass`](Self::PostPass) re-derivation after [`crate::ccl::erase_refinements`],
    /// which keeps refinements on data function domains only. A refined type relates by its
    /// base, except inside an edge between the domains of two data functions, where both sides
    /// kept their refinements ([`ConstrainCache::in_data_domains`]).
    RefinementBlind,
}

impl Derivation {
    /// Whether a closed `Fun`/`Fun` codomain opens unconditionally rather than
    /// only toward a side carrying inference variables. A re-derivation is
    /// reconciling two passes' spellings of one type; the live solve is not, and
    /// opening a concrete pair at display names lets a free reference sharing a
    /// binder's spelling capture the reopened index.
    fn opens_unconditionally(self) -> bool {
        self != Derivation::LiveSolve
    }
}

impl ConstrainCache {
    #[allow(clippy::new_without_default)]
    pub fn new() -> Self {
        Self::for_derivation(Derivation::LiveSolve)
    }

    /// The cache for one of the re-derivations — see [`Derivation`] for what
    /// each one changes.
    pub fn for_derivation(derivation: Derivation) -> Self {
        Self {
            edges: HashMap::new(),
            codomain_binders: Vec::new(),
            derivation,
            lctx: crate::ccl::ty::WitnessContext::default(),
            rctx: crate::ccl::ty::WitnessContext::default(),
            origins: (None, None),
            value_on_right: false,
            in_data_domains: false,
            failure: None,
            unreported: Vec::new(),
            extruded: HashMap::new(),
            relates_capabilities: true,
            checks_guarded: true,
            within_product: false,
            next_within_product: false,
            product_value: None,
            product_path: Vec::new(),
            #[cfg(any(test, feature = "test-helpers"))]
            asked_context: Vec::new(),
        }
    }

    /// This cache, relating no capabilities: each use's capabilities were collected apart at its
    /// instantiation, and a pin relates only what chooses its clone.
    pub fn without_capabilities(mut self) -> Self {
        self.relates_capabilities = false;
        self
    }

    /// This cache, checking no lower bound against a guarded bound. A guarded bound restricts
    /// the values that reach its holder, and a pin chooses the type of a position that no value
    /// reaches, so no value arrives with the type it adds. The bound's base edge is ordinary
    /// and still applies (`src/ccl/design/type-inference.md`, "A variable base takes a guarded
    /// bound").
    pub fn without_guarded_checks(mut self) -> Self {
        self.checks_guarded = false;
        self
    }

    /// Draw the next edge with its value from `value` and its demand from `demand`:
    /// ordinarily both the expression whose typing rule draws it. Clears any failure an
    /// earlier edge left unread.
    pub fn at(&mut self, value: Option<Origin>, demand: Option<Origin>) -> &mut Self {
        self.origins = (value, demand);
        self.failure = None;
        self.unreported.clear();
        self
    }

    /// Give each barrier variable upper bound recorded since [`at`](Self::at) the report
    /// `report` builds: the error the edge raises when it fails as it is drawn. A barrier
    /// variable's upper bound is checked after emission
    /// (`solver::barrier::solve_barrier_vars`), so a failure there reports what the edge's
    /// caller would have. `report` runs only when a bound was recorded.
    /// Whether an edge recorded a barrier bound that no report has been stamped on yet.
    pub fn holds_unreported(&self) -> bool {
        !self.unreported.is_empty()
    }

    pub fn report_recorded(&mut self, solver: &mut Solver, report: impl FnOnce() -> EdgeReport) {
        if !self.unreported.is_empty() {
            self.stamp_recorded(solver, &Rc::new(report()));
        }
    }

    fn stamp_recorded(&mut self, solver: &mut Solver, report: &Rc<EdgeReport>) {
        for (barrier, index) in self.unreported.drain(..) {
            barrier.report_upper(solver, index, Rc::clone(report));
        }
    }

    /// The origins of the innermost edge of the last failure: the value's and the
    /// demand's.
    pub fn take_failure(&mut self) -> (Option<Origin>, Option<Origin>) {
        self.failure.take().unwrap_or_default()
    }

    /// Run `f` walking an edge whose sides came from `origins`, each falling back to the
    /// current side's where it is unknown.
    fn with_origins<R>(
        &mut self,
        origins: (Option<Origin>, Option<Origin>),
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        let saved = self.origins;
        self.origins = (origins.0.or(saved.0), origins.1.or(saved.1));
        let out = f(self);
        self.origins = saved;
        out
    }

    /// Record the current edge's origins as the failure's, unless an edge deeper in the
    /// walk already did.
    pub(super) fn note_failure(&mut self) {
        if self.failure.is_none() {
            self.failure = Some(self.origins);
        }
    }

    /// [`note_failure`](Self::note_failure) with each side replaced where known: a trait
    /// obligation demands from where it was stated, and a contribution it was offered
    /// may come from a stored bound rather than the edge being drawn.
    pub(super) fn note_failure_with(&mut self, value: Option<Origin>, demand: Option<Origin>) {
        if self.failure.is_none() {
            self.failure = Some((value.or(self.origins.0), demand.or(self.origins.1)));
        }
    }

    /// The composite-substitution bridges recorded for a subtyping edge,
    /// inserting an empty list on first visit. This is the cycle breaker: a
    /// re-entry on the same `(lhs, rhs)` pair finds its in-progress entry rather
    /// than recursing forever.
    fn edge_bridges(&mut self, lhs: Type, rhs: Type) -> &mut Vec<(Subst, Subst)> {
        self.edges.entry((lhs, rhs)).or_default()
    }

    /// Start both sides' Γ from `ctx` — for a caller that knows what encloses the types it
    /// is relating, which an edge drawn between parts of a tree does and this cache cannot.
    pub fn seed_context(&mut self, ctx: &crate::ccl::ty::WitnessContext) {
        self.lctx = ctx.clone();
        self.rctx = ctx.clone();
    }

    /// Run `f` under each side's Γ extended by that side's binders — the judgment made
    /// inside a Σ is made under what the Σ binds.
    fn under<R>(
        &mut self,
        lhs: &[crate::ccl::ty::Witness],
        rhs: &[crate::ccl::ty::Witness],
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        let (l, r) = (self.lctx.clone(), self.rctx.clone());
        self.lctx = l.extended(lhs);
        self.rctx = r.extended(rhs);
        let out = f(self);
        self.lctx = l;
        self.rctx = r;
        out
    }

    /// Run `f` with [`in_data_domains`](Self::in_data_domains) set when `both_data`, restoring
    /// it after.
    fn within_data_domains<R>(&mut self, both_data: bool, f: impl FnOnce(&mut Self) -> R) -> R {
        let previous = self.in_data_domains;
        self.in_data_domains |= both_data;
        let out = f(self);
        self.in_data_domains = previous;
        out
    }

    /// Whether the edge being walked relates refined types by their bases: under
    /// [`Derivation::RefinementBlind`], outside the domains of two data functions.
    fn refinement_blind(&self) -> bool {
        self.derivation == Derivation::RefinementBlind && !self.in_data_domains
    }

    /// Run `f` deciding its edges where they are drawn, outside any product edge being walked:
    /// for a check that reaches [`constrain_refined`] without passing through [`constrain_go`].
    fn outside_product<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let previous = std::mem::replace(&mut self.within_product, false);
        let out = f(self);
        self.within_product = previous;
        out
    }

    /// Run `f` with the two sides traded, for a descent that relates them the other way
    /// round: a contravariant domain or argument edge, which already swaps the substitutions,
    /// and the reversed direction of an invariant pair.
    fn swapped<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        std::mem::swap(&mut self.lctx, &mut self.rctx);
        let (l, r) = self.origins;
        self.origins = (r, l);
        self.value_on_right = !self.value_on_right;
        let out = f(self);
        std::mem::swap(&mut self.lctx, &mut self.rctx);
        self.origins = (l, r);
        self.value_on_right = !self.value_on_right;
        out
    }

    /// Run `f` over a tuple's positions, and leave the recorded context as it was. Each position
    /// `f` relates is an earlier position of the ones after it ([`Self::passed_position`]).
    fn over_positions<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        #[cfg(any(test, feature = "test-helpers"))]
        let depth = self.asked_context.len();
        let out = f(self);
        #[cfg(any(test, feature = "test-helpers"))]
        self.asked_context.truncate(depth);
        out
    }

    /// Position `𝑖` of the tuple at the product path is related: the positions after it are
    /// judged with it as an earlier position, read by `name` where a dependent tuple names it.
    fn passed_position(&mut self, i: usize, name: Option<&Name>) {
        #[cfg(any(test, feature = "test-helpers"))]
        {
            let mut at = self.product_path.clone();
            at.push(FieldKey::Index(i));
            self.asked_context
                .push(AskedBinder::Alias(at, name.cloned()));
        }
        #[cfg(not(any(test, feature = "test-helpers")))]
        let _ = (i, name);
    }
}

/// Cache for [`extrude`], keyed by the polar pair (variable uid, polarity).
///
/// Each polarity gets its own extruded copy so positive and negative
/// occurrences of the same variable can be approximated independently
/// (see Parreaux 2020 §3.4).
#[derive(Debug, Default)]
pub struct ExtrudeCache {
    /// Original inference variable → its proxy at the target level, a barrier variable's
    /// included. Registered before the proxy's bounds are extruded, so a bound reaching the
    /// original again resolves to the proxy.
    pub vars: HashMap<(InferVarId, bool), Rc<InferVar>>,
    /// Original funkind variable → its proxy at the target level, by direction, as `vars`.
    pub kinds: HashMap<(crate::ccl::ty::FunKindVarId, bool), Rc<crate::ccl::ty::FunKindVar>>,
    /// Original capability variable → its proxy at the target level, by direction, as `vars`.
    pub capabilities: HashMap<
        (crate::ccl::capabilities::CapabilityVarId, bool),
        Rc<crate::ccl::capabilities::CapabilityVar>,
    >,
}

impl ExtrudeCache {
    pub fn new() -> Self {
        Self::default()
    }
}

/// `outer` with the earlier components of a dependent tuple bound at the types the value's
/// components have, so a later component's refinement reads them as the value's own: `(1, 5)`
/// meets `{(a: Int), (b: {Int where _ >= a})}` with `a` at `{Int where _ == 1}`.
struct ComponentScope<'a> {
    outer: &'a dyn ScopeEnv,
    /// Each earlier component's name, its type at the value, and its path from the product
    /// edge's root.
    components: Vec<(Name, Type, Vec<FieldKey>)>,
    /// The product edge's value side, which a component's type is tied to at the component's
    /// path where the scope answers it ([`tied_to`]).
    value: Option<(Name, Type)>,
}

impl ComponentScope<'_> {
    /// A mismatch leaving this component scope reads its temporary binders at their
    /// literal values. Captured names from the outer scope keep their written spelling.
    fn mismatch_at_values(&self, solver: &mut Solver, error: ConstrainError) -> ConstrainError {
        let ConstrainError::Mismatch { lhs, rhs } = error else {
            return error;
        };
        let values: HashMap<_, _> = self
            .components
            .iter()
            .filter_map(|(name, ty, _)| {
                let value = crate::ccl::ty::singleton_value(ty)?;
                Some((name.clone(), value.clone_preserving_ids()))
            })
            .collect();
        let substitution = {
            let _copies = crate::ccl::provenance::copy_frame("infer.argument_diagnostic");
            Subst::discharging(&values, crate::ccl::Ids::Fresh)
        };
        ConstrainError::Mismatch {
            lhs: Box::new(substitution.apply_type_in(solver, &lhs)),
            rhs: Box::new(substitution.apply_type_in(solver, &rhs)),
        }
    }
}

impl ScopeEnv for ComponentScope<'_> {
    fn binder_type(&self, solver: &mut Solver, name: &Name) -> Option<Type> {
        if let Some((_, ty, at)) = self.components.iter().rev().find(|(n, _, _)| n == name) {
            return Some(match &self.value {
                Some((root, _)) => tied_to(ty.clone(), root, at),
                None => ty.clone(),
            });
        }
        match &self.value {
            Some((root, ty)) if root == name => Some(ty.clone()),
            _ => self.outer.binder_type(solver, name),
        }
    }
    fn facts(&self) -> Vec<TypedExpr> {
        self.outer.facts()
    }
}

/// `outer` with a function's binder bound at the domain the right side states, so two codomains
/// are compared at every input the right side accepts (`src/ccl/design/type-inference.md`,
/// "A codomain is judged under its binder"). The binder is read by name, the names `names` lists,
/// and as `PiBound` 0. A binder further out is `outer`'s, read one crossing nearer, and every type
/// `outer` answers is read one crossing further in.
struct CodomainScope<'a> {
    outer: &'a dyn ScopeEnv,
    /// Each name a codomain reads the input by, with the parameter it reads (`None` for the
    /// whole input).
    names: Vec<(Name, Option<u32>)>,
    /// The right side's domain, read under `subst`, the right side's substitution.
    domain: &'a Type,
    subst: &'a Subst,
}

impl<'a> CodomainScope<'a> {
    /// The scope the codomains `lhs` and `rhs`, of `lhs_binder`'s function and `rhs_binder`'s, are
    /// compared in. A binder's name reads the input only where its side's codomain reads the input
    /// by it. A closed codomain reads its binder as `PiBound` 0, so the binder's spelling in the
    /// other side's codomain is a free name that the binder does not capture. The left side's names
    /// are aligned onto the right side's (`Subst::aligned_binders`): a left name reads the input
    /// only where no right name stands at its position, and a right name reads it where the left
    /// name at its position does.
    fn new(
        outer: &'a dyn ScopeEnv,
        (lhs_binder, lhs): (&FunBinder, &Type),
        (rhs_binder, rhs): (&FunBinder, &Type),
        domain: &'a Type,
        subst: &'a Subst,
    ) -> Self {
        let reads = |binder: &FunBinder| -> Vec<(Name, Option<u32>)> {
            match binder {
                FunBinder::None => Vec::new(),
                FunBinder::Whole(n) => vec![(n.clone(), None)],
                FunBinder::Parameters(ps) => ps
                    .iter()
                    .enumerate()
                    .filter_map(|(j, p)| {
                        let j = u32::try_from(j).expect("a parameter list's length fits u32");
                        p.clone().map(|p| (p, Some(j)))
                    })
                    .collect(),
            }
        };
        let read_in =
            |n: &Name, codomain: &Type| crate::ccl::ccl_utils::is_free_in_type(n, codomain);
        let aligned = match (lhs_binder, rhs_binder) {
            (FunBinder::Whole(_), FunBinder::Whole(_)) => true,
            (FunBinder::Parameters(ks), FunBinder::Parameters(xs)) => ks.len() == xs.len(),
            _ => false,
        };
        let (left, right) = (reads(lhs_binder), reads(rhs_binder));
        let mut names: Vec<(Name, Option<u32>)> = right
            .iter()
            .filter(|(n, component)| {
                read_in(n, rhs)
                    || (aligned && left.iter().any(|(m, c)| c == component && read_in(m, lhs)))
            })
            .cloned()
            .collect();
        for (n, component) in left {
            let renamed = aligned && right.iter().any(|(_, c)| *c == component);
            if !renamed && read_in(&n, lhs) {
                names.push((n, component));
            }
        }
        CodomainScope {
            outer,
            names,
            domain,
            subst,
        }
    }

    /// The type of the input, or of its parameter `component`, in the codomain's frame, where
    /// `PiBound` 0 is the whole input. The input reads its dependent tuples' components through
    /// `PiBound` 0, and a parameter is the input's position. Every other name the scope binds the
    /// input or a parameter by is tied to `PiBound` 0 at its path ([`tied_to`]), so it reads
    /// every fact the domain states there.
    fn input(&self, solver: &mut Solver, name: &Name, component: Option<u32>) -> Option<Type> {
        let domain = self.subst.apply_type_in(solver, self.domain);
        let domain =
            crate::ccl::subst::weaken_pi_binders_to_compare(solver, &domain, 1).into_owned();
        let whole = Name::pi_bound_bare(0);
        let read = bound_view(solver, &domain, &whole).unwrap_or(domain);
        match component {
            None if *name == whole => Some(read),
            None => Some(tied_to(read, &whole, &[])),
            Some(j) => {
                let j = j as usize;
                let Type::Tuple(ts) = read.peel_refinements() else {
                    return None;
                };
                Some(tied_to(ts.get(j)?.clone(), &whole, &[FieldKey::Index(j)]))
            }
        }
    }

    /// A type `outer` answers, read one crossing further in.
    fn inward(solver: &mut Solver, ty: Type) -> Type {
        crate::ccl::subst::weaken_pi_binders_to_compare(solver, &ty, 1).into_owned()
    }
}

impl ScopeEnv for CodomainScope<'_> {
    fn binder_type(&self, solver: &mut Solver, name: &Name) -> Option<Type> {
        if let Some((_, component)) = self.names.iter().find(|(n, _)| n == name) {
            return self.input(solver, name, *component);
        }
        if let Name::PiBound(r) = name {
            return match r.index.checked_sub(1) {
                None => self.input(solver, name, r.component),
                Some(index) => {
                    let further = Name::PiBound(crate::ccl::names::PiRef { index, ..r.clone() });
                    let ty = self.outer.binder_type(solver, &further)?;
                    Some(Self::inward(solver, ty))
                }
            };
        }
        let ty = self.outer.binder_type(solver, name)?;
        Some(Self::inward(solver, ty))
    }
    fn facts(&self) -> Vec<TypedExpr> {
        let facts = self.outer.facts();
        assert!(
            facts.iter().all(|f| {
                !crate::ccl::ccl_utils::free_names(f)
                    .iter()
                    .any(|n| matches!(n, Name::PiBound(_)))
            }),
            "a scope's facts read the binders it names, so none reads a function's binder by \
             index and none moves when the codomain is entered"
        );
        facts
    }
}

/// Constrain `lhs <: rhs`, mutating variable bounds in place.
///
/// The cache argument breaks cycles; pass a fresh empty `HashSet` at
/// the top of each constraint emission and reuse it for the recursive
/// subtyping the rule fires.
///
/// Supplies [`NoScope`]: no scope to resolve a refinement's free names against, so a
/// refinement deficit's query assumes nothing about them. A caller holding the lexical
/// scope uses [`constrain_subtype_in`], or [`constrain_subtype_under_in`] where the two
/// sides are parts of a type it has taken apart.
pub fn constrain_subtype(
    solver: &mut Solver,
    lhs: &Type,
    rhs: &Type,
    cache: &mut ConstrainCache,
) -> Result<(), ConstrainError> {
    constrain_subtype_in(solver, lhs, rhs, cache, &NoScope)
}

/// [`constrain_subtype`] with the lexical scope the edge is drawn in.
///
/// The scope reaches exactly one rule: the refinement deficit's semantic
/// fallback, where `Γ ⊢ ⋀S₁ ⇒ ⋀S₂` is decided against what the scope knows
/// about the free names the two sides' predicates mention (see
/// [`smt_sub`](super::smt::smt_sub)). A caller with no scope uses
/// [`constrain_subtype`].
pub fn constrain_subtype_in(
    solver: &mut Solver,
    lhs: &Type,
    rhs: &Type,
    cache: &mut ConstrainCache,
    scope: &dyn ScopeEnv,
) -> Result<(), ConstrainError> {
    cache.extruded.clear();
    solver.write(|solver| constrain_go(solver, lhs, rhs, &Subst::id(), &Subst::id(), cache, scope))
}

/// [`constrain_subtype_in`] with `rhs` read under `rhs_subst`: an argument against its
/// parameter, whose type reads the parameters before it, discharged at their arguments.
pub fn constrain_subtype_discharged_in(
    solver: &mut Solver,
    lhs: &Type,
    rhs: &Type,
    rhs_subst: &Subst,
    cache: &mut ConstrainCache,
    scope: &dyn ScopeEnv,
) -> Result<(), ConstrainError> {
    cache.extruded.clear();
    solver.write(|solver| constrain_go(solver, lhs, rhs, &Subst::id(), rhs_subst, cache, scope))
}

/// Relabel a parameter-list domain's binders to those of another list. Return the
/// renames separately: the constraint edge must carry them to live variables as well as
/// to the terms in a parameter's type.
fn onto_parameter_names(domain: &Type, from: &FunBinder, to: &FunBinder) -> Option<(Type, Subst)> {
    let (FunBinder::Parameters(from), FunBinder::Parameters(to)) = (from, to) else {
        return None;
    };
    let Type::DepTuple(components) = domain else {
        return None;
    };
    if components.len() != to.len() || from.len() != to.len() {
        return None;
    }
    let renames = components
        .iter()
        .map(|(name, _)| name)
        .chain(from)
        .zip(to.iter().chain(to))
        .fold(Subst::id(), |s, (from, to)| match (from, to) {
            (Some(from), Some(to)) if from != to => s.extended_rename(from, to),
            _ => s,
        });
    Some((
        Type::DepTuple(
            components
                .iter()
                .zip(to)
                .map(|((name, ty), to)| (to.clone().or_else(|| name.clone()), ty.clone()))
                .collect(),
        ),
        renames,
    ))
}

/// Check a barrier variable's upper bound against `resolved`, the type the variable resolved to:
/// `resolved‹upper.self_subst› <: upper.ty‹upper.ty_subst›`, the edge the bound recorded
/// with `resolved` in the variable's place. `value` is where `resolved` came from.
///
/// An upper bound the check records on another barrier variable reports what `upper` does:
/// it is the same edge, carried further.
pub(super) fn constrain_opaque_upper(
    solver: &mut Solver,
    resolved: &Type,
    value: Option<Origin>,
    upper: &BarrierUpper,
    cache: &mut ConstrainCache,
) -> Result<(), ConstrainError> {
    let bound = &upper.bound;
    cache.at(value, bound.origin);
    let result = constrain_go(
        solver,
        resolved,
        &bound.ty,
        &bound.self_subst,
        &bound.ty_subst,
        cache,
        &NoScope,
    );
    if let Some(report) = &upper.report {
        cache.stamp_recorded(solver, report);
    }
    result
}

/// [`constrain_subtype`], with both sides judged **under `binders`** and in `scope`.
///
/// For an edge drawn between parts of a type the caller has already taken apart: a function's
/// domain compared on its own is a reference stripped of the Σ that classifies it, so the
/// caller that still holds the function says what binds it
/// (`src/ccl/design/type-inference.md`, "The witness context").
///
/// `scope` is the lexical environment the deficit rule's semantic fallback reads, exactly
/// as in [`constrain_subtype_in`]; [`NoScope`] leaves the query
/// running with nothing assumed about the names its predicates mention.
pub fn constrain_subtype_under_in(
    solver: &mut Solver,
    lhs: &Type,
    rhs: &Type,
    lhs_binders: &[crate::ccl::ty::Witness],
    rhs_binders: &[crate::ccl::ty::Witness],
    cache: &mut ConstrainCache,
    scope: &dyn ScopeEnv,
) -> Result<(), ConstrainError> {
    // **The right side's binders are instantiated by the left.** A caller relating a value
    // to a shape written over binders — an application's argument against the domain it
    // lands in — is instantiating those binders, and the instance is the left side. Reading
    // the instantiation off the two types is what puts both sides in one spelling, so the
    // reference comparison below is name equality rather than two unrelated names.
    let instantiation = witness_instantiation(rhs, lhs, rhs_binders);
    cache.extruded.clear();
    solver.write(|solver| {
        cache.under(lhs_binders, rhs_binders, |cache| {
            constrain_go(solver, lhs, rhs, &Subst::id(), &instantiation, cache, scope)
        })
    })
}

/// The renaming that instantiates `pattern`'s binders from `instance`, by walking the two
/// together: wherever the pattern names one of `binders`, the instance says what it is.
///
/// Structural and partial. A position the two do not share contributes nothing — the
/// comparison then reports the disagreement it is there to report — and a binder the pattern
/// never names is left alone, since nothing instantiated it.
fn witness_instantiation(
    pattern: &Type,
    instance: &Type,
    binders: &[crate::ccl::ty::Witness],
) -> Subst {
    fn go(pattern: &Type, instance: &Type, binders: &[crate::ccl::ty::WitnessId], out: &mut Subst) {
        if let Type::WitnessRef(p) = pattern {
            if binders.contains(p)
                && let Type::WitnessRef(i) = instance
                && p != i
            {
                *out = out.extended_witness_rename(p, i);
            }
            return;
        }
        // One frame per constructor pair, so only positions the two share are visited.
        match (pattern, instance) {
            (Type::Refinement(pb, _), _) => go(pb, instance, binders, out),
            (_, Type::Refinement(ib, _)) => go(pattern, ib, binders, out),
            _ => {
                for part in crate::ccl::pairing::paired_parts(pattern, instance)
                    .map(|p| p.parts)
                    .unwrap_or_default()
                {
                    go(part.left, part.right, binders, out);
                }
            }
        }
    }
    let ids: Vec<crate::ccl::ty::WitnessId> = binders.iter().map(|w| *w.id()).collect();
    let mut out = Subst::id();
    go(pattern, instance, &ids, &mut out);
    out
}

/// The substitution from the far side of an edge to the holder's frame, as the type bound
/// renders it. Function kinds and capability keys use the same correspondence.
fn edge_subst(solver: &mut Solver, own: &Subst, far: &Type, far_subst: &Subst) -> Subst {
    if own.is_id() && far_subst.is_id() {
        return Subst::id();
    }
    Bound::edge(solver, own.clone(), far.clone(), far_subst.clone()).render_subst(solver)
}

/// Capabilities are covariant: a function that does less stands where one that may do more is
/// expected, so what the left side's capabilities hold flows into the right side's
/// (`src/ccl/design/type-inference.md`, "Capability variables").
///
/// A known set on the right is a ceiling only where a written clause states it, and no
/// clause is written yet, so a known right side records nothing.
// Kept out of line: `constrain_go_impl` recurses through every type, and the edge's
// `Filter` would otherwise widen each of its frames.
#[inline(never)]
fn constrain_capabilities(
    solver: &mut Solver,
    e0: &Capabilities,
    e1: &Capabilities,
    sl: &Subst,
    sr: &Subst,
    cache: &ConstrainCache,
) {
    if !cache.relates_capabilities {
        return;
    }
    match (e0.repr(), e1.repr()) {
        // Each label crossing the edge entered at the value's node: an argument passed where
        // a written function type bounds it is where a label beyond the bound is reported.
        (Repr::Var(v0), Repr::Var(v1)) => {
            let keys = KeyTransport::edge(sl, sr, |name| v1.binds_key(name));
            v1.flows_from(
                solver,
                v0,
                Filter {
                    at: match cache.origins.0 {
                        Some(Origin::Node(node)) => Some(node),
                        _ => None,
                    },
                    keys,
                    ..Filter::default()
                },
            );
        }
        (Repr::Known(set), Repr::Var(v1)) => {
            let filter = Filter {
                keys: KeyTransport::edge(sl, sr, |name| v1.binds_key(name)),
                ..Filter::default()
            };
            for item in set.items() {
                if let Some(item) = filter.pass(solver, &LocatedCapability { item, at: None }) {
                    v1.record(solver, item);
                }
            }
        }
        // A known set is a type the compiler built or materialized, which bounds nothing: a
        // written type's clauses are normalized to a bounded variable
        // (`InferCtx::normalize_annotation`).
        (_, Repr::Known(_)) => {}
        (Repr::Written(_), _) | (_, Repr::Written(_)) => {
            unreachable!("written clauses are normalized before the solver relates them")
        }
        (Repr::Children(_), _) | (_, Repr::Children(_)) => {
            unreachable!("a union of a node's children's capabilities is in no type")
        }
    }
}

/// Relate two function kinds by **recording the edge**, and nothing else.
///
/// Whether the two are compatible, how many binders each is over, and what those binders
/// range over are all read off the bounds once the kind graph is closed — not decided here,
/// where a kind may not have been reached yet. The binder correspondence between them is
/// derived then too, for the same reason: its positions do not exist until an arity does.
///
/// A concrete pair is the one thing settled at the edge, since neither side can learn
/// anything later: two kinds that denote different points of the lattice have no common
/// function, whichever side is which.
fn constrain_fun_kind(
    solver: &mut Solver,
    k0: &FunKind,
    k1: &FunKind,
    lhs: &Type,
    rhs: &Type,
    sl: &Subst,
    sr: &Subst,
) -> Result<(), ConstrainError> {
    let mismatch = || ConstrainError::KindMismatch {
        lhs: Box::new(lhs.clone()),
        rhs: Box::new(rhs.clone()),
    };
    match (k0, k1) {
        // **Two variables meeting are one kind**, so the edge is recorded on both: the
        // lattice is flat, an edge fixes a variable rather than bounding it, and which side
        // a fact arrived on says nothing about which variable it is about
        // (`src/ccl/design/type-inference.md`, "Consuming a sum: pinning the consumer's
        // kind"). Recording one side leaves the other reading nothing, so a pin that
        // reaches either end after the edge is drawn never crosses it.
        (FunKind::Var(v0), FunKind::Var(v1)) => {
            let transport = edge_subst(solver, sl, rhs, sr);
            v0.record_under(solver, k1.clone(), false, transport);
            let transport = edge_subst(solver, sr, lhs, sl);
            v1.record_under(solver, k0.clone(), true, transport);
        }
        (FunKind::Var(v), other) if matches!(k0, FunKind::Var(_)) => {
            let transport = edge_subst(solver, sl, rhs, sr);
            v.record_under(solver, other.clone(), false, transport);
        }
        (other, FunKind::Var(v)) => {
            let transport = edge_subst(solver, sr, lhs, sl);
            v.record_under(solver, other.clone(), true, transport);
        }
        // Both concrete: a compute function is not a collection, a plain collection is not a sum —
        // entering one is a term — and two sums of different width are two types. Nothing
        // arriving later can change any of that.
        _ if k0.resolved_in(solver) == k1.resolved_in(solver) => return Ok(()),
        _ => return Err(mismatch()),
    }
    // **A kind required to be two points is rejected at the edge that completed it.** A
    // consumer is minted pinned `Data` ([`FunKind::fresh_data`]), so a compute function reaching
    // one is this rejection — the same one a concrete pair is, reported where both sides can
    // still be named rather than left for coalesce, which reaches a conflicted variable only
    // where some position happens to materialize from it.
    //
    // **However many variables lie between the two ends.** [`FunKindVar::resolved`] folds the
    // whole component, so one contribution settles nothing and a variable in the middle
    // hides nothing: the question this asks is the same question at every edge. What the
    // arms above must not do is *copy* one side's point onto the other — that answers from
    // the points that happen to have arrived and drops every one that arrives later, which
    // is why the edge is recorded and the join taken at the read.
    //
    // Reading it here is sound because `Conflict` **absorbs** in [`KindPin::join`] and
    // contributions are only ever appended, so a component that has reached it can never
    // leave, and the first edge to observe it is the one that completed it.
    if k0.resolved_in(solver) == KindPin::Conflict || k1.resolved_in(solver) == KindPin::Conflict {
        return Err(mismatch());
    }
    Ok(())
}

/// Whether `d` is a variable that names one data domain ([`InferVar::names_domain`]), whose
/// edges are invariant before any kind reaches it.
fn named_domain(solver: &mut Solver, d: &Type) -> bool {
    matches!(d, Type::Infer(v) if v.names_domain(solver))
}

/// Bridge the holder gap when chaining two edges through one variable.
///
/// A lower entry `L‹σ_L› <: V‹lo›` and an upper entry `V‹hi› <: U‹σ_U›`
/// relate *different views* of `V` unless `lo == hi`. Transitivity needs the
/// two views reconciled; the returned bridge `(τ_L, τ_U)` is composed onto the
/// lower and upper **content** sides respectively, yielding the closure edge
/// `L‹τ_L∘σ_L› <: U‹τ_U∘σ_U›`.
///
/// The bridge is a common instance of `V‹lo›` and `V‹hi›`: `lo; τ_L` and `hi; τ_U` act alike on
/// `V`. Substitution application is monotone w.r.t. subtyping, so applying `τ_L` to both sides of
/// the lower edge and `τ_U` to both sides of the upper one meets them at that instance. Each rule
/// below reads a common instance off the two directly:
/// - equal morphisms need no bridge (covers two entries that arrived under
///   the *same* discharge);
/// - an invertible `lo` (identity or rename) moves the lower into the upper's
///   frame: `τ_L = hi ∘ lo⁻¹` — the common case;
/// - otherwise an invertible `hi` moves the upper into the lower's frame:
///   `τ_U = lo ∘ hi⁻¹`. A discharge lands on a holder side at every contravariant edge swap, and
///   `V <: U` and `L <: V‹[x↦k]›` derive `L <: U‹[x↦k]›`, which keeps what `L`'s side knows of
///   `k`: an argument meeting a parameter whose type reads an earlier parameter knows the
///   earlier argument;
/// - two non-invertible morphisms meet where their discharges do ([`Subst::common_instance`]):
///   each is its discharges, read back into `V`'s frame, then its renames, and two discharge
///   parts of disjoint binders meet at the instance where each takes the other's entries. A
///   feed parameter's call-site rename meets the join of a binder the feed crosses, and a call's
///   discharge of a definition's parameters meets a body's discharge of a parameter's own
///   parameter to one of them, through a copy's renames of the definition's binders or not;
/// - two morphisms with equal discharge parts meet through whichever rename part inverts;
/// - morphisms with no common instance read off them relate two instances of `V` between which
///   nothing follows: `L <: V[x ↦ 𝑎]` and `V[x ↦ 𝑏] <: U` say nothing about `L` and `U`, so
///   there is no bridge (`None`) and the closure draws no edge.
fn bridge_holder_gap(
    solver: &mut Solver,
    lo: &Subst,
    hi: &Subst,
    holder: Option<&InferVar>,
) -> Option<(Subst, Subst)> {
    if lo == hi {
        return Some((Subst::id(), Subst::id()));
    }
    // **Two views that act alike on the holder state one instance of it.** A discharge whose
    // binder the holder cannot name leaves the holder unchanged, so where the views differ only
    // there, `𝐿 <: 𝑉‹lo›` and `𝑉‹hi› <: 𝑈` meet at one type and `𝐿 <: 𝑈` needs no transport.
    if let Some(v) = holder
        && lo.acting_on(solver, v) == hi.acting_on(solver, v)
    {
        return Some((Subst::id(), Subst::id()));
    }
    if let Some(lo_inv) = lo.invert() {
        return Some((Subst::then(solver, &lo_inv, hi), Subst::id()));
    }
    // **A discharge on the lower view moves the upper, not the lower.** `𝐿 <: 𝑉‹[𝑥 ↦ 𝑘]›` and
    // `𝑉 <: 𝑈` derive `𝐿 <: 𝑈‹[𝑥 ↦ 𝑘]›`. A discharge has no inverse, so `𝐿` cannot move into
    // `𝑉`'s frame, and it need not: `𝐿` keeps what it knows of `𝑘`, as an argument meeting a
    // parameter whose type reads an earlier parameter knows the earlier argument and the
    // parameter's frame does not (`Typing::apply`).
    if let Some(hi_inv) = hi.invert() {
        return Some((Subst::id(), Subst::then(solver, &hi_inv, lo)));
    }
    // **Two discharges of different binders meet where each takes the other's entries.**
    // `𝐿 <: 𝑉‹[lo ↦ 0, y ↦ 0]›` from a call and `𝑉‹[𝑎 ↦ y]› <: 𝑈` from the body's `f(y)` meet
    // at `𝑉‹[lo ↦ 0, y ↦ 0, 𝑎 ↦ 0]›`: `𝐿‹[𝑎 ↦ 0]› <: 𝑈‹[lo ↦ 0, y ↦ 0]›`, a fact at that call.
    // A view that also renames, as a body's view of a copy of its definition does, meets the
    // other after its discharge is read back through those renames.
    if let Some(bridge) = lo.common_instance(solver, hi) {
        return Some(bridge);
    }
    // Both composites are non-invertible. Factor each into its rename part
    // and its term (discharge) part: when the term parts agree — the common
    // shape, two views of ONE instantiation reached through different routes —
    // the gap is purely a rename gap, bridged on whichever side inverts. The
    // routes arise without any dependent types in play: every application
    // mints its discharge edge unconditionally (vacuous when the codomain is
    // non-dependent), composition faithfully records its action on
    // intermediate binders (§3.6), and extrude's level-crossing proxies and
    // specialization clones copy bound lists — so one variable
    // receives the same content under composites that differ only in which
    // fresh expected binders and correspondences each route threaded. Such
    // entries are inert on all content (nothing references the minted
    // binders); reconciling them is bookkeeping, not semantics. The extra
    // composite entries the bridge result carries are likewise inert on
    // content that doesn't mention the intermediate binders free (the §3.6
    // freshness discipline).
    let (lo_ren, lo_term) = lo.split_renames();
    let (hi_ren, hi_term) = hi.split_renames();
    // Term parts compare modulo type slots: a discharge captures its argument
    // at emit time with freshly-minted inference-var slots, so two captures of
    // the SAME argument can differ in slots while denoting the same term
    // (`Subst::eq_modulo_ty_slots`). Strict `==` here would shunt a sound
    // same-fiber meeting into the tripwire below.
    if lo_term.eq_modulo_ty_slots(&hi_term) {
        if let Some(lo_ren_inv) = lo_ren.invert() {
            return Some((Subst::then(solver, &lo_ren_inv, &hi_ren), Subst::id()));
        }
        if let Some(hi_ren_inv) = hi_ren.invert() {
            return Some((Subst::id(), Subst::then(solver, &hi_ren_inv, &lo_ren)));
        }
    }
    // Last resort before declaring the morphisms genuinely different: equal
    // up to type slots as WHOLES (two captures of one fiber whose rename
    // parts also coincide) bridges as the same view.
    if lo.eq_modulo_ty_slots(hi) {
        return Some((Subst::id(), Subst::id()));
    }
    // Two *distinct* non-invertible morphisms meeting at one variable: two instances of it,
    // `V[𝑎]` and `V[𝑏]`, between which nothing follows.
    None
}

/// The **uniquely-keyed** invariant the record and variant arms rest on, checked
/// where they rest on it.
///
/// Both arms look a key up with `iter().find(..)` — *first* match wins — so on a
/// duplicate-keyed product the answer depends on which copy comes first, and the
/// arm disagrees with `constrain_go`'s own trivial-equality short-circuit: the
/// short-circuit accepts `𝑡 <: 𝑡` while find-first demands cross-subtyping
/// between the duplicates and rejects it. Whether a type is a subtype of itself
/// would then depend on whether the two sides happened to be structurally
/// identical.
///
/// Nothing in `Type` enforces uniqueness — `Record(Vec<(Label, Type)>)` admits
/// duplicates and the builders merely happen not to produce them — so this is a
/// real invariant that is not type-enforced, which is where a `debug_assert`
/// earns its keep. `dup_key_record_trips_the_uniquely_keyed_invariant` pins that
/// this assert fires, so the guard cannot rot into a no-op.
///
/// No program in the suite trips it, so the invariant does hold across the
/// pipeline today; what changes is that a builder which starts violating it fails
/// loudly instead of silently making subtyping depend on incidental structure.
///
/// Debug-only and shallow: it checks the type's own key list, not its payloads,
/// since recursion reaches every nested product on its own.
#[cfg(debug_assertions)]
fn debug_assert_unique_product_keys(t: &Type) {
    match t {
        Type::Record(fs) => debug_assert_unique_keys(fs.iter().map(|(n, _)| n), "record", t),
        Type::Variant(tags, _) => {
            debug_assert_unique_keys(tags.iter().map(|(k, _)| k), "variant", t)
        }
        _ => {}
    }
}

#[cfg(not(debug_assertions))]
fn debug_assert_unique_product_keys(_t: &Type) {}

#[cfg(debug_assertions)]
fn debug_assert_unique_keys<'a, K: Eq + std::fmt::Debug + 'a>(
    keys: impl Iterator<Item = &'a K>,
    what: &str,
    in_type: &Type,
) {
    let keys: Vec<&K> = keys.collect();
    for (i, k) in keys.iter().enumerate() {
        debug_assert!(
            !keys[..i].contains(k),
            "duplicate {what} key {k:?} in {in_type}: find-first lookup makes the \
             uniquely-keyed invariant load-bearing here, and the trivial-equality \
             short-circuit disagrees with it on `t <: t`"
        );
    }
}

/// Two lower bounds that are **collections over distinct domains**, if the set contains
/// any such pair.
///
/// Their join is a sum, and a sum is entered by a term — so with no subtyping edge into one, there
/// is no type above both, and the author has to say which arms are boxed. Reported here
/// rather than left to the pointwise fallback because that fallback relates each
/// collection to the consumer separately, which is the silent narrowing a lossless data
/// join rules out, and which does not terminate.
///
/// **Two bounds conflict only where they bound one type.** A bound on an instance of the holder
/// ([`Subst::states_an_instance_of`]) bounds that instance (`src/ccl/design/type-inference.md`,
/// "An edge through a discharge is a fact about an instance"). Two bounds on the holder, or on one
/// instance of it, compare as they are. A bound on the holder bounds every instance of it too, so
/// it compares with a bound on an instance once the instance's substitution has acted on its
/// domain. Bounds on two different instances bound two types and do not compare.
fn distinct_data_domains(
    solver: &mut Solver,
    holder: &InferVar,
    lows: &[Bound],
) -> Option<(Type, Type)> {
    /// A collection bound's domain in the holder's terms, and the substitution taking the holder
    /// to the instance it bounds, if it bounds one.
    struct Seen {
        instance: Option<Subst>,
        fun_kind: FunKind,
        domain: Type,
    }
    // A dependent tuple whose components read no earlier one is the plain tuple
    // (`Type::dep_tuple`), so the two compare as one domain.
    let normal = |solver: &mut Solver, d: Type| match d {
        Type::DepTuple(components) => Type::dep_tuple_in(solver, components),
        d => d,
    };
    let mut seen: Vec<Seen> = Vec::new();
    for low in lows {
        let Type::Fun {
            fun_kind: fun_kind @ FunKind::Data(..),
            domain,
            ..
        } = &low.ty
        else {
            continue;
        };
        // A **witness-indexed** collection joins losslessly — its sum keeps every
        // domain — so it is not a party to this conflict. A domain that is not yet a
        // concrete type is not one either: invariance between variable-involving
        // domains is decided at materialization, in the compact domain lattice
        // (`src/ccl/design/type-inference.md`, "Materialization").
        if low.ty.sum().is_some() {
            continue;
        }
        // Each domain is read in the holder's terms ([`Bound::render_subst`]): two bounds that
        // reached it through applications at different binders name one domain. A joined
        // binder's refinement stays on the domain, as on any data domain, so two rows over keys
        // that differ by the binder conflict here.
        let d = low
            .render_subst(solver)
            .apply_domain(solver, fun_kind, domain);
        let d = normal(solver, d);
        if matches!(d.peel_refinements(), Type::WitnessRef(_))
            || crate::ccl::subst::type_contains_infer(&d)
        {
            continue;
        }
        let instance = low
            .self_subst
            .states_an_instance_of(solver, holder)
            .then(|| {
                low.self_subst
                    .split_renames()
                    .1
                    .acting_on(solver, holder)
                    .into_owned()
            });
        for prev in &seen {
            // The pair at the type both bound, if they bound one.
            let (p, q) = match (&prev.instance, &instance) {
                (None, None) => (prev.domain.clone(), d.clone()),
                (Some(at), None) => {
                    let q = at.apply_domain(solver, fun_kind, &d);
                    (prev.domain.clone(), normal(solver, q))
                }
                (None, Some(at)) => {
                    let p = at.apply_domain(solver, &prev.fun_kind, &prev.domain);
                    (normal(solver, p), d.clone())
                }
                (Some(a), Some(b)) if a.eq_modulo_ty_slots(b) => (prev.domain.clone(), d.clone()),
                (Some(_), Some(_)) => continue,
            };
            // Compaction's rule, so the solver and the merge never answer this differently.
            let compacted_p = super::compact::compact_type(solver, &p).term;
            let compacted_q = super::compact::compact_type(solver, &q).term;
            if super::compact::data_domains_disagree(&compacted_p, &compacted_q) {
                return Some((p, q));
            }
        }
        if !seen
            .iter()
            .any(|prev| prev.domain == d && prev.instance == instance)
        {
            seen.push(Seen {
                instance,
                fun_kind: fun_kind.clone(),
                domain: d,
            });
        }
    }
    None
}

/// A refinement on the data domain `domain` naming a binder `subst` joins over with no term at
/// the key, with the binders it names ([`ConstrainError::NoJoinOverBinder`]).
fn joined_keys(domain: &Type, subst: &Subst) -> Option<ConstrainError> {
    let mut t = domain;
    while let Type::Refinement(base, rs) = t {
        if let Some(r) = rs.iter().find(|r| subst.joins_unkeyed_refinement(r)) {
            let binders = subst.joined_in(&r.predicate);
            return Some(ConstrainError::NoJoinOverBinder {
                site: subst.join_site(&binders),
                binders,
                refinement: r.clone(),
            });
        }
        t = base;
    }
    None
}

/// Hold the first unsupported edge while closing the remaining bounds. A definite failure
/// takes precedence, including its origins; if none occurs, report the unsupported edge.
#[derive(Default)]
struct DeferredNotCompiled {
    error: Option<ConstrainError>,
    origins: Option<(Option<Origin>, Option<Origin>)>,
}

impl DeferredNotCompiled {
    fn check(
        &mut self,
        closed: Result<(), ConstrainError>,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        match closed {
            Err(e @ ConstrainError::NotCompiledYet(_)) => {
                let origins = cache.failure.take();
                if self.error.is_none() {
                    self.error = Some(e);
                    self.origins = origins;
                }
                Ok(())
            }
            other => other,
        }
    }

    fn finish(self, cache: &mut ConstrainCache) -> Result<(), ConstrainError> {
        match self.error {
            Some(error) => {
                cache.failure = self.origins;
                Err(error)
            }
            None => Ok(()),
        }
    }
}

/// The substitution taking the lower side of the edge `lhs‹sl› <: rhs‹sr›` into the frame `rhs`
/// stands in: `sl`, then `sr` undone where it can be.
fn edge_into_holder(solver: &mut Solver, sl: &Subst, sr: &Subst) -> Subst {
    if sr.is_id() {
        return sl.clone();
    }
    Subst::then(solver, sl, &sr.invert().unwrap_or_else(Subst::id))
}

/// A bound that would put the binder of a function whose codomain edge the descent is inside
/// outside its scope on `holder`: the holder is one type for every value of the binder, and the
/// edge would bound it at each value, a meet or a join over the binder, which the solver does
/// not compute (`docs/chl-spec.md`, "Family parameters"). Any other gap stays
/// [`enforce_bound_scope`](crate::ccl::infer_var::enforce_bound_scope)'s internal error.
fn codomain_binder_gap(
    solver: &mut Solver,
    holder: &InferVar,
    bound: &Bound,
    cache: &ConstrainCache,
) -> Option<ConstrainError> {
    if cache.codomain_binders.is_empty() {
        return None;
    }
    let binder = bound
        .scope_gaps(solver, holder)
        .into_iter()
        .find(|n| cache.codomain_binders.contains(n))?;
    Some(ConstrainError::NotCompiledYet(
        match binder.source_spelling() {
            Some(binder) => format!(
                "a value that is one type for every `{binder}`, related to a type that reads \
                 `{binder}`,"
            ),
            None => "a value that is one type for every key of the collection it is part of, \
                     related to a type that reads the key,"
                .to_string(),
        },
    ))
}

/// The binders of the functions whose codomain edges the descent is inside that `bound` carries
/// out of the context it is recorded in ([`Bound::reachable_gaps`]): the type reads one, or a
/// variable it holds outside a function type is in one's scope. The holder is one type for every
/// value of each, so a lower bound reaches it as the join over their values ([`Subst::join`]).
fn crossed_codomain_binders(
    solver: &mut Solver,
    holder: &InferVar,
    bound: &Bound,
    cache: &ConstrainCache,
) -> Vec<Name> {
    if cache.codomain_binders.is_empty() {
        return Vec::new();
    }
    let gaps = bound.reachable_gaps(solver, holder);
    let mut crossed: Vec<Name> = Vec::new();
    for b in &cache.codomain_binders {
        if gaps.contains(b) && !crossed.contains(b) {
            crossed.push(b.clone());
        }
    }
    crossed
}

/// The two domains a failed domain edge found unequal: the comparison at the bottom of `err`'s
/// chain of domain mismatches, where it compares two types. `None` where it does not.
fn colliding_domains(err: &ConstrainError) -> Option<Vec<Type>> {
    match err {
        ConstrainError::DataDomainMismatch { cause, .. } => colliding_domains(cause),
        ConstrainError::Mismatch { lhs, rhs } => Some(vec![(**lhs).clone(), (**rhs).clone()]),
        ConstrainError::DomainJoinConflict { domains } => Some(domains.clone()),
        _ => None,
    }
}

/// What [`admits`] does with a type that has not resolved.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Membership {
    /// Record the requirement on the variable, for materialization to decide.
    Solve,
    /// Abstain: a resolved position is being checked, and a part still open says nothing.
    Check,
}

/// Check containment of two stated witness kinds: every member of `sub` is admitted by `sup`
/// (`formal/CclFormal/TypeKind.lean`, `ContainedIn`).
///
/// The caller must not substitute a kind derived from a variable's current bounds: later
/// arrivals can change that answer. The complete relation is specified in
/// `src/ccl/design/type-inference.md`, "Type kind containment".
#[allow(clippy::too_many_arguments)]
fn constrain_type_kinds(
    solver: &mut Solver,
    sub: &TypeKind,
    sup: &TypeKind,
    sl: &Subst,
    sr: &Subst,
    lhs: &Type,
    rhs: &Type,
    cache: &mut ConstrainCache,
    scope: &dyn ScopeEnv,
    mode: Membership,
) -> Result<(), ConstrainError> {
    let mut mismatch = || mismatch(solver, lhs, rhs, sl, sr);
    match (sub, sup) {
        (TypeKind::Family { .. }, _) | (_, TypeKind::Family { .. }) => {
            unreachable!("a family's kind is a family parameter's, and no witness ranges over it")
        }
        // The universe admits every domain, so nothing is left to ask.
        (_, TypeKind::Type) => Ok(()),
        // Candidates are members, so containment is membership, once per member.
        (TypeKind::Enumerated(subs), _) => {
            for d in subs {
                admits(solver, d, sup, sl, sr, lhs, rhs, cache, scope, mode)?;
            }
            Ok(())
        }
        // **Two bounds are ordered by their bounds.** Every domain below `a` is below `b`
        // exactly when `a <: b`, which is one ordinary covariant edge — and the edge is
        // what determines an unannotated `b`.
        (TypeKind::SubtypesOf(a), TypeKind::SubtypesOf(b)) => {
            if mode == Membership::Check
                && (crate::ccl::subst::type_contains_infer(a)
                    || crate::ccl::subst::type_contains_infer(b))
            {
                return Ok(());
            }
            constrain_go(solver, a, b, sl, sr, cache, scope)
        }
        (TypeKind::UIntRanges, TypeKind::UIntRanges) => Ok(()),
        // A kind that names no members offers none to place in the kind above it, so nothing
        // relates it upward: the universe, every `UIntRange`, and every type below a key
        // type name three incomparable sets, and none of them sits inside a set of named
        // candidates.
        (TypeKind::Type | TypeKind::UIntRanges | TypeKind::SubtypesOf(_), _) => Err(mismatch()),
    }
}

/// **Does `k` admit `d`** — the one membership judgment (`formal/CclFormal/TypeKind.lean`,
/// `Admits`): equality for a candidate list, a dense prefix range for `UIntRanges`, a subtype
/// edge for `SubtypesOf`, anything for `Type`.
///
/// **A witness is admitted where its whole range is.** A witness reference in scope, or a
/// witness projected through a sum (`σᵢ(𝑐)`), is whichever candidate of its binder's kind the
/// value carries, so `k` admits it exactly when it contains that kind. Filtered, it has gaps,
/// which `UIntRanges` refuses whatever the range. A candidate list naming the witness itself
/// admits it by equality.
///
/// **Nothing is eager.** An unresolved `d` records `k` on its variable in every kind, drawing
/// no bound; materialization decides it ([`admits_resolved`]), and the coalesce pass decides one
/// recorded on a suspension, which no tree position holds. In [`Membership::Check`] it abstains
/// instead.
///
/// Pass the whole type, including refinements: a refined range is not a dense range.
/// See `src/ccl/design/type-inference.md`, "Membership is decided at materialization".
#[allow(clippy::too_many_arguments)]
fn admits(
    solver: &mut Solver,
    d: &Type,
    k: &TypeKind,
    sl: &Subst,
    sr: &Subst,
    lhs: &Type,
    rhs: &Type,
    cache: &mut ConstrainCache,
    scope: &dyn ScopeEnv,
    mode: Membership,
) -> Result<(), ConstrainError> {
    let not_of_kind = || ConstrainError::NotOfKind {
        found: d.clone(),
        type_kind: k.clone(),
    };
    // Each side is read in its own frame, through the edge's substitutions: two candidates
    // spelling a binder each side names differently are one candidate.
    let mut listed = |k: &TypeKind| match k {
        TypeKind::Enumerated(sups) => {
            let d = sl.apply_type_in(solver, d);
            sups.iter().any(|s| sr.apply_type_in(solver, s) == d)
        }
        _ => false,
    };
    let filtered = !d.refinements().is_empty();
    let range = match d.peel_refinements() {
        Type::Infer(v) => {
            if mode == Membership::Check {
                return Ok(());
            }
            // The requirement is on `𝑣` as this edge reads it: through `sl`, the variable
            // that stands for it there.
            let held = match sl.apply_type_in(solver, &Type::Infer(Rc::clone(v))) {
                Type::Infer(h) => h,
                _ => Rc::clone(v),
            };
            let k = if sr.is_id() {
                k.clone()
            } else {
                k.map_children(|t| sr.apply_type_in(solver, t))
            };
            let recorded = {
                let b = held.bounds_mut(solver);
                let fresh = !b.type_kinds.contains(&k);
                if fresh {
                    b.type_kinds.push(k.clone());
                }
                fresh
            };
            // A suspension stands at no tree position, so no materialization collects what is
            // recorded on it: the coalesce pass decides it on the suspension itself.
            if recorded && !Rc::ptr_eq(&held, v) {
                crate::ccl::infer_var::record_suspended_membership(
                    solver,
                    crate::ccl::infer_var::SuspendedMembership {
                        var: held,
                        kind: k,
                        witnesses: cache.lctx.clone(),
                        origin: cache.origins.0,
                    },
                );
            }
            return Ok(());
        }
        _ if listed(k) => return Ok(()),
        Type::WitnessProjection(p) => match p.witness() {
            Some(w) => Some(w.type_kind()),
            None if mode == Membership::Check => {
                return if filtered && matches!(k, TypeKind::UIntRanges) {
                    Err(not_of_kind())
                } else {
                    Ok(())
                };
            }
            None => panic!(
                "a projection candidate's sum is not known when its kind is checked: {d} \
                 against {k}"
            ),
        },
        Type::WitnessRef(w) => cache.lctx.type_kind_of(w),
        _ => None,
    };
    if let Some(range) = range {
        if filtered && matches!(k, TypeKind::UIntRanges) {
            return Err(not_of_kind());
        }
        return constrain_type_kinds(solver, &range, k, sl, sr, lhs, rhs, cache, scope, mode);
    }
    // A check abstains only where the answer reads a part still open: a dense range is decided
    // by the head alone, while equality and subtyping read the whole type. A check runs on a
    // materialized position, predicates included, so what is left open is a variable.
    let open = mode == Membership::Check
        && (crate::ccl::subst::type_contains_infer(d)
            || k.children()
                .iter()
                .any(crate::ccl::subst::type_contains_infer));
    match k {
        TypeKind::Family { .. } => {
            unreachable!("a family's kind is a family parameter's, and no witness ranges over it")
        }
        TypeKind::Type => Ok(()),
        // A barrier variable is a head nothing has resolved yet, so it abstains.
        TypeKind::UIntRanges => match d {
            Type::UIntRange(_) | Type::Hole | Type::SharedHole(_) | Type::BarrierHole(_) => Ok(()),
            _ => Err(not_of_kind()),
        },
        TypeKind::SubtypesOf(_) | TypeKind::Enumerated(_) if open => Ok(()),
        TypeKind::SubtypesOf(b) => constrain_go(solver, d, b, sl, sr, cache, scope),
        TypeKind::Enumerated(_) => Err(mismatch(solver, lhs, rhs, sl, sr)),
    }
}

/// [`admits`] for a resolved position at materialization, run as a check: nothing is recorded
/// and an open part abstains. `in_scope` are the witness binders enclosing the position, which
/// classify a witness reference there, and `scope` the term binders a refinement reads. `false`
/// only where `k` certainly does not admit `d`.
pub fn admits_resolved(
    solver: &mut Solver,
    d: &Type,
    k: &TypeKind,
    in_scope: &[crate::ccl::ty::Witness],
    scope: &dyn ScopeEnv,
) -> bool {
    let mut cache = ConstrainCache::for_derivation(Derivation::PostPass);
    cache.lctx = cache.lctx.extended(in_scope);
    let id = Subst::id();
    #[cfg(debug_assertions)]
    let before = solver.capability_revision();
    let admitted = admits(
        solver,
        d,
        k,
        &id,
        &id,
        d,
        d,
        &mut cache,
        scope,
        Membership::Check,
    )
    .is_ok();
    #[cfg(debug_assertions)]
    debug_assert!(
        solver.capability_revision() == before,
        "a membership check records nothing on the graph: {d} against {k}"
    );
    admitted
}

/// [`admits`] for a resolved position whose kind is bounded by a type still open, run as
/// solving: `d <: b` is recorded, which is what determines an unannotated `b`. The write pass
/// settles these before the stamp pass reads the graph (`src/ccl/design/type-inference.md`,
/// "Coalescing in two passes"). The caller keeps a refusal for the position that reports it.
pub fn settle_open_membership(
    solver: &mut Solver,
    d: &Type,
    k: &TypeKind,
    in_scope: &[crate::ccl::ty::Witness],
    scope: &dyn ScopeEnv,
) -> bool {
    let mut cache = ConstrainCache::for_derivation(Derivation::PostPass);
    cache.lctx = cache.lctx.extended(in_scope);
    let id = Subst::id();
    admits(
        solver,
        d,
        k,
        &id,
        &id,
        d,
        d,
        &mut cache,
        scope,
        Membership::Solve,
    )
    .is_ok()
}

/// [`admits_resolved`] under a walk's whole witness context rather than a list of binders.
pub fn admits_in_context(
    solver: &mut Solver,
    d: &Type,
    k: &TypeKind,
    ctx: &crate::ccl::ty::WitnessContext,
    scope: &dyn ScopeEnv,
) -> bool {
    let mut cache = ConstrainCache::for_derivation(Derivation::PostPass);
    cache.seed_context(ctx);
    let id = Subst::id();
    admits(
        solver,
        d,
        k,
        &id,
        &id,
        d,
        d,
        &mut cache,
        scope,
        Membership::Check,
    )
    .is_ok()
}

/// [`admits_resolved`] for a whole resolved kind: whether `k` contains `sub`, run as a check.
pub fn contains_resolved(
    solver: &mut Solver,
    sub: &TypeKind,
    k: &TypeKind,
    in_scope: &[crate::ccl::ty::Witness],
    scope: &dyn ScopeEnv,
) -> bool {
    let mut cache = ConstrainCache::for_derivation(Derivation::PostPass);
    cache.lctx = cache.lctx.extended(in_scope);
    let id = Subst::id();
    let t = Type::Hole;
    #[cfg(debug_assertions)]
    let before = solver.capability_revision();
    let contained = constrain_type_kinds(
        solver,
        sub,
        k,
        &id,
        &id,
        &t,
        &t,
        &mut cache,
        scope,
        Membership::Check,
    )
    .is_ok();
    #[cfg(debug_assertions)]
    debug_assert!(
        solver.capability_revision() == before,
        "a containment check records nothing on the graph: {sub} in {k}"
    );
    contained
}

/// Is `t` a witness (a reference or a projection) or an inference variable, refined or not —
/// the types the witness ordering rule leaves to other arms. A refinement of a witness is
/// compared by the refinement arms, which reach the witness beneath it.
fn is_witness_or_var(t: &Type) -> bool {
    matches!(
        t.peel_refinements(),
        Type::WitnessRef(_) | Type::WitnessProjection(_) | Type::Infer(_)
    )
}

/// What the witness `t` ranges over: a reference's binder as `gamma` classifies it, a
/// projection's binder as the projected term's sum states it. `None` where neither states it,
/// which fails the edge comparing `t`: a projection whose term's type is not yet a sum, as one a
/// scheme's binder carries into a variable before the term's sum is solved, has no range to
/// compare against.
fn witness_range(t: &Type, gamma: &crate::ccl::ty::WitnessContext) -> Option<TypeKind> {
    match t {
        Type::WitnessRef(w) => gamma.type_kind_of(w),
        Type::WitnessProjection(p) => match p.witness() {
            Some(w) => Some(w.type_kind()),
            // A term planning erased to a plain collection carries no witness: erasing a
            // determined sum leaves the collection over its one candidate, which is the
            // projection's one member.
            None => match p.term.ty.peel_refinements() {
                Type::Fun {
                    fun_kind: FunKind::Data(None),
                    domain,
                    ..
                } => Some(TypeKind::Enumerated(vec![(**domain).clone()])),
                _ => None,
            },
        },
        _ => None,
    }
}

/// `s` as it acts on `t`'s side of an edge: what can act on the variable when `t` is one, and
/// `s` itself otherwise.
fn acting_side<'s>(solver: &mut Solver, t: &Type, s: &'s Subst) -> std::borrow::Cow<'s, Subst> {
    match t {
        Type::Infer(v) => s.acting_on(solver, v),
        _ => std::borrow::Cow::Borrowed(s),
    }
}

/// A bound from the value's side of the edge that would put a binder outside its scope on a
/// variable standing for a type chosen outside it ([`crate::ccl::infer_var::StandsFor`]): a
/// user error rather than a missing discharge, since nothing can discharge a value's dependence
/// on the binder (`docs/chl-spec.md`, "Family parameters"). `bound_is_value` says whether the
/// bound is on the value's side ([`ConstrainCache::value_on_right`]).
///
/// A bound from the demand's side reads a binder the value does not: the variable is bounded
/// by the demand at every value of the binder, which [`codomain_binder_gap`] reports where the
/// binder is a codomain edge's. Every other gap stays
/// [`enforce_bound_scope`](crate::ccl::infer_var::enforce_bound_scope)'s internal error.
fn param_reads_binder(
    solver: &mut Solver,
    holder: &InferVar,
    bound: &Bound,
    bound_is_value: bool,
) -> Option<ConstrainError> {
    if !bound_is_value {
        return None;
    }
    let chosen = holder.stands_for(solver)?;
    let binder = bound.scope_gaps(solver, holder).into_iter().next()?;
    Some(ConstrainError::ParamReadsBinder { chosen, binder })
}

fn constrain_go(
    solver: &mut Solver,
    lhs: &Type,
    rhs: &Type,
    sl: &Subst,
    sr: &Subst,
    cache: &mut ConstrainCache,
    scope: &dyn ScopeEnv,
) -> Result<(), ConstrainError> {
    // A part of a product edge stays within it while its value side is one the root reads
    // through ([`read_at_product_root`]). Any other edge is decided where it is drawn.
    let within = std::mem::take(&mut cache.next_within_product)
        && cache.within_product
        && read_at_product_root(lhs.peel_refinements());
    let outer = std::mem::replace(&mut cache.within_product, within);
    let out = constrain_edge(solver, lhs, rhs, sl, sr, cache, scope);
    cache.within_product = outer;
    out
}

/// A position, a field or a refinement's base of the product edge being walked: the edge
/// `lhs‹sl› <: rhs‹sr›`, whose refinements the product's root decides
/// ([`constrain_product_root`]).
fn constrain_within_product(
    solver: &mut Solver,
    lhs: &Type,
    rhs: &Type,
    sl: &Subst,
    sr: &Subst,
    cache: &mut ConstrainCache,
    scope: &dyn ScopeEnv,
) -> Result<(), ConstrainError> {
    cache.next_within_product = true;
    constrain_go(solver, lhs, rhs, sl, sr, cache, scope)
}

/// [`constrain_go`] once the edge's place in a product edge is settled.
fn constrain_edge(
    solver: &mut Solver,
    lhs: &Type,
    rhs: &Type,
    sl: &Subst,
    sr: &Subst,
    cache: &mut ConstrainCache,
    scope: &dyn ScopeEnv,
) -> Result<(), ConstrainError> {
    // Checked *before* the short-circuit, deliberately: the case the two
    // disagree on is `𝑡 <: 𝑡` itself, which the short-circuit would answer and
    // return before any arm looked at the keys.
    debug_assert_unique_product_keys(lhs);
    debug_assert_unique_product_keys(rhs);

    // **A variable's side of an edge keeps only what can act on it** (`Subst::acting_on`): a
    // binder outside the variable's telescope, a witness no scope of it may bind, and an
    // `Onto`/`Map` relating to none of its scopes leave its content unchanged, so the edge is
    // the same constraint without them. Kept, they make one constraint reached along several
    // paths a different edge per path: each path through a dependent application or a lambda
    // composes its own entries onto the substitution, and the variable then records the same
    // bound once per path.
    let (sl, sr) = (acting_side(solver, lhs, sl), acting_side(solver, rhs, sr));
    let (sl, sr) = (&*sl, &*sr);

    // **An elimination meeting its function reads it through the term** before the arms
    // compare anything: the function is plain, and its binders are the witnesses the value
    // carries (`crate::ccl::subst::Elim`). A variable keeps the elimination on its edge.
    if let Some((l2, sl2)) = eliminate_at(solver, lhs, sl) {
        return constrain_go(solver, &l2, rhs, &sl2, sr, cache, scope);
    }
    if let Some((r2, sr2)) = eliminate_at(solver, rhs, sr) {
        return constrain_go(solver, lhs, &r2, sl, &sr2, cache, scope);
    }
    // **A reference its substitution discharges is the type it becomes**: the domain an
    // instantiation put where the witness stood, compared as itself, on either side.
    if let Some(l2) = discharged_witness(solver, lhs, sl) {
        return constrain_go(solver, &l2, rhs, &Subst::id(), sr, cache, scope);
    }
    if let Some(r2) = discharged_witness(solver, rhs, sr) {
        return constrain_go(solver, lhs, &r2, sl, &Subst::id(), cache, scope);
    }
    // A projection holds a term, and a substitution acting on that term makes it the
    // projection of what the term becomes: compared as that, as a predicate is.
    if let Some(l2) = substituted_projection(solver, lhs, sl) {
        return constrain_go(solver, &l2, rhs, &Subst::id(), sr, cache, scope);
    }
    if let Some(r2) = substituted_projection(solver, rhs, sr) {
        return constrain_go(solver, lhs, &r2, sl, &Subst::id(), cache, scope);
    }

    // Structural descent over two types at once, one frame per constructor pair;
    // grow on demand as the other deep walks do.
    let out = crate::util::ensure_sufficient_stack(|| {
        constrain_go_impl(solver, lhs, rhs, sl, sr, cache, scope)
    });
    if out.is_err() {
        cache.note_failure();
    }
    out
}

/// The projection `ty` becomes under `s`, where `s` is not the identity: the projection's term
/// substituted. A projection binds no witness, so nothing else in `s` reaches it.
fn substituted_projection(solver: &mut Solver, ty: &Type, s: &Subst) -> Option<Type> {
    let Type::WitnessProjection(_) = ty else {
        return None;
    };
    if s.is_id() {
        return None;
    }
    Some(s.apply_type_in(solver, ty))
}

/// The type a witness reference `ty` becomes under `s`, where `s` discharges it rather than
/// renaming it.
fn discharged_witness(solver: &mut Solver, ty: &Type, s: &Subst) -> Option<Type> {
    let Type::WitnessRef(_) = ty else {
        return None;
    };
    match s.apply_witnesses(solver, ty) {
        Type::WitnessRef(_) => None,
        other => Some(other),
    }
}

/// `ty` read under `s`'s elimination, where `s` carries one and `ty` is not a variable: the
/// eliminated function and the substitution its parts are read under. `None` where there is
/// nothing to eliminate here.
fn eliminate_at(solver: &mut Solver, ty: &Type, s: &Subst) -> Option<(Type, Subst)> {
    use crate::ccl::ty::FunKind;
    let (term, rest) = s.top_elim()?;
    match ty {
        // A parameter is eliminated as its bound is, once the parameter's arm reads it, and a
        // family application as the bound on its family's values is.
        Type::Infer(_) | Type::Param(_) | Type::FamilyApp(_) => None,
        Type::Refinement(base, refinements) => {
            let (b2, s2) = eliminate_at(solver, base, s)?;
            Some((Type::Refinement(Box::new(b2), refinements.clone()), s2))
        }
        Type::Fun {
            binder,
            fun_kind,
            domain,
            codomain,
            capabilities,
        } => {
            let parts = match fun_kind {
                FunKind::Data(Some(ws)) => rest.discharged_through(ws, &term),
                FunKind::Var(k) => Subst::then(solver, &rest, &Subst::kind_elim(k, &term)),
                // Nothing to eliminate: the sum over no binders, or not a collection.
                FunKind::Data(None) | FunKind::Compute => return Some((ty.clone(), rest)),
            };
            Some((
                Type::Fun {
                    binder: binder.clone(),
                    fun_kind: FunKind::Data(None),
                    domain: domain.clone(),
                    codomain: codomain.clone(),
                    capabilities: capabilities.clone(),
                },
                parts,
            ))
        }
        _ => Some((ty.clone(), rest)),
    }
}

fn constrain_go_impl(
    solver: &mut Solver,
    lhs: &Type,
    rhs: &Type,
    sl: &Subst,
    sr: &Subst,
    cache: &mut ConstrainCache,
    scope: &dyn ScopeEnv,
) -> Result<(), ConstrainError> {
    // The trivial-equality short-circuit is only sound when the edge carries
    // no transformation — under non-identity morphisms `lhs` and `rhs` live
    // in different contexts even when structurally equal.
    if sl.is_id() && sr.is_id() && lhs == rhs {
        return Ok(());
    }

    // Cycle-break: only constraints involving variables can recur.
    // Non-variable structural types are regular trees; their constraints
    // bottom out without revisiting themselves. Key by value — identity at
    // `Infer` is by `uid`, so this is cycle-safe. The side morphisms ARE part
    // of the visited state: the same pair under different morphisms is a
    // different constraint (see `ConstrainCache`).
    let either_var = matches!(lhs, Type::Infer(_)) || matches!(rhs, Type::Infer(_));
    if either_var {
        let seen = cache.edge_bridges(lhs.clone(), rhs.clone());
        // Morphisms compare modulo emit-time type slots — the SAME notion of
        // constraint identity the closure bridge uses (`eq_modulo_ty_slots`).
        // Strict `==` here would admit a near-duplicate edge (two captures of
        // one fiber differing only in minted slots) that the bridge would then
        // immediately reconcile as same-fiber: wasted edges and traversal, and
        // two components disagreeing about what "the same constraint" means.
        if seen
            .iter()
            .any(|(a, b)| a.eq_modulo_ty_slots(sl) && b.eq_modulo_ty_slots(sr))
        {
            return Ok(());
        }
        seen.push((sl.clone(), sr.clone()));
    }

    if !cache.within_product
        && !cache.refinement_blind()
        && is_product(lhs.peel_refinements())
        && is_product(rhs.peel_refinements())
    {
        return constrain_product_root(solver, lhs, rhs, sl, sr, &[], cache, scope);
    }

    match (lhs, rhs) {
        // A type a finished run determined nothing about imposes nothing on a run reading it
        // later, a check of the typed tree or planning, and nothing that run relates it to
        // is read back into it (`src/ccl/design/type-inference.md`, "A run closes what it
        // hands back").
        (Type::Undetermined(_), _) | (_, Type::Undetermined(_)) => Ok(()),
        // Leaf types match by structural equality.
        (Type::Base(a), Type::Base(b)) if a == b => Ok(()),
        // `0..𝑛` is the `Int`s from 0 up to and excluding `𝑛`, so a range is below every range
        // that includes it and below `Int`. A data domain stays invariant: the function edge
        // relates two data domains in both directions, and inclusion both ways is equality.
        (Type::UIntRange(a), Type::UIntRange(b)) if a <= b => Ok(()),
        (Type::UIntRange(_), Type::Base(BaseType::Int)) => Ok(()),
        // The bounds `0..𝑛` puts on an `Int` are a refinement the bases carry, so a
        // refinement-blind edge relates the two by the `Int` they refine. A proven lookup's
        // key, erased to `Int`, meets its list's domain `0..𝑛` this way.
        (Type::Base(BaseType::Int) | Type::UIntRange(_), Type::UIntRange(_))
            if cache.refinement_blind() =>
        {
            Ok(())
        }
        // Within a product edge the bound is one of the demands its root decides
        // ([`constrain_product_root`]).
        (Type::Base(BaseType::Int) | Type::UIntRange(_), Type::UIntRange(_))
            if cache.within_product =>
        {
            Ok(())
        }
        (Type::DataSource(a), Type::DataSource(b)) if a == b => Ok(()),
        // a channel's nominal domain is reflexively equal to
        // itself (the common read-vs-read case short-circuits here).
        (Type::ChanDom(a, _), Type::ChanDom(b, _)) if a == b => Ok(()),
        // A type parameter is reflexively equal to itself, as the short-circuit above
        // decides when the edge carries no morphism.
        (Type::Param(a), Type::Param(b)) if a == b => Ok(()),
        // Two applications of one generalized family are one type where they apply it at the same
        // values, each read under its own side's substitution.
        (Type::FamilyApp(a), Type::FamilyApp(b)) if a.param == b.param => {
            if sl.apply_type_in(solver, &Type::FamilyApp(a.clone()))
                == sr.apply_type_in(solver, &Type::FamilyApp(b.clone()))
            {
                Ok(())
            } else {
                Err(mismatch(solver, lhs, rhs, sl, sr))
            }
        }
        // A commit domain is equal to its own realm's alone, and incomparable to every other
        // type (the catch-all `Mismatch` below). Its realm is concrete, so equality decides.
        (Type::Txn(a), Type::Txn(b)) if a == b => Ok(()),

        // Two applications of one nominal type relate argument by argument, as each
        // parameter's variance requires. A contravariant argument flips the way a
        // function's domain does, swapping the two sides' morphisms. An invariant one
        // equates in both directions under no morphism, as a history's children do: both
        // directions carrying the sides' morphisms would meet two non-invertible
        // morphisms at one variable. The second direction relates the sides the other way
        // round, so it swaps them as a contravariant argument does, and its left side is the
        // demand's. A nominal type relates to no other type, so every
        // other pairing falls to the catch-all `Mismatch` below (`docs/chl-spec.md`, "A
        // nominal type is opaque").
        (Type::Nominal(d0, a0), Type::Nominal(d1, a1)) if d0 == d1 => {
            for ((x, y), v) in a0.iter().zip(a1).zip(&d0.body().variances) {
                match v {
                    Variance::Covariant => constrain_go(solver, x, y, sl, sr, cache, scope)?,
                    Variance::Contravariant => {
                        cache.swapped(|cache| constrain_go(solver, y, x, sr, sl, cache, scope))?
                    }
                    Variance::Invariant => {
                        constrain_go(solver, x, y, &Subst::id(), &Subst::id(), cache, scope)?;
                        cache.swapped(|cache| {
                            constrain_go(solver, y, x, &Subst::id(), &Subst::id(), cache, scope)
                        })?;
                    }
                    // The output sides relate as a covariant argument does and the input
                    // sides as a contravariant one. An argument that is not split is both
                    // sides, so two of those relate both ways, as an invariant pair does, and
                    // with no morphism carried in, as an invariant pair's.
                    Variance::Bipolar => {
                        let ((xi, xo), (yi, yo)) = (sides(x), sides(y));
                        constrain_go(solver, xo, yo, &Subst::id(), &Subst::id(), cache, scope)?;
                        cache.swapped(|cache| {
                            constrain_go(solver, yi, xi, &Subst::id(), &Subst::id(), cache, scope)
                        })?;
                    }
                }
            }
            Ok(())
        }

        // Function: contravariant on domain, covariant on codomain. The
        // codomain edge *derives* the binder correspondence — aligning the two
        // Pi binders `k ↦ x` — and carries it onward (design §3.6); the domain
        // edge flips with the polarity by **swapping the two sides'
        // morphisms** — no inversion, so a discharge crosses a domain edge
        // intact. When neither side is a Pi (both names `None`) the
        // correspondence is unchanged, so this is exactly the ordinary
        // contravariant/covariant rule.
        (
            Type::Fun {
                binder: n0,
                fun_kind: k0,
                domain: d0,
                codomain: c0,
                capabilities: e0,
            },
            Type::Fun {
                binder: n1,
                fun_kind: k1,
                domain: d1,
                codomain: c1,
                capabilities: e1,
            },
        ) => {
            // The kind edge (see [`constrain_fun_kind`]): recorded, not answered. What the two
            // kinds turn out to be, and how their binders correspond, is read once the kind
            // graph is closed.
            constrain_fun_kind(solver, k0, k1, lhs, rhs, sl, sr)?;
            // **A parameter list's length is part of the type**: a function of two parameters
            // is not a function of one pair, nor of three (`docs/chl-spec.md`, "Parameter
            // lists").
            if n0.parameter_count() != n1.parameter_count() {
                return Err(mismatch(solver, lhs, rhs, sl, sr));
            }
            constrain_capabilities(solver, e0, e1, sl, sr, cache);
            // **Binders correspond by position across this edge.** A sum's binders are its
            // kind's positions, so position `i` of one side is position `i` of the other,
            // and the edge carries that correspondence in its own substitution — the Σ
            // analog of the Pi binder rename below. Unlike a Pi binder a Σ binder scopes
            // over the *domain* as well, so it is in hand before the domain edge, not only
            // the codomain one.
            //
            // [`FunKind::named_binders`], not `bound_witnesses`: every bound this edge goes
            // on to record carries the rename, and a bound outlives the walk that drew it.
            // A position answers with the one name it settles to, so what lands in the
            // graph is an ordinary binder — nothing that has to be reconciled later, and
            // nothing naming a kind variable a freshening could copy out from under it.
            //
            // What each side's fun kind states, so one that has not resolved to a sum
            // states nothing and the edge is the ordinary function rule.
            // **The kind premise**, per binder position, at every derivation. Asked of the
            // type kinds the two fun kinds *state* — a variable states none, and a verdict
            // against a derived type kind would depend on when the edge was drawn
            // ([`constrain_type_kinds`]).
            //
            // A check runs the same rule as the solve, because a check that asks a weaker
            // question is not checking. Containment needs nothing recorded to answer
            // between two settled kinds: the arms that would record take a variable, and a
            // settled tree has none. What a check must not do is *decide* a kind, and this
            // does not — it reads what each side states.
            // Each candidate of a kind is a data function's domain.
            let both_data = k0.resolved_in(solver).is_data() && k1.resolved_in(solver).is_data();
            if let (Some(w0), Some(w1)) = (k0.sum_binders(), k1.sum_binders()) {
                cache.within_data_domains(both_data, |cache| {
                    w0.iter().zip(w1.iter()).try_for_each(|(a, b)| {
                        constrain_type_kinds(
                            solver,
                            &a.type_kind(),
                            &b.type_kind(),
                            sl,
                            sr,
                            lhs,
                            rhs,
                            cache,
                            scope,
                            Membership::Solve,
                        )
                    })
                })?;
            }
            let corresponding;
            // **Between two variable kinds the correspondence names the kind.** Their arities
            // may not be known yet: binders named now would be named for positions neither kind
            // may get, and an edge drawn before either arity is known would carry no
            // correspondence at all, so two consumers of one sum would meet with a binder each.
            // The edge respells onto `k1`'s binders instead, reading each reference's position
            // where it stands ([`Subst::onto`]). Respellings within one kind component compose
            // to the later, so a chain of such edges carries one rather than a rename per kind
            // it passed.
            let sl = if let (FunKind::Var(_), FunKind::Var(v1)) = (k0, k1) {
                corresponding = Subst::then(solver, sl, &Subst::onto(v1));
                &corresponding
            } else {
                // **Identities, so a variable-kinded consumer gets a correspondence too.**
                // The consumer of a sum is a sum ("Consuming a sum: pinning the consumer's
                // kind"), but its kind is a variable that states no *range* until compaction
                // derives one — while its binder identities exist from the moment its arity
                // does. Asking for stated binders here leaves a variable contributing none,
                // no rename is drawn, and the domain premise then compares an arm's witness
                // against the consumer's raw domain as though the two were one domain rather
                // than corresponding binders of two sums.
                let (b0, b1) = (k0.binder_ids(solver), k1.binder_ids(solver));
                // **A position left uncorresponded is silent**, which is why it is asserted
                // rather than tested: the domain premise still runs, and it compares an arm's
                // witness against whatever the other side put at that position. Nothing
                // downstream reports the difference, and no oracle sees this rule — the
                // model's `CompactTy` has no binder slot
                // (`src/ccl/design/type-inference.md`, "What checks each premise"). Each
                // side states one identity per position of its own arity, so a side stating
                // fewer is a kind answering its width and its binders differently.
                for (k, ids) in [(k0, &b0), (k1, &b1)] {
                    assert!(
                        k.arity(solver).is_none_or(|n| ids.len() == n),
                        "the Σ rule pairs binders positionally, so a kind states one binder \
                         identity per position: {ids:?} against arity {:?}",
                        k.arity(solver)
                    );
                }
                if b0.is_empty() || b1.is_empty() {
                    sl
                } else {
                    assert_eq!(
                        b0.len(),
                        b1.len(),
                        "two sums meeting at one edge pair every binder, so their arities \
                         agree by the time the kind premise has passed"
                    );
                    corresponding = b0
                        .iter()
                        .zip(b1.iter())
                        .fold(sl.clone(), |acc, (a, b)| acc.extended_witness_rename(a, b));
                    &corresponding
                }
            };
            // **Invariance is a property of the data-domain position**, so it is asked of
            // the position. A kind nothing has reached yet is not known to be a collection,
            // and the reverse obligation a variable's domain owes is discharged where every
            // contribution to it meets.
            let invariant_domains = k0.resolved_in(solver).is_data()
                || k1.resolved_in(solver).is_data()
                || [d0, d1]
                    .iter()
                    .any(|d| matches!(&***d, Type::Infer(v) if v.names_domain(solver)));
            // A parameter list names each parameter, so the side whose codomain is read under
            // the other's names all of them ([`crate::ccl::subst::named_binder`]).
            let n1 = &crate::ccl::subst::named_binder(n1);
            let cod_sl = sl.aligned_binders(n0, n1);
            // Descent opens (`src/ccl/design/type-inference.md`, "Where the
            // conversions run"): a *closed* codomain — one whose refinements
            // reference this function's binder as indices — opens at its own
            // binder name before the edge decomposes it, so the bounds
            // recorded on inner variables are name-spelled against their
            // telescopes and the correspondence above applies to them.
            //
            // Live solving opens toward unresolved variables or a concrete codomain still
            // spelling its binder by name. Two closed codomains compare index to index:
            // opening them could capture an unrelated free name matching a display name.
            // Post-pass checks open unconditionally to reconcile stored forms from different
            // passes. Every derivation enforces the same closure invariant on recorded bounds.
            let mut open = |n: &FunBinder,
                            d: &Type,
                            c: &Type,
                            other_n: &FunBinder,
                            other: &Type|
             -> Option<Type> {
                // An unnamed function whose codomain references it by index has no
                // binder to open at, so the reference reaches the codomain edge and
                // compares against the other side's name — a mismatch reported as a
                // type error rather than as the malformed input it is. The same
                // tripwire guards `subst::open_codomain`, the rebuild passes' entry
                // to this conversion. A binder dropped off a closed function arms it:
                // `Type::without_pi_names`, or a pass rebuilding a `Fun` and filtering
                // the name slot.
                debug_assert!(
                    !n.is_none() || !crate::ccl::subst::references_enclosing_function(c),
                    "an unnamed function's codomain references it: the index has no \
                     binder to open at, so the codomain edge compares an index \
                     against a name",
                );
                (!n.is_none()
                    && crate::ccl::subst::references_enclosing_function(c)
                    && (cache.derivation.opens_unconditionally()
                        || crate::ccl::subst::type_contains_infer(other)
                        || (!crate::ccl::subst::references_enclosing_function(other)
                            && other_n
                                .names()
                                .any(|name| crate::ccl::ccl_utils::is_free_in_type(name, other)))))
                .then(|| {
                    crate::ccl::subst::open_at_binder_in(solver, n, d, c, crate::ccl::Ids::Fresh)
                })
            };
            let c0_opened = open(&crate::ccl::subst::named_binder(n0), d0, c0, n1, c1);
            let c1_opened = open(n1, d1, c1, n0, c0);
            // The domain edge. A *compute* domain is contravariant: it is a
            // parameter, nothing can enumerate it, and accepting more inputs than
            // demanded only under-promises. A **data** domain is *invariant* — it is
            // the loop bound op-conversion emits and it reappears in every
            // consumer's result, so narrowing or widening it changes which rows the
            // consumer reads (`src/ccl/design/type-inference.md`, "Data domains are
            // invariant").
            //
            // The invariance is two inequalities, drawn whatever the domains are: a variable
            // on either side receives both bounds, so two collections over different domains
            // reaching one variable meet as an equation. The edge that closes them reports it
            // where both bases are concrete; over a variable base the comparison waits until
            // the bases resolve (`src/ccl/design/type-inference.md`, "Refinements on the
            // lattice").
            //
            // The kind edge above reports which rule its two sides call for, so
            // this asks one question rather than inspecting both spellings — a var
            // it just pinned to `Data` counts as a collection here like any other.
            // **The body is judged under what this function binds.** Both the domain and the
            // codomain sit inside a Σ's binders, so Γ gains them for the descent and loses
            // them on the way out (`src/ccl/design/type-inference.md`, "The witness
            // context").
            let (b0, b1) = (k0.named_binders(), k1.named_binders());
            cache.under(&b0, &b1, |cache| {
                if invariant_domains {
                    // Swapped with the substitutions: this edge relates the sides the other
                    // way round, and a reference in `d1` is classified by `d1`'s binders.
                    let decided = cache.within_data_domains(both_data, |cache| {
                        cache
                            .swapped(|cache| constrain_go(solver, d1, d0, sr, sl, cache, scope))
                            .and_then(|()| constrain_go(solver, d0, d1, sl, sr, cache, scope))
                    });
                    // Whichever edge found the two domains unequal, the report is the
                    // inequality and not the sub-comparison that exposed it — except for
                    // a `NotProven`, which established nothing: relabelling it would claim
                    // a conflict that no comparison decided. See [`super::smt`]. The
                    // sub-comparison rides along as the inequality's `cause`. A `NotOfKind`
                    // is not an inequality either: it says a domain is not of the kind a
                    // collection annotation demands, which holds whatever it is compared to.
                    // Nor is a `ParamReadsBinder`: it says a type parameter cannot hold a domain
                    // that reads a binder outside it, whatever the other side is.
                    // Nor is a `NoTraitInstance`: an obligation on the domain, such as an
                    // ordered loop's `Orderable` of its positions, refused what arrived.
                    //
                    // **Between two inferred domains it is a join.** A demand is a domain a
                    // declaration or parameter states; where neither side is one, the two
                    // domains that disagree reached one variable as contributions, each
                    // carried there by invariance, and that is the conflict a join reports.
                    if let Err(err) = decided {
                        return match err {
                            ConstrainError::NotProven { .. }
                            | ConstrainError::NotOfKind { .. }
                            | ConstrainError::ParamReadsBinder { .. }
                            | ConstrainError::NoTraitInstance { .. } => Err(err),
                            _ if matches!(&**d0, Type::Infer(_))
                                && matches!(&**d1, Type::Infer(_))
                                && let Some(domains) = colliding_domains(&err) =>
                            {
                                Err(ConstrainError::DomainJoinConflict { domains })
                            }
                            _ if let Some(joined) =
                                joined_keys(d0, sl).or_else(|| joined_keys(d1, sr)) =>
                            {
                                Err(joined)
                            }
                            _ => Err(ConstrainError::DataDomainMismatch {
                                lhs: Box::new((**d0).clone()),
                                rhs: Box::new((**d1).clone()),
                                cause: Box::new(err),
                            }),
                        };
                    }
                } else {
                    // Two parameter lists correspond parameter by parameter, as their results do:
                    // the left's domain is read under the right's names, so a later parameter
                    // reads an earlier one in the frame the right's arguments are discharged in.
                    if let Some((d0_aligned, renames)) = onto_parameter_names(d0, n0, n1) {
                        let domain_sl = Subst::then(solver, &renames, sl);
                        cache.swapped(|cache| {
                            constrain_go(solver, d1, &d0_aligned, sr, &domain_sl, cache, scope)
                        })?;
                    } else {
                        cache
                            .swapped(|cache| constrain_go(solver, d1, d0, sr, sl, cache, scope))?;
                    }
                }
                let entered = cache.codomain_binders.len();
                cache
                    .codomain_binders
                    .extend(n0.names().chain(n1.names()).cloned());
                // A codomain is read at the inputs the right side accepts: the binder stands at
                // the right side's domain.
                let (c0_walked, c1_walked) = (
                    c0_opened.as_ref().map_or(&**c0, |c| c),
                    c1_opened.as_ref().map_or(&**c1, |c| c),
                );
                let under = CodomainScope::new(scope, (n0, c0_walked), (n1, c1_walked), d1, sr);
                #[cfg(any(test, feature = "test-helpers"))]
                {
                    let domain = sr.apply_type_in(solver, d1);
                    cache.asked_context.push(AskedBinder::Dom(domain));
                }
                let codomain =
                    constrain_go(solver, c0_walked, c1_walked, &cod_sl, sr, cache, &under);
                #[cfg(any(test, feature = "test-helpers"))]
                cache.asked_context.pop();
                cache.codomain_binders.truncate(entered);
                codomain
            })
        }

        // (Two sums are related by the function arm above and nothing else: the width
        // premise rides it as [`constrain_type_kinds`], and there is no arm that enters a
        // sum (a sum is introduced by `box`, a term) or eliminates one (a sum reaches a
        // consumer by pinning its kind variable, never by subsumption) —
        // `src/ccl/design/type-inference.md`, "Subtyping for sums". No arm here dispatches
        // on the kind, which is why a new kind needs no new arm: containment is the only
        // kind-dependent question, and it is asked in one place.)

        // Tuple: the width is part of the type, so two closed tuples relate only at
        // equal width, position by position (`docs/chl-spec.md`, "Tuple width").
        (Type::Tuple(a), Type::Tuple(b)) => {
            if a.len() != b.len() {
                return Err(mismatch(solver, lhs, rhs, sl, sr));
            }
            cache.over_positions(|cache| {
                for (i, (t0, t1)) in a.iter().zip(b).enumerate() {
                    cache.product_path.push(FieldKey::Index(i));
                    let related = constrain_within_product(solver, t0, t1, sl, sr, cache, scope);
                    cache.product_path.pop();
                    related?;
                    cache.passed_position(i, None);
                }
                Ok(())
            })
        }

        // An open tuple `{𝐵₀, …, 𝐵ₖ, ..}` is above every tuple, open or closed, that lists
        // at least its positions, each below the one it lists. An open left side is a
        // type parameter's bound, met while its definition is checked with the
        // parameter opaque.
        // A dependent tuple lists its positions as a tuple does, each component read where an
        // open tuple's position stands. A position there stands outside the earlier
        // components, which it has no names for, so a component is read joined over them: a
        // refinement reading one is dropped (`Mapping::Join`). A projection whose own type is
        // known reads the component at the projected value instead (`emit::emit_proj`).
        (Type::DepTuple(a), Type::OpenTuple(b)) => {
            if a.len() < b.len() {
                return Err(ConstrainError::MissingField {
                    key: FieldKey::Index(b.len() - 1),
                    in_type: lhs.clone(),
                });
            }
            let (names, opened) = components_at_names(solver, a, crate::ccl::Ids::Fresh);
            cache.over_positions(|cache| {
                for (i, t1) in b.iter().enumerate() {
                    let joined = names[..i].iter().flatten().fold(Subst::id(), |s, n| {
                        Subst::then(solver, &s, &Subst::join_arm(n.clone()))
                    });
                    let opened_i = joined.apply_type_in(solver, &opened[i]);
                    cache.product_path.push(FieldKey::Index(i));
                    let related =
                        constrain_within_product(solver, &opened_i, t1, sl, sr, cache, scope);
                    cache.product_path.pop();
                    related?;
                    cache.passed_position(i, None);
                }
                Ok(())
            })
        }
        (Type::Tuple(a) | Type::OpenTuple(a), Type::OpenTuple(b)) => {
            cache.over_positions(|cache| {
                for (i, t1) in b.iter().enumerate() {
                    match a.get(i) {
                        Some(t0) => {
                            cache.product_path.push(FieldKey::Index(i));
                            let related =
                                constrain_within_product(solver, t0, t1, sl, sr, cache, scope);
                            cache.product_path.pop();
                            related?;
                            cache.passed_position(i, None);
                        }
                        None => {
                            // A `Tuple` is **dense**, so the failure here is one of *width*
                            // and the widest position rhs demands is its sharpest witness —
                            // report that rather than the first absent one, which is just
                            // `lhs`'s own width restated. This is what makes a positional
                            // projection diagnosable: `t.99` requires a 100-wide tuple, so
                            // the demand a 3-tuple fails is `.99`, not `.3`.
                            return Err(ConstrainError::MissingField {
                                key: FieldKey::Index(b.len() - 1),
                                in_type: lhs.clone(),
                            });
                        }
                    }
                }
                Ok(())
            })
        }

        // Dependent tuple: component by component, each side's components read at names in a
        // plain tuple's coordinates (`components_at_names`), so a plain tuple meets a dependent
        // one as its positions: a product comprehension's domain, flattened to a dependent
        // tuple, meets the tuple of its generators' domains. Each side's names are aligned onto
        // the other's for the components after them, as the function arm aligns a codomain
        // (`sl.aligned`). A later component is judged with the earlier ones bound at the value
        // side's component types, under the names the right side reads them by
        // (`ComponentScope`). Each is the value side's component at its path from the product
        // edge's root, so it carries every fact the whole value states there.
        (Type::Tuple(a), Type::DepTuple(b)) if a.len() == b.len() => {
            let b = components_at_names(solver, b, crate::ccl::Ids::Fresh);
            constrain_components(
                solver,
                (vec![None; a.len()], a.clone()),
                b,
                sl,
                sr,
                cache,
                scope,
            )
        }
        (Type::DepTuple(a), Type::Tuple(b)) if a.len() == b.len() => {
            let a = components_at_names(solver, a, crate::ccl::Ids::Fresh);
            constrain_components(
                solver,
                a,
                (vec![None; b.len()], b.clone()),
                sl,
                sr,
                cache,
                scope,
            )
        }
        (Type::DepTuple(a), Type::DepTuple(b)) if a.len() == b.len() => {
            let a = components_at_names(solver, a, crate::ccl::Ids::Fresh);
            let b = components_at_names(solver, b, crate::ccl::Ids::Fresh);
            constrain_components(solver, a, b, sl, sr, cache, scope)
        }

        // An open tuple fixes no width, so it is below no closed tuple: a type parameter
        // bounded by `{𝐴, ..}` cannot be taken apart as a tuple of any one width.
        (Type::OpenTuple(_), Type::Tuple(_)) => Err(mismatch(solver, lhs, rhs, sl, sr)),

        // Family: pointwise, a family below another where at each value of the binders its
        // body is below the other's (`src/ccl/design/nominal-types.md`, "Family parameters").
        // The domains do not relate here: a family is the argument of a family parameter, whose
        // domains are its declaration's index types at the other arguments
        // (`NominalDecl::family_domains_at`), and those arguments relate where the two
        // applications do. Relating each domain again adds a path to every index argument per
        // family, which compaction walks once per path. The bodies relate under the two sides'
        // binders aligned, as two codomains do (`sl.aligned`), each side opening at its names
        // where the other side is live, as a dependent tuple's components do.
        (
            Type::Family {
                binders: a,
                body: a_body,
            },
            Type::Family {
                binders: b,
                body: b_body,
            },
        ) if a.len() == b.len() => {
            let mut opened =
                |binders: &[(Option<Name>, Type)], body: &Type, other: &Type| -> Type {
                    let live = cache.derivation.opens_unconditionally()
                        || crate::ccl::subst::type_contains_infer(other);
                    live.then(|| {
                        crate::ccl::subst::opened_family_body(
                            solver,
                            binders,
                            body,
                            crate::ccl::Ids::Fresh,
                        )
                    })
                    .flatten()
                    .unwrap_or_else(|| body.clone())
                };
            let (a_opened, b_opened) = (opened(a, a_body, rhs), opened(b, b_body, lhs));
            let aligned = a
                .iter()
                .zip(b)
                .fold(sl.clone(), |s, ((n0, _), (n1, _))| s.aligned(n0, n1));
            constrain_go(solver, &a_opened, &b_opened, &aligned, sr, cache, scope)
        }

        // Record: named width-subtyping. rhs's fields must all appear in lhs.
        (Type::Record(a), Type::Record(b)) => {
            for (name, t1) in b {
                match a.iter().find(|(n, _)| n == name) {
                    Some((_, t0)) => {
                        cache.product_path.push(FieldKey::Name(name.clone()));
                        let related =
                            constrain_within_product(solver, t0, t1, sl, sr, cache, scope);
                        cache.product_path.pop();
                        related?
                    }
                    None => {
                        return Err(ConstrainError::MissingField {
                            key: FieldKey::Name(name.clone()),
                            in_type: lhs.clone(),
                        });
                    }
                }
            }
            Ok(())
        }

        // **A reference denotes a runtime choice, so two of them relate by identity.**
        // `σ` means "whichever domain `σ` turned out to be", and two binders are two
        // independent choices — so one is below the other only when they are the same
        // binder. Comparing their *kinds* instead would make two collections over the same
        // candidates interchangeable when the program picked differently.
        //
        // Two sums therefore have *corresponding* binders, never identical ones, and the
        // correspondence rides this edge's substitutions ([`Subst::apply_witnesses`])
        // exactly as a Pi binder's does. Reaching here uncorresponded is two domains where
        // one was demanded.
        //
        // **One rule for the solve and the check**
        // (`src/ccl/design/type-inference.md`, "One rule for the solve and the check").
        // Two derivations of one consumption need not have
        // agreed on a name — a comprehension's result binds its own index and the collection
        // it iterates binds that collection's, and the two are one index — so the
        // correspondence is what brings them into one spelling, and the comparison is
        // identity either side of inference.
        (Type::WitnessRef(a), Type::WitnessRef(b)) => {
            let (a, b) = (
                sl.apply_witnesses(solver, &Type::WitnessRef(*a)),
                sr.apply_witnesses(solver, &Type::WitnessRef(*b)),
            );
            // A discharge maps a reference to the domain it instantiates (a projection, or a
            // candidate), and the edge then relates those types.
            let (Type::WitnessRef(a), Type::WitnessRef(b)) = (&a, &b) else {
                let id = Subst::id();
                return constrain_go(solver, &a, &b, &id, &id, cache, scope);
            };
            // Compare IDs after applying the caller's binder correspondence. Equal kinds
            // do not identify independent witnesses. This arm does not inspect either scope,
            // so even a free ID equals itself: post-inference `check_scope_valid` checks
            // witness scope in every build. `enforce_bound_scope` checks a recorded bound's
            // witnesses only under `debug_assertions`.
            if a == b {
                Ok(())
            } else {
                Err(mismatch(solver, lhs, rhs, sl, sr))
            }
        }

        // **A witness is ordered by what it ranges over.** A reference in scope and a
        // projection through a sum (`σᵢ(𝑐)`) are each one candidate of a binder's kind, and
        // which one is not the edge's to choose, so an edge against a type that is not a
        // witness must hold whichever it is. Below `𝑇` exactly when the range lies in
        // `SubtypesOf(𝑇)` — the one membership judgment, [`constrain_type_kinds`]. Above `𝑇`
        // exactly when every candidate is: a kind that names no candidates has members below
        // nothing in particular, so nothing is known to lie below all of them. Invariance is
        // not this rule's: a data domain is compared in both directions by the function arm,
        // and the two directions together are equality with every candidate (see
        // `src/ccl/design/type-inference.md`, "Data domains are invariant"). A variable is not
        // a type: it falls through to the variable arms below, and the witness lands in its
        // bounds like any other leaf. Two witnesses compare by identity (the arm above).
        (Type::WitnessRef(_) | Type::WitnessProjection(_), other) if !is_witness_or_var(other) => {
            let Some(range) = witness_range(lhs, &cache.lctx) else {
                return Err(mismatch(solver, lhs, rhs, sl, sr));
            };
            constrain_type_kinds(
                solver,
                &range,
                &TypeKind::SubtypesOf(Box::new(other.clone())),
                sl,
                sr,
                lhs,
                rhs,
                cache,
                scope,
                Membership::Solve,
            )
        }
        (other, Type::WitnessRef(_) | Type::WitnessProjection(_)) if !is_witness_or_var(other) => {
            let Some(TypeKind::Enumerated(candidates)) = witness_range(rhs, &cache.rctx) else {
                return Err(mismatch(solver, lhs, rhs, sl, sr));
            };
            for c in &candidates {
                constrain_go(solver, other, c, sl, sr, cache, scope)?;
            }
            Ok(())
        }

        // Variant: width-subtyping is the dual. lhs's tags must all appear
        // in rhs (with a payload subtype check). Payload depth is covariant.
        // Variant: width-subtyping is the dual of records — lhs's tags must all
        // appear in rhs, each with a payload subtype check. Payload depth is
        // covariant.
        //
        // The loop does **two** jobs, and they are separable only by rhs's
        // [`Openness`]. Recursing into a shared tag is what carries the payload
        // *into* rhs's slot — how a `match` arm's binder learns its type from the
        // scrutinee. Rejecting an lhs tag that rhs lacks is the exhaustiveness
        // check. An **open** rhs keeps the first and drops the second: it commits
        // to the arms it lists and says nothing about the rest, which is what a
        // `case _:` needs (the default arm handles the tags no arm names, so the
        // scrutinee must stay free to carry them).
        //
        // Skipping — rather than returning early — is the whole point: `Ok(())` on
        // a missing tag would abandon every *shared* tag ordered after it, so the
        // payloads that do need constraining would be lost by tag order.
        (Type::Variant(a, lhs_openness), Type::Variant(b, openness)) => {
            debug_assert!(
                !lhs_openness.permits_extra_tags(),
                "an open arm set reached the left of a subtyping edge: openness is a \
                 property of a demand, so only the right-hand side may be open"
            );
            for (k, t0) in a {
                match b.iter().find(|(bk, _)| bk == k) {
                    Some((_, t1)) => constrain_go(solver, t0, t1, sl, sr, cache, scope)?,
                    None if openness.permits_extra_tags() => continue,
                    None => {
                        return Err(ConstrainError::ExtraTag {
                            tag: k.clone(),
                            in_type: rhs.clone(),
                        });
                    }
                }
            }
            Ok(())
        }

        // A mutable place type is invariant in BOTH value and domain: a `Mut`
        // parameter both reads its value (covariant) and writes it
        // (contravariant), so the values equate; and the domain must equate so a
        // `Mut` param's fresh per-call domain resolves to the argument mutable variable's
        // domain (borrowing — the two-way edge is what carries the
        // resolution back to the caller). Value/domain edges carry only the renames of the
        // edge's substitutions, like a `Feed` payload: a `Mut`'s value and domain are plain
        // types, not content in a Pi binder's scope, so discharges accumulated on the way to
        // the place type do not transport in. A rename does: it relates two copies of one
        // definition, each with binders of its own, and the variables in the two value types
        // stand in their copies' scopes (`src/ccl/design/type-inference.md`, "Every binder is
        // bound in one place").
        // Two histories of the **same kind** equate invariantly in both value
        // and domain (a mutable param reads *and* writes; a feed place both feeds
        // and is read). A cross-kind pair (a mutable variable demanded as a feed, or vice
        // versa) is *not* matched here: it falls through to the `(_, Append)` arm below,
        // which accepts any left-hand shape, so a mutable variable demanded as a feed
        // lands in `NotAFeed` — the type-level guardrail that `<<` targets a `defer`
        // channel, not a `:=` mutable variable.
        //
        // The functions relate in both directions, which is invariance in both the domain and
        // the value, and the function rule aligns their binders. The second direction swaps
        // the sides, as an invariant nominal argument's does.
        (
            Type::History {
                function: w0,
                history_kind: k0,
            },
            Type::History {
                function: w1,
                history_kind: k1,
            },
        ) if k0 == k1 => {
            let (sl, sr) = (sl.split_renames().0, sr.split_renames().0);
            constrain_go(solver, w0, w1, &sl, &sr, cache, scope)?;
            cache.swapped(|cache| constrain_go(solver, w1, w0, &sr, &sl, cache, scope))
        }
        // A barrier variable's upper edge, recorded in native form (`H‹sl› <: rhs‹sr›`) as
        // the `(Type::Infer(_), _)` arm below records one, and not closed against the lowers:
        // `solver::barrier::solve_barrier_vars` checks each upper against the variable's
        // resolution once the lowers have arrived. An edge to an ordinary variable is that
        // variable's to record, as a lower bound it closes against its own uppers.
        (Type::Infer(barrier), rhs)
            if barrier.is_barrier()
                && !is_ordinary_var(rhs)
                && type_level(solver, rhs) <= barrier.level(solver) =>
        {
            let bound = Bound::edge(solver, sl.clone(), rhs.clone(), sr.clone())
                .with_origin(cache.origins.1);
            crate::ccl::infer_var::enforce_bound_scope(solver, barrier, "upper", &bound);
            let uppers = barrier.bounds_mut(solver).upper_mut();
            cache.unreported.push((Rc::clone(barrier), uppers.len()));
            uppers.push(bound);
            Ok(())
        }
        // A barrier variable's lower edge (`lhs‹sl› <: H‹sr›`), likewise not closed against
        // the uppers. The contribution is delivered to the obligations watching a variable
        // this one flows into (see `link_barrier_watches`).
        (lhs, Type::Infer(barrier))
            if barrier.is_barrier()
                && !is_ordinary_var(lhs)
                && type_level(solver, lhs) <= barrier.level(solver) =>
        {
            let bound = Bound::edge(solver, sr.clone(), lhs.clone(), sl.clone())
                .with_origin(cache.origins.0);
            crate::ccl::infer_var::enforce_bound_scope(solver, barrier, "lower", &bound);
            barrier.bounds_mut(solver).lower_mut().push(bound);
            notify_barrier_lower(solver, barrier, lhs, cache)
        }
        // There is deliberately **no deref arm here.** A mutable variable mention that denotes
        // its value is dereffed by the rule that emits it (`emit::emit_value_read`), so a
        // place type reaching this relation is a place: the only edges that carry one are
        // a lent argument against its borrowed parameter, which the invariance arm
        // above relates, and a write's target.
        //
        // As a subtyping rule the deref was a coercion in disguise — it made `Mut(V)`
        // sit *below* `V` while `Mut` is invariant in `V`, and it fired against a fresh
        // inference variable, so nothing downstream could tell a read from a place
        // being lent. That is precisely why passing a mutable variable to a `Mut(V)`
        // parameter needed a separate compensating contribution: the place type was gone
        // before the invariance rule could see it.

        // Variable on lhs, rhs has compatible level: record the upper edge in
        // native form (`V‹sl› <: rhs‹sr›`, no inversion), then close each
        // existing lower (`low.ty‹low.ty_subst› <: V‹low.self_subst›`) against
        // the new upper by bridging the holder gap and composing **forward**
        // onto the two content sides.
        (Type::Infer(lv), _) if !lv.is_barrier() && type_level(solver, rhs) <= lv.level(solver) => {
            // The content side keeps what can act on `rhs` (`Subst::acting_on_type`).
            let sr = &sr.acting_on_type(solver, rhs);
            let lows = {
                let bound = Bound::edge(solver, sl.clone(), rhs.clone(), sr.clone())
                    .with_origin(cache.origins.1);
                if let Some(e) = param_reads_binder(solver, lv, &bound, cache.value_on_right) {
                    return Err(e);
                }
                if let Some(e) = codomain_binder_gap(solver, lv, &bound, cache) {
                    return Err(e);
                }
                crate::ccl::infer_var::enforce_bound_scope(solver, lv, "upper", &bound);
                let s = lv.bounds_mut(solver);
                s.upper_mut().push(bound);
                #[cfg(test)]
                bounds_probe::record();
                let lows = Rc::clone(s.lower());
                // **A function-shaped bound carries a kind, so it lands on this variable's.**
                // Unconditional: a variable no function reaches keeps an unpinned kind
                // nobody consults, so nothing here dispatches on what the variable will turn
                // out to be.
                if let Some(k) = rhs.fun_kind_of() {
                    // **Both ends, because the relation is symmetric.** A kind related to
                    // this one is reachable from either side or from neither: recording only
                    // here leaves a walk that arrives at the far end unable to get back, and
                    // two kinds at one position then rename onto their own binders with
                    // nothing composing the two. Each end reads the other under this edge's
                    // substitutions, as the bound each would hold does.
                    //
                    // An end read under an elimination is plain whatever its own kind is
                    // (`crate::ccl::subst::Elim`), so that end relates as `Data(None)`.
                    let mine = if sl.top_elim().is_some() {
                        FunKind::Data(None)
                    } else {
                        FunKind::Var(Rc::clone(lv.fun_kind()))
                    };
                    let k = if sr.top_elim().is_some() {
                        FunKind::Data(None)
                    } else {
                        k
                    };
                    if let FunKind::Var(other) = &k {
                        let transport = edge_subst(solver, sr, lhs, sl);
                        other.record_under(solver, mine.clone(), true, transport);
                    }
                    if let FunKind::Var(v) = &mine {
                        let transport = edge_subst(solver, sl, rhs, sr);
                        v.record_under(solver, k, false, transport);
                    }
                }
                lows
            };
            // A collection above a watched operand answers a trait that reads collections,
            // and a nominal type above a receiver answers a method call.
            notify_upper(solver, lv, rhs, cache)?;
            // **No join here.** A variable's lower bounds are joined where every other
            // join is: at compaction, off these same bounds. Assembling one here as well
            // would compute it twice, by two rules, and — because this arm runs again on
            // every arriving upper edge — recompute it, which is what made the joined
            // sum's binder need an identity stable under recomputation.
            // A declined join over **collection** lower bounds is a type error, not a
            // reason to fall back. Relating two collections over distinct domains to one
            // consumer pointwise is exactly what the join exists to prevent — the
            // consumer's domain would have to lie below both — and the transitive closure
            // does not terminate on it. Now that only sums join, this is the case `box`
            // is there to resolve: box each arm, and the arms join as sums.
            if let Some(domains) = distinct_data_domains(solver, lv, &lows) {
                return Err(ConstrainError::DomainJoinConflict {
                    domains: vec![domains.0, domains.1],
                });
            }
            // A var-var edge carries the watch downward (see `link_watches`); the
            // closure below only re-offers `lv`'s lowers to `rhs` when the levels let
            // this arm run, which is precisely what a `let` RHS breaks.
            if let Type::Infer(rv) = rhs {
                let into = edge_into_holder(solver, sl, sr);
                link_watches(solver, lv, rv, &into, cache)?;
            }
            let mut not_compiled = DeferredNotCompiled::default();
            for low in lows.iter() {
                let Some((tau_l, tau_u)) = bridge_holder_gap(solver, &low.self_subst, sl, Some(lv))
                else {
                    continue;
                };
                // Each half of the bridge acts in its edge's frame: the holder read through that
                // edge's holder side (`Subst::instance_context`). An entry for a binder outside
                // the frame names nothing there.
                let (low_frame, high_frame) =
                    (low.self_subst.instance_context(lv), sl.instance_context(lv));
                let tau_l = tau_l.binders_where(|b| low_frame.contains(b));
                let tau_u = tau_u.binders_where(|b| high_frame.contains(b));
                let closed = cache.with_origins((low.origin, None), |cache| {
                    let left = Subst::then(solver, &low.ty_subst, &tau_l);
                    let right = Subst::then(solver, sr, &tau_u);
                    constrain_go(solver, &low.ty, rhs, &left, &right, cache, scope)
                });
                not_compiled.check(closed, cache)?;
            }
            not_compiled.finish(cache)
        }

        // Variable on rhs, lhs has compatible level: record the lower edge in
        // native form (`lhs‹sl› <: V‹sr›`), then close the new lower against
        // each existing upper (`V‹up.self_subst› <: up.ty‹up.ty_subst›`) the
        // same way — forward composition only. This closure step is where the
        // inverted-storage convention lost dependent discharges: the upper
        // edge's forward morphism was reconstructed by inverting its stored
        // inverse, and a non-invertible discharge degraded to `id` twice over.
        // Here the forward morphism is read directly off the edge.
        (_, Type::Infer(rv)) if !rv.is_barrier() && type_level(solver, lhs) <= rv.level(solver) => {
            // The content side keeps what can act on `lhs` (`Subst::acting_on_type`).
            let sl = &sl.acting_on_type(solver, lhs);
            let ups = {
                let bound = Bound::edge(solver, sr.clone(), lhs.clone(), sl.clone())
                    .with_origin(cache.origins.0);
                if let Some(e) = param_reads_binder(solver, rv, &bound, !cache.value_on_right) {
                    return Err(e);
                }
                // **A lower bound leaving a codomain binder's scope is joined over it.** The
                // edge's content side gains the join, so compaction keeps what holds at every
                // value of the binder by the polarity of each position: a refinement reading it
                // is dropped at a covariant position, and reported at a contravariant one and
                // in a data domain (`src/ccl/design/type-inference.md`, "The invariant").
                let crossed = crossed_codomain_binders(solver, rv, &bound, cache);
                if !crossed.is_empty() {
                    let join = crossed.into_iter().fold(Subst::id(), |acc, b| {
                        Subst::then(solver, &acc, &Subst::join(b))
                    });
                    return {
                        let composed = Subst::then(solver, sl, &join);
                        constrain_go(solver, lhs, rhs, &composed, sr, cache, scope)
                    };
                }
                debug_assert!(
                    codomain_binder_gap(solver, rv, &bound, cache).is_none(),
                    "a lower bound reading a codomain binder outside its holder's scope is joined \
                     over the binder before it is recorded"
                );
                crate::ccl::infer_var::enforce_bound_scope(solver, rv, "lower", &bound);
                let s = rv.bounds_mut(solver);
                s.lower_mut().push(bound);
                #[cfg(test)]
                bounds_probe::record();
                let ups = Rc::clone(s.upper());
                if let Some(k) = lhs.fun_kind_of() {
                    // Both ends, as above, an eliminated end relating as plain.
                    let mine = if sr.top_elim().is_some() {
                        FunKind::Data(None)
                    } else {
                        FunKind::Var(Rc::clone(rv.fun_kind()))
                    };
                    let k = if sl.top_elim().is_some() {
                        FunKind::Data(None)
                    } else {
                        k
                    };
                    if let FunKind::Var(other) = &k {
                        let transport = edge_subst(solver, sl, rhs, sr);
                        other.record_under(solver, mine.clone(), false, transport);
                    }
                    if let FunKind::Var(v) = &mine {
                        let transport = edge_subst(solver, sr, lhs, sl);
                        v.record_under(solver, k, true, transport);
                    }
                }
                ups
            };
            // No join here, and none is needed: a candidate arriving at a variable that
            // already holds others reaches the joining arm above when *its* own outgoing
            // edge is drawn, and a variable's denotation is read from its lower bounds
            // whenever that happens. Joining here as well would mean re-deriving a join
            // per arriving candidate, and the pointwise closure this arm performs is
            // exactly right for the edge it draws.
            //
            // Deliver the contribution to any trait obligation this variable is an
            // operand of. This arm is the *only* hook site needed: an operand type
            // reaches an obligation as a lower bound, and the closure below plus its
            // dual in the upper arm mean a bound reaching a variable that flows into
            // a watched one is re-constrained *directly against* the watched
            // variable — so both arrival orders (edge-then-bound, bound-then-edge)
            // land the concrete type here. The one path that bypasses the closure is
            // `extrude`, which seeds a proxy's bounds by direct writes; it copies the
            // watch list instead.
            // A family application's terms are read where the variable stands, so the edge's
            // substitution on its side reaches them before it is delivered.
            if let Type::FamilyApp(_) = lhs.peel_refinements() {
                let into = edge_into_holder(solver, sl, sr);
                let at = into
                    .copying(crate::ccl::Ids::Kept)
                    .apply_type_in(solver, lhs);
                notify_lower(solver, rv, &at, cache)?;
            } else {
                notify_lower(solver, rv, lhs, cache)?;
            }
            match lhs {
                Type::Infer(barrier) if barrier.is_barrier() => {
                    link_barrier_watches(solver, barrier, rv, cache)?
                }
                Type::Infer(lv) => {
                    let into = edge_into_holder(solver, sl, sr);
                    link_watches(solver, lv, rv, &into, cache)?
                }
                // A refinement offers what its base does, so the watch follows the edge down to
                // a refined variable as to a bare one: a map loop's positions are its key
                // variable refined by membership.
                Type::Refinement(inner, _) => {
                    if let Type::Infer(lv) = &**inner {
                        let into = edge_into_holder(solver, sl, sr);
                        link_watches(solver, lv, rv, &into, cache)?;
                    }
                }
                // A barrier variable's lowers are not closed against `rv`'s uppers, and
                // `notify_lower` offers nothing for it, so the watch follows the edge
                // down as it does for a var-var edge.
                _ => {}
            }
            let mut not_compiled = DeferredNotCompiled::default();
            for up in ups.iter() {
                let Some((tau_l, tau_u)) = bridge_holder_gap(solver, sr, &up.self_subst, Some(rv))
                else {
                    continue;
                };
                // Each half of the bridge acts in its edge's frame, as in the arm above.
                let (low_frame, high_frame) =
                    (sr.instance_context(rv), up.self_subst.instance_context(rv));
                let tau_l = tau_l.binders_where(|b| low_frame.contains(b));
                let tau_u = tau_u.binders_where(|b| high_frame.contains(b));
                let closed = cache.with_origins((None, up.origin), |cache| {
                    let left = Subst::then(solver, sl, &tau_l);
                    let right = Subst::then(solver, &up.ty_subst, &tau_u);
                    constrain_go(solver, lhs, &up.ty, &left, &right, cache, scope)
                });
                not_compiled.check(closed, cache)?;
            }
            let guarded = rv.bounds(solver).guarded_upper.clone();
            if !guarded.is_empty() && cache.checks_guarded {
                let low = Bound::edge(solver, sr.clone(), lhs.clone(), sl.clone())
                    .with_origin(cache.origins.0);
                for entry in &guarded {
                    let closed = close_guarded(solver, rv, &low, entry, cache, scope);
                    not_compiled.check(closed, cache)?;
                }
            }
            not_compiled.finish(cache)
        }

        // Level mismatch: variable's level is below the other side's.
        // Lift the other side down via extrude and retry. A type parameter cannot be
        // lifted: below its level no use has substituted for it, so carrying one
        // down is the parameter escaping its definition.
        (Type::Infer(lv), _) => {
            if let Some(param) = super::levels::escaping_param(solver, rhs, lv.level(solver)) {
                return Err(ConstrainError::TypeParamEscapes { param });
            }
            let new_rhs = extrude(
                solver,
                rhs,
                false,
                lv.level(solver),
                cache.extruded.entry(lv.level(solver)).or_default(),
            );
            constrain_go(solver, lhs, &new_rhs, sl, sr, cache, scope)
        }
        (_, Type::Infer(rv)) => {
            if let Some(param) = super::levels::escaping_param(solver, lhs, rv.level(solver)) {
                return Err(ConstrainError::TypeParamEscapes { param });
            }
            let new_lhs = extrude(
                solver,
                lhs,
                true,
                rv.level(solver),
                cache.extruded.entry(rv.level(solver)).or_default(),
            );
            constrain_go(solver, &new_lhs, rhs, sl, sr, cache, scope)
        }

        // A type parameter is a subtype of whatever its bound is a subtype of
        // (`src/ccl/design/type-parameters.md`, "Subtyping with a type parameter").
        // After the variable arms, so a variable on either side records an edge, and
        // before the refinement arm, so `𝑃 <: {Int | 𝑝}` reaches the bound. A refined
        // `𝑃` on the right stays with the refinement arm, which has no sort for a
        // parameter and so cannot discharge the refinement. With no bound, nothing
        // but `𝑃` itself is above `𝑃`.
        (Type::Param(param), _) if !matches!(rhs.peel_refinements(), Type::Param(q) if q == param) => {
            match &param.bound {
                Some(bound) => constrain_go(solver, bound, rhs, sl, sr, cache, scope),
                None => Err(mismatch(solver, lhs, rhs, sl, sr)),
            }
        }
        // A family's bound holds at every value it is applied to.
        (Type::FamilyApp(app), _) if !matches!(rhs.peel_refinements(), Type::FamilyApp(b) if b.param == app.param) =>
        {
            match &app.param.bound {
                // A bound on a family's values is a family itself, read at the application's
                // terms (`docs/chl-spec.md`, "Family parameters").
                Some(Type::Family { .. }) => {
                    let at = crate::ccl::subst::family_bound_at(solver, app)
                        .expect("a family parameter's bound is a family");
                    constrain_go(solver, &at, rhs, sl, sr, cache, scope)
                }
                Some(bound) => constrain_go(solver, bound, rhs, sl, sr, cache, scope),
                None => Err(mismatch(solver, lhs, rhs, sl, sr)),
            }
        }

        // Feed place types are invariant in the payload: feeding writes into
        // the channel (contravariant) while reading consumes it
        // (covariant), so two feed place types meeting equate the
        // payloads. The bidirectional edge is what carries a feed
        // contribution made through a function parameter back to the
        // caller's channel — with a one-way edge the callee's contribution
        // would land on the parameter variable and never reach the
        // argument's payload.
        // The payload edges run under *identity* morphisms: a feed place type's
        // payload is the channel's plain value type, not content living
        // inside a Pi binder's scope, so apply-site discharges accumulated
        // on the way to the place type do not transport into it. (They also
        // must not: the invariant two-way edge would make two distinct
        // discharges meet at one payload variable — the non-invertible
        // bridge corner — for ordinary chained defer functions. The cost is
        // that a binder-dependent refinement *inside* a fed value's type is
        // not discharged across the place type — out of scope alongside the
        // filter-feed-through-UDF gaps (see design/mutability.md §4 and the
        // `ccl/channelize.rs` module docs).)
        // Nothing but a feed place satisfies a feed requirement. Its explicit read yields a
        // collection value, which cannot be borrowed as a place
        // (`g(5)` or `g([1, 2])` where `g` feeds its parameter, `x = [1, 2]; x << 3`). A
        // `<<` targeting a `:=` mutable variable lands here
        // too, as the place it is — the left side matches `_`, so the cross-kind pair
        // the invariance arm above declined needs no rule of its own.
        (
            _,
            Type::History {
                history_kind: HistoryKind::Append,
                ..
            },
        ) => Err(ConstrainError::NotAFeed {
            found: Box::new(lhs.clone()),
            required: Box::new(rhs.clone()),
        }),

        // A nominal channel domain is *deferred-compatible* with any
        // domain-shaped type it meets — the assembly (channelize) is what
        // determines the concrete domain, and the strict post-channelize
        // `typecheck` wall re-checks the substituted result, so the solver
        // records nothing here. Legitimate edges this absorbs:
        //   - `x <<= [v, …]` (define): `ChanDom(x)` vs `UIntRange(n)` — the
        //     defined collection's domain IS the channel's eventual domain;
        //   - `x <<= y` (forwarding): `ChanDom(x)` vs `ChanDom(y)` (distinct
        //     names — the reflexive same-name arm short-circuits above);
        //   - a refined-source contribution: `ChanDom(d)` vs `{D | p}`;
        //   - a source-domained contribution: `ChanDom(d)` vs a
        //     `DataSource`/`Variant` (union-of-sources) domain;
        //   - a feed under nested loops, keyed by the tuple of their positions: a
        //     projection out of the channel's key, `𝑘 ▷ .𝑖`, against the open tuple it
        //     demands, or a tuple.
        // A structurally non-domain meet — a channel domain against a scalar,
        // function, record, or history — is a genuine type error and falls
        // through to the mismatch arm, so an ill-domained feed program gets
        // an inference diagnostic rather than a post-channelize wall panic.
        (
            Type::ChanDom(..),
            Type::UIntRange(_)
            | Type::DataSource(_)
            | Type::Variant(..)
            | Type::Refinement(..)
            | Type::Tuple(_)
            | Type::OpenTuple(_)
            | Type::DepTuple(_)
            | Type::ChanDom(..)
            | Type::Hole,
        )
        | (
            Type::UIntRange(_)
            | Type::DataSource(_)
            | Type::Variant(..)
            | Type::Refinement(..)
            | Type::Tuple(_)
            | Type::DepTuple(_)
            | Type::Hole,
            Type::ChanDom(..),
        ) => Ok(()),

        // Refinement subtyping:
        //   {b₁ | S₁} <: {b₂ | S₂}  iff  b₁ <: b₂  and  σ(S₂) ⊆ σ(S₁) ∪ refinements(b₁)
        // (more refinements ⇒ subtype). Refinements match by [`Refinement`]'s
        // `PartialEq` — structural predicate equality — so a refinement join planning
        // rebuilt as a fresh term still matches; never by predicate
        // implication. The two sides live in different binder contexts, so an
        // lhs refinement is transported through the correspondence (`σ(S₁)`, via
        // [`Subst::force_refinement`]) before comparing: a predicate mentioning
        // a Pi binder matches its renamed — or, when a discharge edge composed
        // into σ on the way through a variable, *discharged* — copy on the
        // rhs. Under the identity this is plain structural equality. The lhs
        // carries every
        // refinement rhs requires when its explicit layers `S₁` plus whatever
        // its *base* `b₁` carries cover `S₂`.
        //
        // `peel_refinements` strips the explicit layers down to the bases, so a
        // top-level refinement whose base is a variable reaches here rather than
        // the var arms above. That base variable can still acquire the deficit
        // `S₂ \ S₁`, so we flow it onto the variable (`b₁ <: {b₂ | deficit}`)
        // rather than rejecting — the refinement analog of how the
        // record/function arms thread structure through variables. The
        // requirement then fails later iff the variable resolves to a concrete
        // base lacking those refinements. Without this, a value that is *already*
        // refined could never be cast to add a further refinement (nested
        // list-comprehension filters: `{D|p} ⇒ V <: {?a|q} ⇒ V`), even though
        // the assignment `?a := {D|p}` exists.
        //
        // When `b₁` is *concrete* and the deficit is non-empty it is a genuine
        // mismatch: an unrefined value cannot stand in where a refined one is
        // demanded (`T ⊀ {T|p}`), and a value refined by S₁ cannot carry a
        // *different* refinement it lacks (`{T|q} ⊀ {T|p}`). Acquiring a
        // refinement on a concrete value is an explicit `Restrict`, not
        // subsumption.
        (Type::Refinement(..), _) | (_, Type::Refinement(..)) => {
            let lbase = lhs.peel_refinements();
            if cache.refinement_blind() {
                return constrain_go(solver, lbase, rhs.peel_refinements(), sl, sr, cache, scope);
            }
            // The product's root decides both sides' refinements here.
            if cache.within_product {
                return constrain_within_product(
                    solver,
                    lbase,
                    rhs.peel_refinements(),
                    sl,
                    sr,
                    cache,
                    scope,
                );
            }
            // Each side's refinements are forced through its own morphism into the ambient
            // frame before comparing (`sl(S₁)` vs `sr(S₂)`), each in its normal form
            // ([`normal_refinement_in`]), which is what refinement equality compares and what
            // the SMT encoder can read: it has no `let` or eliminated combinator.
            let lrefs_in_ambient: Vec<Refinement> = lhs
                .refinements()
                .iter()
                .map(|l| {
                    let forced = sl.force_refinement(solver, l);
                    normal_refinement_in(solver, &forced)
                })
                .collect();
            constrain_refined(
                solver,
                lhs,
                lbase,
                lrefs_in_ambient,
                &[],
                rhs,
                sl,
                sr,
                cache,
                scope,
            )
        }

        // An unrefined `Int`, or a range wider than the right side's, below a range: refused
        // without asking whether the edge's context entails the range's bound. The model's
        // checker asks that question, so the refusal is recorded as the solver's answer to it
        // (`formal/design.md`, "The differential oracles").
        #[cfg(any(test, feature = "test-helpers"))]
        (Type::Base(BaseType::Int) | Type::UIntRange(_), Type::UIntRange(n)) => {
            let demanded = super::rows::range_bound_to_compare(solver, *n, &[]).to_vec();
            solver.note_entailment(|| EntailmentAsked {
                context: cache.asked_context.clone(),
                base: lhs.clone(),
                held: Vec::new(),
                demanded,
                answer: Entailment::Refuted,
            });
            Err(mismatch(solver, lhs, rhs, sl, sr))
        }

        _ => Err(mismatch(solver, lhs, rhs, sl, sr)),
    }
}

/// The refinement arm of [`constrain_go_impl`] once the producer's refinements are in the
/// ambient frame: `{lbase | lrefs_in_ambient, guard}‹sl› <: rhs‹sr›`, where `lrefs_in_ambient`
/// are already transported (`sl(S₁)`, in normal form). `lhs` is the producer as a message names
/// it. `guard` is a guarded bound's guard, already in the ambient frame, which a check of a lower
/// bound under it adds ([`close_guarded`]); it is empty for the arm itself.
///
/// Taking the producer's predicates already transported is what lets a guarded bound's check
/// add its guard, which reads in the holder's frame, to a lower bound that reads in its own,
/// without applying the lower bound's morphism to the lower bound itself.
#[expect(
    clippy::too_many_arguments,
    reason = "the two sides of an edge, each with its morphism, the producer's transported predicates, and the walk's state"
)]
fn constrain_refined(
    solver: &mut Solver,
    lhs: &Type,
    lbase: &Type,
    lrefs_in_ambient: Vec<Refinement>,
    guard: &[Refinement],
    rhs: &Type,
    sl: &Subst,
    sr: &Subst,
    cache: &mut ConstrainCache,
    scope: &dyn ScopeEnv,
) -> Result<(), ConstrainError> {
    let (rbase, rrefs) = (rhs.peel_refinements(), rhs.refinements());
    // A guarded bound's check meets two products here rather than in `constrain_go_impl`.
    if is_product(lbase) && is_product(rbase) && !cache.within_product {
        return constrain_product_root(solver, lhs, rhs, sl, sr, guard, cache, scope);
    }
    // Transported, unlike `deficit`'s members: `smt_sub` below reads both
    // sides' predicates as terms of one formula, so a name has to mean the
    // same thing on both. It is also what makes the entailment decidable at
    // all here — an untransported lhs predicate mentions the `let` binder a
    // discharge edge on `sl` replaces with the bound term.
    let rrefs_in_ambient: Vec<Refinement> = rrefs
        .iter()
        .map(|r| {
            let forced = sr.force_refinement(solver, r);
            normal_refinement_in(solver, &forced)
        })
        .collect();
    // The refinements rhs requires that the transported lhs layers and the guard do not supply
    // ([`supplied`]). The deficit keeps the *untransported* rhs refinements, since the
    // recursive constraint below carries `sr` for them.
    let held: Vec<Refinement> = lrefs_in_ambient.iter().chain(guard).cloned().collect();
    let mut joined = None;
    let deficit: RefinementSet = rrefs
        .iter()
        .zip(&rrefs_in_ambient)
        .filter(|(_, forced)| !supplied(solver, &held, &mut joined, forced))
        .map(|(r, _)| r.clone())
        .collect();
    // `0..𝑛` is the `Int`s from 0 up to and excluding `𝑛`, so a refined `Int` or wider range
    // is below it exactly when its refinements entail the range's bound. That bound is a demand
    // the bases carry rather than a refinement layer, so no deficit records it. An unrefined pair
    // never reaches this arm: no predicate bounds it, so the base arm's mismatch is already the
    // answer.
    let range_bound = match (lbase, rbase) {
        (Type::Base(BaseType::Int), Type::UIntRange(n)) => Some(*n),
        (Type::UIntRange(m), Type::UIntRange(n)) if m > n => Some(*n),
        _ => None,
    };
    // Two refined variable bases within two data domains are two collections' domains, each
    // settled by its own collection, and the variable can hold filters in its own bounds: a
    // comprehension over a filtered collection ranges over that collection's domain. Tying
    // the bases would hand one side's filters to the other and make two domains that differ
    // agree. The edge relates neither base; coalescing compares the two domains whole
    // (`src/ccl/design/type-inference.md`, "A variable base takes a guarded bound").
    if cache.in_data_domains
        && matches!(lbase, Type::Infer(_))
        && matches!(rbase, Type::Infer(_))
        && !lrefs_in_ambient.is_empty()
        && !rrefs.is_empty()
    {
        return Ok(());
    }
    if deficit.is_empty() && range_bound.is_none() {
        // lhs's explicit layers already supply every refinement rhs requires.
        constrain_go(solver, lbase, rbase, sl, sr, cache, scope)
    } else if let Type::Infer(lv) = lbase {
        // Variable base: the edge constrains only the values of `lbase` that `lhs`'s
        // own refinements keep, so it is recorded as written, a guarded upper bound
        // `{lbase | S₁} <: rhs`, and each lower bound of `lbase` is checked under the
        // guard. Copying the deficit onto `lbase` would narrow its other values by
        // this edge's filter. Within two data domains the edge is an equation, which
        // coalescing decides once the bases resolve (`data_domains_disagree`)
        // (`src/ccl/design/type-inference.md`, "A variable base takes a guarded
        // bound").
        constrain_go(solver, lbase, rbase, sl, sr, cache, scope)?;
        if cache.in_data_domains {
            return Ok(());
        }
        let guard: RefinementSet = lrefs_in_ambient
            .into_iter()
            .chain(guard.iter().cloned())
            .collect();
        record_guarded_upper(solver, lv, &guard, rhs, sl, sr, cache, scope)
    } else {
        // A concrete base: the held refinements must entail what they do not supply of the
        // rhs's refinements and the range's bound, the question the model's `withinCheck` asks
        // (`formal/design.md`, "The declarative subtype relation").
        let mut goals: Vec<Refinement> = rrefs_in_ambient
            .iter()
            .filter(|forced| !supplied(solver, &held, &mut joined, forced))
            .cloned()
            .collect();
        if let Some(n) = range_bound {
            for bound in super::rows::range_bound_to_compare(solver, n, &[]) {
                if !supplied(solver, &held, &mut joined, &bound) {
                    goals.push(bound);
                }
            }
        }
        if !goals.is_empty() {
            let answer =
                super::smt::smt_sub_guarded(solver, lbase, &lrefs_in_ambient, guard, &goals, scope);
            #[cfg(any(test, feature = "test-helpers"))]
            solver.note_entailment(|| EntailmentAsked {
                context: cache.asked_context.clone(),
                base: lbase.clone(),
                held: held.clone(),
                demanded: goals.clone(),
                answer: answer.clone(),
            });
            if !entailed(solver, answer, lhs, rhs, sl, sr)? {
                return Err(mismatch(solver, lhs, rhs, sl, sr));
            }
        }
        // Where the range's bound is entailed, the two leaves of the `Int` chain are related: the
        // base arm relates them only where the lhs is the narrower.
        if range_bound.is_some() {
            Ok(())
        } else {
            constrain_go(solver, lbase, rbase, sl, sr, cache, scope)
        }
    }
}

/// A tuple, an open tuple, a dependent tuple or a record: a type whose positions or fields a
/// refinement of it reads through `.𝑘` and field names.
fn is_product(t: &Type) -> bool {
    matches!(
        t,
        Type::Tuple(_) | Type::OpenTuple(_) | Type::DepTuple(_) | Type::Record(_)
    )
}

/// Whether the root of a product edge decides the refinements at a part of it whose value side
/// is `t`, a type with its refinements peeled. A variable is not read through: the walk gives it
/// the demand's whole type as a bound, refinements included. Neither are the other forms a
/// predicate cannot read a product through, such as a nominal type and a witness; each starts an
/// edge of its own. A dependent tuple is read through, its components at their paths
/// ([`root_view`]).
fn read_at_product_root(t: &Type) -> bool {
    matches!(
        t,
        Type::Tuple(_)
            | Type::OpenTuple(_)
            | Type::DepTuple(_)
            | Type::Record(_)
            | Type::Base(_)
            | Type::UIntRange(_)
            | Type::DataSource(_)
            | Type::Txn(_)
            | Type::Fun { .. }
            | Type::Variant(..)
    )
}

/// Whether `held` supplies `required`: as a member, or by `entails_structurally` over `held` read
/// as a disjunction. `joined` caches that reading across calls with the same `held`.
fn supplied(
    solver: &mut Solver,
    held: &[Refinement],
    joined: &mut Option<Vec<super::compact::JoinDisjunct>>,
    required: &Refinement,
) -> bool {
    use super::compact::{JoinDisjunct, entails_structurally};
    if held.contains(required) {
        return true;
    }
    let all = joined.get_or_insert_with(|| JoinDisjunct::of_set(&held.iter().cloned().collect()));
    entails_structurally(solver, all, required)
}

/// What the rhs of a product edge demands, read at the product's root, each demand with the
/// edge whose rhs states it.
struct Demands<'t> {
    refinements: Vec<(Refinement, (&'t Type, &'t Type))>,
    /// A range leaf's bound `0..𝑛` at a path, where the lhs leaf there is wider.
    ranges: Vec<(u64, Vec<FieldKey>, (&'t Type, &'t Type))>,
}

/// Collect into `out` what `rhs` demands of `lhs` at `path` and below it: each rhs refinement,
/// and each range bound a wider lhs leaf owes, read at the root. A refinement an lhs layer at the
/// same path states is supplied there and left out. A part whose lhs the root does not read
/// through ([`read_at_product_root`]) is left to the edge the walk draws there, which decides
/// its refinements itself.
#[expect(
    clippy::too_many_arguments,
    reason = "the edge's two sides with their morphisms and the names each side's dependent \
              tuples read their components by"
)]
fn collect_demands<'t>(
    solver: &mut Solver,
    path: &mut Vec<FieldKey>,
    lhs: &'t Type,
    rhs: &'t Type,
    sl: &Subst,
    sr: &Subst,
    reads: (&ComponentReads, &ComponentReads),
    out: &mut Demands<'t>,
) {
    let lbase = lhs.peel_refinements();
    if !read_at_product_root(lbase) {
        return;
    }
    let rbase = rhs.peel_refinements();
    let rrefs = all_refinements(rhs);
    if !rrefs.is_empty() {
        let local: Vec<Refinement> = all_refinements(lhs)
            .iter()
            .map(|l| {
                let forced = sl.force_refinement(solver, l);
                let forced = normal_refinement_in(solver, &forced);
                super::rows::lift_to_compare_reading(solver, &forced, path, reads.0)
            })
            .collect();
        for r in rrefs {
            let forced = sr.force_refinement(solver, r);
            let forced = normal_refinement_in(solver, &forced);
            let lifted = super::rows::lift_to_compare_reading(solver, &forced, path, reads.1);
            if !local.contains(&lifted) {
                out.refinements.push((lifted, (lhs, rhs)));
            }
        }
    }
    match (lbase, rbase) {
        (Type::Base(BaseType::Int), Type::UIntRange(n)) => {
            out.ranges.push((*n, path.clone(), (lhs, rhs)));
        }
        (Type::UIntRange(m), Type::UIntRange(n)) if n < m => {
            out.ranges.push((*n, path.clone(), (lhs, rhs)));
        }
        (Type::Tuple(a) | Type::OpenTuple(a), Type::Tuple(b) | Type::OpenTuple(b)) => {
            for (i, (t0, t1)) in a.iter().zip(b).enumerate() {
                path.push(FieldKey::Index(i));
                collect_demands(solver, path, t0, t1, sl, sr, reads, out);
                path.pop();
            }
        }
        (Type::Record(a), Type::Record(b)) => {
            for (name, t1) in b {
                if let Some((_, t0)) = a.iter().find(|(n, _)| n == name) {
                    path.push(FieldKey::Name(name.clone()));
                    collect_demands(solver, path, t0, t1, sl, sr, reads, out);
                    path.pop();
                }
            }
        }
        _ => {}
    }
}

/// A dependent tuple's components, each with the name a later component reads it by (a fresh one
/// for a component with none), opened at those names and read in a plain tuple's coordinates:
/// component `𝑘`'s references to binders around the tuple come `𝑘` crossings closer
/// (`subst::tuple_of_components`), so every component reads them as a plain tuple's position
/// does.
fn components_at_names(
    solver: &mut Solver,
    cs: &[(Option<Name>, Type)],
    ids: crate::ccl::Ids,
) -> (Vec<Option<Name>>, Vec<Type>) {
    let names: Vec<Name> = cs
        .iter()
        .map(|(n, _)| n.clone().unwrap_or_else(|| Name::fresh("__component")))
        .collect();
    let opened = crate::ccl::subst::open_tuple_components(
        solver,
        cs,
        |j, _| crate::ccl::subst::Mapping::Rename(names[j].clone()),
        ids,
    );
    let plain = crate::ccl::subst::tuple_of_components(
        solver,
        opened.into_iter().map(|t| (None, t)).collect(),
        ids,
    );
    (names.into_iter().map(Some).collect(), plain)
}

/// Two tuples of one width, at least one of them dependent, component by component: each side
/// is its components with the names later components read them by ([`components_at_names`]), a
/// plain tuple's positions reading none. Component `𝑘` is judged in the scope that binds the
/// earlier components' names at the value side's types ([`ComponentScope`]).
fn constrain_components(
    solver: &mut Solver,
    (a_names, a): (Vec<Option<Name>>, Vec<Type>),
    (b_names, b): (Vec<Option<Name>>, Vec<Type>),
    sl: &Subst,
    sr: &Subst,
    cache: &mut ConstrainCache,
    scope: &dyn ScopeEnv,
) -> Result<(), ConstrainError> {
    let value = cache
        .within_product
        .then(|| cache.product_value.clone())
        .flatten();
    let mut bound = ComponentScope {
        outer: scope,
        components: Vec::new(),
        value,
    };
    cache.over_positions(|cache| {
        let mut aligned = sl.clone();
        for (k, (t0, t1)) in a.iter().zip(&b).enumerate() {
            cache.product_path.push(FieldKey::Index(k));
            let related = constrain_within_product(solver, t0, t1, &aligned, sr, cache, &bound);
            cache.product_path.pop();
            related.map_err(|error| bound.mismatch_at_values(solver, error))?;
            aligned = aligned.aligned(&a_names[k], &b_names[k]);
            let name = b_names[k].clone().or_else(|| a_names[k].clone());
            cache.passed_position(k, name.as_ref());
            if let Some(name) = name {
                let at_value = aligned.apply_type_in(solver, t0);
                let mut at = cache.product_path.clone();
                at.push(FieldKey::Index(k));
                bound.components.push((name, at_value, at));
            }
        }
        Ok(())
    })
}

/// `ty` read as the value bound to `root`: [`root_view`], with each component name read at its
/// path from `root`. `None` where `ty` holds no dependent tuple, which `ty` itself then reads as.
fn bound_view(solver: &mut Solver, ty: &Type, root: &Name) -> Option<Type> {
    let mut reads = ComponentReads::new();
    let view = root_view(solver, ty, &mut Vec::new(), &mut reads)?;
    let at_paths: HashMap<Name, TypedExpr> = reads
        .into_iter()
        .map(|(n, at, ty)| {
            let term = super::rows::path_term_from(root.clone(), &at, ty, TypedExpr::throwaway);
            (n, term)
        })
        .collect();
    Some(Subst::discharging(&at_paths, crate::ccl::Ids::Kept).apply_type_in(solver, &view))
}

/// `ty` with one refinement per leaf stating that the value there is `root`'s at `at` followed by
/// the leaf's path, so a name bound at the result reads every fact `root`'s type states there.
fn tied_to(ty: Type, root: &Name, at: &[FieldKey]) -> Type {
    fn leaf_paths(ty: &Type, path: &mut Vec<FieldKey>, out: &mut Vec<(Vec<FieldKey>, Type)>) {
        let mut at = |path: &mut Vec<FieldKey>, key: FieldKey, t: &Type| {
            path.push(key);
            leaf_paths(t, path, out);
            path.pop();
        };
        match ty.peel_refinements() {
            Type::Tuple(ts) | Type::OpenTuple(ts) => {
                for (i, t) in ts.iter().enumerate() {
                    at(path, FieldKey::Index(i), t);
                }
            }
            Type::DepTuple(cs) => {
                for (i, (_, t)) in cs.iter().enumerate() {
                    at(path, FieldKey::Index(i), t);
                }
            }
            Type::Record(fs) => {
                for (name, t) in fs {
                    at(path, FieldKey::Name(name.clone()), t);
                }
            }
            leaf @ (Type::Base(_) | Type::UIntRange(_)) => out.push((path.clone(), leaf.clone())),
            _ => {}
        }
    }
    let mut leaves = Vec::new();
    leaf_paths(&ty, &mut Vec::new(), &mut leaves);
    let ties: RefinementSet = leaves
        .into_iter()
        .map(|(path, leaf)| {
            let here = super::rows::path_term_from(
                Name::elem(),
                &path,
                leaf.clone(),
                TypedExpr::throwaway,
            );
            let there = super::rows::path_term_from(
                root.clone(),
                &[at, &path].concat(),
                leaf,
                TypedExpr::throwaway,
            );
            let equal = TypedExpr::throwaway(crate::ccl::TypedExprNode::BinOp {
                left: Box::new(here),
                op: crate::ccl::BinOpKind::Compare(crate::ccl::CompareKind::Equals),
                right: Box::new(there),
                obligation: crate::ccl::expr::CallObligation::default(),
            })
            .with_ty(Type::Base(BaseType::Bool));
            Refinement::born(Rc::new(equal))
        })
        .collect();
    Type::refined(ty, ties)
}

/// The names a product edge's root reads the components of one side's dependent tuples by, each
/// with its component's path and type ([`super::rows::lift_to_compare_reading`]).
type ComponentReads = Vec<(Name, Vec<FieldKey>, Type)>;

/// `t` as a product edge's root reads it. Each dependent tuple reached through positions and
/// fields becomes the tuple of its components opened at their names, and `reads` records each
/// name at its component's path, so a component's reference to an earlier one is read at that
/// component's path (`src/ccl/design/type-inference.md`, "A dependent tuple is read at the
/// product's root"). The view only reads: its terms reach no tree.
fn root_view(
    solver: &mut Solver,
    t: &Type,
    path: &mut Vec<FieldKey>,
    reads: &mut ComponentReads,
) -> Option<Type> {
    fn positions(
        solver: &mut Solver,
        ts: &[Type],
        path: &mut Vec<FieldKey>,
        reads: &mut ComponentReads,
    ) -> Option<Vec<Type>> {
        let viewed: Vec<Option<Type>> = ts
            .iter()
            .enumerate()
            .map(|(i, t)| {
                path.push(FieldKey::Index(i));
                let v = root_view(solver, t, path, reads);
                path.pop();
                v
            })
            .collect();
        viewed.iter().any(Option::is_some).then(|| {
            viewed
                .into_iter()
                .zip(ts)
                .map(|(v, t)| v.unwrap_or_else(|| t.clone()))
                .collect()
        })
    }
    match t {
        Type::Refinement(base, refinements) => root_view(solver, base, path, reads)
            .map(|b| Type::Refinement(Box::new(b), refinements.clone())),
        Type::Tuple(ts) => positions(solver, ts, path, reads).map(Type::Tuple),
        Type::OpenTuple(ts) => positions(solver, ts, path, reads).map(Type::OpenTuple),
        Type::Record(fs) => {
            let viewed: Vec<Option<Type>> = fs
                .iter()
                .map(|(name, t)| {
                    path.push(FieldKey::Name(name.clone()));
                    let v = root_view(solver, t, path, reads);
                    path.pop();
                    v
                })
                .collect();
            viewed.iter().any(Option::is_some).then(|| {
                Type::Record(
                    viewed
                        .into_iter()
                        .zip(fs)
                        .map(|(v, (name, t))| (name.clone(), v.unwrap_or_else(|| t.clone())))
                        .collect(),
                )
            })
        }
        Type::DepTuple(cs) => {
            let (names, opened) = components_at_names(solver, cs, crate::ccl::Ids::Kept);
            for (j, (name, component)) in names.into_iter().zip(&opened).enumerate() {
                let name = name.expect("a dependent tuple's component is read at a name");
                let mut at = path.clone();
                at.push(FieldKey::Index(j));
                reads.push((name, at, component.peel_refinements().clone()));
            }
            let viewed = positions(solver, &opened, path, reads).unwrap_or(opened);
            Some(Type::Tuple(viewed))
        }
        _ => None,
    }
}

/// Collect into `out` the refinements `lhs` carries at `path` and below it, through its tuple
/// positions and record fields, read at the root.
fn collect_lifted(
    solver: &mut Solver,
    path: &mut Vec<FieldKey>,
    lhs: &Type,
    sl: &Subst,
    reads: &ComponentReads,
    out: &mut Vec<Refinement>,
) {
    for l in all_refinements(lhs) {
        let forced = sl.force_refinement(solver, l);
        let forced = normal_refinement_in(solver, &forced);
        let lifted = super::rows::lift_to_compare_reading(solver, &forced, path, reads);
        if !out.contains(&lifted) {
            out.push(lifted);
        }
    }
    match lhs.peel_refinements() {
        Type::Tuple(ts) | Type::OpenTuple(ts) => {
            for (i, t) in ts.iter().enumerate() {
                path.push(FieldKey::Index(i));
                collect_lifted(solver, path, t, sl, reads, out);
                path.pop();
            }
        }
        Type::Record(fs) => {
            for (name, t) in fs {
                path.push(FieldKey::Name(name.clone()));
                collect_lifted(solver, path, t, sl, reads, out);
                path.pop();
            }
        }
        _ => {}
    }
}

/// The refinements of every layer `t` carries above its base, outermost first.
fn all_refinements(t: &Type) -> Vec<&Refinement> {
    let mut out = Vec::new();
    let mut t = t;
    while let Type::Refinement(base, refinements) = t {
        out.extend(refinements.iter());
        t = base;
    }
    out
}

/// An edge between two products, `{lhs | guard}‹sl› <: rhs‹sr›` (`docs/chl-spec.md`, "Joining
/// tuples and records"; `src/ccl/design/type-inference.md`, "A product edge is decided at its
/// root"). The walk relates the two sides' shapes part by part and passes over every refinement
/// it meets, except where a part starts an edge of its own ([`read_at_product_root`]). Then the
/// refinements of `lhs` and the guard, read at the root through the paths they stand at, must
/// supply what `rhs` demands there: its refinements and the bounds of the ranges a wider lhs leaf
/// meets. The shapes are related first, as the model's `structCheck` is, so a pair of unrelated
/// shapes asks the solver nothing.
#[expect(
    clippy::too_many_arguments,
    reason = "the edge's two sides with their morphisms, a guarded bound's guard, and the walk's \
              state"
)]
fn constrain_product_root(
    solver: &mut Solver,
    lhs: &Type,
    rhs: &Type,
    sl: &Subst,
    sr: &Subst,
    guard: &[Refinement],
    cache: &mut ConstrainCache,
    scope: &dyn ScopeEnv,
) -> Result<(), ConstrainError> {
    debug_assert!(
        !cache.within_product,
        "a product edge's root is not within another"
    );
    // Each side read at the root, its dependent tuples' components at their paths.
    let (mut lreads, mut rreads) = (ComponentReads::new(), ComponentReads::new());
    let lview = root_view(solver, lhs, &mut Vec::new(), &mut lreads);
    let rview = root_view(solver, rhs, &mut Vec::new(), &mut rreads);
    let (lread, rread) = (lview.as_ref().unwrap_or(lhs), rview.as_ref().unwrap_or(rhs));

    // The walk binds the value side once, for the components of the dependent tuples it passes:
    // the value side's own, or a plain tuple's positions meeting the demand side's. `sl` acts on
    // the value before its view is read: the view's path terms are throwaway nodes, and like
    // `rows::lift_to_compare`'s they pass through no substitution after they are built.
    let value = (!lreads.is_empty() || !rreads.is_empty()).then(|| {
        let name = Name::fresh("__product");
        let at_value = sl.apply_type_in(solver, lhs);
        let read = bound_view(solver, &at_value, &name).unwrap_or(at_value);
        (name, read)
    });
    let outer_value = std::mem::replace(&mut cache.product_value, value);
    let outer_path = std::mem::take(&mut cache.product_path);
    cache.within_product = true;
    #[cfg(any(test, feature = "test-helpers"))]
    {
        let root = sl.apply_type_in(solver, lhs);
        cache.asked_context.push(AskedBinder::Root(root));
    }
    let walked = constrain_go_impl(solver, lhs, rhs, sl, sr, cache, scope);
    #[cfg(any(test, feature = "test-helpers"))]
    cache.asked_context.pop();
    cache.within_product = false;
    cache.product_value = outer_value;
    cache.product_path = outer_path;
    walked?;
    let mut demands = Demands {
        refinements: Vec::new(),
        ranges: Vec::new(),
    };
    collect_demands(
        solver,
        &mut Vec::new(),
        lread,
        rread,
        sl,
        sr,
        (&lreads, &rreads),
        &mut demands,
    );
    if demands.refinements.is_empty() && demands.ranges.is_empty() {
        return Ok(());
    }
    let mut held: Vec<Refinement> = guard.to_vec();
    collect_lifted(solver, &mut Vec::new(), lread, sl, &lreads, &mut held);

    let mut joined = None;
    let mut deficit: Vec<(Refinement, (&Type, &Type))> = Vec::new();
    for (r, origin) in demands.refinements {
        if !supplied(solver, &held, &mut joined, &r) {
            deficit.push((r, origin));
        }
    }
    // A range demand stays a question even with nothing held: another leaf of the product may be
    // `0..0`, which leaves the product no value and entails every demand.
    for (n, path, origin) in demands.ranges {
        for bound in super::rows::range_bound_to_compare(solver, n, &path) {
            if !supplied(solver, &held, &mut joined, &bound) {
                deficit.push((bound, origin));
            }
        }
    }
    let Some(((_, first), rest)) = deficit.split_first() else {
        return Ok(());
    };
    // A deficit stated at one part reports that part, as the part's own edge would.
    let (l, r) = if rest
        .iter()
        .all(|(_, o)| std::ptr::eq(o.0, first.0) && std::ptr::eq(o.1, first.1))
    {
        *first
    } else {
        (lhs, rhs)
    };
    // The base's refinements are in `held`, transported through `sl`; read untransported off
    // the base they would name the lhs's binders in the rhs's frame.
    let base = crate::ccl::ccl_utils::strip_refinements_in(solver, lread);
    let goals: Vec<Refinement> = deficit.into_iter().map(|(d, _)| d).collect();
    let answer = super::smt::smt_sub(solver, &base, &held, &goals, scope);
    #[cfg(any(test, feature = "test-helpers"))]
    solver.note_entailment(|| EntailmentAsked {
        context: cache.asked_context.clone(),
        base: base.clone(),
        held: held.clone(),
        demanded: goals.clone(),
        answer: answer.clone(),
    });
    if entailed(solver, answer, l, r, sl, sr)? {
        Ok(())
    } else {
        Err(mismatch(solver, l, r, sl, sr))
    }
}

/// One entailment question [`constrain_refined`] put to the SMT solver, and the solver's answer:
/// whether `held` entails `demanded` at every value of `base`. Both sets are as asked, read at
/// the root of `base` and in the ambient frame, so a concrete edge's question is spelled as the
/// formal model asks it.
///
/// The differential oracle records these ([`Solver::record_entailments`]) and hands them to the
/// formal model as its theory's answers (`formal/Main.lean`).
#[cfg(any(test, feature = "test-helpers"))]
#[derive(Debug, Clone)]
pub struct EntailmentAsked {
    /// The binders the edge is judged under, innermost last.
    pub context: Vec<AskedBinder>,
    /// The lhs base: a leaf, or a product with its refinements stripped.
    pub base: Type,
    /// The lhs refinements, its positions' and fields' among them at a product, and the guard an
    /// edge under a guarded bound holds beside them.
    pub held: Vec<Refinement>,
    /// What the held set does not supply of the rhs refinements and range bounds.
    pub demanded: Vec<Refinement>,
    /// The solver's answer.
    pub answer: Entailment,
}

/// An entry of the context an entailment question is asked in, as the formal model's `Binder`
/// reads it (`formal/design.md`, "Binder contexts"). The walk enters a function's binder at its
/// codomain, and a product edge's root and a tuple's earlier positions at the product's parts.
#[cfg(any(test, feature = "test-helpers"))]
#[derive(Debug, Clone)]
pub enum AskedBinder {
    /// A function's binder, at the right side's domain, read as `PiBound` 0.
    Dom(Type),
    /// The value side of the product edge whose parts are related.
    Root(Type),
    /// An earlier position of a tuple: the root's value at the path, read by the name a
    /// dependent tuple's later components read it by. A plain tuple's positions read none.
    Alias(Vec<FieldKey>, Option<Name>),
}

/// Record `{lv | guard}‹sl› <: rhs‹sr›` on `lv` ([`GuardedBound`]) and check each lower bound
/// `lv` already has under it. A guarded bound already recorded is not recorded or checked
/// again, which is what ends the walk on a cyclic bound graph: the check of a variable lower
/// bound records the same guarded bound on it.
#[expect(
    clippy::too_many_arguments,
    reason = "the run's solver, the guarded edge's two sides with their morphisms, and the \
              walk's state"
)]
fn record_guarded_upper(
    solver: &mut Solver,
    lv: &Rc<InferVar>,
    guard: &RefinementSet,
    rhs: &Type,
    sl: &Subst,
    sr: &Subst,
    cache: &mut ConstrainCache,
    scope: &dyn ScopeEnv,
) -> Result<(), ConstrainError> {
    // An upper bound sits at or below its holder's level, as the upper-bound arm keeps it.
    let rhs = if type_level(solver, rhs) > lv.level(solver) {
        if let Some(param) = super::levels::escaping_param(solver, rhs, lv.level(solver)) {
            return Err(ConstrainError::TypeParamEscapes { param });
        }
        extrude(
            solver,
            rhs,
            false,
            lv.level(solver),
            cache.extruded.entry(lv.level(solver)).or_default(),
        )
    } else {
        rhs.clone()
    };
    let entry = GuardedBound {
        guard: guard.clone(),
        bound: Bound::edge(solver, sl.clone(), rhs, sr.clone()).with_origin(cache.origins.1),
    };
    let lows = {
        let bounds = lv.bounds_mut(solver);
        let recorded = bounds.guarded_upper.iter().any(|g| {
            g.guard == entry.guard
                && g.bound.ty == entry.bound.ty
                && g.bound
                    .self_subst
                    .eq_modulo_ty_slots(&entry.bound.self_subst)
                && g.bound.ty_subst.eq_modulo_ty_slots(&entry.bound.ty_subst)
        });
        if recorded {
            return Ok(());
        }
        bounds.guarded_upper.push(entry.clone());
        Rc::clone(bounds.lower())
    };
    let mut not_compiled = DeferredNotCompiled::default();
    for low in lows.iter() {
        let closed = close_guarded(solver, lv, low, &entry, cache, scope);
        not_compiled.check(closed, cache)?;
    }
    not_compiled.finish(cache)
}

/// The closure step for a guarded bound: the lower bound `low.ty‹low.ty_subst› <:
/// holder‹low.self_subst›` meets `{holder | guard} <: 𝑈‹ty_subst›`, and the edge it draws is
/// `{low.ty | guard} <: 𝑈`, the views of `holder` bridged as [`bridge_holder_gap`] bridges an
/// ordinary bound's. The guard is stored transported into the holder's view, and the bridge
/// moves it with the upper side; the lower bound's own refinements are transported through its
/// morphism, and its base keeps that morphism. Applying the morphism to the base instead would
/// suspend a variable base on it, and the guard would land on the suspension rather than on the
/// variable the lower bounds reach.
fn close_guarded(
    solver: &mut Solver,
    holder: &Rc<InferVar>,
    low: &Bound,
    entry: &GuardedBound,
    cache: &mut ConstrainCache,
    scope: &dyn ScopeEnv,
) -> Result<(), ConstrainError> {
    let Some((tau_l, tau_u)) = bridge_holder_gap(
        solver,
        &low.self_subst,
        &entry.bound.self_subst,
        Some(holder),
    ) else {
        return Ok(());
    };
    let low_subst = Subst::then(solver, &low.ty_subst, &tau_l);
    let upper_subst = Subst::then(solver, &entry.bound.ty_subst, &tau_u);
    let lrefs_in_ambient: Vec<Refinement> = low
        .ty
        .refinements()
        .iter()
        .map(|l| {
            let forced = low_subst.force_refinement(solver, l);
            normal_refinement_in(solver, &forced)
        })
        .collect();
    let guard: Vec<Refinement> = entry
        .guard
        .iter()
        .map(|g| {
            if tau_u.is_id() {
                g.clone()
            } else {
                let forced = tau_u.force_refinement(solver, g);
                normal_refinement_in(solver, &forced)
            }
        })
        .filter(|g| !lrefs_in_ambient.contains(g))
        .collect();
    cache.outside_product(|cache| {
        cache.with_origins((low.origin, entry.bound.origin), |cache| {
            if cache.refinement_blind() {
                return constrain_go(
                    solver,
                    low.ty.peel_refinements(),
                    entry.bound.ty.peel_refinements(),
                    &low_subst,
                    &upper_subst,
                    cache,
                    scope,
                );
            }
            constrain_refined(
                solver,
                &low.ty,
                low.ty.peel_refinements(),
                lrefs_in_ambient,
                &guard,
                &entry.bound.ty,
                &low_subst,
                &upper_subst,
                cache,
                scope,
            )
        })
    })
}

/// The failed edge `lhs‹sl› <: rhs‹sr›`, each side under its substitution, so a message
/// reads a dependent application's result at its argument rather than at the binder the
/// argument discharges.
fn mismatch(solver: &mut Solver, lhs: &Type, rhs: &Type, sl: &Subst, sr: &Subst) -> ConstrainError {
    ConstrainError::Mismatch {
        lhs: Box::new(sl.apply_type_in(solver, lhs)),
        rhs: Box::new(sr.apply_type_in(solver, rhs)),
    }
}

/// The deficit rule's reading of an entailment query: `Ok(true)` when it is proven.
///
/// A refuted query is a mismatch. So is one outside the encoded fragment: undecided is the
/// answer structural matching already gave, and reporting the encoder's limit instead would
/// turn an ill-typed program's diagnostic into a note about the encoder. An `unknown` is
/// reported as not proven, with the solver's reason, since only the solver's answer is
/// missing.
fn entailed(
    solver: &mut Solver,
    answer: Entailment,
    lhs: &Type,
    rhs: &Type,
    sl: &Subst,
    sr: &Subst,
) -> Result<bool, ConstrainError> {
    match answer {
        Entailment::Proven => Ok(true),
        Entailment::Refuted | Entailment::Unreadable => Ok(false),
        Entailment::NotProven(why) => Err(ConstrainError::NotProven {
            lhs: Box::new(sl.apply_type_in(solver, lhs)),
            rhs: Box::new(sr.apply_type_in(solver, rhs)),
            why: Box::new(why),
        }),
    }
}

/// Give an extrusion proxy the same trait obligations as the variable it
/// approximates.
///
/// Extrusion seeds a proxy's bounds by **direct writes** rather than through
/// `constrain_go`, so it is the one path where a concrete type can reach a watched
/// variable's stand-in without passing the narrowing hook. A bound recorded on the
/// proxy afterwards would otherwise never reach the obligation, and the operand's
/// type would silently fail to narrow it.
///
/// Copied unconditionally, at both polarities. The proxy and the original stay
/// linked, so a fact can legitimately arrive at both — but narrowing is an
/// idempotent set intersection, which makes the duplicate delivery a no-op rather
/// than something to reason about per polarity. The proxy stands where the original
/// does, so each obligation reads it in the original's frame.
fn copy_watches(solver: &mut Solver, from: &Rc<InferVar>, to: &Rc<InferVar>) {
    let watches = from.watches(solver).to_vec();
    for (obligation, pos) in &watches {
        obligation.copy_frame(obligation, *pos, from.uid, to.uid);
    }
    if !watches.is_empty() {
        to.watches_mut(solver).extend(watches);
    }
}

/// Whether `ty` is an ordinary inference variable: one that closes its bounds against each
/// other, unlike a barrier variable ([`InferVar::opaque`]).
fn is_ordinary_var(ty: &Type) -> bool {
    matches!(ty, Type::Infer(v) if !v.is_barrier())
}

/// Lift `ty` so that all its variables live at level ≤ `target_level`.
///
/// When a constraint crosses level boundaries (e.g. an outer-scope variable
/// gets constrained against an inner-scope type), variables at higher
/// levels must be approximated by fresh variables at the target level so
/// the constraint can be recorded locally. `pol` selects which bound to
/// preserve: positive (`true`) keeps the lower bound, negative (`false`)
/// keeps the upper bound.
///
/// Outside generalized `let`s every variable shares level 0, so extrude is a
/// no-op there; it fires for real once let-generalization (`scoped_let`) mints
/// RHS variables at a deeper level and a cross-level constraint arises (the
/// constrain_subtype solver's level-mismatch branches).
pub fn extrude(
    solver: &mut Solver,
    ty: &Type,
    pol: bool,
    target_level: Level,
    cache: &mut ExtrudeCache,
) -> Type {
    if type_level(solver, ty) <= target_level {
        return ty.clone();
    }
    match ty {
        // Not a type — an annotation-position obligation, erased by
        // `normalize_annotation` before any constraint is emitted (see `Type::BoundedHole`).
        Type::BoundedHole(_) | Type::BarrierHole(_) => {
            unreachable!("{ty:?} reached the solver; `normalize_annotation` must erase it")
        }
        // A barrier variable's proxy is a barrier variable at the target level over the
        // original's bounds, each extruded at `pol`, standing where the original does. Both
        // lists extrude at the same polarity: a positive extrusion widens the lowers, so the
        // resolution can only grow, and widens the uppers it is checked against with it; a
        // negative one narrows both. An ordinary proxy would close the original's lowers,
        // refinements naming its opaque binders included, against what it flows into.
        //
        // The proxy is linked to the original through a fresh variable `?v` at the target
        // level: `B <: ?v <: B'` at a positive extrusion, `B' <: ?v <: B` at a negative one.
        // A bound reaching `B` after a positive extrusion then reaches `B'` through the
        // barrier checks: `B`'s resolution is checked against `?v`, which records it as a
        // lower bound of `?v`, and compacting `B'` reads the lower bounds of `?v`, one of its
        // own lowers. A negative extrusion mirrors it with `B` and `B'` exchanged.
        Type::Infer(barrier) if barrier.is_barrier() => {
            if let Some(existing) = cache.vars.get(&(barrier.uid, pol)) {
                return Type::Infer(Rc::clone(existing));
            }
            let opaque = Rc::clone(
                barrier
                    .opaque()
                    .expect("a barrier variable has opaque binders"),
            );
            // Registered before the bounds are extruded, as `freshen_above` registers its
            // copy: a bound reaching `B` through structure resolves to `B'` instead of
            // extruding `B` again.
            let fresh = InferVar::barrier(solver, target_level, &barrier.telescope, opaque);
            cache.vars.insert((barrier.uid, pol), Rc::clone(&fresh));
            // Snapshot bounds before recursing, as the `Infer` arm does.
            let lows = Rc::clone(barrier.bounds(solver).lower());
            let ups = barrier.barrier_uppers(solver);
            let mut extrude_bound = |solver: &mut Solver, b: &Bound| Bound {
                origin: b.origin,
                self_subst: b.self_subst.clone(),
                ty: extrude(solver, &b.ty, pol, target_level, cache),
                ty_subst: b.ty_subst.clone(),
                rendered: Default::default(),
            };
            let new_lows: Vec<_> = lows.iter().map(|b| extrude_bound(solver, b)).collect();
            let new_ups: Vec<_> = ups
                .iter()
                .map(|u| extrude_bound(solver, &u.bound))
                .collect();
            fresh.bounds_mut(solver).set_lower(new_lows);
            fresh.bounds_mut(solver).set_upper(new_ups);
            for (i, u) in ups.iter().enumerate() {
                if let Some(report) = &u.report {
                    fresh.report_upper(solver, i, Rc::clone(report));
                }
            }
            // The bounds above are direct writes, so the proxy carries the original's
            // watches, as an ordinary proxy does.
            copy_watches(solver, barrier, &fresh);
            let link = Type::Infer(InferVar::fresh(solver, target_level));
            let (from, to) = if pol {
                (barrier, &fresh)
            } else {
                (&fresh, barrier)
            };
            from.bounds_mut(solver)
                .upper_mut()
                .push(Bound::conc(link.clone()));
            to.bounds_mut(solver).lower_mut().push(Bound::conc(link));
            Type::Infer(fresh)
        }
        Type::Base(_)
        | Type::UIntRange(_)
        | Type::DataSource(_)
        | Type::Undetermined(_)
        | Type::ChanDom(..)
        | Type::Txn(_)
        | Type::Hole
        | Type::SharedHole(_) => ty.clone(),
        // A domain is an index type and extrudes as an invariant argument does; the body at
        // the family's polarity, its binders staying its own.
        Type::Family { binders, body } => Type::Family {
            binders: binders
                .iter()
                .map(|(name, t)| {
                    (
                        name.clone(),
                        extrude_invariant(solver, t, target_level, cache),
                    )
                })
                .collect(),
            body: Box::new(extrude(solver, body, pol, target_level, cache)),
        },
        // Componentwise, as a tuple is: a component's names stay its binders.
        Type::DepTuple(components) => Type::DepTuple(
            components
                .iter()
                .map(|(name, t)| (name.clone(), extrude(solver, t, pol, target_level, cache)))
                .collect(),
        ),
        // `constrain_go` refuses an edge carrying a parameter below its level before
        // it extrudes (`escaping_param`), and the level short-circuit above returns
        // every other parameter unchanged.
        Type::Param(param) => unreachable!(
            "type parameter `{}` reached `extrude` above the target level; the escape \
             check precedes extrusion",
            param.spelling
        ),
        Type::Poly(_) => unreachable!("a polymorphic type reached `extrude`"),
        Type::Fun {
            binder,
            fun_kind,
            domain: d,
            codomain: c,
            capabilities,
        } => Type::Fun {
            // A function's capabilities are what calling it does, so they cross at the
            // function's polarity, through a proxy as a variable does.
            capabilities: extrude_capabilities(solver, capabilities, &[pol], target_level, cache),
            binder: binder.clone(),
            // A sum's **candidates** are an invariant position, so they cross a level
            // boundary through two-way proxies rather than the polar one-way
            // approximation — the same reason a `History` payload does. The kind premise matches
            // candidates *by value*, so neither direction of a candidate's bounds is the
            // "unused" one: a one-way proxy inherits whichever side the polarity picked
            // and silently drops the other, which for a candidate is usually fatal.
            fun_kind: match fun_kind {
                FunKind::Var(kind) => {
                    FunKind::Var(extrude_kind(solver, kind, &[pol], target_level, cache))
                }
                FunKind::Data(Some(ws)) => FunKind::Data(Some(Rc::new(
                    ws.iter()
                        .map(|w| w.map_types(|t| extrude_invariant(solver, t, target_level, cache)))
                        .collect(),
                ))),
                other => other.clone(),
            },
            // A data function's domain is invariant (`src/ccl/design/type-inference.md`, "Data
            // domains are invariant"), so it crosses through two-way proxies as the candidates
            // do: a one-way proxy would carry only the contravariant half of the equation the
            // domain owes, and a domain variable copied up a level would never learn the
            // domain the collection reaching the copy brings.
            domain: Box::new(
                if fun_kind.resolved_in(solver).is_data() || named_domain(solver, d) {
                    extrude_invariant(solver, d, target_level, cache)
                } else {
                    extrude(solver, d, !pol, target_level, cache)
                },
            ),
            codomain: Box::new(extrude(solver, c, pol, target_level, cache)),
        },
        Type::Tuple(ts) => Type::Tuple(
            ts.iter()
                .map(|t| extrude(solver, t, pol, target_level, cache))
                .collect(),
        ),
        Type::OpenTuple(ts) => Type::OpenTuple(
            ts.iter()
                .map(|t| extrude(solver, t, pol, target_level, cache))
                .collect(),
        ),
        // Each argument extrudes at the polarity its variance gives it, and an invariant
        // one through two-way proxies, as a history's payload does.
        Type::Nominal(decl, args) => Type::Nominal(
            decl.clone(),
            args.iter()
                .zip(&decl.body().variances)
                .map(|(t, v)| match (v, t) {
                    (Variance::Covariant, _) => extrude(solver, t, pol, target_level, cache),
                    (Variance::Contravariant, _) => extrude(solver, t, !pol, target_level, cache),
                    (Variance::Bipolar, Type::Split { .. }) => {
                        extrude(solver, t, pol, target_level, cache)
                    }
                    (Variance::Invariant | Variance::Bipolar, _) => {
                        extrude_invariant(solver, t, target_level, cache)
                    }
                })
                .collect(),
        ),
        // A bipolar argument's input side is read where its output side's polarity flips.
        Type::Split { input, output } => Type::Split {
            input: Box::new(extrude(solver, input, !pol, target_level, cache)),
            output: Box::new(extrude(solver, output, pol, target_level, cache)),
        },
        Type::Record(fs) => Type::Record(
            fs.iter()
                .map(|(n, t)| (n.clone(), extrude(solver, t, pol, target_level, cache)))
                .collect(),
        ),
        Type::Variant(tags, openness) => Type::Variant(
            tags.iter()
                // Variant payloads are covariant — same polarity, no flip.
                .map(|(k, t)| (k.clone(), extrude(solver, t, pol, target_level, cache)))
                .collect(),
            *openness,
        ),
        Type::Refinement(inner, r) => {
            Type::refined(extrude(solver, inner, pol, target_level, cache), r.clone())
        }
        Type::WitnessRef(_) | Type::WitnessProjection(_) | Type::FamilyApp(_) => ty.clone(),
        // Invariant payload: polarity is meaningless under invariance, so
        // both children are extruded with two-way proxies (a history is read
        // *and* written) instead of the polar one-way approximation below.
        Type::History {
            function,
            history_kind,
        } => {
            let Type::Fun {
                binder,
                fun_kind,
                domain,
                codomain,
                capabilities,
            } = function.as_ref()
            else {
                unreachable!("a history's function is an unrefined function, got {function}")
            };
            let fun_kind = match fun_kind {
                FunKind::Var(kind) => FunKind::Var(extrude_kind(
                    solver,
                    kind,
                    &[true, false],
                    target_level,
                    cache,
                )),
                other => other.clone(),
            };
            Type::history_over(
                Type::Fun {
                    binder: binder.clone(),
                    fun_kind,
                    domain: Box::new(extrude_invariant(solver, domain, target_level, cache)),
                    codomain: Box::new(extrude_invariant(solver, codomain, target_level, cache)),
                    capabilities: extrude_capabilities(
                        solver,
                        capabilities,
                        &[true, false],
                        target_level,
                        cache,
                    ),
                },
                *history_kind,
            )
        }
        Type::Infer(tv) => {
            if let Some(existing) = cache.vars.get(&(tv.uid, pol)) {
                return Type::Infer(Rc::clone(existing));
            }
            // Conservative approximation: a fresh variable at the target
            // level, linked to the original by the appropriate bound. It
            // proxies the original, so it inherits the original's telescope —
            // the bounds copied below close against the same scope.
            // Each field of the original, and what the proxy makes of it.
            let crate::ccl::infer_var::InferVarFields {
                // The proxy's own.
                uid: (),
                // The target level.
                level: (),
                // Minted by this solver.
                home: (),
                // The original's: the bounds copied below close against the same scope.
                telescope: (),
                // None: a barrier variable extrudes in its own arm, above.
                opaque: (),
                // Linked to the original, and the side the polarity reads copied, below.
                bounds: (),
                // Its own funkind variable, related to the original's as the link bound relates
                // the two variables (`relate_proxy_funkinds`).
                fun_kind: (),
                // The original's (`copy_watches`).
                watches: (),
                // A memo of the variables reading this one under substitutions, minted afresh as
                // the proxy is read.
                suspensions: (),
                // Marked, so a function edge whose domain is the proxy is an equation as one
                // whose domain is the original is.
                named_domain: (),
                // `inherit_stands_for`.
                stands_for: (),
                // `inherit_witness_placement`.
                witness_scopes: (),
                // None: a barrier variable extrudes in its own arm, above.
                barrier: (),
            } = tv.fields(solver);
            let nvs = InferVar::fresh_in(solver, target_level, &tv.telescope);
            nvs.inherit_witness_placement(solver, tv);
            nvs.inherit_stands_for(solver, tv);
            if tv.names_domain(solver) {
                nvs.mark_named_domain(solver);
            }
            relate_proxy_funkinds(solver, tv, &nvs, &[pol]);
            cache.vars.insert((tv.uid, pol), Rc::clone(&nvs));
            copy_watches(solver, tv, &nvs);
            // Kinding constraints ride along at **both** polarities, unlike the bounds
            // below. The proxy stands in for the original wherever the outer scope reads
            // it, and "must inhabit 𝐾" is a property of what that resolves to, not of a
            // direction of flow — a one-sided copy would let a scope boundary launder
            // the constraint away. The kind's own type children extrude with it: a
            // parameterized kind carries types like any other position.
            {
                let kinds = tv.bounds(solver).type_kinds.clone();
                let carried: Vec<_> = kinds
                    .iter()
                    .map(|k| k.map_children(|t| extrude(solver, t, pol, target_level, cache)))
                    .collect();
                nvs.bounds_mut(solver).type_kinds = carried;
            }

            // Each branch snapshots only the list it does *not* push to — the
            // positive one seeds from `lower` and writes `upper`, the negative
            // mirrors it — so a branch never holds the list it is about to write
            // and its own push never forks the shared list. (The snapshot is
            // needed regardless: the bounds are read across a `borrow_mut` and
            // across the recursion below.)
            if pol {
                // Positive: original flows into new var. Original gains
                // `nvs` as an upper bound; new var inherits original's
                // lower bounds (extruded at the same polarity).
                let lows = Rc::clone(tv.bounds(solver).lower());
                tv.bounds_mut(solver)
                    .upper_mut()
                    .push(Bound::conc(Type::Infer(Rc::clone(&nvs))));
                let new_lows: Vec<_> = lows
                    .iter()
                    .map(|b| Bound {
                        origin: b.origin,
                        self_subst: b.self_subst.clone(),
                        ty: extrude(solver, &b.ty, pol, target_level, cache),
                        ty_subst: b.ty_subst.clone(),
                        rendered: Default::default(),
                    })
                    .collect();
                nvs.bounds_mut(solver).set_lower(new_lows);
            } else {
                // Negative: new var flows into original. Original gains
                // `nvs` as a lower bound; new var inherits original's
                // upper bounds.
                let ups = Rc::clone(tv.bounds(solver).upper());
                tv.bounds_mut(solver)
                    .lower_mut()
                    .push(Bound::conc(Type::Infer(Rc::clone(&nvs))));
                let new_ups: Vec<_> = ups
                    .iter()
                    .map(|b| Bound {
                        origin: b.origin,
                        self_subst: b.self_subst.clone(),
                        ty: extrude(solver, &b.ty, pol, target_level, cache),
                        ty_subst: b.ty_subst.clone(),
                        rendered: Default::default(),
                    })
                    .collect();
                nvs.bounds_mut(solver).set_upper(new_ups);
                // A guarded bound restricts what reaches `tv`, so the proxy flowing into it
                // carries it as it carries the upper bounds.
                let guarded = extrude_guarded(solver, tv, pol, target_level, cache);
                nvs.bounds_mut(solver).guarded_upper.extend(guarded);
            }
            Type::Infer(nvs)
        }
    }
}

/// Record between `original`'s funkind variable and `proxy`'s the edges the bound linking the two
/// draws, as relating two variables records their funkinds' (`constrain_go`): `original <: proxy`
/// for a positive direction, `proxy <: original` for a negative one. The link is written directly,
/// so without this the proxy's funkind variable relates to nothing the original's does.
fn relate_proxy_funkinds(
    solver: &mut Solver,
    original: &InferVar,
    proxy: &InferVar,
    directions: &[bool],
) {
    for &positive in directions {
        relate_proxy_kind(solver, original.fun_kind(), proxy.fun_kind(), positive);
    }
}

/// Record between the funkind variables `original` and `proxy` the edges a link in the direction
/// `positive` draws: `original <: proxy` for a positive one, `proxy <: original` for a negative
/// one, each recorded on both ends.
fn relate_proxy_kind(
    solver: &mut Solver,
    original: &Rc<crate::ccl::ty::FunKindVar>,
    proxy: &Rc<crate::ccl::ty::FunKindVar>,
    positive: bool,
) {
    let (lower, upper) = if positive {
        (original, proxy)
    } else {
        (proxy, original)
    };
    upper.record(solver, FunKind::Var(Rc::clone(lower)), true);
    lower.record(solver, FunKind::Var(Rc::clone(upper)), false);
}

/// `kind` as seen from `target_level`: itself where it stands at or below it, and otherwise a
/// proxy at the target level related to it in each of `directions`, as [`relate_proxy_funkinds`]
/// relates a proxy variable's funkind variable to its original's. One proxy serves a direction;
/// a two-way extrusion adds the missing direction to a one-way proxy rather than minting another.
///
/// The proxy binds the original's binders ([`crate::ccl::ty::FunKindVar::proxy`]): the parts of
/// the function type it stands in name them, and so do the telescopes of the variables in those
/// parts, which a proxy variable inherits.
fn extrude_kind(
    solver: &mut Solver,
    kind: &Rc<crate::ccl::ty::FunKindVar>,
    directions: &[bool],
    target_level: Level,
    cache: &mut ExtrudeCache,
) -> Rc<crate::ccl::ty::FunKindVar> {
    if kind.level(solver) <= target_level {
        return Rc::clone(kind);
    }
    let proxy = directions
        .iter()
        .find_map(|d| cache.kinds.get(&(kind.uid, *d)).cloned())
        .unwrap_or_else(|| crate::ccl::ty::FunKindVar::proxy(solver, target_level, kind));
    for &positive in directions {
        if cache
            .kinds
            .get(&(kind.uid, positive))
            .is_some_and(|p| Rc::ptr_eq(p, &proxy))
        {
            continue;
        }
        relate_proxy_kind(solver, kind, &proxy, positive);
        cache.kinds.insert((kind.uid, positive), Rc::clone(&proxy));
    }
    proxy
}

/// `capabilities` as seen from `target_level`: every capability variable and every type they
/// hold, rewritten to stand at the target level. That covers a variable, a known or written set,
/// and each part of a union with its catch types.
///
/// A capability variable above the target crosses through a proxy there in each of
/// `directions`. A positive proxy holds what the original holds (`original → proxy`); a negative
/// one flows into the original (`proxy → original`). An instantiation that copies the original
/// keeps the copy's edge to the proxy, which stands outside it
/// ([`crate::ccl::infer::solver::scheme`]).
///
/// A raised type takes the polarity of the position the capabilities stand at, both directions
/// at an invariant one.
///
/// A requirement's arguments, an exclusion's types and a catch's types are invariant: they
/// extrude in both directions.
fn extrude_capabilities(
    solver: &mut Solver,
    capabilities: &Capabilities,
    directions: &[bool],
    target_level: Level,
    cache: &mut ExtrudeCache,
) -> Capabilities {
    match capabilities.repr() {
        Repr::Var(v) => Capabilities::var(extrude_capability_var(
            solver,
            v,
            directions,
            target_level,
            cache,
        )),
        Repr::Known(set) => Capabilities::known(extrude_capability_set(
            solver,
            set,
            directions,
            target_level,
            cache,
        )),
        Repr::Written(written) => {
            let mut written = written.clone();
            written.set =
                extrude_capability_set(solver, &written.set, directions, target_level, cache);
            Capabilities::written(written)
        }
        Repr::Children(_) => capabilities.map_children(|part, catches| {
            let part = extrude_capabilities(solver, part, directions, target_level, cache);
            let catches = catches.map(|types| {
                Rc::from(
                    types
                        .iter()
                        .map(|ty| extrude_invariant(solver, ty, target_level, cache))
                        .collect::<Vec<_>>(),
                )
            });
            (part, catches)
        }),
    }
}

fn extrude_capability_var(
    solver: &mut Solver,
    original: &Rc<crate::ccl::capabilities::CapabilityVar>,
    directions: &[bool],
    target_level: Level,
    cache: &mut ExtrudeCache,
) -> Rc<crate::ccl::capabilities::CapabilityVar> {
    if original.level(solver) <= target_level {
        return Rc::clone(original);
    }
    let proxy = directions
        .iter()
        .find_map(|d| cache.capabilities.get(&(original.uid, *d)).cloned())
        .unwrap_or_else(|| {
            crate::ccl::capabilities::CapabilityVar::fresh(
                solver,
                target_level,
                &original.telescope,
            )
        });
    for &positive in directions {
        if cache
            .capabilities
            .get(&(original.uid, positive))
            .is_some_and(|p| Rc::ptr_eq(p, &proxy))
        {
            continue;
        }
        let filter = Filter::default();
        if positive {
            proxy.flows_from(solver, original, filter);
        } else {
            // What flows into the original at the lower level flows into the proxy: an input
            // each use supplies to it is supplied to the proxy.
            let open = original.open_input(solver);
            proxy.set_open_input(solver, open);
            original.flows_from(solver, &proxy, filter);
        }
        cache
            .capabilities
            .insert((original.uid, positive), Rc::clone(&proxy));
    }
    proxy
}

fn extrude_capability_set(
    solver: &mut Solver,
    set: &crate::ccl::capabilities::CapabilitySet,
    directions: &[bool],
    level: Level,
    cache: &mut ExtrudeCache,
) -> crate::ccl::capabilities::CapabilitySet {
    let mut set = set.clone();
    set.requires = set
        .requires
        .iter()
        .map(|r| extrude_requirement(solver, r, level, cache))
        .collect();
    set.causes = set
        .causes
        .iter()
        .map(|e| extrude_effect(solver, e, directions, level, cache))
        .collect();
    set.vars = set
        .vars
        .values()
        .map(|v| {
            let v = extrude_capability_var(solver, v, directions, level, cache);
            (v.uid, v)
        })
        .collect();
    set.params = set
        .params
        .into_iter()
        .map(|mut p| {
            p.except = extrude_exclusions(solver, &p.except, level, cache);
            p
        })
        .collect();
    set.tops = set
        .tops
        .into_iter()
        .map(|mut top| {
            top.except = extrude_exclusions(solver, &top.except, level, cache);
            top
        })
        .collect();
    set
}

fn extrude_requirement(
    solver: &mut Solver,
    requirement: &crate::ccl::capabilities::Requirement,
    level: Level,
    cache: &mut ExtrudeCache,
) -> crate::ccl::capabilities::Requirement {
    if requirement.ordering().is_some() {
        return requirement.clone();
    }
    requirement.map_types(|ty| extrude_invariant(solver, ty, level, cache))
}

fn extrude_effect(
    solver: &mut Solver,
    effect: &crate::ccl::capabilities::Effect,
    directions: &[bool],
    level: Level,
    cache: &mut ExtrudeCache,
) -> crate::ccl::capabilities::Effect {
    use crate::ccl::capabilities::{Effect, Raised};
    match effect {
        Effect::Raise(raised) => {
            let ty = match directions {
                [positive] => extrude(solver, &raised.ty, *positive, level, cache),
                _ => extrude_invariant(solver, &raised.ty, level, cache),
            };
            Effect::Raise(Raised {
                ty,
                ..raised.clone()
            })
        }
        _ => effect.clone(),
    }
}

#[expect(
    clippy::mutable_key_type,
    reason = "capability ordering does not read solver state"
)]
fn extrude_exclusions(
    solver: &mut Solver,
    exclusions: &std::collections::BTreeSet<crate::ccl::capabilities::Capability>,
    level: Level,
    cache: &mut ExtrudeCache,
) -> std::collections::BTreeSet<crate::ccl::capabilities::Capability> {
    use crate::ccl::capabilities::Capability;
    exclusions
        .iter()
        .map(|item| match item {
            Capability::Requires(r) => {
                Capability::Requires(extrude_requirement(solver, r, level, cache))
            }
            Capability::Causes(e) => {
                Capability::Causes(extrude_effect(solver, e, &[true, false], level, cache))
            }
            Capability::Param(p) => {
                let mut p = p.clone();
                p.except = extrude_exclusions(solver, &p.except, level, cache);
                Capability::Param(p)
            }
            Capability::Every(top) => {
                let mut top = top.clone();
                top.except = extrude_exclusions(solver, &top.except, level, cache);
                Capability::Every(top)
            }
        })
        .collect()
}

/// `ty` as seen from `level`: every variable it reaches above `level` is moved down to
/// `level`, through type variables' bounds and kinds transitively, each function type's
/// funkind and capability variables included, and the returned type's channel names are at
/// `level` too.
///
/// A monomorphic binding's right-hand side is emitted one level above the binding,
/// where a generalized sibling's is, so its variables and its `defer`'s channel would
/// otherwise be quantified by that sibling and copied at each of its uses. Bound at
/// its own level, the binding is one type the sibling shares
/// (`src/ccl/design/type-inference.md`, "A monomorphic binding's variables sit at its
/// level"). The transitive walk keeps the level invariant, that a variable's bounds
/// sit at or below it. A channel's level does not take part in its identity
/// ([`crate::ccl::ChanLevel`]), so the lowered name is the same channel.
pub fn lower_levels(solver: &mut Solver, ty: &Type, level: Level) -> Type {
    lower_var_levels(solver, ty, level);
    let mut ty = ty.clone();
    lower_chan_levels(&mut ty, level);
    ty
}

fn lower_chan_levels(ty: &mut Type, level: Level) {
    if let Type::ChanDom(_, at) = ty {
        at.0 = at.0.min(level);
    }
    ty.walk_children_mut(|child| lower_chan_levels(child, level));
}

fn lower_var_levels(solver: &mut Solver, ty: &Type, level: Level) {
    use super::held::{Held, HeldVisitor, HoldsSolverState};
    // Lowering a monomorphic binding also covers the handles in its held terms.
    #[derive(Default)]
    struct Handles {
        pending: Vec<Held>,
        terms: std::collections::HashSet<*const TypedExpr>,
    }
    impl HeldVisitor for Handles {
        fn held(&mut self, held: Held) {
            if !matches!(held, Held::Ordering(_) | Held::Obligation(_)) {
                self.pending.push(held);
            }
        }
        fn enter_term(&mut self, term: &Rc<TypedExpr>) -> bool {
            self.terms.insert(Rc::as_ptr(term))
        }
        fn enter_ordering(&mut self, _: &crate::ccl::capabilities::Requirement) -> bool {
            false
        }
    }
    let mut handles = Handles::default();
    ty.walk_held(&mut handles);
    while let Some(held) = handles.pending.pop() {
        if held.level(solver).is_none_or(|at| at <= level) {
            continue;
        }
        match held {
            Held::Infer(v) => {
                // Lower before following its bounds, so a cycle returns to a lowered variable.
                v.lower_level(solver, level);
                handles.pending.push(Held::FunKind(Rc::clone(v.fun_kind())));
                let bounds = v.bounds(solver);
                for b in bounds
                    .lower()
                    .iter()
                    .chain(bounds.upper().iter())
                    .chain(bounds.guarded_upper.iter().map(|g| &g.bound))
                {
                    b.ty.walk_held(&mut handles);
                }
                for kind in &bounds.type_kinds {
                    for ty in kind.children() {
                        ty.walk_held(&mut handles);
                    }
                }
            }
            Held::FunKind(k) => k.lower_level(solver, level),
            Held::Capability(v) => v.lower_level(solver, level),
            Held::Ordering(_) | Held::Obligation(_) => unreachable!(),
        }
    }
}

/// Extrusion for an *invariant* position — a [`Type::History`] payload.
///
/// The polar extrusion above approximates a variable one-directionally
/// (positive keeps lower bounds, negative keeps upper). Under invariance the
/// proxy must track the original in **both** directions, so every variable
/// gets a single fresh proxy at the target level linked to the original by
/// both a lower and an upper bound. The standard lower×upper closure in
/// `constrain_go` then keeps the pair equated: every future bound recorded
/// on the original closes against the proxy edge and lands on the proxy
/// (and vice versa for reads through the original), so neither side's
/// constraints are lost. Structural recursion does not flip polarity —
/// equality is symmetric in every position.
/// `tv`'s guarded upper bounds, their bounding types extruded at `pol` to `target_level` as an
/// upper bound's is. The guard is a predicate, which extrusion does not walk.
fn extrude_guarded(
    solver: &mut Solver,
    tv: &InferVar,
    pol: bool,
    target_level: Level,
    cache: &mut ExtrudeCache,
) -> Vec<GuardedBound> {
    let guarded = tv.bounds(solver).guarded_upper.clone();
    guarded
        .into_iter()
        .map(|g| GuardedBound {
            guard: g.guard,
            bound: Bound {
                origin: g.bound.origin,
                self_subst: g.bound.self_subst,
                ty: extrude(solver, &g.bound.ty, pol, target_level, cache),
                ty_subst: g.bound.ty_subst,
                rendered: Default::default(),
            },
        })
        .collect()
}

fn extrude_invariant(
    solver: &mut Solver,
    ty: &Type,
    target_level: Level,
    cache: &mut ExtrudeCache,
) -> Type {
    if type_level(solver, ty) <= target_level {
        return ty.clone();
    }
    match ty {
        Type::Infer(tv) => {
            // The proxy is polarity-agnostic and must be linked to the original
            // in BOTH directions. Two cache states can precede us:
            //
            //  * A prior *invariant* extrusion of this variable registered one
            //    two-way proxy under both keys — reuse it wholesale.
            //  * A prior *polar* extrusion (`extrude` above) minted a proxy
            //    under a single key with only *one* bound link. Reusing that
            //    proxy naively would hand the invariant position a one-way
            //    proxy, silently dropping the other bound direction across the
            //    level boundary. Instead,
            //    reuse the proxy (it is the same original variable) but add the
            //    link the polar extrusion omitted, upgrading it to two-way.
            let cached_pos = cache.vars.get(&(tv.uid, true)).cloned();
            let cached_neg = cache.vars.get(&(tv.uid, false)).cloned();
            if let (Some(p), Some(n)) = (&cached_pos, &cached_neg)
                && Rc::ptr_eq(p, n)
            {
                // Already two-way (a prior invariant extrusion).
                return Type::Infer(Rc::clone(p));
            }

            // Reuse a one-way polar proxy if present (prefer the positive-key
            // one; either is the same original variable), else mint fresh.
            let nvs = cached_pos
                .clone()
                .or_else(|| cached_neg.clone())
                .unwrap_or_else(|| InferVar::fresh_in(solver, target_level, &tv.telescope));
            // Each field of the original, and what the proxy makes of it.
            let crate::ccl::infer_var::InferVarFields {
                // The proxy's own.
                uid: (),
                // The target level.
                level: (),
                // Minted by this solver.
                home: (),
                // The original's: the bounds copied below close against the same scope.
                telescope: (),
                // None: a barrier variable extrudes in its own arm, above.
                opaque: (),
                // Linked both ways, and both sides copied, below.
                bounds: (),
                // Its own funkind variable, related to the original's as the link bound relates
                // the two variables (`relate_proxy_funkinds`).
                fun_kind: (),
                // The original's (`copy_watches`).
                watches: (),
                // A memo of the variables reading this one under substitutions, minted afresh as
                // the proxy is read.
                suspensions: (),
                // Marked, so a function edge whose domain is the proxy is an equation as one
                // whose domain is the original is.
                named_domain: (),
                // `inherit_stands_for`.
                stands_for: (),
                // `inherit_witness_placement`.
                witness_scopes: (),
                // None: a barrier variable extrudes in its own arm, above.
                barrier: (),
            } = tv.fields(solver);
            nvs.inherit_witness_placement(solver, tv);
            nvs.inherit_stands_for(solver, tv);
            if tv.names_domain(solver) {
                nvs.mark_named_domain(solver);
            }
            relate_proxy_funkinds(solver, tv, &nvs, &[true, false]);
            // Which bound links does the reused proxy already carry? A polar
            // proxy under the `true` key has the positive link (`tv <: proxy`);
            // under the `false` key, the negative link (`proxy <: tv`). A fresh
            // proxy has neither.
            let has_pos_link = cached_pos.as_ref().is_some_and(|p| Rc::ptr_eq(p, &nvs));
            let has_neg_link = cached_neg.as_ref().is_some_and(|n| Rc::ptr_eq(n, &nvs));
            cache.vars.insert((tv.uid, true), Rc::clone(&nvs));
            cache.vars.insert((tv.uid, false), Rc::clone(&nvs));
            copy_watches(solver, tv, &nvs);

            // Snapshot the original's bounds, excluding any edge that already
            // points at this proxy (a polar extrusion pushed one such link into
            // `tv`); re-seeding from it would create a spurious `proxy <: proxy`
            // self-edge.
            let (lows, ups) = {
                let s = tv.bounds(solver);
                let not_proxy = |b: &Bound| !matches!(&b.ty, Type::Infer(v) if v.uid == nvs.uid);
                (
                    s.lower()
                        .iter()
                        .filter(|b| not_proxy(b))
                        .cloned()
                        .collect::<Vec<_>>(),
                    s.upper()
                        .iter()
                        .filter(|b| not_proxy(b))
                        .cloned()
                        .collect::<Vec<_>>(),
                )
            };
            // Positive link: `tv <: proxy`; proxy inherits `tv`'s lower bounds.
            if !has_pos_link {
                tv.bounds_mut(solver)
                    .upper_mut()
                    .push(Bound::conc(Type::Infer(Rc::clone(&nvs))));
                let new_lows: Vec<_> = lows
                    .iter()
                    .map(|b| Bound {
                        origin: b.origin,
                        self_subst: b.self_subst.clone(),
                        ty: extrude(solver, &b.ty, true, target_level, cache),
                        ty_subst: b.ty_subst.clone(),
                        rendered: Default::default(),
                    })
                    .collect();
                nvs.bounds_mut(solver).lower_mut().extend(new_lows);
            }
            // Negative link: `proxy <: tv`; proxy inherits `tv`'s upper bounds.
            if !has_neg_link {
                tv.bounds_mut(solver)
                    .lower_mut()
                    .push(Bound::conc(Type::Infer(Rc::clone(&nvs))));
                let new_ups: Vec<_> = ups
                    .iter()
                    .map(|b| Bound {
                        origin: b.origin,
                        self_subst: b.self_subst.clone(),
                        ty: extrude(solver, &b.ty, false, target_level, cache),
                        ty_subst: b.ty_subst.clone(),
                        rendered: Default::default(),
                    })
                    .collect();
                nvs.bounds_mut(solver).upper_mut().extend(new_ups);
                let guarded = extrude_guarded(solver, tv, false, target_level, cache);
                nvs.bounds_mut(solver).guarded_upper.extend(guarded);
            }
            Type::Infer(nvs)
        }
        // Every structural position under an invariant constructor is
        // itself invariant; refinement predicates are not walked (same as
        // the polar extrusion).
        _ => {
            let mut out = ty.clone();
            if let Type::Fun {
                fun_kind,
                capabilities,
                ..
            } = &mut out
            {
                if let FunKind::Var(kind) = fun_kind {
                    *kind = extrude_kind(solver, kind, &[true, false], target_level, cache);
                }
                *capabilities =
                    extrude_capabilities(solver, capabilities, &[true, false], target_level, cache);
            }
            out.walk_children_mut(|t| *t = extrude_invariant(solver, t, target_level, cache));
            out
        }
    }
}

/// Counts the bounds [`constrain_go`] records on variables, so a test can bound how they grow
/// with a program's shape (`bounds_grow_twofold_per_nested_filter`).
///
/// Thread-local, because `cargo test` runs tests concurrently in one process.
#[cfg(test)]
pub(crate) mod bounds_probe {
    use std::cell::Cell;

    thread_local! {
        static RECORDED: Cell<usize> = const { Cell::new(0) };
    }

    pub fn record() {
        RECORDED.with(|c| c.set(c.get() + 1));
    }

    /// Run `body`, returning how many bounds it recorded.
    pub fn count(body: impl FnOnce()) -> usize {
        RECORDED.with(|c| c.set(0));
        body();
        RECORDED.with(Cell::get)
    }
}

#[cfg(test)]
mod tests {
    use crate::ccl::Occurrence;
    use crate::ccl::ty::FunKindVar;
    use std::rc::Rc;

    use super::*;
    use crate::ccl::infer::solver::test_helpers::{above, record, refined, variant};
    use crate::ccl::infer::solver::{coalesce_compact, compact_type, fresh_var, fun, prim};
    use crate::ccl::subst::Subst;
    use crate::ccl::{
        BaseType, BinOpKind, CompareKind, Lit, Name, Refinement, Type, TypedExpr, TypedExprNode,
    };

    #[test]
    fn distinct_instance_domains_do_not_join_their_holder() {
        let solver = &mut Solver::new();
        let x = Name::fresh("x");
        let holder = InferVar::fresh_in(
            solver,
            0,
            &crate::ccl::infer_var::Telescope::empty().extended(x.clone()),
        );
        let left = Type::data_fun(Type::UIntRange(2), Type::Base(BaseType::Int));
        let right = Type::data_fun(Type::UIntRange(3), Type::Base(BaseType::Int));
        assert!(
            distinct_data_domains(
                solver,
                &holder,
                &[Bound::conc(left.clone()), Bound::conc(right.clone())]
            )
            .is_some()
        );
        let a = Bound::edge(
            solver,
            Subst::discharge(x.clone(), TypedExpr::lit(Lit::int(0))),
            left,
            Subst::id(),
        );
        let b = Bound::edge(
            solver,
            Subst::discharge(x, TypedExpr::lit(Lit::int(1))),
            right,
            Subst::id(),
        );
        assert!(distinct_data_domains(solver, &holder, &[a, b]).is_none());
    }

    /// Two collections on one instance of their holder bound one type, so their distinct
    /// domains conflict.
    #[test]
    fn distinct_domains_on_one_instance_conflict() {
        let solver = &mut Solver::new();
        let x = Name::fresh("x");
        let holder = InferVar::fresh_in(
            solver,
            0,
            &crate::ccl::infer_var::Telescope::empty().extended(x.clone()),
        );
        let at_zero = || Subst::discharge(x.clone(), TypedExpr::lit(Lit::int(0)));
        let left = Type::data_fun(Type::UIntRange(2), Type::Base(BaseType::Int));
        let right = Type::data_fun(Type::UIntRange(3), Type::Base(BaseType::Int));
        let a = Bound::edge(solver, at_zero(), left, Subst::id());
        let b = Bound::edge(solver, at_zero(), right, Subst::id());
        assert!(distinct_data_domains(solver, &holder, &[a, b]).is_some());
    }

    /// A collection on the holder bounds each instance of it as well, so its domain conflicts with
    /// a distinct one on an instance.
    #[test]
    fn a_holder_s_domain_conflicts_with_a_distinct_one_on_its_instance() {
        let solver = &mut Solver::new();
        let x = Name::fresh("x");
        let holder = InferVar::fresh_in(
            solver,
            0,
            &crate::ccl::infer_var::Telescope::empty().extended(x.clone()),
        );
        let own = Bound::conc(Type::data_fun(
            Type::UIntRange(2),
            Type::Base(BaseType::Int),
        ));
        let on_instance = Bound::edge(
            solver,
            Subst::discharge(x, TypedExpr::lit(Lit::int(0))),
            Type::data_fun(Type::UIntRange(3), Type::Base(BaseType::Int)),
            Subst::id(),
        );
        assert!(distinct_data_domains(solver, &holder, &[own, on_instance]).is_some());
    }

    /// A plain tuple and the dependent tuple of the same components, which reads no component,
    /// are two types and one data domain, so collections over them are not distinct.
    #[test]
    fn collections_over_redundant_plain_and_dependent_tuples_share_a_data_domain() {
        let solver = &mut Solver::new();
        let components = || vec![Type::UIntRange(2), Type::UIntRange(3)];
        let plain = Type::Tuple(components());
        let dependent = Type::DepTuple(components().into_iter().map(|t| (None, t)).collect());
        assert_ne!(plain, dependent);
        let lows = vec![
            Bound::conc(Type::data_fun(plain, Type::Base(BaseType::Int))),
            Bound::conc(Type::data_fun(dependent, Type::Base(BaseType::Int))),
        ];
        let holder = InferVar::fresh(solver, 0);
        assert!(distinct_data_domains(solver, &holder, &lows).is_none());
    }

    #[test]
    fn monomorphic_functions_keep_their_kind_at_the_bindings_level() {
        let solver = &mut Solver::new();
        let kind = FunKindVar::fresh(solver, 2, &crate::ccl::infer_var::Telescope::empty());
        let function = Type::Fun {
            binder: FunBinder::None,
            fun_kind: FunKind::Var(Rc::clone(&kind)),
            domain: Box::new(prim(BaseType::Int)),
            codomain: Box::new(prim(BaseType::Int)),
            capabilities: Capabilities::none(),
        };
        let nested = Type::Tuple(vec![function]);
        assert_eq!(type_level(solver, &nested), 2);
        lower_levels(solver, &nested, 0);
        assert_eq!(kind.level(solver), 0);
        assert_eq!(type_level(solver, &nested), 0);
    }

    /// Extrusion gives a function's kind above the target a proxy at the target, which binds the
    /// original's binders: the parts of the function name them. The original stays where it is.
    #[test]
    fn extrusion_proxies_a_functions_kind_binding_its_binders() {
        let solver = &mut Solver::new();
        for has_variable in [false, true] {
            for invariant in [false, true] {
                let kind = FunKindVar::fresh(solver, 2, &crate::ccl::infer_var::Telescope::empty());
                let function = Type::Fun {
                    binder: FunBinder::None,
                    fun_kind: FunKind::Var(Rc::clone(&kind)),
                    domain: Box::new(prim(BaseType::Int)),
                    codomain: Box::new(if has_variable {
                        fresh_var(solver, 2)
                    } else {
                        prim(BaseType::Int)
                    }),
                    capabilities: Capabilities::none(),
                };
                let extruded = if invariant {
                    extrude_invariant(solver, &function, 0, &mut ExtrudeCache::new())
                } else {
                    extrude(solver, &function, true, 0, &mut ExtrudeCache::new())
                };
                assert_eq!(type_level(solver, &extruded), 0);
                assert_eq!(kind.level(solver), 2);
                let Type::Fun {
                    fun_kind: FunKind::Var(proxy),
                    ..
                } = &extruded
                else {
                    panic!("a function extrudes to a function over a kind variable: {extruded}");
                };
                assert!(!Rc::ptr_eq(proxy, &kind));
                assert_eq!(proxy.level(solver), 0);
                assert_eq!(proxy.binder_id_at(solver, 0), kind.binder_id_at(solver, 0));
            }
        }
    }

    #[test]
    fn capability_exclusions_cross_levels_with_their_types() {
        use super::super::held::{Held, HoldsSolverState};
        use super::super::scheme::{FreshenCache, FreshenLevel, freshen_above};
        use crate::ccl::capabilities::{Capability, CapabilitySet, Effect, Every, Raised};
        let solver = &mut Solver::new();
        let raised = InferVar::fresh(solver, 2);
        let excluded = InferVar::fresh(solver, 3);
        let function = Type::Fun {
            binder: FunBinder::None,
            fun_kind: FunKind::Compute,
            domain: Box::new(prim(BaseType::Int)),
            codomain: Box::new(prim(BaseType::Int)),
            capabilities: Capabilities::known(CapabilitySet {
                causes: [Effect::Raise(Raised::at(
                    crate::ccl::provenance::NodeId::fresh(),
                    Type::Infer(Rc::clone(&raised)),
                ))]
                .into(),
                tops: [Every {
                    except: [Capability::Causes(Effect::Raise(Raised::at(
                        crate::ccl::provenance::NodeId::fresh(),
                        Type::Infer(Rc::clone(&excluded)),
                    )))]
                    .into(),
                    ..Every::of_direction(true)
                }]
                .into(),
                ..Default::default()
            }),
        };
        assert_eq!(type_level(solver, &function), 3);
        for positive in [true, false] {
            let cache = &mut ExtrudeCache::new();
            let copy = extrude(solver, &function, positive, 0, cache);
            assert_eq!(type_level(solver, &copy), 0);
            let mut vars = Vec::new();
            copy.walk_held(&mut |h| {
                if let Held::Infer(v) = h {
                    vars.push(v);
                }
            });
            assert_eq!(vars.len(), 2);
            assert!(
                vars.iter()
                    .all(|v| v.uid != raised.uid && v.uid != excluded.uid)
            );
            let points_to = |proxy: &Rc<InferVar>| {
                let uid = proxy.uid;
                move |b: &Bound| matches!(&b.ty, Type::Infer(v) if v.uid == uid)
            };
            // The raised type crosses in its position's direction only: the original flows into
            // its proxy at a positive position, and the proxy into the original at a negative one.
            let raised_proxy = &cache.vars[&(raised.uid, positive)];
            assert!(!cache.vars.contains_key(&(raised.uid, !positive)));
            let (into_proxy, from_proxy) = (
                raised
                    .bounds(solver)
                    .upper()
                    .iter()
                    .any(points_to(raised_proxy)),
                raised
                    .bounds(solver)
                    .lower()
                    .iter()
                    .any(points_to(raised_proxy)),
            );
            assert_eq!((into_proxy, from_proxy), (positive, !positive));
            // The excluded type is invariant: one proxy, linked both ways.
            let excluded_proxy = &cache.vars[&(excluded.uid, true)];
            assert!(Rc::ptr_eq(
                excluded_proxy,
                &cache.vars[&(excluded.uid, false)]
            ));
            let links = excluded.bounds(solver);
            assert!(links.lower().iter().any(points_to(excluded_proxy)));
            assert!(links.upper().iter().any(points_to(excluded_proxy)));
        }
        let copy = freshen_above(
            solver,
            0,
            &function,
            FreshenLevel::At(1),
            &mut FreshenCache::new(),
        );
        assert_eq!(type_level(solver, &copy), 1);
        assert_eq!(type_level(solver, &function), 3);
        let mono = lower_levels(solver, &function, 0);
        assert_eq!(type_level(solver, &mono), 0);
    }

    #[rstest::rstest]
    #[case(&[true][..])]
    #[case(&[false][..])]
    #[case(&[true, false][..])]
    fn capability_extrusion_preserves_each_requested_direction(#[case] directions: &[bool]) {
        use crate::ccl::capabilities::CapabilityVar;
        let solver = &mut Solver::new();
        let original = CapabilityVar::fresh(solver, 2, &crate::ccl::infer_var::Telescope::empty());
        original.set_open_input(solver, true);
        let extruded = extrude_capabilities(
            solver,
            &Capabilities::var(Rc::clone(&original)),
            directions,
            0,
            &mut ExtrudeCache::new(),
        );
        let Repr::Var(proxy) = extruded.repr() else {
            unreachable!()
        };
        assert_ne!(proxy.uid, original.uid);
        assert_eq!(proxy.level(solver), 0);
        assert_eq!(original.level(solver), 2);
        assert_eq!(
            proxy
                .incoming(solver)
                .iter()
                .any(|(v, _)| v.uid == original.uid),
            directions.contains(&true),
        );
        assert_eq!(
            original
                .incoming(solver)
                .iter()
                .any(|(v, _)| v.uid == proxy.uid),
            directions.contains(&false),
        );
        if directions.contains(&false) {
            assert!(proxy.open_input(solver));
        }
    }

    /// An extruded variable's proxy reads what the original later learns of its funkind, and
    /// names a domain where the original does: both hold of a proxy the link bound reaches
    /// directly, with no constraint between the two variables.
    #[test]
    fn an_extruded_proxy_follows_its_originals_funkind_and_named_domain() {
        let solver = &mut Solver::new();
        for invariant in [false, true] {
            let original = InferVar::fresh(solver, 2);
            original.mark_named_domain(solver);
            let ty = Type::Infer(Rc::clone(&original));
            let extruded = if invariant {
                extrude_invariant(solver, &ty, 0, &mut ExtrudeCache::new())
            } else {
                extrude(solver, &ty, true, 0, &mut ExtrudeCache::new())
            };
            let Type::Infer(proxy) = extruded else {
                panic!("expected the original's proxy");
            };
            assert_ne!(proxy.uid, original.uid, "the original is proxied");
            assert!(proxy.names_domain(solver), "the proxy names a domain");
            assert_eq!(proxy.fun_kind().resolved_in(solver), KindPin::Unpinned);
            original
                .fun_kind()
                .record(solver, FunKind::fresh_data(), true);
            assert_eq!(
                proxy.fun_kind().resolved_in(solver),
                KindPin::Data,
                "the proxy's funkind reads the original's"
            );
        }
    }

    #[test]
    fn family_mismatches_report_the_substituted_sides() {
        use crate::ccl::ty::{FamilyApp, TypeParam};
        let solver = &mut Solver::new();
        let family = Type::FamilyApp(FamilyApp::new(
            TypeParam::declared_family("V", 1),
            vec![Rc::new(TypedExpr::var("n"))],
        ));
        let sl = Subst::discharge("n", TypedExpr::lit(Lit::int(1)));
        let sr = Subst::discharge("n", TypedExpr::lit(Lit::int(2)));
        for demand in [&family, &Type::Base(BaseType::Int)] {
            let error = constrain_go(
                solver,
                &family,
                demand,
                &sl,
                &sr,
                &mut ConstrainCache::new(),
                &NoScope,
            )
            .expect_err("different family arguments, or an unbounded family meeting Int");
            let ConstrainError::Mismatch { lhs, rhs } = error else {
                panic!("expected a mismatch, got {error:?}");
            };
            assert_eq!(*lhs, sl.apply_type_in(solver, &family));
            assert_eq!(*rhs, sr.apply_type_in(solver, demand));
            assert_ne!(*lhs, family);
        }
    }

    #[test]
    fn an_unproven_edge_reports_the_substituted_sides() {
        use crate::ccl::ty::{FamilyApp, TypeParam};
        let solver = &mut Solver::new();
        let ty = Type::FamilyApp(FamilyApp::new(
            TypeParam::declared_family("V", 1),
            vec![Rc::new(TypedExpr::var("n"))],
        ));
        let sl = Subst::discharge("n", TypedExpr::lit(Lit::int(1)));
        let sr = Subst::discharge("n", TypedExpr::lit(Lit::int(2)));
        let answer = Entailment::NotProven(Undecided::ResourceLimit);
        let error = entailed(solver, answer, &ty, &ty, &sl, &sr)
            .expect_err("an unanswered query is not proven");
        let ConstrainError::NotProven { lhs, rhs, .. } = error else {
            panic!("expected a not-proven edge, got {error:?}");
        };
        assert_eq!(*lhs, sl.apply_type_in(solver, &ty));
        assert_eq!(*rhs, sr.apply_type_in(solver, &ty));
        assert_ne!(*lhs, *rhs);
    }

    /// `{Int | escaped}` — a refinement naming a uniquified binder that nothing in
    /// scope binds, the shape the closure invariant rejects.
    #[cfg(debug_assertions)]
    fn escaped_refinement() -> Type {
        crate::ccl::ccl_utils::refine_with_bare(
            Type::Base(BaseType::Int),
            &TypedExpr::var(Name::fresh("escaped")),
        )
    }

    /// **The `Fun`/`Fun` opening is the whole behavioral content of [`Derivation`]**, and
    /// one pair of types shows both answers.
    ///
    /// `(x: Int) ⇒ {Int | __elem == #0}` and `Int ⇒ {Int | __elem == x}` state
    /// different refinements: one is about the function's own argument, the other about
    /// whatever binds `x` outside the type. The live solve leaves the closed side closed, so
    /// the index and the free name stay apart and the edge is a mismatch — uniquified binders
    /// would make the collision need the same uid, which is the same binder, and the concrete
    /// relation must not depend on that convention. A re-derivation opens at the display name,
    /// which spells both `__elem == x` and reads them as one: its two sides are two passes'
    /// spellings of one type rather than two types a program wrote, so a shared spelling there
    /// is the same binder.
    #[test]
    fn the_derivation_decides_whether_a_concrete_pair_opens() {
        let solver = &mut Solver::new();
        let x = Name::raw("x");
        let refinement = |referenced: &Name| {
            Type::Refinement(
                Box::new(Type::Base(BaseType::Int)),
                Refinement::born(Rc::new(TypedExpr::binop(
                    TypedExpr::var(Name::elem()),
                    BinOpKind::Compare(CompareKind::Equals),
                    TypedExpr::var(referenced.clone()),
                )))
                .into(),
            )
        };
        // Construction closes the reference into `#0`.
        let closed = Type::pi_in(solver, x.clone(), Type::Base(BaseType::Int), refinement(&x));
        // The same spelling, free: no function in this type binds it.
        let free = Type::fun(Type::Base(BaseType::Int), refinement(&x));
        assert!(
            crate::ccl::subst::type_free_vars(&free).contains(&x),
            "the right side's reference must be free for this to be the capture case"
        );
        assert!(
            constrain_subtype(solver, &closed, &free, &mut ConstrainCache::new()).is_err(),
            "a closed refinement about the function's own binder does not satisfy one \
             about a free name that shares its spelling"
        );
        assert!(
            constrain_subtype(
                solver,
                &closed,
                &free,
                &mut ConstrainCache::for_derivation(Derivation::PostPass),
            )
            .is_ok(),
            "a re-derivation opens the closed side at its display name, so the two \
             refinements arrive in one spelling"
        );
    }

    /// A whole-tree re-derivation enforces the closure invariant, exactly as the
    /// live solve does: the tree it walks holds every binder its refinements name, so
    /// a reference to one it does not is the escape the invariant catches.
    ///
    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "open bound recorded")]
    fn a_whole_tree_re_derivation_enforces_the_closure_invariant() {
        let solver = &mut Solver::new();
        let escaped = escaped_refinement();
        let mut cache = ConstrainCache::for_derivation(Derivation::PostPass);
        let v = fresh_var(solver, 0);
        let _ = constrain_subtype(solver, &escaped, &v, &mut cache);
    }

    /// The tripwire is armed for the one place the record/variant arms and the
    /// trivial-equality short-circuit can disagree.
    ///
    /// On a duplicate-keyed record the short-circuit accepts `t <: t`, while the
    /// arm it shadows — find-first field lookup — answers the *first* `a` for both
    /// of the rhs's `a` fields and demands `Int <: Bool`. The disagreement is not a
    /// bug in either one; it is a type outside the uniquely-keyed invariant both
    /// rest on. Pinning that the assert *fires* is what keeps the guard from
    /// rotting into a no-op.
    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "duplicate record key")]
    fn dup_key_record_trips_the_uniquely_keyed_invariant() {
        let solver = &mut Solver::new();
        let dup = Type::Record(vec![
            ("a".into(), Type::Base(BaseType::Int)),
            ("a".into(), Type::Base(BaseType::Bool)),
        ]);
        let mut cache = ConstrainCache::new();
        let _ = constrain_subtype(solver, &dup, &dup.clone(), &mut cache);
    }

    /// A kinding constraint must cross a scope boundary with its variable. `extrude`
    /// mints a proxy at the target level and copies the variable's constraint state
    /// onto it; a kinding constraint is part of that state, and unlike a bound it is
    /// not polar, so both polarities carry it.
    ///
    /// Losing it here is a silent *acceptance* — the constraint would survive only on a
    /// variable the outer scope no longer reads — which is the same failure mode
    /// `test_kinding_constraint_survives_instantiation` pins for the freshening
    /// boundary.
    #[test]
    fn extrusion_carries_a_kinding_constraint_at_both_polarities() {
        let solver = &mut Solver::new();
        for pol in [true, false] {
            let fresh = InferVar::fresh(solver, 2);
            fresh
                .bounds_mut(solver)
                .type_kinds
                .push(TypeKind::UIntRanges);
            let mut cache = ExtrudeCache::new();
            let out = extrude(solver, &Type::Infer(Rc::clone(&fresh)), pol, 0, &mut cache);
            let Type::Infer(proxy) = out else {
                panic!("extruding a variable yields a variable, got {out:?}");
            };
            assert_eq!(proxy.level(solver), 0, "proxy sits at the target level");
            assert_eq!(
                proxy.bounds(solver).type_kinds,
                vec![TypeKind::UIntRanges],
                "pol={pol}: the proxy must inhabit the same kind"
            );
        }
    }

    /// A barrier variable `𝐵` whose lower bound `?a ⇒ 𝐵` reaches `𝐵` through structure,
    /// with `?a` above the target level so the level short-circuit does not return the
    /// bound unchanged. Extrusion terminates, and the copy's lower bound reaches the copy:
    /// both references to `𝐵` become one copy `𝐵'`.
    #[test]
    fn extruding_a_barrier_reaching_itself_through_its_lower_reuses_the_copy() {
        let solver = &mut Solver::new();
        for pol in [true, false] {
            // At level 1, the level its lower bound's domain stands at.
            let barrier = InferVar::barrier(
                solver,
                1,
                &crate::ccl::infer_var::Telescope::empty(),
                Rc::from([]),
            );
            let b = Type::Infer(Rc::clone(&barrier));
            let domain = Type::Infer(InferVar::fresh(solver, 1));
            barrier
                .bounds_mut(solver)
                .lower_mut()
                .push(Bound::conc(Type::fun(domain, b.clone())));
            let out = extrude(solver, &b, pol, 0, &mut ExtrudeCache::new());
            let Type::Infer(copy) = out else {
                panic!("extruding a barrier variable yields one, got {out:?}");
            };
            assert_ne!(copy.uid, barrier.uid, "pol={pol}: the extrusion copies");
            let lowers = copy.bounds(solver).lower();
            let Some(Type::Fun { codomain, .. }) = lowers.first().map(|b| &b.ty) else {
                panic!("pol={pol}: the copy keeps the function lower, got {lowers:?}");
            };
            assert!(
                matches!(&**codomain, Type::Infer(c) if c.uid == copy.uid),
                "pol={pol}: the copy's lower reaches the copy, got {codomain:?}"
            );
        }
    }

    /// A factored pairing is a data-function edge, so it inherits domain invariance
    /// (`src/ccl/design/type-inference.md`, "The Σ rule"): a refined range and the
    /// bare range pair in neither direction — the plain data functions do not relate
    /// either (`a_data_domain_relates_only_to_itself`).
    #[test]
    fn sigma_width_pairs_factored_domains_invariantly() {
        let solver = &mut Solver::new();
        let sum = |kind| Type::sum_over(kind, None, prim(BaseType::Int));
        let refined_range = refined(Type::UIntRange(3), 7);

        let bare = sum(TypeKind::Enumerated(vec![Type::UIntRange(3)]));
        let filtered = sum(TypeKind::Enumerated(vec![refined_range.clone()]));
        let wider = sum(TypeKind::Enumerated(vec![
            Type::UIntRange(3),
            refined_range.clone(),
        ]));

        assert!(
            constrain_subtype(solver, &bare, &wider, &mut ConstrainCache::new()).is_ok(),
            "a candidate subset widens"
        );
        assert!(
            constrain_subtype(solver, &wider, &bare, &mut ConstrainCache::new()).is_err(),
            "and not conversely"
        );
        assert!(
            constrain_subtype(solver, &bare, &filtered, &mut ConstrainCache::new()).is_err(),
            "a refined candidate is a different candidate"
        );
        assert!(
            constrain_subtype(solver, &filtered, &bare, &mut ConstrainCache::new()).is_err(),
            "in either direction"
        );
    }

    /// `{Int | __elem == 𝑛}`, with an encodable predicate.
    fn int_eq(n: i64) -> Type {
        let pred = TypedExpr::binop(
            TypedExpr::var(Name::elem()).with_ty(prim(BaseType::Int)),
            BinOpKind::Compare(CompareKind::Equals),
            TypedExpr::lit(Lit::int(n)).with_ty(prim(BaseType::Int)),
        )
        .with_ty(prim(BaseType::Bool));
        Type::Refinement(
            Box::new(prim(BaseType::Int)),
            Refinement::born(Rc::new(pred)).into(),
        )
    }

    /// `__elem ▷ .0 <op> 𝑛`: what a refinement of position 0 states, read at its product's root.
    fn position_0(op: CompareKind, n: i64) -> Refinement {
        let int = prim(BaseType::Int);
        let pred = TypedExpr::binop(
            TypedExpr::apply(TypedExpr::var(Name::elem()), TypedExpr::proj_index(0))
                .with_ty(int.clone()),
            BinOpKind::Compare(op),
            TypedExpr::lit(Lit::int(n)).with_ty(int),
        )
        .with_ty(prim(BaseType::Bool));
        Refinement::born(Rc::new(pred))
    }

    fn pair_refined(refinements: Vec<Refinement>) -> Type {
        Type::Refinement(
            Box::new(Type::Tuple(vec![prim(BaseType::Int), prim(BaseType::Int)])),
            refinements.into_iter().collect(),
        )
    }

    /// A position's refinement and the product's refinement reading that position state one
    /// fact (`src/ccl/design/type-inference.md`, "A product edge is decided at its root").
    #[test]
    fn a_position_s_refinement_and_the_product_s_reading_it_supply_each_other() {
        let solver = &mut Solver::new();
        let at_position = Type::Tuple(vec![int_eq(1), prim(BaseType::Int)]);
        let at_root = pair_refined(vec![position_0(CompareKind::Equals, 1)]);
        let mut cache = ConstrainCache::new();
        assert!(constrain_subtype(solver, &at_position, &at_root, &mut cache).is_ok());
        assert!(constrain_subtype(solver, &at_root, &at_position, &mut cache).is_ok());
        let other = pair_refined(vec![position_0(CompareKind::Equals, 2)]);
        assert!(constrain_subtype(solver, &at_position, &other, &mut cache).is_err());
    }

    /// The bound of a range position is a demand the product's root decides, so the root
    /// stating it supplies it, and an unrefined `Int` position reports its own mismatch.
    #[test]
    fn a_range_position_s_bound_is_decided_at_the_root() {
        let solver = &mut Solver::new();
        let ranged = Type::Tuple(vec![Type::UIntRange(3), prim(BaseType::Int)]);
        let bounded = pair_refined(vec![
            position_0(CompareKind::GreaterOrEq, 0),
            position_0(CompareKind::Less, 3),
        ]);
        let mut cache = ConstrainCache::new();
        assert!(constrain_subtype(solver, &bounded, &ranged, &mut cache).is_ok());
        let proven = constrain_subtype(
            solver,
            &pair_refined(vec![position_0(CompareKind::Equals, 1)]),
            &ranged,
            &mut cache,
        );
        assert!(proven.is_ok(), "{proven:?}");
        let plain = Type::Tuple(vec![prim(BaseType::Int), prim(BaseType::Int)]);
        let err = constrain_subtype(solver, &plain, &ranged, &mut cache).unwrap_err();
        assert!(
            matches!(&err, ConstrainError::Mismatch { lhs, rhs }
                if **lhs == prim(BaseType::Int) && **rhs == Type::UIntRange(3)),
            "{err:?}"
        );
    }

    /// A variable at a position is an edge of its own, and takes the demand's refined type as
    /// its bound.
    #[test]
    fn a_variable_position_takes_the_refined_demand_as_its_bound() {
        let solver = &mut Solver::new();
        let a = fresh_var(solver, 0);
        let lhs = Type::Tuple(vec![a.clone(), prim(BaseType::Int)]);
        let rhs = Type::Tuple(vec![int_eq(1), prim(BaseType::Int)]);
        let mut cache = ConstrainCache::new();
        assert!(constrain_subtype(solver, &lhs, &rhs, &mut cache).is_ok());
        let Type::Infer(v) = &a else { unreachable!() };
        let uppers: Vec<Type> = v
            .bounds(solver)
            .upper()
            .iter()
            .map(|u| u.ty.clone())
            .collect();
        assert_eq!(uppers, vec![int_eq(1)]);
    }

    /// `0..𝑚 <: 0..𝑛` for `𝑚 ≤ 𝑛`, and `0..𝑛 <: Int`, hold structurally; the converses do not.
    #[test]
    fn a_range_is_below_int_and_every_range_including_it() {
        let solver = &mut Solver::new();
        let mut cache = ConstrainCache::new();
        let int = prim(BaseType::Int);
        let (narrow, wide) = (Type::UIntRange(3), Type::UIntRange(4));
        assert!(constrain_subtype(solver, &narrow, &int, &mut cache).is_ok());
        assert!(constrain_subtype(solver, &int, &narrow, &mut cache).is_err());
        assert!(constrain_subtype(solver, &narrow, &wide, &mut cache).is_ok());
        assert!(constrain_subtype(solver, &wide, &narrow, &mut cache).is_err());
    }

    /// A refined `Int` is below `0..𝑛` exactly when the solver proves its refinements entail
    /// both bounds.
    #[test]
    fn a_refined_int_is_below_a_range_it_is_proven_inside() {
        let solver = &mut Solver::new();
        let range = Type::UIntRange(3);
        let mut cache = ConstrainCache::new();
        assert!(constrain_subtype(solver, &int_eq(1), &range, &mut cache).is_ok());
        assert!(constrain_subtype(solver, &int_eq(3), &range, &mut cache).is_err());
        assert!(constrain_subtype(solver, &int_eq(-1), &range, &mut cache).is_err());
    }

    /// A refined range is below a narrower range exactly when the solver proves its
    /// refinements entail the narrower bound.
    #[test]
    fn a_refined_range_is_below_a_narrower_range_it_is_proven_inside() {
        let solver = &mut Solver::new();
        let range = Type::UIntRange(3);
        let within = |n: i64| {
            let Type::Refinement(_, refinements) = int_eq(n) else {
                unreachable!("int_eq builds a refinement")
            };
            Type::Refinement(Box::new(Type::UIntRange(9)), refinements)
        };
        let mut cache = ConstrainCache::new();
        assert!(constrain_subtype(solver, &within(1), &range, &mut cache).is_ok());
        assert!(constrain_subtype(solver, &within(3), &range, &mut cache).is_err());
    }

    /// A codomain is read at the inputs the right side accepts, so a codomain refinement that
    /// reads the binder is proven from the right side's domain (`src/ccl/design/
    /// type-inference.md`, "A codomain is judged under its binder").
    #[test]
    fn a_codomain_is_judged_at_the_right_side_s_domain() {
        let solver = &mut Solver::new();
        let int = prim(BaseType::Int);
        let refined = |op: CompareKind, right: TypedExpr| {
            let pred = TypedExpr::binop(
                TypedExpr::var(Name::elem()).with_ty(int.clone()),
                BinOpKind::Compare(op),
                right,
            )
            .with_ty(prim(BaseType::Bool));
            Type::Refinement(
                Box::new(int.clone()),
                Refinement::born(Rc::new(pred)).into(),
            )
        };
        let x = Name::raw("x");
        let positive = refined(
            CompareKind::Greater,
            TypedExpr::lit(Lit::int(0)).with_ty(int.clone()),
        );
        let echo = Type::fun_over(
            x.clone(),
            int.clone(),
            refined(
                CompareKind::Equals,
                TypedExpr::var(x.clone()).with_ty(int.clone()),
            ),
            FunKind::Compute,
        );
        let mut cache = ConstrainCache::new();
        let mut below = |domain: Type| {
            let demand = Type::fun_over(x.clone(), domain, positive.clone(), FunKind::Compute);
            constrain_subtype_in(solver, &echo, &demand, &mut cache, &NoScope)
        };
        let proven = below(positive.clone());
        assert!(proven.is_ok(), "{proven:?}");
        assert!(
            below(int.clone()).is_err(),
            "an input the right side's domain admits below 0 refutes the codomain"
        );
    }

    #[test]
    fn refined_superset_is_subtype() {
        let solver = &mut Solver::new();
        // {Int | p, q} <: {Int | p}  — more refinements ⇒ subtype.
        let (p, q) = (1, 2);
        let lhs = refined(refined(prim(BaseType::Int), p), q);
        let rhs = refined(prim(BaseType::Int), p);
        let mut cache = ConstrainCache::new();
        assert!(constrain_subtype(solver, &lhs, &rhs, &mut cache).is_ok());
    }

    #[test]
    fn refined_missing_refinement_is_not_subtype() {
        let solver = &mut Solver::new();
        // {Int | q} </: {Int | p}  — a q-refined value cannot stand in for a
        // p-refined one. `refined` gives p and q structurally-distinct
        // predicates, so the refinements don't match.
        let (p, q) = (1, 2);
        let lhs = refined(prim(BaseType::Int), q);
        let rhs = refined(prim(BaseType::Int), p);
        let mut cache = ConstrainCache::new();
        assert!(matches!(
            constrain_subtype(solver, &lhs, &rhs, &mut cache),
            Err(ConstrainError::Mismatch { .. })
        ));
    }

    #[test]
    fn structurally_equal_predicate_matches_across_distinct_terms() {
        let solver = &mut Solver::new();
        // {Int | p} <: {Int | q} when p and q carry *structurally identical*
        // predicates in distinct `Rc`s — exactly what join planning produces
        // by re-minting a refinement at each marker. Equality of the
        // predicate `Expr`, not `Rc` identity, decides the match
        // (`Refinement: PartialEq`).
        use crate::ccl::{Lit, TypedExpr};
        let mk = || {
            Type::refined_one(
                prim(BaseType::Int),
                Refinement::born(Rc::new(TypedExpr::lit(Lit::Bool(true)))),
            )
        };
        let lhs = mk();
        let rhs = mk();
        let mut cache = ConstrainCache::new();
        assert!(constrain_subtype(solver, &lhs, &rhs, &mut cache).is_ok());
    }

    #[test]
    fn a_data_domain_relates_only_to_itself() {
        let solver = &mut Solver::new();
        // A data domain is invariant (`design/type-inference.md`, "Data domains are
        // invariant"), so a data function relates to another only when the domains
        // are the same domain — pinned in all four directions, base and refinement.
        // Two collections that differ are not ordered either way; their join is a Σ,
        // not one of them.
        // A refinement the solver cannot prove of a bare `0..3`, as it would prove `true`.
        let refined_dom = || above(Type::UIntRange(3), 0);
        let refined = Type::data_fun(refined_dom(), prim(BaseType::Int));
        let bare = Type::data_fun(Type::UIntRange(3), prim(BaseType::Int));
        let wider = Type::data_fun(Type::UIntRange(9), prim(BaseType::Int));

        // Bare domain position: the plain lattice, drop-only.
        assert!(
            constrain_subtype(
                solver,
                &refined_dom(),
                &Type::UIntRange(3),
                &mut ConstrainCache::new()
            )
            .is_ok()
        );
        assert!(
            constrain_subtype(
                solver,
                &Type::UIntRange(3),
                &refined_dom(),
                &mut ConstrainCache::new()
            )
            .is_err()
        );

        // Behind a data function, neither refinement direction relates.
        assert!(
            matches!(
                constrain_subtype(solver, &bare, &refined, &mut ConstrainCache::new()),
                Err(ConstrainError::DataDomainMismatch { .. })
            ),
            "a collection may not acquire a domain filter by subsumption"
        );
        assert!(
            constrain_subtype(solver, &refined, &bare, &mut ConstrainCache::new()).is_err(),
            "nor drop one"
        );

        // A *compute* function over the same domains keeps the contravariant lattice:
        // invariance is about collections, not about refinements behind any function.
        assert!(
            constrain_subtype(
                solver,
                &fun(Type::UIntRange(3), prim(BaseType::Int)),
                &fun(refined_dom(), prim(BaseType::Int)),
                &mut ConstrainCache::new()
            )
            .is_ok(),
            "a compute function's domain is not data — acquiring a refinement is sound"
        );

        // Nor either base direction.
        assert!(
            constrain_subtype(solver, &bare, &wider, &mut ConstrainCache::new()).is_err(),
            "a narrower range domain does not stand in for a wider one"
        );
        assert!(
            constrain_subtype(solver, &wider, &bare, &mut ConstrainCache::new()).is_err(),
            "nor a wider one for a narrower — no contravariant widening of a data domain"
        );

        // The same domain does relate: invariance is equality, not a blanket
        // rejection of `Data`/`Data` edges.
        assert!(
            constrain_subtype(solver, &bare, &bare, &mut ConstrainCache::new()).is_ok(),
            "a data function relates to itself"
        );
        assert!(
            constrain_subtype(solver, &refined, &refined, &mut ConstrainCache::new()).is_ok(),
            "including through a domain refinement"
        );
    }

    #[test]
    fn structurally_equal_refinements_hash_equal() {
        // The `Hash`/`Eq` contract: structurally-equal refinements in
        // distinct `Rc`s are `==`, so they must also hash equal — otherwise the
        // `ConstrainCache` (`HashSet<(Type, Type)>`) cycle-break could miss a
        // match. Pins consistency between `Refinement`'s `PartialEq` and `Hash`.
        use crate::ccl::{Lit, TypedExpr};
        use std::collections::hash_map::DefaultHasher;
        use std::hash::{Hash, Hasher};
        let mk = || {
            Type::refined_one(
                prim(BaseType::Int),
                Refinement::born(Rc::new(TypedExpr::lit(Lit::Bool(true)))),
            )
        };
        let a = mk();
        let b = mk();
        let hash = |t: &Type| {
            let mut h = DefaultHasher::new();
            t.hash(&mut h);
            h.finish()
        };
        assert_eq!(a, b, "structurally-equal refinements must be ==");
        assert_eq!(hash(&a), hash(&b), "== refinements must hash equal");

        // The cache scenario: a structurally-equal pair finds the same entry
        // (same key), so a revisit under the same side-morphisms is recognised.
        let mut cache = ConstrainCache::new();
        let sid = (Subst::id(), Subst::id());
        cache
            .edge_bridges(a.clone(), prim(BaseType::Int))
            .push(sid.clone());
        assert!(
            cache.edge_bridges(b, prim(BaseType::Int)).contains(&sid),
            "structurally-equal refined key must hit the same cache entry"
        );

        // A structurally *different* predicate must not collapse into it.
        let c = Type::refined_one(
            prim(BaseType::Int),
            Refinement::born(Rc::new(TypedExpr::lit(Lit::Bool(false)))),
        );
        assert_ne!(a, c, "distinct predicates must stay distinct");
    }

    #[test]
    fn refined_drops_to_base() {
        let solver = &mut Solver::new();
        // {Int | p} <: Int  — dropping a refinement is widening.
        let p = 1;
        let lhs = refined(prim(BaseType::Int), p);
        let rhs = prim(BaseType::Int);
        let mut cache = ConstrainCache::new();
        assert!(constrain_subtype(solver, &lhs, &rhs, &mut cache).is_ok());
    }

    #[test]
    fn refined_var_base_takes_a_guarded_bound() {
        let solver = &mut Solver::new();
        // {?a | q} <: {Int | p}: the explicit layer supplies only q. The edge relates the bases,
        // `?a <: Int`, and is kept as written, a guarded bound `{?a | q} <: {Int | p}`. The
        // deficit {p} is not copied onto ?a, which would narrow its values outside q.
        let (p, q) = (1, 2);
        let a = fresh_var(solver, 0);
        let lhs = refined(a.clone(), q);
        let rhs = refined(prim(BaseType::Int), p);
        let mut cache = ConstrainCache::new();
        assert!(constrain_subtype(solver, &lhs, &rhs, &mut cache).is_ok());
        let Type::Infer(v) = &a else { unreachable!() };
        let bounds = v.bounds(solver);
        let uppers: Vec<Type> = bounds.upper().iter().map(|u| u.ty.clone()).collect();
        assert_eq!(uppers, vec![prim(BaseType::Int)], "?a takes the base alone");
        let guarded: Vec<(Type, Type)> = bounds
            .guarded_upper
            .iter()
            .map(|g| {
                (
                    Type::refined(prim(BaseType::Int), g.guard.clone()),
                    g.bound.ty.clone(),
                )
            })
            .collect();
        assert_eq!(guarded, vec![(refined(prim(BaseType::Int), q), rhs)]);
    }

    #[test]
    fn a_guarded_bound_checks_each_lower_bound_under_its_guard() {
        let solver = &mut Solver::new();
        // {Int | p} <: ?a <: Int, then {?a | q} <: {Int | p}: the lower bound already carries p.
        // A later lower bound {Int | r} carries neither, so `{Int | r, q} <: {Int | p}` fails:
        // `_ > 1` and `_ > 2` do not imply `_ > 3`, so the solver cannot prove it either.
        let (p, q, r) = (3, 2, 1);
        let a = fresh_var(solver, 0);
        let mut cache = ConstrainCache::new();
        constrain_subtype(solver, &above(prim(BaseType::Int), p), &a, &mut cache).unwrap();
        let rhs = above(prim(BaseType::Int), p);
        constrain_subtype(solver, &above(a.clone(), q), &rhs, &mut cache).unwrap();
        assert!(matches!(
            constrain_subtype(solver, &above(prim(BaseType::Int), r), &a, &mut cache),
            Err(ConstrainError::Mismatch { .. })
        ));
    }

    #[test]
    fn a_guarded_bound_reaches_a_lower_bound_recorded_before_it() {
        let solver = &mut Solver::new();
        // {Int | r} <: ?a first: recording {?a | q} <: {Int | p} checks it at once.
        let (p, q, r) = (3, 2, 1);
        let a = fresh_var(solver, 0);
        let mut cache = ConstrainCache::new();
        constrain_subtype(solver, &above(prim(BaseType::Int), r), &a, &mut cache).unwrap();
        assert!(matches!(
            constrain_subtype(
                solver,
                &above(a.clone(), q),
                &above(prim(BaseType::Int), p),
                &mut cache
            ),
            Err(ConstrainError::Mismatch { .. })
        ));
    }

    #[test]
    fn a_guarded_bound_reaches_a_variable_below() {
        let solver = &mut Solver::new();
        // ?b <: ?a, then {?a | q} <: {Int | p}: the guarded bound is recorded on ?b too, so a
        // lower bound reaching ?b is checked under the guard.
        let (p, q, r) = (3, 2, 1);
        let (a, b) = (fresh_var(solver, 0), fresh_var(solver, 0));
        let mut cache = ConstrainCache::new();
        constrain_subtype(solver, &b, &a, &mut cache).unwrap();
        constrain_subtype(
            solver,
            &above(a.clone(), q),
            &above(prim(BaseType::Int), p),
            &mut cache,
        )
        .unwrap();
        assert!(matches!(
            constrain_subtype(solver, &above(prim(BaseType::Int), r), &b, &mut cache),
            Err(ConstrainError::Mismatch { .. })
        ));
    }

    #[test]
    fn refined_concrete_base_still_rejects_deficit() {
        let solver = &mut Solver::new();
        // {Int | q} </: {Int | p}: with a *concrete* base there is nothing to
        // absorb the deficit, so the strict rejection (`{T|q} ⊀ {T|p}`) is
        // preserved — only a variable base can acquire missing refinements.
        let (p, q) = (1, 2);
        let lhs = refined(prim(BaseType::Int), q);
        let rhs = refined(prim(BaseType::Int), p);
        let mut cache = ConstrainCache::new();
        assert!(matches!(
            constrain_subtype(solver, &lhs, &rhs, &mut cache),
            Err(ConstrainError::Mismatch { .. })
        ));
    }

    #[test]
    fn unrefined_does_not_flow_into_refined() {
        let solver = &mut Solver::new();
        // Int </: {Int | p}  — a refinement is *required*, not one the
        // consumer silently applies. An unrefined value cannot stand in
        // where a refined one is demanded; acquiring the refinement is an
        // explicit `Restrict`, not subsumption.
        let p = 1;
        let lhs = prim(BaseType::Int);
        let rhs = refined(prim(BaseType::Int), p);
        let mut cache = ConstrainCache::new();
        assert!(matches!(
            constrain_subtype(solver, &lhs, &rhs, &mut cache),
            Err(ConstrainError::Mismatch { .. })
        ));
    }

    #[test]
    fn constrain_identical_primitives_succeeds() {
        let solver = &mut Solver::new();
        let a = prim(BaseType::Int);
        let b = prim(BaseType::Int);
        let mut cache = ConstrainCache::new();
        assert!(constrain_subtype(solver, &a, &b, &mut cache).is_ok());
    }

    #[test]
    fn constrain_distinct_primitives_fails() {
        let solver = &mut Solver::new();
        let a = prim(BaseType::Int);
        let b = prim(BaseType::String);
        let mut cache = ConstrainCache::new();
        assert!(matches!(
            constrain_subtype(solver, &a, &b, &mut cache),
            Err(ConstrainError::Mismatch { .. })
        ));
    }

    #[test]
    fn constrain_function_propagates_contravariance() {
        let solver = &mut Solver::new();
        // (Int -> Int) <: (Int -> Int) — succeeds.
        let f1 = fun(prim(BaseType::Int), prim(BaseType::Int));
        let f2 = fun(prim(BaseType::Int), prim(BaseType::Int));
        let mut cache = ConstrainCache::new();
        assert!(constrain_subtype(solver, &f1, &f2, &mut cache).is_ok());
    }

    #[test]
    fn constrain_function_mismatch_on_codomain_fails() {
        let solver = &mut Solver::new();
        // (Int -> Int) <: (Int -> String) — fails on codomain.
        let f1 = fun(prim(BaseType::Int), prim(BaseType::Int));
        let f2 = fun(prim(BaseType::Int), prim(BaseType::String));
        let mut cache = ConstrainCache::new();
        assert!(constrain_subtype(solver, &f1, &f2, &mut cache).is_err());
    }

    #[test]
    fn constrain_record_width_subtyping_succeeds() {
        let solver = &mut Solver::new();
        // {a: Int, b: Bool} <: {a: Int} — drop field b, OK.
        let lhs = record(&[
            (FieldKey::Name("a".into()), prim(BaseType::Int)),
            (FieldKey::Name("b".into()), prim(BaseType::Bool)),
        ]);
        let rhs = record(&[(FieldKey::Name("a".into()), prim(BaseType::Int))]);
        let mut cache = ConstrainCache::new();
        assert!(constrain_subtype(solver, &lhs, &rhs, &mut cache).is_ok());
    }

    #[test]
    fn constrain_record_missing_field_fails() {
        let solver = &mut Solver::new();
        // {a: Int} <: {a: Int, b: Bool} — lhs lacks field b.
        let lhs = record(&[(FieldKey::Name("a".into()), prim(BaseType::Int))]);
        let rhs = record(&[
            (FieldKey::Name("a".into()), prim(BaseType::Int)),
            (FieldKey::Name("b".into()), prim(BaseType::Bool)),
        ]);
        let mut cache = ConstrainCache::new();
        assert!(matches!(
            constrain_subtype(solver, &lhs, &rhs, &mut cache),
            Err(ConstrainError::MissingField { .. })
        ));
    }

    #[test]
    fn constrain_var_against_prim_records_upper_bound() {
        let solver = &mut Solver::new();
        // α <: Int → α gains Int as an upper bound.
        let v = fresh_var(solver, 0);
        let p = prim(BaseType::Int);
        let mut cache = ConstrainCache::new();
        constrain_subtype(solver, &v, &p, &mut cache).unwrap();
        if let Type::Infer(state) = &v {
            let s = state.bounds(solver);
            assert_eq!(s.upper().len(), 1);
            assert!(s.lower().is_empty());
        } else {
            unreachable!()
        }
    }

    #[test]
    fn constrain_prim_against_var_records_lower_bound() {
        let solver = &mut Solver::new();
        // Int <: α → α gains Int as a lower bound.
        let v = fresh_var(solver, 0);
        let p = prim(BaseType::Int);
        let mut cache = ConstrainCache::new();
        constrain_subtype(solver, &p, &v, &mut cache).unwrap();
        if let Type::Infer(state) = &v {
            let s = state.bounds(solver);
            assert!(s.upper().is_empty());
            assert_eq!(s.lower().len(), 1);
        } else {
            unreachable!()
        }
    }

    /// One constraint reached along two paths whose substitutions differ only in entries that
    /// cannot act on the variable, a discharge and a rename of binders outside its telescope,
    /// is one bound (`Subst::acting_on`).
    #[test]
    fn entries_that_cannot_act_on_a_variable_leave_one_bound() {
        let solver = &mut Solver::new();
        let v = fresh_var(solver, 0);
        let int = prim(BaseType::Int);
        let mut cache = ConstrainCache::new();
        let paths = [
            Subst::discharge("n", TypedExpr::lit(Lit::int(1))),
            Subst::rename("x", "y"),
        ];
        for path in &paths {
            constrain_go(solver, &int, &v, &Subst::id(), path, &mut cache, &NoScope).unwrap();
        }
        let Type::Infer(state) = &v else {
            unreachable!("a fresh variable")
        };
        assert_eq!(state.bounds(solver).lower().len(), 1);
    }

    #[test]
    fn constrain_var_to_var_records_bound_without_immediate_propagation() {
        let solver = &mut Solver::new();
        // Setup: α has upper Int. Then β <: α.
        //
        // Note: the solver's constrain_subtype rule, when both sides are
        // variables, fires the Var-on-lhs branch first and registers
        // rhs (α) directly in lhs (β)'s upper bounds. α's existing
        // uppers are NOT eagerly transferred to β — that transitive
        // chain (β <: Int) is recovered at simplification time by
        // walking the bounds graph.
        let alpha = fresh_var(solver, 0);
        let beta = fresh_var(solver, 0);
        let int_ty = prim(BaseType::Int);
        let mut cache = ConstrainCache::new();
        constrain_subtype(solver, &alpha, &int_ty, &mut cache).unwrap();
        constrain_subtype(solver, &beta, &alpha, &mut cache).unwrap();

        if let Type::Infer(state) = &beta {
            let s = state.bounds(solver);
            assert_eq!(s.upper().len(), 1);
            // The recorded upper bound is α itself, not Int.
            assert!(matches!(&s.upper()[0].ty, Type::Infer(_)));
        } else {
            unreachable!()
        }
    }

    #[test]
    fn constrain_propagates_when_var_already_has_lower_bound() {
        let solver = &mut Solver::new();
        // β has Int as a lower bound (e.g. Int has flowed in). Now
        // constrain_subtype β <: String. The propagation rule pushes the new
        // upper through β's existing lowers, raising Int <: String —
        // which fails as expected.
        let beta = fresh_var(solver, 0);
        let mut cache = ConstrainCache::new();
        constrain_subtype(solver, &prim(BaseType::Int), &beta, &mut cache).unwrap();
        let result = constrain_subtype(solver, &beta, &prim(BaseType::String), &mut cache);
        assert!(matches!(result, Err(ConstrainError::Mismatch { .. })));
    }

    #[test]
    fn constrain_function_via_var_succeeds() {
        let solver = &mut Solver::new();
        // λx. x typed as α -> α; constrain_subtype α -> α <: Int -> Int succeeds.
        let v = fresh_var(solver, 0);
        let identity = fun(v.clone(), v.clone());
        let int_to_int = fun(prim(BaseType::Int), prim(BaseType::Int));
        let mut cache = ConstrainCache::new();
        assert!(constrain_subtype(solver, &identity, &int_to_int, &mut cache).is_ok());
    }

    /// `[A] <: [A, B]` — subtype's tag set is a subset of supertype's. Accept.
    #[test]
    fn variant_width_sub_accept() {
        let solver = &mut Solver::new();
        let lhs = variant([("A", prim(BaseType::Int))]);
        let rhs = variant([("A", prim(BaseType::Int)), ("B", prim(BaseType::String))]);
        let mut cache = ConstrainCache::new();
        constrain_subtype(solver, &lhs, &rhs, &mut cache).expect("[A] <: [A, B] should hold");
    }

    /// `[A, B] <: [A]` — supertype is missing a tag that lhs has. Reject.
    #[test]
    fn variant_width_sub_reject_missing_tag() {
        let solver = &mut Solver::new();
        let lhs = variant([("A", prim(BaseType::Int)), ("B", prim(BaseType::String))]);
        let rhs = variant([("A", prim(BaseType::Int))]);
        let mut cache = ConstrainCache::new();
        let err = constrain_subtype(solver, &lhs, &rhs, &mut cache)
            .expect_err("[A, B] <: [A] should be rejected: B not in rhs");
        match err {
            ConstrainError::ExtraTag { tag, .. } => {
                assert_eq!(tag, FieldKey::Name("B".into()))
            }
            other => panic!("expected ExtraTag, got {other:?}"),
        }
    }

    /// Payload depth is covariant: `[A(Int)] <: [A(Int)]` passes,
    /// `[A(Int)] <: [A(Str)]` fails on payload mismatch.
    #[test]
    fn variant_payload_covariance() {
        let solver = &mut Solver::new();
        let lhs = variant([("A", prim(BaseType::Int))]);
        let rhs_ok = variant([("A", prim(BaseType::Int))]);
        let rhs_bad = variant([("A", prim(BaseType::String))]);

        let mut c = ConstrainCache::new();
        constrain_subtype(solver, &lhs, &rhs_ok, &mut c).expect("equal payloads accept");

        let mut c = ConstrainCache::new();
        constrain_subtype(solver, &lhs, &rhs_bad, &mut c)
            .expect_err("Int payload should not flow into String payload");
    }

    /// Variable on lhs flowed against a variant: rhs becomes upper bound;
    /// subsequent lower-bound additions on lhs propagate against rhs.
    #[test]
    fn variant_var_lhs_propagation() {
        let solver = &mut Solver::new();
        let v = fresh_var(solver, 0);
        let upper = variant([("A", prim(BaseType::Int))]);
        let mut cache = ConstrainCache::new();
        constrain_subtype(solver, &v, &upper, &mut cache).unwrap();
        // The propagation rule recorded `upper` on v's upper bounds. A
        // subsequent `concrete <: v` adds concrete to lower and propagates
        // it against upper — concrete must satisfy `concrete <: upper`.
        let concrete_ok = variant([("A", prim(BaseType::Int))]);
        constrain_subtype(solver, &concrete_ok, &v, &mut cache)
            .expect("[A(Int)] <: v <: [A(Int)] ok");

        let v2 = fresh_var(solver, 0);
        let upper2 = variant([("A", prim(BaseType::Int))]);
        let mut cache2 = ConstrainCache::new();
        constrain_subtype(solver, &v2, &upper2, &mut cache2).unwrap();
        let concrete_bad = variant([("A", prim(BaseType::Int)), ("B", prim(BaseType::String))]);
        constrain_subtype(solver, &concrete_bad, &v2, &mut cache2)
            .expect_err("[A, B] must not flow into v whose upper is [A]");
    }

    // --- Feed places (`Type::History { kind: Feed }`) ---

    /// A feed history over `domain ⤇ value`. Its read view is the whole
    /// collection `Fun { domain, value }` (unlike an `Overwrite`, which derefs to the
    /// scalar `value`); the invariant `constrain` arms treat it as that `Fun`.
    fn feed_ty(domain: Type, value: Type) -> Type {
        Type::feed(domain, value)
    }

    #[test]
    fn feed_meets_feed_invariantly() {
        let solver = &mut Solver::new();
        // feed(D, a) <: feed(D, b) equates value and domain: a contribution
        // that later lands on b (the function-parameter side) must reach a (the
        // caller's argument) — and an incompatible read off a must then fail.
        let a = fresh_var(solver, 0);
        let b = fresh_var(solver, 0);
        let d = fresh_var(solver, 0);
        let mut cache = ConstrainCache::new();
        constrain_subtype(
            solver,
            &feed_ty(d.clone(), a.clone()),
            &feed_ty(d.clone(), b.clone()),
            &mut cache,
        )
        .unwrap();
        // The callee feeds an Int into its parameter's value.
        constrain_subtype(solver, &prim(BaseType::Int), &b, &mut cache).unwrap();
        // Reading the caller's value as a String must now fail: the Int
        // contribution flowed backwards through the invariant edge.
        assert!(matches!(
            constrain_subtype(solver, &a, &prim(BaseType::String), &mut cache),
            Err(ConstrainError::Mismatch { .. })
        ));
    }

    #[test]
    fn a_feed_requires_an_explicit_value_read() {
        let solver = &mut Solver::new();
        let d = Type::UIntRange(3);
        let reference = feed_ty(d.clone(), prim(BaseType::Int));
        let mut cache = ConstrainCache::new();
        assert!(
            constrain_subtype(
                solver,
                &reference,
                &data_fun(d.clone(), prim(BaseType::Int)),
                &mut cache
            )
            .is_err()
        );
        let mut cache = ConstrainCache::new();
        assert!(
            constrain_subtype(
                solver,
                reference.read_value_type(),
                &data_fun(d.clone(), prim(BaseType::Int)),
                &mut cache,
            )
            .is_ok()
        );
        let mut cache = ConstrainCache::new();
        assert!(
            constrain_subtype(
                solver,
                reference.read_value_type(),
                &data_fun(d, prim(BaseType::String)),
                &mut cache,
            )
            .is_err()
        );
    }

    #[test]
    fn plain_value_is_not_a_feed() {
        let solver = &mut Solver::new();
        // Int </: feed(D, Int) and (D ⤇ Int) </: feed(D, Int) — a feed reads as its
        // collection, but a feed place cannot be conjured from a value, a
        // collection included.
        for value in [
            prim(BaseType::Int),
            data_fun(Type::UIntRange(3), prim(BaseType::Int)),
        ] {
            let mut cache = ConstrainCache::new();
            assert!(matches!(
                constrain_subtype(
                    solver,
                    &value,
                    &feed_ty(Type::UIntRange(3), prim(BaseType::Int)),
                    &mut cache
                ),
                Err(ConstrainError::NotAFeed { .. })
            ));
        }
    }

    #[test]
    fn a_reference_in_variable_bounds_does_not_implicitly_read() {
        let solver = &mut Solver::new();
        let d = Type::UIntRange(3);
        let x = fresh_var(solver, 0);
        let mut cache = ConstrainCache::new();
        constrain_subtype(
            solver,
            &feed_ty(d.clone(), prim(BaseType::Int)),
            &x,
            &mut cache,
        )
        .unwrap();
        assert!(
            constrain_subtype(solver, &x, &data_fun(d, prim(BaseType::Int)), &mut cache).is_err()
        );
    }

    #[test]
    fn feed_var_coalesces_to_feed() {
        let solver = &mut Solver::new();
        // A var bounded by feed(D, Int) coalesces carrying the Feed
        // constructor (the `history_slot` survives compact → simplify →
        // coalesce). An `Overwrite` place type reaching a variable survives the same
        // way — the relation holds no rule that would collapse it to its value,
        // because a read derefs at the rule that emits it instead.
        use crate::ccl::infer::solver::simplify_type;
        let v = fresh_var(solver, 0);
        let h = feed_ty(Type::UIntRange(3), prim(BaseType::Int));
        let mut cache = ConstrainCache::new();
        constrain_subtype(solver, &h, &v, &mut cache).unwrap();
        let out = {
            let c = simplify_type(compact_type(solver, &v));
            coalesce_compact(solver, &c)
        }
        .unwrap();
        assert_eq!(out, h);
    }

    #[test]
    fn feed_payload_level_and_freshen() {
        let solver = &mut Solver::new();
        // `type_level` sees through the value; freshening a quantified value
        // var mints a fresh one (freshening is polarity-free).
        use crate::ccl::infer::solver::{FreshenCache, FreshenLevel, freshen_above};
        let v1 = fresh_var(solver, 1);
        let h = feed_ty(Type::UIntRange(3), v1.clone());
        assert_eq!(type_level(solver, &h), 1);
        let inst = freshen_above(solver, 0, &h, FreshenLevel::At(0), &mut FreshenCache::new());
        assert_eq!(type_level(solver, &inst), 0);
        let Some((_, value, _)) = inst.history_parts() else {
            panic!("freshen changed the constructor: {inst}");
        };
        let (Type::Infer(orig), Type::Infer(minted)) = (&v1, value) else {
            unreachable!("fresh_var yields Type::Infer");
        };
        assert_ne!(
            orig.uid, minted.uid,
            "quantified value var must be freshened"
        );
    }

    #[test]
    fn barrier_var_extrudes_through_its_bounds() {
        let solver = &mut Solver::new();
        // `constrain_go` records a bound on a barrier variable only when the other side
        // is not a bare variable, so the variables sit inside a structured type:
        // `Int ⇒ ?a@1 <: B <: ?b@1 ⇒ Int`. Extruding `B` positively to level 0 extrudes
        // each bound positively, so `?a` (a positive position) gets a proxy it flows
        // into and `?b` (a domain, so negative) a proxy that flows into it. The copy `B'`
        // is linked to `B` by `B <: ?v@0 <: B'`, recorded on `B`'s uppers and `B'`'s
        // lowers.
        let a = fresh_var(solver, 1);
        let b = fresh_var(solver, 1);
        let (Type::Infer(a_var), Type::Infer(b_var)) = (&a, &b) else {
            unreachable!("fresh_var yields Type::Infer");
        };
        let barrier = crate::ccl::infer_var::test_barrier(
            solver,
            Rc::from(Vec::new()),
            vec![Bound::conc(fun(prim(BaseType::Int), a.clone()))],
            vec![BarrierUpper::unreported(Bound::conc(fun(
                b.clone(),
                prim(BaseType::Int),
            )))],
        );
        assert_eq!(barrier.level(solver), 1);
        let out = extrude(
            solver,
            &Type::Infer(Rc::clone(&barrier)),
            true,
            0,
            &mut ExtrudeCache::new(),
        );
        let Type::Infer(extruded) = &out else {
            panic!("extrude changed the constructor: {out}");
        };
        assert_ne!(
            extruded.uid, barrier.uid,
            "extrusion mints a fresh barrier variable"
        );
        assert_eq!(extruded.level(solver), 0);
        assert_eq!(extruded.opaque(), barrier.opaque());
        let lows = extruded.bounds(solver).lower();
        let ups = extruded.barrier_uppers(solver);
        assert_eq!((lows.len(), ups.len()), (2, 1));

        let Type::Infer(link) = &lows[1].ty else {
            panic!(
                "the last lower bound should be the link, got {}",
                lows[1].ty
            );
        };
        assert_eq!(link.level(solver), 0);
        assert!(
            barrier
                .barrier_uppers(solver)
                .iter()
                .any(|bd| bd.bound.ty == lows[1].ty),
            "`B` should flow into the link that flows into `B'`"
        );

        let Type::Fun { codomain, .. } = &lows[0].ty else {
            panic!("the lower bound should stay a function, got {}", lows[0].ty);
        };
        let Type::Infer(a_proxy) = codomain.as_ref() else {
            panic!("the lower bound's codomain should be a proxy, got {codomain}");
        };
        assert_ne!(a_proxy.uid, a_var.uid);
        assert_eq!(a_proxy.level(solver), 0);
        let a_proxy_ty = Type::Infer(Rc::clone(a_proxy));
        assert!(
            a_var
                .bounds(solver)
                .upper()
                .iter()
                .any(|bd| bd.ty == a_proxy_ty),
            "`?a` should flow into its proxy"
        );

        let Type::Fun { domain, .. } = &ups[0].bound.ty else {
            panic!(
                "the upper bound should stay a function, got {}",
                ups[0].bound.ty
            );
        };
        let Type::Infer(b_proxy) = domain.as_ref() else {
            panic!("the upper bound's domain should be a proxy, got {domain}");
        };
        assert_ne!(b_proxy.uid, b_var.uid);
        assert_eq!(b_proxy.level(solver), 0);
        let b_proxy_ty = Type::Infer(Rc::clone(b_proxy));
        assert!(
            b_var
                .bounds(solver)
                .lower()
                .iter()
                .any(|bd| bd.ty == b_proxy_ty),
            "the proxy should flow into `?b`"
        );
    }

    #[test]
    fn barrier_var_extrudes_negatively_through_its_bounds() {
        let solver = &mut Solver::new();
        // The negative mirror of `barrier_var_extrudes_through_its_bounds`:
        // `Int ⇒ ?a@1 <: B <: ?b@1 ⇒ Int`, extruded negatively to level 0. Each bound
        // extrudes negatively, so `?a` (a codomain, so negative) gets a proxy that flows
        // into it and `?b` (a domain, so positive) a proxy it flows into. The copy `B'`
        // is linked to `B` by `B' <: ?v@0 <: B`, recorded on `B'`'s uppers and `B`'s
        // lowers.
        let a = fresh_var(solver, 1);
        let b = fresh_var(solver, 1);
        let (Type::Infer(a_var), Type::Infer(b_var)) = (&a, &b) else {
            unreachable!("fresh_var yields Type::Infer");
        };
        let barrier = crate::ccl::infer_var::test_barrier(
            solver,
            Rc::from(Vec::new()),
            vec![Bound::conc(fun(prim(BaseType::Int), a.clone()))],
            vec![BarrierUpper::unreported(Bound::conc(fun(
                b.clone(),
                prim(BaseType::Int),
            )))],
        );
        assert_eq!(barrier.level(solver), 1);
        let out = extrude(
            solver,
            &Type::Infer(Rc::clone(&barrier)),
            false,
            0,
            &mut ExtrudeCache::new(),
        );
        let Type::Infer(extruded) = &out else {
            panic!("extrude changed the constructor: {out}");
        };
        assert_ne!(
            extruded.uid, barrier.uid,
            "extrusion mints a fresh barrier variable"
        );
        assert_eq!(extruded.level(solver), 0);
        assert_eq!(extruded.opaque(), barrier.opaque());
        let lows = extruded.bounds(solver).lower();
        let ups = extruded.barrier_uppers(solver);
        assert_eq!((lows.len(), ups.len()), (1, 2));

        let Type::Infer(link) = &ups[1].bound.ty else {
            panic!(
                "the last upper bound should be the link, got {}",
                ups[1].bound.ty
            );
        };
        assert_eq!(link.level(solver), 0);
        assert!(
            barrier
                .bounds(solver)
                .lower()
                .iter()
                .any(|bd| bd.ty == ups[1].bound.ty),
            "`B'` should flow into the link that flows into `B`"
        );
        assert!(
            !barrier
                .barrier_uppers(solver)
                .iter()
                .any(|bd| bd.bound.ty == ups[1].bound.ty),
            "a negative extrusion links `B` from below only"
        );

        let Type::Fun { codomain, .. } = &lows[0].ty else {
            panic!("the lower bound should stay a function, got {}", lows[0].ty);
        };
        let Type::Infer(a_proxy) = codomain.as_ref() else {
            panic!("the lower bound's codomain should be a proxy, got {codomain}");
        };
        assert_ne!(a_proxy.uid, a_var.uid);
        assert_eq!(a_proxy.level(solver), 0);
        let a_proxy_ty = Type::Infer(Rc::clone(a_proxy));
        assert!(
            a_var
                .bounds(solver)
                .lower()
                .iter()
                .any(|bd| bd.ty == a_proxy_ty),
            "the proxy should flow into `?a`"
        );

        let Type::Fun { domain, .. } = &ups[0].bound.ty else {
            panic!(
                "the upper bound should stay a function, got {}",
                ups[0].bound.ty
            );
        };
        let Type::Infer(b_proxy) = domain.as_ref() else {
            panic!("the upper bound's domain should be a proxy, got {domain}");
        };
        assert_ne!(b_proxy.uid, b_var.uid);
        assert_eq!(b_proxy.level(solver), 0);
        let b_proxy_ty = Type::Infer(Rc::clone(b_proxy));
        assert!(
            b_var
                .bounds(solver)
                .upper()
                .iter()
                .any(|bd| bd.ty == b_proxy_ty),
            "`?b` should flow into its proxy"
        );
    }

    #[test]
    fn barrier_var_extrusion_carries_later_lower_bounds() {
        let solver = &mut Solver::new();
        // `B` at level 1 extrudes positively to `B'` at level 0, which the outer scope
        // checks against `Int ⇒ Int`. A lower bound `Int ⇒ Bool` that reaches `B` after
        // the extrusion flows out through `B'` as one reaching an extruded `InferVar`
        // flows into its proxy, so the check fails.
        let a = fresh_var(solver, 1);
        let barrier = crate::ccl::infer_var::test_barrier(
            solver,
            Rc::from(Vec::new()),
            vec![Bound::conc(fun(prim(BaseType::Int), a))],
            Vec::new(),
        );
        assert_eq!(barrier.level(solver), 1);
        let extruded = extrude(
            solver,
            &Type::Infer(Rc::clone(&barrier)),
            true,
            0,
            &mut ExtrudeCache::new(),
        );
        let mut cache = ConstrainCache::new();
        constrain_subtype(
            solver,
            &extruded,
            &fun(prim(BaseType::Int), prim(BaseType::Int)),
            &mut cache,
        )
        .expect("the extruded barrier variable takes the outer upper bound");
        constrain_subtype(
            solver,
            &fun(prim(BaseType::Int), prim(BaseType::Bool)),
            &Type::Infer(Rc::clone(&barrier)),
            &mut cache,
        )
        .expect("the original barrier variable takes the later lower bound");

        let failures = crate::ccl::infer::solver::barrier::solve_barrier_vars(solver);
        assert!(
            !failures.is_empty(),
            "`Int ⇒ Bool` reached `{barrier:?}` after its extrusion to `{extruded}` and \
             never met the upper bound `Int ⇒ Int`"
        );
    }

    #[test]
    fn barrier_var_negative_extrusion_carries_later_upper_bounds() {
        let solver = &mut Solver::new();
        // `B` at level 1 extrudes negatively to `B'` at level 0, which the outer scope
        // gives the lower bound `Int ⇒ Bool`. An upper bound `Int ⇒ Int` that reaches `B`
        // after the extrusion meets that lower bound through `B' <: ?v <: B`, as one
        // reaching an extruded `InferVar` meets its proxy's lower bounds, so the check
        // fails.
        //
        // `B`'s level comes from the upper bound `?b@1`. A level-1 variable among `B`'s
        // lowers would carry `Int ⇒ Int` into `B'` through its proxy instead, and `B'`'s
        // resolution `Int ⇒ (Int ∨ Bool)` would not coalesce, which the barrier check
        // skips rather than reports.
        let b = fresh_var(solver, 1);
        let barrier = crate::ccl::infer_var::test_barrier(
            solver,
            Rc::from(Vec::new()),
            Vec::new(),
            vec![BarrierUpper::unreported(Bound::conc(b))],
        );
        assert_eq!(barrier.level(solver), 1);
        let extruded = extrude(
            solver,
            &Type::Infer(Rc::clone(&barrier)),
            false,
            0,
            &mut ExtrudeCache::new(),
        );
        let mut cache = ConstrainCache::new();
        constrain_subtype(
            solver,
            &fun(prim(BaseType::Int), prim(BaseType::Bool)),
            &extruded,
            &mut cache,
        )
        .expect("the extruded barrier variable takes the outer lower bound");
        constrain_subtype(
            solver,
            &Type::Infer(Rc::clone(&barrier)),
            &fun(prim(BaseType::Int), prim(BaseType::Int)),
            &mut cache,
        )
        .expect("the original barrier variable takes the later upper bound");

        let failures = crate::ccl::infer::solver::barrier::solve_barrier_vars(solver);
        assert!(
            !failures.is_empty()
                && failures.iter().all(|f| matches!(
                    f,
                    crate::ccl::infer::solver::barrier::BarrierFailure::Upper { .. }
                )),
            "`Int ⇒ Int` reached `{barrier:?}` after its extrusion to `{extruded}` and \
             should fail against the lower bound `Int ⇒ Bool`, got {failures:?}"
        );
    }

    #[test]
    fn feed_extrudes_with_two_way_proxy() {
        let solver = &mut Solver::new();
        // Extruding feed(D, ?v@1) to level 0 must produce feed(D, ?proxy@0)
        // with the original linked to the proxy in BOTH directions — the
        // invariant value may neither lose writes (lower) nor reads (upper)
        // across the level boundary.
        let v1 = fresh_var(solver, 1);
        let h = feed_ty(Type::UIntRange(3), v1.clone());
        let out = extrude(solver, &h, true, 0, &mut ExtrudeCache::new());
        let Some((_, value, _)) = out.history_parts() else {
            panic!("extrude changed the constructor: {out}");
        };
        let Type::Infer(proxy) = value else {
            panic!("extruded value should be the proxy var, got {value}");
        };
        assert_eq!(proxy.level(solver), 0);
        let Type::Infer(orig) = &v1 else {
            unreachable!("fresh_var yields Type::Infer");
        };
        let bounds = orig.bounds(solver);
        let proxy_ty = Type::Infer(Rc::clone(proxy));
        assert!(
            bounds.upper().iter().any(|b| b.ty == proxy_ty),
            "original value var is missing the upper link to its proxy"
        );
        assert!(
            bounds.lower().iter().any(|b| b.ty == proxy_ty),
            "original value var is missing the lower link to its proxy"
        );
    }

    #[test]
    fn invariant_extrude_upgrades_a_one_way_polar_cache_hit() {
        let solver = &mut Solver::new();
        // The same variable appears in BOTH a polar position and an invariant
        // (`Feed` value) payload within one type. The structural walk extrudes
        // the polar occurrence first — minting a *one-way* proxy cached under
        // that polarity — then reaches the `Feed` value, whose
        // `extrude_invariant` hits the cache. The cached proxy must be upgraded
        // to link the original in BOTH directions; otherwise the invariant
        // payload silently loses one bound direction across the level boundary.
        let v1 = fresh_var(solver, 1);
        let Type::Infer(orig) = &v1 else {
            unreachable!("fresh_var yields Type::Infer");
        };
        // Tuple element 0 (covariant, polar) extrudes before element 1's `Feed`
        // value (invariant), so the one-way polar proxy lands in the cache
        // first and the `Feed` extrusion is the cache hit under test.
        let ty = Type::Tuple(vec![v1.clone(), feed_ty(Type::UIntRange(3), v1.clone())]);
        let out = extrude(solver, &ty, true, 0, &mut ExtrudeCache::new());
        let Type::Tuple(elems) = &out else {
            panic!("extrude changed the constructor: {out}");
        };
        let Type::Infer(polar_proxy) = &elems[0] else {
            panic!(
                "polar element should extrude to a proxy var, got {}",
                elems[0]
            );
        };
        let Some((_, value, _)) = elems[1].history_parts() else {
            panic!("second element should stay a Feed, got {}", elems[1]);
        };
        let Type::Infer(feed_proxy) = value else {
            panic!("feed value should extrude to a proxy var, got {value}");
        };
        // The invariant position must reuse the polar proxy — same original
        // variable — not mint a disconnected second one.
        assert!(
            Rc::ptr_eq(polar_proxy, feed_proxy),
            "invariant position minted a second proxy instead of reusing the polar one"
        );
        // Both bound directions must survive the cache hit.
        let proxy_ty = Type::Infer(Rc::clone(feed_proxy));
        let bounds = orig.bounds(solver);
        assert!(
            bounds.upper().iter().any(|b| b.ty == proxy_ty),
            "original is missing the upper (positive) link to its proxy"
        );
        assert!(
            bounds.lower().iter().any(|b| b.ty == proxy_ty),
            "original is missing the lower (negative) link after the cache hit"
        );
    }

    // --- Mutable places (`Type::History { kind: Overwrite }`) ---

    /// A mutable variable over `domain` holding `value`. Argument order is
    /// [`Type::mutable`]'s rather than the `Mut(value, domain)` rendering's, so the two
    /// spellings on one line never disagree.
    fn mut_ty(domain: Type, value: Type) -> Type {
        Type::mutable(domain, value)
    }

    // There is no deref arm to test: a mutable variable mention that denotes its value is
    // dereffed by the rule that emits it (`emit::emit_value_read`), so `Mut(V) <: V` is not
    // a subtyping fact. That `cnt + 1` yields `Int` rather than leaving a `Mut` on an
    // inference variable is pinned where it is decided,
    // `a_mut_var_read_yields_its_value_in_a_value_position` in `tests/it/type_check.rs`.

    #[test]
    fn mut_meets_mut_invariantly() {
        let solver = &mut Solver::new();
        // Mut(?v0,?d0) <: Mut(?v1,?d1) equates values AND domains (a borrow):
        // the callee's per-call domain resolves to the argument mutable variable's domain,
        // and the value is invariant (read + write). A value flowing into v1
        // reaches v0 through the two-way edge, so a conflicting read of v0 fails.
        let (v0, d0, v1, d1) = (
            fresh_var(solver, 0),
            fresh_var(solver, 0),
            fresh_var(solver, 0),
            fresh_var(solver, 0),
        );
        let mut cache = ConstrainCache::new();
        constrain_subtype(
            solver,
            &mut_ty(d0.clone(), v0.clone()),
            &mut_ty(d1.clone(), v1.clone()),
            &mut cache,
        )
        .unwrap();
        constrain_subtype(solver, &prim(BaseType::Int), &v1, &mut cache).unwrap();
        assert!(matches!(
            constrain_subtype(solver, &v0, &prim(BaseType::String), &mut cache),
            Err(ConstrainError::Mismatch { .. })
        ));
        // The domains equated too: a value pinned on d1 conflicts on d0.
        constrain_subtype(solver, &prim(BaseType::Bool), &d1, &mut cache).unwrap();
        assert!(matches!(
            constrain_subtype(solver, &d0, &prim(BaseType::String), &mut cache),
            Err(ConstrainError::Mismatch { .. })
        ));
    }

    #[test]
    fn a_value_does_not_satisfy_a_mut_demand() {
        let solver = &mut Solver::new();
        // `Int <: Mut(Int, D)` is **not** a subtyping fact, the mirror of
        // `Mut(V) <: V` not being one: a mutable variable is neither above nor below its
        // value, and a relation that coerces either way cannot tell a read from a
        // place. A position that means the value says so itself — `emit_apply`
        // passes a lent place as itself and reads every other argument,
        // and any other operand derefs at `emit::emit_value_read`.
        let m = mut_ty(prim(BaseType::Int), prim(BaseType::Int));
        let mut cache = ConstrainCache::new();
        assert!(matches!(
            constrain_subtype(solver, &prim(BaseType::Int), &m, &mut cache),
            Err(ConstrainError::Mismatch { .. })
        ));
    }

    #[test]
    fn a_definite_closure_failure_takes_precedence_over_an_unsupported_edge() {
        let first = Some(Origin::Node(crate::ccl::provenance::NodeId::fresh()));
        let second = Some(Origin::Node(crate::ccl::provenance::NodeId::fresh()));
        let mut cache = ConstrainCache::new();
        for mismatch in [false, true] {
            let mut deferred = DeferredNotCompiled::default();
            cache.note_failure_with(None, first);
            deferred
                .check(
                    Err(ConstrainError::NotCompiledYet("first".into())),
                    &mut cache,
                )
                .unwrap();
            if mismatch {
                cache.note_failure_with(None, second);
                let err = deferred.check(
                    Err(ConstrainError::Mismatch {
                        lhs: Box::new(prim(BaseType::Int)),
                        rhs: Box::new(prim(BaseType::Bool)),
                    }),
                    &mut cache,
                );
                assert!(matches!(err, Err(ConstrainError::Mismatch { .. })));
                assert_eq!(cache.take_failure().1, second);
            } else {
                cache.note_failure_with(None, second);
                deferred
                    .check(
                        Err(ConstrainError::NotCompiledYet("second".into())),
                        &mut cache,
                    )
                    .unwrap();
                assert!(
                    matches!(deferred.finish(&mut cache), Err(ConstrainError::NotCompiledYet(s)) if s == "first")
                );
                assert_eq!(cache.take_failure().1, first);
            }
        }
    }

    /// A value that is one type for every value of a binder, below a type that reads the binder,
    /// is not compiled yet. The message names a binder the program wrote and calls a binder the
    /// compiler minted the key.
    #[test]
    fn a_meet_over_a_codomain_binder_names_only_a_written_binder() {
        let solver = &mut Solver::new();
        for (binder, what) in [
            (
                Name::fresh("i"),
                "a value that is one type for every `i`, related to a type that reads `i`,",
            ),
            (
                Name::fresh("__k"),
                "a value that is one type for every key of the collection it is part of, \
                 related to a type that reads the key,",
            ),
        ] {
            let value = Type::fun(prim(BaseType::Int), fresh_var(solver, 0));
            let demand = Type::pi_in(
                solver,
                binder.clone(),
                prim(BaseType::Int),
                Type::refined_one(prim(BaseType::Int), gt_refinement(TypedExpr::var(binder))),
            );
            let err = constrain_subtype(solver, &value, &demand, &mut ConstrainCache::new())
                .expect_err("a meet over the binder");
            let ConstrainError::NotCompiledYet(got) = err else {
                panic!("expected not compiled yet, got {err:?}")
            };
            assert_eq!(got, what);
        }
    }

    /// Build a refinement whose predicate is the **bare** `__elem > <rhs>` —
    /// the element is the implicit `REFINEMENT_BINDER`, free in the predicate,
    /// exactly as real refinements are shaped (no element-binding lambda).
    fn gt_refinement(rhs: TypedExpr) -> Refinement {
        let pred = TypedExpr::binop(
            TypedExpr::var(Name::elem()),
            BinOpKind::Compare(CompareKind::Greater),
            rhs,
        );
        Refinement::born(Rc::new(pred))
    }

    fn coalesce(solver: &mut Solver, ty: &Type) -> Type {
        let c = compact_type(solver, ty);
        coalesce_compact(solver, &c).expect("coalesce")
    }

    /// The refinement predicate of a `Fun(Refinement(_, r), _)`, rendered.
    fn domain_predicate(ty: &Type) -> String {
        let Type::Fun { domain, .. } = ty else {
            panic!("expected fun, got {ty}");
        };
        let [r] = domain.refinements() else {
            panic!("expected a singly-refined domain, got {domain}");
        };
        crate::ccl::symbolic::symbolic(&r.predicate)
    }

    // renaming the codomain refinement's reference to the bound key.
    #[test]
    fn pi_correspondence_renames_codomain_refinement() {
        let solver = &mut Solver::new();
        // The codomain stands under the expected function's binder `x`, which it names
        // once the correspondence lands.
        let result = Type::Infer(InferVar::fresh_in(
            solver,
            0,
            &crate::ccl::infer_var::Telescope::empty().extended(Name::from("x")),
        ));
        let Type::Infer(result_var) = &result else {
            unreachable!()
        };

        // g : (k: Int) ⇒ ({i | i > k} ⇒ Int)
        let g_ty = Type::pi_in(
            solver,
            "k",
            prim(BaseType::Int),
            Type::fun(
                Type::refined_one(prim(BaseType::Int), gt_refinement(TypedExpr::var("k"))),
                prim(BaseType::Int),
            ),
        );
        // expected : (x: Int) ⇒ result
        let expected = Type::pi_in(solver, "x", prim(BaseType::Int), result.clone());

        let mut cache = ConstrainCache::new();
        constrain_subtype(solver, &g_ty, &expected, &mut cache).expect("constrain");

        // result coalesces to `{i | i > x} ⇒ Int` — k renamed to the expected
        // binder x by the derived correspondence.
        let res = coalesce(solver, &Type::Infer(Rc::clone(result_var)));
        assert_eq!(domain_predicate(&res), "__elem > x");
    }

    // at coalesce, yielding the fully-substituted predicate `i > 0`: the
    // dependent application `g(0)`.
    #[test]
    fn dependent_application_discharges_through_coalesce() {
        let solver = &mut Solver::new();
        // Under `x`, as in [`pi_correspondence_renames_codomain_refinement`].
        let result = Type::Infer(InferVar::fresh_in(
            solver,
            0,
            &crate::ccl::infer_var::Telescope::empty().extended(Name::from("x")),
        ));
        let Type::Infer(result_var) = &result else {
            unreachable!()
        };

        let g_ty = Type::pi_in(
            solver,
            "k",
            prim(BaseType::Int),
            Type::fun(
                Type::refined_one(prim(BaseType::Int), gt_refinement(TypedExpr::var("k"))),
                prim(BaseType::Int),
            ),
        );
        let expected = Type::pi_in(solver, "x", prim(BaseType::Int), result.clone());
        let mut cache = ConstrainCache::new();
        constrain_subtype(solver, &g_ty, &expected, &mut cache).expect("constrain");

        // The application term γ: its type is `result` under the discharge
        // [x ↦ 0] (what emit_apply mints).
        let gamma = fresh_var(solver, 0);
        let Type::Infer(gamma_var) = &gamma else {
            unreachable!()
        };
        let bound = Bound::with_subst(
            solver,
            Type::Infer(Rc::clone(result_var)),
            Subst::discharge("x", TypedExpr::lit(Lit::int(0))),
        );
        gamma_var.bounds_mut(solver).lower_mut().push(bound);

        let app_ty = coalesce(solver, &Type::Infer(Rc::clone(gamma_var)));
        // g(0) : {i | i > 0} ⇒ Int — both the correspondence rename and the
        // discharge fired, composed along the coalesce walk.
        assert_eq!(domain_predicate(&app_ty), "__elem > 0");
    }

    /// `g : (k: Int) ⇒ ({i | i > k} ⇒ Int)`, shared by the dependent-edge
    /// order tests below.
    fn dependent_g_ty(solver: &mut Solver) -> Type {
        Type::pi_in(
            solver,
            "k",
            prim(BaseType::Int),
            Type::fun(
                Type::refined_one(prim(BaseType::Int), gt_refinement(TypedExpr::var("k"))),
                prim(BaseType::Int),
            ),
        )
    }

    // application result flows into a consumer (a contravariant argument
    // slot) BEFORE the function's concrete codomain arrives (the function
    // was a parameter; its value reaches the apply site last). The consumer
    // edge is recorded across `result` while the discharge `[x ↦ 0]` is the
    // only morphism in hand; when `Cod` arrives later it must cross that
    // edge still wearing the discharge. The regression this guards:
    // holder-context-normalized storage (invert at record, re-invert at
    // closure) destroys the non-invertible discharge in the round trip,
    // leaving the consumer's copy with a free binder — `i > x` instead of
    // `i > 0`.
    #[test]
    fn dependent_discharge_survives_opaque_constraint_order() {
        let solver = &mut Solver::new();
        // The codomain stands under `x`, so it is minted where `x` is in scope.
        let result = Type::Infer(InferVar::fresh_in(
            solver,
            0,
            &crate::ccl::infer_var::Telescope::empty().extended(Name::from("x")),
        ));
        let Type::Infer(result_var) = &result else {
            unreachable!()
        };
        let expected = Type::pi_in(solver, "x", prim(BaseType::Int), result.clone());
        let mut cache = ConstrainCache::new();

        // g(0): the application's type is `result` under [x ↦ 0].
        let gamma = fresh_var(solver, 0);
        let Type::Infer(gamma_var) = &gamma else {
            unreachable!()
        };
        let bound = Bound::with_subst(
            solver,
            Type::Infer(Rc::clone(result_var)),
            Subst::discharge("x", TypedExpr::lit(Lit::int(0))),
        );
        gamma_var.bounds_mut(solver).lower_mut().push(bound);

        // The consumer edge first: g(0) flows into an argument slot.
        let consumer = fresh_var(solver, 0);
        let Type::Infer(consumer_var) = &consumer else {
            unreachable!()
        };
        constrain_subtype(solver, &gamma, &consumer, &mut cache).expect("g(0) <: consumer");

        // The function's concrete type arrives last (opaque order).
        {
            let g_ty = dependent_g_ty(solver);
            constrain_subtype(solver, &g_ty, &expected, &mut cache)
        }
        .expect("g <: expected");

        // Both materializations must show the discharged predicate.
        let app_ty = coalesce(solver, &Type::Infer(Rc::clone(gamma_var)));
        assert_eq!(domain_predicate(&app_ty), "__elem > 0", "result node");
        let consumer_ty = coalesce(solver, &Type::Infer(Rc::clone(consumer_var)));
        assert_eq!(
            domain_predicate(&consumer_ty),
            "__elem > 0",
            "consumer copy (crossed the upper edge)"
        );
    }

    // both flowing into one position: the constraint `Cod <: V` arrives
    // twice with *different* morphisms (`[k ↦ 0]`, `[k ↦ 1]`). A cache
    // keyed on the `(lhs, rhs)` pair alone conflates them and silently
    // swallows the second edge; V must receive both discharged copies.
    #[test]
    fn distinct_discharges_of_one_codomain_both_recorded() {
        let solver = &mut Solver::new();
        let g_ty = dependent_g_ty(solver);
        let mut cache = ConstrainCache::new();
        let v = fresh_var(solver, 0);
        let Type::Infer(vv) = &v else { unreachable!() };

        for lit in [0i64, 1] {
            // The codomain stands under `k`, so it is minted where `k` is in scope.
            let r = Type::Infer(InferVar::fresh_in(
                solver,
                0,
                &crate::ccl::infer_var::Telescope::empty().extended(Name::from("k")),
            ));
            let expected = Type::pi_in(solver, "k", prim(BaseType::Int), r.clone());
            constrain_subtype(solver, &g_ty, &expected, &mut cache).expect("g <: expected");
            let app = fresh_var(solver, 0);
            let Type::Infer(av) = &app else {
                unreachable!()
            };
            let bound = Bound::with_subst(
                solver,
                r.clone(),
                Subst::discharge("k", TypedExpr::lit(Lit::int(lit))),
            );
            av.bounds_mut(solver).lower_mut().push(bound);
            constrain_subtype(solver, &app, &v, &mut cache).expect("app <: V");
        }

        let lows = Rc::clone(vv.bounds(solver).lower());
        let rendered: Vec<String> = lows
            .iter()
            .map(|b| format!("{}", b.materialize(solver)))
            .collect();
        assert_eq!(
            lows.len(),
            2,
            "V must receive BOTH discharged copies, got: {rendered:?}"
        );
    }

    // their emit-time inference-var type slots, must bridge as one fiber
    // rather than hitting the distinct-discharge tripwire. A discharge
    // captures its argument expression at emit time; two syntactic
    // occurrences of the same argument (or one type reaching a variable
    // along two propagation paths) mint distinct `Infer` slots, so strict
    // structural `Subst` equality misses and only `eq_modulo_ty_slots`
    // recognizes the captures as the same written term.
    #[test]
    fn bridge_unifies_same_fiber_captures_with_distinct_ty_slots() {
        let solver = &mut Solver::new();
        // Non-var capture (`y + 1`) so neither side is rename-shaped; fresh
        // slot per capture, as emission would mint.
        let mut capture = || {
            let mut y = TypedExpr::var("y");
            y.ty = fresh_var(solver, 0);
            TypedExpr::binop(
                y,
                BinOpKind::Arithmetic(crate::ccl::ArithmeticKind::Add),
                TypedExpr::lit(Lit::int(1)),
            )
        };
        let lo = Subst::discharge("k", capture());
        let hi = Subst::discharge("k", capture());
        assert_ne!(lo, hi, "premise: strict equality misses (distinct slots)");

        let (tau_l, tau_u) = bridge_holder_gap(solver, &lo, &hi, None).expect("one fiber bridges");
        assert!(
            tau_l.is_id() && tau_u.is_id(),
            "same-written captures must bridge as the same fiber"
        );
    }

    // `Subst::eq_modulo_ty_slots` (backed by the codebase's type-blind
    // `eq_term_modulo_ty_slots`) — the comparison the bridge relies on:
    // insensitive to inferred slots (positive), but a genuine structural or
    // name difference must still distinguish (negatives — what keeps the
    // bridge from conflating genuinely different fibers).
    #[test]
    fn eq_modulo_ty_slots_ignores_slots_but_not_structure() {
        let solver = &mut Solver::new();
        let mut capture = |name: &str, lit: i64| {
            let mut v = TypedExpr::var(name);
            v.ty = fresh_var(solver, 0);
            Subst::discharge(
                "k",
                TypedExpr::binop(
                    v,
                    BinOpKind::Arithmetic(crate::ccl::ArithmeticKind::Add),
                    TypedExpr::lit(Lit::int(lit)),
                ),
            )
        };
        // Same written term, distinct slots: equal.
        assert!(capture("y", 1).eq_modulo_ty_slots(&capture("y", 1)));
        // Different literal: unequal.
        assert!(!capture("y", 1).eq_modulo_ty_slots(&capture("y", 2)));
        // Different variable name: unequal.
        assert!(!capture("y", 1).eq_modulo_ty_slots(&capture("z", 1)));
        // Binder slots are blind too: identical lambda captures whose param
        // slots differ compare equal.
        let mut lam = || {
            let mut l = TypedExpr::lambda("w", Occurrence::mint(), Type::Hole, TypedExpr::var("w"));
            if let TypedExprNode::Lambda { params, .. } = &mut l.node {
                params[0].ty = fresh_var(solver, 0);
            }
            Subst::discharge("k", l)
        };
        assert!(lam().eq_modulo_ty_slots(&lam()));
    }

    // ----- FunKind edge (`Data` and `Compute` are incomparable) -----------

    // --- Conditional-collection Sigma rules (subtyping: the Σ rule; consumption:
    //     consume) — see `design/type-inference.md`, "4.6 Data vs compute functions" ---

    /// The sum over `domains` — `Σ (𝐷 : [domains]). 𝐷 ⤇ Int`, what materializing a merged
    /// domain's type kind produces.
    fn conditional(domains: Vec<Type>) -> Type {
        Type::sum_over(TypeKind::Enumerated(domains), None, prim(BaseType::Int))
    }

    /// **A map's key bounds its domains, so the type kinds order by the bound.**
    /// `SubtypesOf` is the first type kind with a parameter, and this is what the parameter buys: a demand
    /// for a map keyed by `Int` is satisfied by one keyed by a *refined* `Int`, because
    /// every domain below the refinement is below `Int`. The converse is not a subtype —
    /// a domain below `Int` need not satisfy the refinement.
    ///
    /// Contrast [`conditional_is_subtype_by_candidate_subset`], where the kinds *list* their
    /// domains and
    /// containment is a pairing: here nothing is enumerated and the containment is one
    /// covariant edge on the bounds.
    #[test]
    fn a_map_orders_by_its_key_bound() {
        let solver = &mut Solver::new();
        let string = || prim(BaseType::String);
        let narrow = Type::map_of(refined(prim(BaseType::Int), 7), string());
        let wide = Type::map_of(prim(BaseType::Int), string());
        assert!(
            constrain_subtype(solver, &narrow, &wide, &mut ConstrainCache::new()).is_ok(),
            "a map keyed by a refined Int satisfies a demand for one keyed by Int"
        );
        assert!(
            constrain_subtype(solver, &wide, &narrow, &mut ConstrainCache::new()).is_err(),
            "and not conversely"
        );
    }

    /// **A map's key type is inferred from the domains that reach it.** Two boxed
    /// collections joined by a conditional are a sum over named candidates; passing that
    /// where a `Map(?k, V)` is demanded relates those candidates to `SubtypesOf(?k)`, and the
    /// containment is one edge per candidate — so both domains land below `?k` and the key
    /// is determined by what was joined rather than annotated.
    ///
    /// The candidate-pairing rule cannot do this: it pairs each candidate *invariantly*
    /// against one of the other kind's, so an unannotated key would have to equal both
    /// domains at once and nothing would flow into it.
    #[test]
    fn a_map_key_is_inferred_from_the_domains_that_reach_it() {
        let solver = &mut Solver::new();
        let key = fresh_var(solver, 0);
        let Type::Infer(kv) = key.clone() else {
            unreachable!("fresh_var is an inference variable")
        };
        let joined = conditional(vec![Type::UIntRange(2), Type::UIntRange(3)]);
        let demand = Type::map_of(key, prim(BaseType::Int));
        constrain_subtype(solver, &joined, &demand, &mut ConstrainCache::new())
            .expect("named domains lie below a bound nothing has fixed");
        let lows = Rc::clone(kv.bounds(solver).lower());
        let rendered: Vec<String> = lows
            .iter()
            .map(|b| format!("{}", b.materialize(solver)))
            .collect();
        assert_eq!(
            rendered,
            vec!["0..2".to_string(), "0..3".to_string()],
            "both joined domains lie below the key"
        );
    }

    /// **A key bound names no domains to pair.** So no set of candidates contains it however
    /// wide the bound is — the direction that would let a map be read as a conditional
    /// collection over an enumerable set of keys.
    #[test]
    fn a_map_kind_is_contained_in_no_candidate_set() {
        let solver = &mut Solver::new();
        let map = Type::map_of(prim(BaseType::Int), prim(BaseType::Int));
        let named = conditional(vec![Type::UIntRange(2)]);
        assert!(constrain_subtype(solver, &map, &named, &mut ConstrainCache::new()).is_err());
    }

    /// **Candidates lie below a kind that admits every one of them.** The premise is set
    /// containment, so it is asked once per candidate and `Type` — which admits all of them
    /// — is above every kind and below nothing narrower. A key bound is a kind like any
    /// other here: a `Map` lies below `Collection`, and `Collection` below no `Map`.
    #[test]
    fn candidates_lie_below_a_kind_that_admits_them() {
        let solver = &mut Solver::new();
        let sum = |kind| Type::sum_over(kind, None, prim(BaseType::Int));
        let ranges = sum(TypeKind::UIntRanges);
        let named = sum(TypeKind::Enumerated(vec![
            Type::UIntRange(2),
            Type::UIntRange(3),
        ]));
        let filtered = sum(TypeKind::Enumerated(vec![refined(Type::UIntRange(3), 7)]));
        let universe = sum(TypeKind::Type);
        let key_bound = Type::map_of(prim(BaseType::Int), prim(BaseType::Int));

        assert!(
            constrain_subtype(solver, &named, &ranges, &mut ConstrainCache::new()).is_ok(),
            "every candidate is a range"
        );
        assert!(
            constrain_subtype(solver, &filtered, &ranges, &mut ConstrainCache::new()).is_err(),
            "a refined range is not a range, so a filtered collection is not a `List`"
        );
        for k in [&named, &ranges, &universe, &key_bound] {
            assert!(
                constrain_subtype(solver, k, &universe, &mut ConstrainCache::new()).is_ok(),
                "{k} <: ⊤"
            );
        }
        for narrower in [&ranges, &key_bound] {
            assert!(
                constrain_subtype(solver, &universe, narrower, &mut ConstrainCache::new()).is_err(),
                "⊤ is below nothing narrower, and {narrower} is narrower"
            );
        }
    }

    /// **An unresolved candidate is not a rejection.** It has no shape to read a property
    /// off, so it takes the kinding edge and is answered wherever a type reaches it — which
    /// is what lets a generalized definition carry a `List` annotation whose source only its
    /// uses can supply (`test_kinding_constraint_survives_instantiation`).
    #[test]
    fn an_unresolved_candidate_takes_the_kinding_edge() {
        let solver = &mut Solver::new();
        let sum = |kind| Type::sum_over(kind, None, prim(BaseType::Int));
        let d = fresh_var(solver, 0);
        let Type::Infer(v) = d.clone() else {
            unreachable!("fresh_var is an inference variable")
        };
        constrain_subtype(
            solver,
            &sum(TypeKind::Enumerated(vec![d])),
            &sum(TypeKind::UIntRanges),
            &mut ConstrainCache::new(),
        )
        .expect("an unresolved candidate defers rather than rejecting");
        assert_eq!(
            v.bounds(solver).type_kinds,
            vec![TypeKind::UIntRanges],
            "the demand rides the candidate until it resolves"
        );
    }

    #[test]
    fn conditional_is_subtype_by_candidate_subset() {
        let solver = &mut Solver::new();
        // A conditional collection is a Sigma over candidate domains;
        // the kind premise is by-value subset — every lhs candidate domain
        // appears among the rhs candidates. The reverse (rhs has an extra
        // domain the lhs lacks) is not a subtype.
        let sub = conditional(vec![Type::UIntRange(2), Type::UIntRange(3)]);
        let sup = conditional(vec![
            Type::UIntRange(2),
            Type::UIntRange(3),
            Type::UIntRange(4),
        ]);
        assert!(constrain_subtype(solver, &sub, &sup, &mut ConstrainCache::new()).is_ok());
        assert!(constrain_subtype(solver, &sup, &sub, &mut ConstrainCache::new()).is_err());
    }

    #[test]
    fn conditional_consumed_as_fun() {
        let solver = &mut Solver::new();
        // A conditional collection reaching a consumer pins the consumer's kind
        // variable; a *fresh* domain var accumulates the witness (the `sum` /
        // comprehension case).
        let cond = conditional(vec![Type::UIntRange(2), Type::UIntRange(3)]);
        let consumer = {
            let fresh = fresh_var(solver, 0);
            Type::consumer_fun(
                solver,
                0,
                &crate::ccl::infer_var::Telescope::empty(),
                fresh,
                prim(BaseType::Int),
            )
        };
        assert!(constrain_subtype(solver, &cond, &consumer, &mut ConstrainCache::new()).is_ok());
        // A consumer demanding a *concrete narrower* domain fails: the concrete type
        // meets the witness at every candidate, and `0..3` is not `0..2` — the
        // conditional collection never silently narrows to a single domain.
        let narrow = Type::consumer_fun(
            solver,
            0,
            &crate::ccl::infer_var::Telescope::empty(),
            Type::UIntRange(2),
            prim(BaseType::Int),
        );
        assert!(constrain_subtype(solver, &cond, &narrow, &mut ConstrainCache::new()).is_err());
    }

    // --- `UIntRanges`-kind Sigma rules (List): consumption, subtyping ---

    /// **A kind naming no candidates is consumed by the same rule candidates are.** Naming
    /// the witness needs no candidates — that is what naming buys over presenting — so
    /// `List`'s `UIntRanges` and `Collection`'s `Type` reach a consumer through the factored
    /// arm with nothing to enumerate.
    ///
    /// Worth its own test because the failure is silent in the other direction: a rule
    /// written to read candidates first answers `None` for `UIntRanges` and falls through to
    /// a flat mismatch, so a `List(𝑇)` annotation stops being consumable and nothing else in
    /// the suite says why.
    #[test]
    fn a_kind_naming_no_candidates_pins_a_consumer() {
        let solver = &mut Solver::new();
        let int = prim(BaseType::Int);
        for kind in [TypeKind::UIntRanges, TypeKind::Type] {
            let collection = Type::sum_over(kind.clone(), None, int.clone());
            // A consumer with a fresh domain variable: the common case (`sum`, a
            // comprehension). Its domain accumulates the witness.
            let consumer = {
                let fresh = fresh_var(solver, 0);
                Type::consumer_fun(
                    solver,
                    0,
                    &crate::ccl::infer_var::Telescope::empty(),
                    fresh,
                    int.clone(),
                )
            };
            assert!(
                constrain_subtype(solver, &collection, &consumer, &mut ConstrainCache::new())
                    .is_ok(),
                "a {kind} collection must be consumable: {collection}"
            );
        }
    }

    /// The **cross-form** Σ edge: the unfactored sum `box` builds, below the
    /// factored sum a `List(𝑉)` annotation is. Both spellings of one type, so this is
    /// the ordinary Σ rule read on instantiated bodies — and it is the edge every
    /// `List`-annotated parameter depends on.
    #[test]
    fn a_boxed_collection_is_below_a_list_annotation() {
        let solver = &mut Solver::new();
        let int = prim(BaseType::Int);
        let boxed = Type::sum_over(
            TypeKind::Enumerated(vec![Type::UIntRange(2)]),
            None,
            int.clone(),
        );
        let list = Type::list_of(int);
        assert!(
            constrain_subtype(solver, &boxed, &list, &mut ConstrainCache::new()).is_ok(),
            "box(xs) must reach List(V) by the Σ rule"
        );
    }

    // ----- FunKind edge (the `Compute <: Data` rejection) -----------

    fn data_fun(d: Type, c: Type) -> Type {
        Type::data_fun(d, c)
    }

    #[test]
    fn kind_data_where_compute_is_rejected() {
        let solver = &mut Solver::new();
        // `Data ⋠ Compute`: there is no upcast from a collection to a
        // compute function. A collection's domain is invariant — it *is* the data — so
        // re-viewing it as a compute function, whose domain is contravariant, is not a
        // weakening of the same claim but a different one.
        // `0..3 ⤇ Int ⊀ 0..3 ⇒ Int`.
        let mut cache = ConstrainCache::new();
        assert!(matches!(
            constrain_subtype(
                solver,
                &data_fun(Type::UIntRange(3), prim(BaseType::Int)),
                &fun(Type::UIntRange(3), prim(BaseType::Int)),
                &mut cache,
            ),
            Err(ConstrainError::KindMismatch { .. })
        ));
    }

    #[test]
    fn kind_compute_where_data_is_rejected() {
        let solver = &mut Solver::new();
        // `Compute ⋠ Data`: a compute function supplied where a collection is demanded is
        // the rejection (the silent-row-loss guard). `0..3 ⇒ Int ⊀ 0..3 ⤇ Int`.
        let mut cache = ConstrainCache::new();
        assert!(matches!(
            constrain_subtype(
                solver,
                &fun(Type::UIntRange(3), prim(BaseType::Int)),
                &data_fun(Type::UIntRange(3), prim(BaseType::Int)),
                &mut cache,
            ),
            Err(ConstrainError::KindMismatch { .. })
        ));
    }

    /// A function over a fixed domain and codomain, so a test varies only the
    /// kind — which is the only thing `constrain_fun_kind` reads.
    fn fun_at(fun_kind: FunKind) -> Type {
        Type::Fun {
            binder: FunBinder::None,
            fun_kind,
            domain: Box::new(Type::UIntRange(3)),
            codomain: Box::new(prim(BaseType::Int)),
            capabilities: Capabilities::none(),
        }
    }

    #[test]
    fn a_var_var_kind_edge_makes_each_side_read_the_other_s_pin() {
        let solver = &mut Solver::new();
        // The edge relates the two kinds, so a pin either side carries is a pin
        // both read — whichever side it was recorded on.
        let (a, b) = (
            FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty()),
            FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty()),
        );
        let mut cache = ConstrainCache::new();
        // Pin `a` to compute, leaving `b` unpinned.
        constrain_subtype(
            solver,
            &fun_at(FunKind::Var(Rc::clone(&a))),
            &fun_at(FunKind::Compute),
            &mut cache,
        )
        .expect("a var meeting Compute records the pin");
        assert_eq!(a.resolved_in(solver), KindPin::Compute);
        assert_eq!(b.resolved_in(solver), KindPin::Unpinned);

        constrain_subtype(
            solver,
            &fun_at(FunKind::Var(Rc::clone(&b))),
            &fun_at(FunKind::Var(Rc::clone(&a))),
            &mut cache,
        )
        .expect("a var-var kind edge is never a rejection");
        assert_eq!(
            b.resolved_in(solver),
            KindPin::Compute,
            "the unpinned side reads the other's pin"
        );
        assert_eq!(
            a.resolved_in(solver),
            KindPin::Compute,
            "and the pinned side is unchanged"
        );
    }

    /// A pin arriving **after** the edge crosses it, which is what makes the arm
    /// order-independent: the join is folded at the read, so it sees every pin the
    /// component ever acquired rather than the ones present when the edge landed.
    #[test]
    fn a_pin_arriving_after_a_var_var_kind_edge_still_crosses_it() {
        let solver = &mut Solver::new();
        let (a, b) = (
            FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty()),
            FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty()),
        );
        // The edge first, both sides unpinned — nothing to carry.
        constrain_subtype(
            solver,
            &fun_at(FunKind::Var(Rc::clone(&a))),
            &fun_at(FunKind::Var(Rc::clone(&b))),
            &mut ConstrainCache::new(),
        )
        .expect("a var-var kind edge is never a rejection");
        assert_eq!(a.resolved_in(solver), KindPin::Unpinned);
        assert_eq!(b.resolved_in(solver), KindPin::Unpinned);

        // Then a concrete kind reaches `a` only.
        constrain_subtype(
            solver,
            &fun_at(FunKind::Var(Rc::clone(&a))),
            &fun_at(FunKind::Data(None)),
            &mut ConstrainCache::new(),
        )
        .expect("a var meeting Data records the pin");
        // `Data(None)` is a *plain* collection, one of the three concrete kinds — the pin
        // records which, not merely that it is not a compute function.
        assert_eq!(a.resolved_in(solver), KindPin::Plain);
        assert_eq!(
            b.resolved_in(solver),
            KindPin::Plain,
            "the far side of the edge reads a pin that arrived after it"
        );
    }

    /// The relation is transitive at the read, because the join folds the whole
    /// component and not just one edge's far end.
    #[test]
    fn a_pin_crosses_a_chain_of_var_var_kind_edges() {
        let solver = &mut Solver::new();
        let (a, b, c) = (
            FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty()),
            FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty()),
            FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty()),
        );
        for (x, y) in [(&a, &b), (&b, &c)] {
            constrain_subtype(
                solver,
                &fun_at(FunKind::Var(Rc::clone(x))),
                &fun_at(FunKind::Var(Rc::clone(y))),
                &mut ConstrainCache::new(),
            )
            .expect("a var-var kind edge is never a rejection");
        }
        constrain_subtype(
            solver,
            &fun_at(FunKind::Var(Rc::clone(&a))),
            &fun_at(FunKind::Data(None)),
            &mut ConstrainCache::new(),
        )
        .unwrap();
        assert_eq!(
            c.resolved_in(solver),
            KindPin::Plain,
            "two edges away, and still one answer"
        );
        assert_eq!(b.resolved_in(solver), KindPin::Plain);
        assert_eq!(a.resolved_in(solver), KindPin::Plain);
    }

    /// **A plain collection and a sum do not merge.** Neither is below the other, so one
    /// function required to be both holds two fun kinds at once — the same contradiction a
    /// compute function meeting a collection is, and read at the same place.
    #[test]
    fn a_plain_collection_and_a_sum_do_not_merge() {
        let solver = &mut Solver::new();
        let v = FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty());
        let mut cache = ConstrainCache::new();
        constrain_subtype(
            solver,
            &fun_at(FunKind::Data(None)),
            &fun_at(FunKind::Var(Rc::clone(&v))),
            &mut cache,
        )
        .expect("a plain collection pins the var plain");
        assert_eq!(v.resolved_in(solver), KindPin::Plain);

        let sum = Type::sum_over(
            TypeKind::Enumerated(vec![Type::UIntRange(3)]),
            None,
            prim(BaseType::Int),
        );
        let _ = constrain_subtype(
            solver,
            &sum,
            &fun_at(FunKind::Var(Rc::clone(&v))),
            &mut cache,
        );
        assert_eq!(
            v.resolved_in(solver),
            KindPin::Conflict,
            "a sum reaching a variable already pinned to a plain collection is the conflict"
        );
    }

    /// Pinning either end of a related pair to a different point is the conflict,
    /// read from every member — the pins are joined, never arbitrated.
    #[test]
    fn a_var_var_kind_edge_between_disagreeing_pins_conflicts_from_either_end() {
        let solver = &mut Solver::new();
        // The pin crosses the edge, so the *second* concrete kind meets a component that
        // already holds the first — and a concrete kind settles the variable it meets, so
        // the contradiction is reported at that edge rather than carried to coalesce.
        let (a, b) = (
            FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty()),
            FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty()),
        );
        constrain_subtype(
            solver,
            &fun_at(FunKind::Var(Rc::clone(&a))),
            &fun_at(FunKind::Var(Rc::clone(&b))),
            &mut ConstrainCache::new(),
        )
        .expect("a var-var kind edge is never a rejection");
        constrain_subtype(
            solver,
            &fun_at(FunKind::Var(Rc::clone(&a))),
            &fun_at(FunKind::Compute),
            &mut ConstrainCache::new(),
        )
        .expect("nothing else has reached the component yet");
        assert!(
            matches!(
                constrain_subtype(
                    solver,
                    &fun_at(FunKind::Var(Rc::clone(&b))),
                    &fun_at(FunKind::Data(None)),
                    &mut ConstrainCache::new(),
                ),
                Err(ConstrainError::KindMismatch { .. })
            ),
            "a collection demanded of a component pinned compute, read from the far end"
        );
        assert_eq!(a.resolved_in(solver), KindPin::Conflict);
        assert_eq!(b.resolved_in(solver), KindPin::Conflict);
    }

    #[test]
    fn a_var_var_kind_edge_between_disagreeing_pins_is_a_conflict() {
        let solver = &mut Solver::new();
        // Absorption, not arbitration: holding both points is `Conflict`, exactly as on a
        // concrete edge — and it is the edge that *completes* the conflict that reports it,
        // whichever kind of edge that is. A variable between the two ends hides nothing:
        // `resolved` folds the whole component.
        let fun_over = fun_at;
        let (a, b) = (
            FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty()),
            FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty()),
        );
        let mut cache = ConstrainCache::new();
        constrain_subtype(
            solver,
            &fun_over(FunKind::Var(Rc::clone(&a))),
            &fun_over(FunKind::Compute),
            &mut cache,
        )
        .unwrap();
        constrain_subtype(
            solver,
            &fun_over(FunKind::Var(Rc::clone(&b))),
            &fun_over(FunKind::Data(None)),
            &mut cache,
        )
        .unwrap();
        assert!(
            matches!(
                constrain_subtype(
                    solver,
                    &fun_over(FunKind::Var(Rc::clone(&a))),
                    &fun_over(FunKind::Var(Rc::clone(&b))),
                    &mut cache,
                ),
                Err(ConstrainError::KindMismatch { .. })
            ),
            "relating a compute-pinned kind to a data-pinned one is the same rejection a \
             concrete pair is"
        );
        assert_eq!(a.resolved_in(solver), KindPin::Conflict);
        assert_eq!(b.resolved_in(solver), KindPin::Conflict);
    }

    #[test]
    fn kind_var_demanded_as_data_is_pinned_data() {
        let solver = &mut Solver::new();
        // A kind var meeting `Data` is *pinned* to it, never an eager rejection,
        // and resolves at coalesce. A compute function meeting the same var would
        // pin it the other way, and holding both points is `KindPin::Conflict`.
        let v = FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty());
        let var_fun = Type::Fun {
            binder: FunBinder::None,
            fun_kind: FunKind::Var(Rc::clone(&v)),
            domain: Box::new(Type::UIntRange(3)),
            codomain: Box::new(prim(BaseType::Int)),
            capabilities: Capabilities::none(),
        };
        let mut cache = ConstrainCache::new();
        constrain_subtype(
            solver,
            &var_fun,
            &data_fun(Type::UIntRange(3), prim(BaseType::Int)),
            &mut cache,
        )
        .expect("a var meeting Data records the pin, never an eager rejection");
        assert_eq!(
            v.resolved_in(solver),
            KindPin::Plain,
            "pinned to a plain collection, and no compute function met this var"
        );
    }
}
