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

use crate::ccl::capabilities::{
    Capabilities, CapabilityFlow, CapabilityPremise, Filter, KeyTransport, LocatedCapability,
};
use crate::ccl::infer::solver::Solver;
use crate::ccl::nominal::{Variance, sides};
use std::borrow::Cow;
use std::collections::HashMap;
use std::rc::Rc;

use crate::ccl::Duplicate;
use crate::ccl::ccl_utils::normal_refinement_in;
use crate::ccl::infer_var::{GuardedBound, Origin};
use crate::ccl::subst::{RefinementScope, Subst};
use crate::ccl::ty::{FunBinder, FunKind, KindPin, TypeKind};
use crate::ccl::{
    BarrierUpper, BaseType, Bound, HistoryKind, InferVar, Level, Name, Refinement, RefinementSet,
    Type,
};

use super::barrier::EdgeReport;
use super::held::HeldKind;
use super::smt::{Entailment, ScopeEnv, Undecided};
use super::traits::{
    Trait, link_barrier_watches, link_watches, notify_barrier_lower, notify_lower, notify_upper,
};
use super::transport::{Side, Transport, transport, transport_fun_kind};
#[cfg(test)]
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
    /// Surviving proofs at different operand types disagree on a requested member.
    AmbiguousAssociation {
        trait_: Trait,
        member: super::traits::Assoc,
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

/// An open comparison could still be refuted by a later bound.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Probe {
    Proved,
    Open,
}

/// An inequality waiting for evidence from this definition. A lower
/// contribution leaving a scope waits under the crossed binders. An
/// ambiguous proof waits on the original inequality alone.
struct PendingBound {
    relation: crate::ccl::ty::SubtypeRequirement,
    /// The same diagnostic the emitting rule would give an immediate failure.
    report: Option<Rc<EdgeReport>>,
    /// Types already known to be keys of this collection. A formal
    /// input of an ascribed function may settle to one of them.
    key_types: Vec<Type>,
    scope: Option<super::smt::BinderScope>,
    scoped_binders: Vec<Name>,
    witnesses: (
        crate::ccl::ty::WitnessContext,
        crate::ccl::ty::WitnessContext,
    ),
    value_on_right: bool,
    in_data_domains: bool,
}

impl PendingBound {
    /// The lower side crosses its binders from the inside out. A value
    /// that reaches the input supplies evidence. Its uses supply none.
    /// When nothing reaches it at the fixed point, take the ordinary join.
    fn resolved_lower(&self, solver: &mut Solver, close_empty: bool) -> Option<Subst> {
        let context = self.relation.context.as_ref()?;
        let mut exit = Subst::id();
        for (name, domain) in context.binders.iter().rev() {
            let current = crate::ccl::infer::solve::value_type(solver, domain);
            if current.is_none() && !close_empty {
                return None;
            }
            let part = binder_exit(solver, name.clone(), current.as_ref());
            exit = Subst::then(solver, &exit, &part);
        }
        let lower = &context.lower;
        if !lower.has_lets() || exit.unkeyed_joined_binders().next().is_none() {
            return Some(Subst::then(solver, lower, &exit));
        }
        // Joining over an input can erase a local definition that reads
        // it. First use any singleton the definition has since acquired.
        // For example, the value of y = f(v) may now be exactly v + 1
        // even when f itself has no single value. Leave inner lets first.
        let mut frame = lower.without_lets().into_owned();
        for (name, def) in lower
            .lets_read_by(lower.let_binders().cloned())
            .into_iter()
            .rev()
        {
            let current = crate::ccl::infer::solve::value_type(solver, &def.ty);
            let part = current
                .as_ref()
                .and_then(|ty| singleton_exit(&name, ty))
                .unwrap_or_else(|| Subst::let_exit(name, def));
            frame = Subst::then(solver, &frame, &part);
        }
        Some(Subst::then(solver, &frame, &exit))
    }
}

type Comparison<'a> = (&'a Type, &'a Subst, &'a Type, &'a Subst);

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
pub struct ConstrainCache<'proof> {
    edges: HashMap<(Type, Type), Vec<(Subst, Subst)>>,
    /// Values joined on leaving the current scope or comparison, innermost last.
    /// A bound that crosses one of these binders on its way to an outer variable holds at
    /// every value of it.
    pub(in crate::ccl::infer) scoped_binders: Vec<Name>,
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
    /// Whether a `Fun`/`Fun` edge relates the two sides' capabilities. A specialization pin does
    /// not: uses that differ only in what they cause share one clone, and relating their
    /// capabilities through it would give each the others' ([`Self::without_capabilities`]).
    relates_capabilities: bool,
    /// Whether a lower bound arriving at a variable is checked against its guarded bounds. A
    /// pin's is not ([`Self::without_guarded_checks`]).
    checks_guarded: bool,
    /// A read of a generalized graph proves each leaf judgment from its
    /// retained premises instead of recording new constraints.
    proof: Option<&'proof dyn PremiseProof>,
    /// Present only while testing an alternative without recording its consequences.
    probing: Option<Probe>,
    /// Only an emission walk has a boundary at which to discharge or generalize a premise.
    pending: Option<Vec<PendingBound>>,
    /// Comparisons appended since the last call to `at` belong to the current rule.
    pending_start: usize,
}

pub(super) trait PremiseProof {
    fn comparison(
        &self,
        solver: &mut Solver,
        lower: &Type,
        upper: &Type,
        scope: &dyn ScopeEnv,
    ) -> bool;
    fn capability(&self, premise: &CapabilityPremise) -> bool;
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

    /// A live variable can acquire a bound from either side. Both types must use
    /// the same binder coordinates when the comparison records it.
    fn opens_live_pair(self, left: &Type, right: &Type) -> bool {
        self.opens_unconditionally()
            || super::held::has_solver_handles(left)
            || super::held::has_solver_handles(right)
    }
}

impl<'proof> ConstrainCache<'proof> {
    #[allow(clippy::new_without_default)]
    pub fn new() -> Self {
        Self::for_derivation(Derivation::LiveSolve)
    }

    /// The cache for one of the re-derivations — see [`Derivation`] for what
    /// each one changes.
    pub fn for_derivation(derivation: Derivation) -> Self {
        Self {
            edges: HashMap::new(),
            scoped_binders: Vec::new(),
            derivation,
            lctx: crate::ccl::ty::WitnessContext::default(),
            rctx: crate::ccl::ty::WitnessContext::default(),
            origins: (None, None),
            value_on_right: false,
            in_data_domains: false,
            failure: None,
            unreported: Vec::new(),
            relates_capabilities: true,
            checks_guarded: true,
            proof: None,
            probing: None,
            pending: None,
            pending_start: 0,
        }
    }

    pub(in crate::ccl::infer) fn for_emission() -> Self {
        Self {
            pending: Some(Vec::new()),
            ..Self::new()
        }
    }

    pub(in crate::ccl::infer) fn pending_bounds(&self) -> usize {
        self.pending.as_ref().map_or(0, Vec::len)
    }

    pub(in crate::ccl::infer) fn discard_bounds_since(&mut self, start: usize) {
        self.pending.as_mut().expect("emission").truncate(start);
    }

    pub(in crate::ccl::infer) fn assume_key(&mut self, app: &crate::ccl::ty::FamilyApp) {
        if let Some(pending) = &mut self.pending {
            pending.retain_mut(|bound| {
                let Some(key) = bound.relation.key_type_for(app) else {
                    return true;
                };
                if crate::ccl::ty::cmp_type_for_term(&bound.relation.lower, key).is_eq() {
                    return false;
                }
                if matches!(bound.relation.lower, Type::Infer(_)) {
                    bound.key_types.push(key.clone());
                }
                true
            });
        }
    }

    /// A declaration returning an element already requires the caller to
    /// supply its key. Read the definition's result with its own binder,
    /// since an ascription can introduce different names for the inputs.
    /// Inferred inputs wait for the same check after scheme projection.
    pub(in crate::ccl::infer) fn check_result_keys(&mut self, solver: &mut Solver, ty: &Type) {
        let Some(pending) = &mut self.pending else {
            return;
        };
        if !pending.iter().any(|bound| matches!(&bound.relation.upper, Type::CollectionProjection(p)
            if p.part == crate::ccl::ty::CollectionPart::Keys && matches!(p.term.ty, Type::Param(_))))
        {
            return;
        }
        let Type::Fun {
            binder,
            domain,
            codomain,
            ..
        } = ty.former()
        else {
            return;
        };
        let Some(result) = crate::ccl::infer::solve::value_type(solver, codomain) else {
            return;
        };
        let result = crate::ccl::subst::open_at_binder_in(
            solver,
            &crate::ccl::subst::named_binder(binder),
            domain,
            &result,
            crate::ccl::Ids::Kept,
        );
        for app in result.lookups() {
            if let Some((c, _)) = app.lookup_arguments()
                && matches!(&c.node, crate::ccl::TypedExprNode::Var(n) if binder.binds(n))
            {
                self.assume_key(app);
            }
        }
    }

    fn defer(
        &mut self,
        solver: &mut Solver,
        (lhs, sl, rhs, sr): Comparison<'_>,
        scope: &dyn ScopeEnv,
    ) -> Result<(), ConstrainError> {
        self.defer_over(solver, (lhs, sl, rhs, sr), scope, Vec::new())
    }

    fn defer_over(
        &mut self,
        solver: &mut Solver,
        (lhs, sl, rhs, sr): Comparison<'_>,
        scope: &dyn ScopeEnv,
        binders: Vec<(Name, Type)>,
    ) -> Result<(), ConstrainError> {
        let Some(pending) = &mut self.pending else {
            // A one-shot check has no owner for an outstanding obligation.
            return Err(mismatch(solver, lhs, rhs, sl, sr));
        };
        use crate::ccl::ty::{SubtypeContext, SubtypeRequirement};
        let mut relation = SubtypeRequirement::new(lhs.clone(), rhs.clone()).at(self.origins);
        let crosses_binders = !binders.is_empty();
        if !sl.is_id() || !sr.is_id() || crosses_binders {
            relation.context = Some(Box::new(SubtypeContext {
                lexical: Vec::new(),
                binders,
                lower: sl.clone(),
                upper: sr.clone(),
                guard: None,
            }));
        }
        let scope = (!scope.is_skip_smt()).then(|| {
            let mut saved = super::smt::BinderScope::default();
            saved.extend_facts(scope.facts());
            // Closing a delayed lower against a later upper can read a
            // parameter absent from both original endpoints. Keep its
            // declared domain, never a partial reading of its inputs.
            if crosses_binders {
                for name in &self.scoped_binders {
                    if let Some(ty) = scope.comparison_domain(solver, name) {
                        saved.push(name, ty);
                    }
                }
            }
            for (ty, frame) in [(lhs, sl), (rhs, sr)] {
                for name in frame.names_after(crate::ccl::subst::type_free_vars(ty)) {
                    if let Some(ty) = scope.binder_type(solver, &name) {
                        saved.push(&name, ty);
                    }
                }
            }
            saved
        });
        pending.push(PendingBound {
            relation,
            report: None,
            key_types: Vec::new(),
            scope,
            scoped_binders: self.scoped_binders.clone(),
            witnesses: (self.lctx.clone(), self.rctx.clone()),
            value_on_right: self.value_on_right,
            in_data_domains: self.in_data_domains,
        });
        Ok(())
    }

    fn retry_bound(
        &mut self,
        solver: &mut Solver,
        bound: &PendingBound,
        relation: &crate::ccl::ty::SubtypeRequirement,
        final_check: bool,
    ) -> Result<(), (ConstrainError, Option<Rc<EdgeReport>>)> {
        let mut retry = if final_check {
            Self::new()
        } else {
            Self::for_emission()
        };
        retry.origins = bound.relation.origins;
        retry.scoped_binders.clone_from(&bound.scoped_binders);
        (retry.lctx, retry.rctx) = bound.witnesses.clone();
        retry.value_on_right = bound.value_on_right;
        retry.in_data_domains = bound.in_data_domains;
        let scope: &dyn ScopeEnv = match &bound.scope {
            Some(saved) => saved,
            None => &SkipSmtScope,
        };
        std::mem::swap(&mut self.edges, &mut retry.edges);
        let result = constrain_subtype_premise(solver, relation, &mut retry, scope);
        std::mem::swap(&mut self.edges, &mut retry.edges);
        if let Some(report) = &bound.report {
            retry.stamp_recorded(solver, report);
        }
        self.unreported.append(&mut retry.unreported);
        if result.is_err() {
            self.failure = retry.failure.or(Some(bound.relation.origins));
        } else if let Some(mut waiting) = retry.pending {
            if !bound.key_types.is_empty() {
                for next in &mut waiting {
                    if next.relation.upper == bound.relation.upper {
                        next.key_types.clone_from(&bound.key_types);
                    }
                }
            }
            self.pending
                .as_mut()
                .expect("emission")
                .append(&mut waiting);
        }
        result.map_err(|e| (e, bound.report.clone()))
    }

    /// Close all the comparisons of this definition together. A forced
    /// comparison can add bounds that disambiguate another, in either order.
    /// Never use a choice of proof to invent a constraint on the caller.
    pub(in crate::ccl::infer) fn settle_bounds(
        &mut self,
        solver: &mut Solver,
        start: usize,
        generalize: Option<Level>,
    ) -> Result<Vec<crate::ccl::ty::SubtypeRequirement>, (ConstrainError, Option<Rc<EdgeReport>>)>
    {
        use super::held::{Held, HoldsSolverState, rewrite_type_payloads, visit_handles};

        let mut joins = Vec::new();
        let mut close_empty = false;
        while self.pending_bounds() > start || !joins.is_empty() {
            let before = (solver.capability_revision(), solver.level_revision());
            for bound in self.pending.as_mut().expect("emission").split_off(start) {
                if bound
                    .relation
                    .context
                    .as_ref()
                    .is_some_and(|ctx| !ctx.binders.is_empty())
                {
                    joins.push((bound, None::<Subst>));
                } else if let Err(error) = self.retry_bound(solver, &bound, &bound.relation, false)
                {
                    self.discard_bounds_since(start);
                    return Err(error);
                }
            }
            // A new contribution can widen a singleton domain. Offer the
            // result at the new domain too, until every exit is stable.
            let mut changed = false;
            for (bound, previous) in &mut joins {
                let Some(exit) = bound.resolved_lower(solver, close_empty) else {
                    continue;
                };
                if previous
                    .as_ref()
                    .is_some_and(|old| old.eq_modulo_ty_slots(&exit))
                {
                    continue;
                }
                let mut relation = bound.relation.clone();
                let context = relation.context.as_mut().expect("a join binds its inputs");
                // A singleton can expose an earlier input. For example,
                // substituting y = v + 1 moves the comparison from y's
                // domain to v's, even if the caller never named v.
                context.binders = exit
                    .names_after(context.binders.iter().map(|(n, _)| n.clone()))
                    .into_iter()
                    .filter(|n| !bound.scoped_binders.contains(n))
                    .filter_map(|n| Some((n.clone(), solver.binder_domains.get(&n)?.clone())))
                    .collect();
                context.lower = exit.clone();
                *previous = Some(exit);
                changed = true;
                if let Err(error) = self.retry_bound(solver, bound, &relation, false) {
                    self.discard_bounds_since(start);
                    return Err(error);
                }
            }
            if !changed && before == (solver.capability_revision(), solver.level_revision()) {
                if joins.iter().all(|(_, exit)| exit.is_some()) {
                    break;
                }
                close_empty = true;
            }
        }
        let mut premises = Vec::new();
        for mut bound in self.pending.as_mut().expect("emission").split_off(start) {
            let mut quantified = false;
            bound.relation.walk_held(&mut visit_handles(1, |h| {
                if let Held::Infer(v) = h {
                    quantified |= generalize.is_some_and(|level| v.level(solver) > level);
                }
            }));
            if quantified {
                // The caller will supply the function at this bound. Its effects
                // reach the call then, just as for a call through an inference
                // variable. A split port already has its written contract.
                if let Type::Fun { capabilities, .. } = &bound.relation.upper
                    && let crate::ccl::capabilities::Repr::Var(input) = capabilities.repr()
                    && generalize.is_some_and(|level| input.level(solver) > level)
                {
                    input.set_open_input(solver, true);
                }
                premises.push(bound.relation);
                continue;
            }
            // A complete signature or a specialization can have several proofs
            // even after the caller has supplied its value. Check that value
            // without writing any candidate's domain back onto its variable.
            let mut read = |v: &Rc<InferVar>| {
                crate::ccl::infer::solve::value_type(solver, &Type::Infer(Rc::clone(v)))
                    .filter(|ty| !ty.holds_type(&Type::is_unresolved))
            };
            rewrite_type_payloads(&mut bound.relation, |ty| match ty {
                Type::Infer(v) => read(v),
                _ => None,
            });
            if !bound
                .key_types
                .iter()
                .any(|key| crate::ccl::ty::cmp_type_for_term(&bound.relation.lower, key).is_eq())
            {
                self.retry_bound(solver, &bound, &bound.relation, true)?;
            }
        }
        Ok(premises)
    }

    /// Read an alternative in the same binder context. The live cycle cache also
    /// holds unrelated earlier judgments. Only a nested probe needs its parent's
    /// visited edges, to break a cycle through the same alternatives.
    fn probe(
        &self,
        solver: &mut Solver,
        check: impl FnOnce(&mut Solver, &mut Self) -> Result<(), ConstrainError>,
    ) -> Result<Probe, ConstrainError> {
        let mut probe = Self::for_derivation(self.derivation).without_capabilities();
        probe.probing = Some(Probe::Proved);
        probe.scoped_binders.clone_from(&self.scoped_binders);
        probe.lctx.clone_from(&self.lctx);
        probe.rctx.clone_from(&self.rctx);
        probe.in_data_domains = self.in_data_domains;
        probe.value_on_right = self.value_on_right;
        probe.origins = self.origins;
        if self.probing.is_some() {
            probe.edges.clone_from(&self.edges);
        }
        #[cfg(debug_assertions)]
        let before = (solver.capability_revision(), solver.level_revision());
        let result = solver.read(|solver| check(solver, &mut probe));
        #[cfg(debug_assertions)]
        debug_assert_eq!(
            before,
            (solver.capability_revision(), solver.level_revision()),
            "a bound probe records no constraints"
        );
        result.map(|()| probe.probing.expect("still probing"))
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
        self.pending_start = self.pending_bounds();
        self
    }

    /// Whether this edge has a check that can fail after the typing rule returns.
    pub fn holds_unreported(&self) -> bool {
        !self.unreported.is_empty() || self.pending_bounds() > self.pending_start
    }

    /// Retain the rule's diagnostic on both barrier bounds and pending comparisons.
    pub fn report_recorded(&mut self, solver: &mut Solver, report: impl FnOnce() -> EdgeReport) {
        if self.holds_unreported() {
            self.stamp_recorded(solver, &Rc::new(report()));
        }
    }

    fn stamp_recorded(&mut self, solver: &mut Solver, report: &Rc<EdgeReport>) {
        if let Some(pending) = &mut self.pending {
            for bound in pending.iter_mut().skip(self.pending_start) {
                bound.report = Some(Rc::clone(report));
            }
            self.pending_start = pending.len();
        }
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

    fn with_scoped_binders<R>(
        &mut self,
        binders: impl IntoIterator<Item = Name>,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        let entered = self.scoped_binders.len();
        self.scoped_binders.extend(binders);
        let result = f(self);
        self.scoped_binders.truncate(entered);
        result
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

    fn revisited(&mut self, lhs: &Type, sl: &Subst, rhs: &Type, sr: &Subst) -> bool {
        let seen = self.edge_bridges(lhs.clone(), rhs.clone());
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
            return true;
        }
        seen.push((sl.clone(), sr.clone()));
        false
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
        names: impl IntoIterator<Item = Name>,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        let (l, r) = (self.lctx.clone(), self.rctx.clone());
        self.lctx = l.extended(lhs);
        self.rctx = r.extended(rhs);
        let out = self.with_scoped_binders(names, f);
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

    /// A collection's domain reads a keyed contribution at its key, as compaction does.
    fn refinement_subst<'s>(&self, subst: &'s Subst) -> Cow<'s, Subst> {
        if self.in_data_domains {
            subst.in_data_domain()
        } else {
            Cow::Borrowed(subst)
        }
    }

    /// Whether the edge being walked relates refined types by their bases: under
    /// [`Derivation::RefinementBlind`], outside the domains of two data functions.
    fn refinement_blind(&self) -> bool {
        self.derivation == Derivation::RefinementBlind && !self.in_data_domains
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
}

/// The empty scope that also suppresses the deficit rule's semantic fallback, so a
/// refinement deficit under it is decided structurally.
///
/// Caller policy rather than a lexical environment — see
/// [`ScopeEnv::is_skip_smt`](super::smt::ScopeEnv::is_skip_smt), which names the
/// argument this wants to be instead. [`NoScope`](super::smt::NoScope) is the other
/// empty scope and differs only in letting the query run.
pub struct SkipSmtScope;

impl ScopeEnv for SkipSmtScope {
    fn binder_type(&self, _solver: &mut Solver, _name: &Name) -> Option<Type> {
        None
    }
    fn is_skip_smt(&self) -> bool {
        true
    }
}

/// A subtyping premise's binder types under the correspondence of the edge.
struct ScopeWithBinders<'a> {
    outer: &'a dyn ScopeEnv,
    bindings: Vec<(Name, Type, Subst)>,
    /// Scheme proofs and function comparisons assume the declared domain.
    /// A partial set of inputs could restrict the demand to one example.
    declared: bool,
}

impl ScopeWithBinders<'_> {
    /// A mismatch leaving this component scope reads its temporary binders at their
    /// literal values. Captured names from the outer scope keep their written spelling.
    fn mismatch_at_values(&self, solver: &mut Solver, error: ConstrainError) -> ConstrainError {
        let ConstrainError::Mismatch { lhs, rhs } = error else {
            return error;
        };
        let values: HashMap<_, _> = self
            .bindings
            .iter()
            .filter_map(|(name, ty, into)| {
                let ty = into.apply_type_in(solver, ty);
                let value = crate::ccl::ty::singleton_value(&ty)?;
                Some((name.clone(), value.clone_preserving_ids()))
            })
            .collect();
        let substitution = {
            let _copies = crate::ccl::provenance::copy_frame("infer.argument_diagnostic");
            Subst::discharging(&values, crate::ccl::Ids::Fresh)
        };
        let lhs = substitution.apply_type_in(solver, &lhs);
        let rhs = substitution.apply_type_in(solver, &rhs);
        // A call checked as a whole can encounter a dependent callback after
        // its argument types have been equated. The demand can then read a
        // synthetic formal with no corresponding earlier component here.
        if !self.declared
            && lhs.peel_refinements() == rhs.peel_refinements()
            && crate::ccl::free_names::names_in_type_reading(
                &rhs,
                crate::ccl::free_names::POSSIBLE_READS,
            )
            .iter()
            .any(|name| {
                is_solver_argument(name)
                    && !self.bindings.iter().any(|(bound, _, _)| bound == name)
                    && self.outer.binder_type(solver, name).is_none()
            })
        {
            return missing_argument_dependency();
        }
        ConstrainError::Mismatch {
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        }
    }
}

impl ScopeEnv for ScopeWithBinders<'_> {
    fn comparison_domain(&self, solver: &mut Solver, name: &Name) -> Option<Type> {
        if let Some((_, ty, into)) = self.bindings.iter().rev().find(|(n, _, _)| n == name) {
            Some(into.apply_type_in(solver, ty))
        } else {
            self.outer.comparison_domain(solver, name)
        }
    }

    fn binder_type(&self, solver: &mut Solver, name: &Name) -> Option<Type> {
        if let Some((_, ty, into)) = self.bindings.iter().rev().find(|(n, _, _)| n == name) {
            let ty = into.apply_type_in(solver, ty);
            if self.declared {
                Some(ty)
            } else {
                crate::ccl::infer::solve::value_type(solver, &ty)
            }
        } else {
            self.outer.binder_type(solver, name)
        }
    }
    fn facts(&self) -> Vec<crate::ccl::TypedExpr> {
        self.outer.facts()
    }
    fn is_skip_smt(&self) -> bool {
        self.outer.is_skip_smt()
    }
}

/// The bridge that moves the active comparison also moves the binders it compares under.
/// A rename transports the domain. A variable passed as an argument
/// already has its own domain, which can be narrower.
fn under_renamed_comparison<'proof, R>(
    solver: &mut Solver,
    cache: &mut ConstrainCache<'proof>,
    scope: &dyn ScopeEnv,
    into: &Subst,
    f: impl FnOnce(&mut Solver, &mut ConstrainCache<'proof>, &dyn ScopeEnv) -> R,
) -> R {
    let renamed: Vec<_> = cache
        .scoped_binders
        .iter()
        .filter_map(|name| into.variable_target(name).map(|to| (name, to)))
        .filter(|(from, to)| *from != to && !cache.scoped_binders.contains(to))
        .collect();
    if renamed.is_empty() {
        return f(solver, cache, scope);
    }
    let bindings = renamed
        .iter()
        .filter_map(|(from, to)| {
            // The destination can already quantify a smaller domain. Its
            // declaration is in the destination frame, so it travels unchanged.
            if cache.proof.is_none()
                && let Some(ty) = solver.binder_domains.get(to)
            {
                return Some((to.clone(), ty.clone(), Subst::id()));
            }
            into.renamed(from)?;
            let ty = if cache.proof.is_some() {
                scope.binder_type(solver, from)
            } else {
                solver
                    .binder_domains
                    .get(*from)
                    .cloned()
                    .or_else(|| scope.binder_type(solver, from))
            }?;
            Some((to.clone(), ty, into.clone()))
        })
        .collect();
    let moved = ScopeWithBinders {
        outer: scope,
        bindings,
        declared: cache.proof.is_some(),
    };
    let names: Vec<_> = moved
        .bindings
        .iter()
        .map(|(name, ..)| name.clone())
        .collect();
    cache.with_scoped_binders(names, |cache| f(solver, cache, &moved))
}

/// Constrain `lhs <: rhs`, mutating variable bounds in place.
///
/// The cache argument breaks cycles; pass a fresh empty `HashSet` at
/// the top of each constraint emission and reuse it for the recursive
/// subtyping the rule fires.
///
/// Supplies [`SkipSmtScope`]: no scope to resolve a refinement's free names
/// against, and no query raised either. A caller holding the lexical scope uses
/// [`constrain_subtype_in`], or [`constrain_subtype_under_in`] where the two sides
/// are parts of a type it has taken apart; a caller holding none that still wants
/// the fallback passes [`NoScope`](super::smt::NoScope) to either.
pub fn constrain_subtype(
    solver: &mut Solver,
    lhs: &Type,
    rhs: &Type,
    cache: &mut ConstrainCache,
) -> Result<(), ConstrainError> {
    constrain_subtype_in(solver, lhs, rhs, cache, &SkipSmtScope)
}

/// Decide a redundant, closed inequality while reading an already-solved
/// graph. Neither side can refer to a live slot or need a scope from the caller.
pub(super) fn proves_closed_subtype(solver: &mut Solver, lower: &Type, upper: &Type) -> bool {
    debug_assert!(super::generalize::closed_witness(lower));
    debug_assert!(super::generalize::closed_witness(upper));
    constrain_go(
        solver,
        lower,
        upper,
        &Subst::id(),
        &Subst::id(),
        &mut ConstrainCache::for_derivation(Derivation::PostPass),
        &super::smt::NoScope,
    )
    .is_ok()
}

/// [`constrain_subtype`] with the lexical scope the edge is drawn in.
///
/// The scope reaches exactly one rule: the refinement deficit's semantic
/// fallback, where `Γ ⊢ ⋀S₁ ⇒ ⋀S₂` is decided against what the scope knows
/// about the free names the two sides' predicates mention (see
/// [`smt_sub`](super::smt::smt_sub)). A caller with no scope — a probe over
/// types built outside any program — passes [`NoScope`](super::smt::NoScope), which
/// only weakens what the fallback can prove.
pub fn constrain_subtype_in(
    solver: &mut Solver,
    lhs: &Type,
    rhs: &Type,
    cache: &mut ConstrainCache,
    scope: &dyn ScopeEnv,
) -> Result<(), ConstrainError> {
    constrain_subtype_with_substs(
        solver,
        (lhs, &Subst::id()),
        (rhs, &Subst::id()),
        cache,
        scope,
    )
}

/// Emit a quantified subtype premise after its types and maps are instantiated.
pub(crate) fn constrain_subtype_premise(
    solver: &mut Solver,
    relation: &crate::ccl::ty::SubtypeRequirement,
    cache: &mut ConstrainCache,
    outer: &dyn ScopeEnv,
) -> Result<(), ConstrainError> {
    solver.proxies.walk();
    solver.write(|solver| constrain_premise_go(solver, relation, cache, outer))
}

/// Re-derive a comparison in a generalized graph. Its types are detached, and
/// its leaf judgments must already follow from the supplied premises.
pub(super) fn proves_scheme_subtype(
    solver: &mut Solver,
    relation: &crate::ccl::ty::SubtypeRequirement,
    proof: &dyn PremiseProof,
) -> bool {
    let mut cache = ConstrainCache::for_derivation(Derivation::PostPass);
    cache.proof = Some(proof);
    #[cfg(debug_assertions)]
    let before = (solver.capability_revision(), solver.level_revision());
    let proved = solver.read(|solver| {
        constrain_premise_go(solver, relation, &mut cache, &super::smt::NoScope).is_ok()
    });
    #[cfg(debug_assertions)]
    debug_assert_eq!(
        before,
        (solver.capability_revision(), solver.level_revision()),
        "a detached comparison records no constraints"
    );
    proved
}

pub(super) fn proof_capabilities(capabilities: &Capabilities) -> bool {
    capabilities
        .known_set()
        .is_some_and(|set| set.params.is_empty() && set.vars.is_empty())
        || capabilities
            .variable_positions()
            .is_some_and(|(accepted, provided)| {
                accepted.is_quantified() && provided.is_quantified()
            })
}

/// A scheme proof must never draw an edge into live state or elaborate a
/// hole. Check the same boundary again if substitution exposes a new type.
pub(super) fn proof_type_node(ty: &Type) -> bool {
    match ty {
        Type::Infer(_)
        | Type::Hole
        | Type::SharedHole(_)
        | Type::BoundedHole(_)
        | Type::BarrierHole(_)
        | Type::Undetermined(_)
        | Type::ChanDom(..)
        | Type::Poly(_) => false,
        Type::Fun {
            fun_kind,
            capabilities,
            ..
        } => !matches!(fun_kind, FunKind::Var(_)) && proof_capabilities(capabilities),
        _ => true,
    }
}

fn constrain_premise_go(
    solver: &mut Solver,
    relation: &crate::ccl::ty::SubtypeRequirement,
    cache: &mut ConstrainCache,
    outer: &dyn ScopeEnv,
) -> Result<(), ConstrainError> {
    let (lhs, rhs) = (&relation.lower, &relation.upper);
    let Some(context) = &relation.context else {
        return constrain_go(solver, lhs, rhs, &Subst::id(), &Subst::id(), cache, outer);
    };
    let scope = ScopeWithBinders {
        outer,
        declared: cache.proof.is_some(),
        bindings: context
            .binders
            .iter()
            .map(|(name, ty)| (name.clone(), ty.clone(), Subst::id()))
            .collect(),
    };
    if cache.derivation == Derivation::LiveSolve {
        // The instantiated binder can enter a bound that is generalized again.
        for (name, domain) in &context.binders {
            solver
                .binder_domains
                .entry(name.clone())
                .or_insert_with(|| domain.clone());
        }
    }
    // Keep the definitions on any bounds this comparison records. Later reads can
    // reach those bounds outside this premise's scope.
    let mut exits = Subst::id();
    for (name, definition) in &context.lexical {
        let exit = Subst::let_exit(name.clone(), Rc::clone(definition));
        exits = Subst::then(solver, &exit, &exits);
    }
    let frames = (!exits.is_id()).then(|| {
        (
            Subst::then(solver, &context.lower, &exits),
            Subst::then(solver, &context.upper, &exits),
        )
    });
    let (sl, sr) = frames
        .as_ref()
        .map_or((&context.lower, &context.upper), |(sl, sr)| (sl, sr));
    cache.with_scoped_binders(context.binders.iter().map(|(n, _)| n.clone()), |cache| {
        if let Some(guard) = &context.guard {
            let refs = Ambient::forced(solver, sl, lhs.refinements(), cache);
            let guard = Ambient::of_guard(solver, guard, &exits, cache);
            constrain_refined(
                solver,
                lhs,
                lhs.peel_refinements(),
                refs,
                &guard,
                rhs,
                sl,
                sr,
                cache,
                &scope,
            )
        } else {
            constrain_go(solver, lhs, rhs, sl, sr, cache, &scope)
        }
    })
}

/// Compare two types in a common scope. Each substitution carries its side
/// into that scope, including any live slots reached after the edge is drawn.
pub fn constrain_subtype_with_substs(
    solver: &mut Solver,
    (lhs, sl): (&Type, &Subst),
    (rhs, sr): (&Type, &Subst),
    cache: &mut ConstrainCache,
    scope: &dyn ScopeEnv,
) -> Result<(), ConstrainError> {
    solver.proxies.walk();
    solver.write(|solver| constrain_go(solver, lhs, rhs, sl, sr, cache, scope))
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
    // The deferred check has no lexical assumptions. The result's own refinements
    // can still entail the demand, as a returned singleton entails a positive range.
    let result = constrain_go(
        solver,
        resolved,
        &bound.ty,
        &bound.self_subst,
        &bound.ty_subst,
        cache,
        &super::smt::NoScope,
    );
    if let Some(report) = &upper.report {
        cache.stamp_recorded(solver, report);
    }
    result
}

/// [`constrain_subtype`], with both sides judged **under `binders`** and in `scope`, and read
/// under the same `let` exits.
///
/// For an edge drawn between parts of a type the caller has already taken apart: a function's
/// domain compared on its own is a reference stripped of the Σ that classifies it, so the
/// caller that still holds the function says what binds it
/// (`src/ccl/design/type-inference.md`, "The witness context").
///
/// `scope` is the lexical environment the deficit rule's semantic fallback reads, exactly
/// as in [`constrain_subtype_in`]; [`NoScope`](super::smt::NoScope) leaves the query
/// running with nothing assumed about the names its predicates mention.
pub fn constrain_subtype_under_in(
    solver: &mut Solver,
    lhs: &Type,
    rhs: &Type,
    (lhs_binders, rhs_binders): (&[crate::ccl::ty::Witness], &[crate::ccl::ty::Witness]),
    lets: &Subst,
    cache: &mut ConstrainCache,
    scope: &dyn ScopeEnv,
) -> Result<(), ConstrainError> {
    // **The right side's binders are instantiated by the left.** A caller relating a value
    // to a shape written over binders — an application's argument against the domain it
    // lands in — is instantiating those binders, and the instance is the left side. Reading
    // the instantiation off the two types is what puts both sides in one spelling, so the
    // reference comparison below is name equality rather than two unrelated names.
    let instantiation = witness_instantiation(rhs, lhs, rhs_binders);
    // Both sides are read under the scope's `let` exits, the right after its instantiation.
    let rhs_subst = Subst::then(solver, lets, &instantiation);
    solver.proxies.walk();
    solver.write(|solver| {
        cache.under(lhs_binders, rhs_binders, [], |cache| {
            constrain_go(solver, lhs, rhs, lets, &rhs_subst, cache, scope)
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

/// Record each variable endpoint's view of the other. The kinds agree on their pin and
/// binder positions. The direction and substitution say where a witness range comes from.
fn record_kind_bounds(
    solver: &mut Solver,
    (first, frame_at_first): (&FunKind, impl FnOnce(&mut Solver) -> Subst),
    (second, frame_at_second): (&FunKind, impl FnOnce(&mut Solver) -> Subst),
    first_lower: bool,
) {
    if let FunKind::Var(owner) = first {
        let frame = frame_at_first(solver);
        owner.record_under(solver, second.clone(), first_lower, frame);
    }
    if let FunKind::Var(owner) = second {
        let frame = frame_at_second(solver);
        owner.record_under(solver, first.clone(), !first_lower, frame);
    }
}

/// A type-variable bound relates the kinds on both sides. An eliminated end denotes a plain
/// collection. Record the content side first, before adding its evidence to the bound's owner.
fn record_type_bound_kinds(
    solver: &mut Solver,
    (owner, owner_ty): (&InferVar, &Type),
    (content_ty, content_frame): (&Type, &Subst),
    lower: bool,
) {
    let Some(content_kind) = content_ty.fun_kind_of() else {
        return;
    };
    let bounds = owner.bounds(solver);
    let side = Rc::clone(if lower {
        bounds.lower()
    } else {
        bounds.upper()
    });
    let bound = side.last().expect("the type bound was just recorded");
    let owner_frame = &bound.self_subst;
    let owner_kind = if owner_frame.top_elim().is_some() {
        FunKind::Data(None)
    } else {
        FunKind::Var(Rc::clone(owner.fun_kind()))
    };
    let content_kind = if content_frame.top_elim().is_some() {
        FunKind::Data(None)
    } else {
        content_kind
    };
    let frame_at_content = |solver: &mut Solver| {
        Bound::render_comparison(solver, content_frame, owner_ty, owner_frame)
    };
    let frame_at_owner = |solver: &mut Solver| {
        if owner_frame.is_id() && content_frame.is_id() {
            Subst::id()
        } else {
            bound.render_subst(solver)
        }
    };
    record_kind_bounds(
        solver,
        (&content_kind, frame_at_content),
        (&owner_kind, frame_at_owner),
        !lower,
    );
}

/// Test each alternative against the facts already recorded. A failed
/// comparison can reach variables, even when the failure itself is concrete.
/// Each alternative therefore needs its own cycle cache and no writes.
fn through_bounds<'a>(
    solver: &mut Solver,
    original: Comparison<'_>,
    mut bounds: impl Iterator<Item = Comparison<'a>>,
    cache: &mut ConstrainCache,
    scope: &dyn ScopeEnv,
) -> Option<Result<(), ConstrainError>> {
    let first = bounds.next()?;
    let check = |solver: &mut Solver,
                 cache: &mut ConstrainCache<'_>,
                 (lhs, sl, rhs, sr): Comparison<'_>| {
        constrain_go(solver, lhs, rhs, sl, sr, cache, scope)
    };
    let Some(second) = bounds.next() else {
        return Some(check(solver, cache, first));
    };
    let mut choice = None;
    let mut ambiguous = false;
    let mut failure = None;
    for candidate in [first, second].into_iter().chain(bounds) {
        match cache.probe(solver, |solver, probe| check(solver, probe, candidate)) {
            // A nested probe already checked this proof in the same mode.
            Ok(Probe::Proved) if cache.probing.is_some() => return Some(Ok(())),
            Ok(Probe::Proved) => return Some(check(solver, cache, candidate)),
            Ok(Probe::Open) => {
                ambiguous |= choice.replace(candidate).is_some();
            }
            Err(e) => {
                failure.get_or_insert(e);
            }
        }
    }
    Some(match choice {
        None => Err(failure.expect("every bound failed")),
        Some(_) if cache.probing.is_some() => {
            cache.probing = Some(Probe::Open);
            Ok(())
        }
        Some(_) if ambiguous => cache.defer(solver, original, scope),
        Some(candidate) => check(solver, cache, candidate),
    })
}

fn above_param(
    solver: &mut Solver,
    lhs: &Type,
    rhs: &Type,
    sl: &Subst,
    sr: &Subst,
    cache: &mut ConstrainCache,
    scope: &dyn ScopeEnv,
) -> Result<(), ConstrainError> {
    let result = match lhs {
        Type::Param(param) => {
            let bounds = param.bound.iter().chain(param.upper.iter().map(|(u, _)| u));
            through_bounds(
                solver,
                (lhs, sl, rhs, sr),
                bounds.map(|u| (u, sl, rhs, sr)),
                cache,
                scope,
            )
        }
        Type::FamilyApp(app) => {
            // Scoped bounds already use the actual arguments in the caller's
            // coordinates. A whole-family bound still uses the left frame.
            let mut scoped = Vec::new();
            if let Some(bounds) = solver.family_bounds.get(&app.param.id).cloned()
                && let Type::FamilyApp(actual) = sl.apply_type_in(solver, lhs)
            {
                scoped.extend(
                    bounds
                        .iter()
                        .filter_map(|bound| scoped_family_upper(solver, bound, &actual, scope)),
                );
            }
            let whole = app.param.bound.as_ref().map(|bound| match bound {
                Type::Family { .. } => crate::ccl::subst::family_at_terms(solver, bound, &app.args),
                other => other.clone(),
            });
            let id = Subst::id();
            let bounds = scoped
                .iter()
                .map(|u| (u, &id, rhs, sr))
                .chain(whole.iter().map(|u| (u, sl, rhs, sr)));
            through_bounds(solver, (lhs, sl, rhs, sr), bounds, cache, scope)
        }
        _ => unreachable!("only a type parameter is above its bounds"),
    };
    result.unwrap_or_else(|| Err(mismatch(solver, lhs, rhs, sl, sr)))
}

/// Capabilities are covariant: a function that does less stands where one that may do more is
/// expected, so what the left side provides flows into what the right side accepts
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
) -> bool {
    if !cache.relates_capabilities {
        return true;
    }
    let at = match cache.origins.0 {
        Some(Origin::Node(node)) => Some(node),
        _ => None,
    };
    let Some(target) = e1.accepted_var() else {
        assert!(
            e1.known_set().is_some(),
            "written capability clauses are normalized before constraints"
        );
        return cache.proof.is_none()
            || e0.known_set().is_some_and(|set| set.is_empty())
            || crate::ccl::ty::cmp_capabilities_for_term(e0, e1).is_eq();
    };
    if let Some(source) = e0.provided_var() {
        let filter = Filter {
            at,
            keys: KeyTransport::edge(sl, sr, |name| target.binds_key(name)),
            ..Filter::default()
        };
        if let Some(proof) = cache.proof {
            if source.uid != target.uid
                && !proof.capability(&CapabilityPremise::Flows(CapabilityFlow {
                    source: Rc::clone(source),
                    target: Rc::clone(target),
                    filter,
                }))
            {
                return false;
            }
        } else {
            target.flows_from(solver, source, filter);
        }
    } else if let Some(set) = e0.known_set() {
        if cache.proof.is_none()
            && set.vars.is_empty()
            && target.open_input(solver)
            && target
                .uppers(solver)
                .iter()
                .any(|upper| upper.of_causes && upper.allowed.provided_var().is_some())
        {
            // A supplied function that causes nothing is evidence too. It
            // contributes no members, but this port no longer awaits input
            // with which to infer its clause parameter.
            target.set_open_input(solver, false);
        }
        let filter = Filter {
            at,
            keys: KeyTransport::edge(sl, sr, |name| target.binds_key(name)),
            ..Filter::default()
        };
        for item in set.items() {
            let Some(value) =
                filter.pass(solver, &LocatedCapability { item, at }, target.telescope())
            else {
                continue;
            };
            if !target.in_scope(&value.item) {
                continue;
            }
            if let Some(proof) = cache.proof {
                if !proof.capability(&CapabilityPremise::Contains {
                    owner: Rc::clone(target),
                    value,
                }) {
                    return false;
                }
            } else {
                target.record(solver, value);
            }
        }
    } else {
        unreachable!("written clauses are normalized before the solver relates them");
    }
    true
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
        (FunKind::Var(_), _) | (_, FunKind::Var(_)) => {
            let frame_at_left = |solver: &mut Solver| Bound::render_comparison(solver, sl, rhs, sr);
            let frame_at_right =
                |solver: &mut Solver| Bound::render_comparison(solver, sr, lhs, sl);
            record_kind_bounds(solver, (k0, frame_at_left), (k1, frame_at_right), false);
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
///   a discharge view also meets a view that it becomes after taking the latter's entries for
///   the remaining binders;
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
    let compose = |solver: &mut Solver, view: &Subst, inverse: &Subst, into: &Subst| {
        if let Some(holder) = holder {
            let context = view.instance_context(holder);
            Subst::then_where(solver, inverse, into, |name| context.contains(name))
        } else {
            Subst::then(solver, inverse, into)
        }
    };
    // **A discharge to a value on the lower view moves the upper, not the lower.**
    // `𝐿 <: 𝑉‹[𝑥 ↦ 𝑘]›` and `𝑉 <: 𝑈` derive `𝐿 <: 𝑈‹[𝑥 ↦ 𝑘]›`. Moving `𝐿` into `𝑉`'s frame
    // instead, by reading a discharge to a variable as a correspondence, loses what the lower
    // side knows of `𝑘`: an argument meeting a parameter whose type reads an earlier parameter
    // knows the earlier argument, and the parameter's frame does not (`Typing::apply`). A
    // discharge to a variable is left to the rules below.
    if lo.discharges_a_value()
        && let Some(hi_inv) = hi.invert()
    {
        return Some((Subst::id(), compose(solver, hi, &hi_inv, lo)));
    }
    if let Some(lo_inv) = lo.invert() {
        return Some((compose(solver, lo, &lo_inv, hi), Subst::id()));
    }
    // **A discharge on the lower view moves the upper, not the lower.** `𝐿 <: 𝑉‹[𝑥 ↦ 𝑘]›` and
    // `𝑉 <: 𝑈` derive `𝐿 <: 𝑈‹[𝑥 ↦ 𝑘]›`. A discharge has no inverse, so `𝐿` cannot move into
    // `𝑉`'s frame, and it need not: `𝐿` keeps what it knows of `𝑘`, as an argument meeting a
    // parameter whose type reads an earlier parameter knows the earlier argument and the
    // parameter's frame does not (`Typing::apply`).
    if let Some(hi_inv) = hi.invert() {
        return Some((Subst::id(), compose(solver, hi, &hi_inv, lo)));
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
            return Some((compose(solver, lo, &lo_ren_inv, &hi_ren), Subst::id()));
        }
        if let Some(hi_ren_inv) = hi_ren.invert() {
            return Some((Subst::id(), compose(solver, hi, &hi_ren_inv, &lo_ren)));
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

/// Report a pair of lower bounds on collections over distinct domains.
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
fn data_domain_conflict(
    solver: &mut Solver,
    holder: &InferVar,
    lows: &[Bound],
) -> Option<ConstrainError> {
    /// A collection bound's domain in the holder's terms, and the substitution taking the holder
    /// to the instance it bounds, if it bounds one.
    struct Seen<'a> {
        instance: Option<Subst>,
        fun_kind: &'a FunKind,
        domain: Type,
        bound: &'a Bound,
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
        if matches!(d.former(), Type::WitnessRef(_)) || crate::ccl::subst::type_contains_infer(&d) {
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
                    let p = at.apply_domain(solver, prev.fun_kind, &prev.domain);
                    (normal(solver, p), d.clone())
                }
                (Some(a), Some(b)) if a.eq_modulo_ty_slots(b) => (prev.domain.clone(), d.clone()),
                (Some(_), Some(_)) => continue,
            };
            // Compaction's rule, so the solver and the merge never answer this differently.
            let compacted_p = super::compact::compact_type(solver, &p).term;
            let compacted_q = super::compact::compact_type(solver, &q).term;
            if super::compact::data_domains_disagree(&compacted_p, &compacted_q) {
                // The rendered domains keep invariant keys. The original
                // bound also tells us which scope each key must leave.
                for bound in [prev.bound, low] {
                    if let Type::Fun { domain, .. } = &bound.ty
                        && let Some(error) = key_join_error(domain, &bound.render_subst(solver))
                    {
                        return Some(error);
                    }
                }
                return Some(ConstrainError::DomainJoinConflict {
                    domains: vec![p, q],
                });
            }
        }
        if !seen
            .iter()
            .any(|prev| prev.domain == d && prev.instance == instance)
        {
            seen.push(Seen {
                instance,
                fun_kind,
                domain: d,
                bound: low,
            });
        }
    }
    None
}

/// A key refinement that cannot survive the join, and the binders it reads.
fn joined_keys<'a>(domain: &'a Type, subst: &Subst) -> Option<(&'a Refinement, Vec<Name>)> {
    let mut t = domain;
    while let Type::Refinement(base, rs) = t {
        if let Some(r) = rs.iter().find(|r| subst.joins_unkeyed_refinement(r)) {
            return Some((r, subst.joined_in(&r.predicate)));
        }
        t = base;
    }
    None
}

fn key_join_error(domain: &Type, subst: &Subst) -> Option<ConstrainError> {
    let (refinement, binders) = joined_keys(domain, subst)?;
    Some(ConstrainError::NoJoinOverBinder {
        site: subst.join_site(&binders),
        binders,
        refinement: refinement.clone(),
    })
}

/// Close one new bound against every bound on the opposite side.
fn close_bounds(
    solver: &mut Solver,
    holder: &InferVar,
    (incoming, content, owner): (&Type, &Subst, &Subst),
    opposite: &[Bound],
    lower: bool,
    cache: &mut ConstrainCache,
    scope: &dyn ScopeEnv,
) -> Result<DeferredNotCompiled, ConstrainError> {
    let mut errors = DeferredNotCompiled::default();
    for bound in opposite {
        let old = (&bound.ty, &bound.ty_subst, &bound.self_subst);
        let new = (incoming, content, owner);
        let ((lhs, sl, lo), (rhs, sr, hi), origins) = if lower {
            (new, old, (None, bound.origin))
        } else {
            (old, new, (bound.origin, None))
        };
        let Some((left, right)) = bridge_holder_gap(solver, lo, hi, Some(holder)) else {
            continue;
        };
        // Each half of the bridge acts only in its own view of the holder.
        let lc = lo.instance_context(holder);
        let uc = hi.instance_context(holder);
        let left = left.binders_where(|b| lc.contains(b));
        let right = right.binders_where(|b| uc.contains(b));

        let closed = cache.with_origins(origins, |cache| {
            let sl = Subst::then_on_type(solver, sl, &left, lhs);
            let sr = Subst::then_on_type(solver, sr, &right, rhs);
            under_renamed_comparison(
                solver,
                cache,
                scope,
                if lower { &left } else { &right },
                |solver, cache, scope| constrain_go(solver, lhs, rhs, &sl, &sr, cache, scope),
            )
        });
        errors.check(closed, cache)?;
    }
    Ok(errors)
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
fn edge_into_holder(solver: &mut Solver, lhs: &Type, sl: &Subst, sr: &Subst) -> Subst {
    if sr.is_id() {
        return sl.clone();
    }
    Subst::then_on_type(solver, sl, &sr.invert().unwrap_or_else(Subst::id), lhs)
}

/// A bound that would put a comparison binder outside its scope on `holder`.
/// The holder is one type for every value of the binder. An upper bound requires a meet
/// over those values (`docs/chl-spec.md`, "Family parameters"). A lower bound may still
/// name the binder after a join, for example in a collection's invariant domain. Any other
/// gap stays [`enforce_bound_scope`](crate::ccl::infer_var::enforce_bound_scope)'s internal error.
fn scoped_binder_gap(
    solver: &mut Solver,
    holder: &InferVar,
    bound: &Bound,
    cache: &ConstrainCache,
) -> Option<ConstrainError> {
    if cache.scoped_binders.is_empty() {
        return None;
    }
    let binder = bound
        .scope_gaps(solver, holder)
        .into_iter()
        .find(|n| cache.scoped_binders.contains(n))?;
    if is_solver_argument(&binder) {
        return Some(missing_argument_dependency());
    }
    // Invariant keys must satisfy both directions of the comparison.
    // Either direction can expose a dependency on a missing binder.
    if cache.in_data_domains
        && let Some(chosen) = holder.stands_for(solver)
    {
        return Some(ConstrainError::ParamReadsBinder { chosen, binder });
    }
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

fn is_solver_argument(name: &Name) -> bool {
    matches!(
        name,
        Name::Synthetic {
            kind: crate::ccl::names::SyntheticKind::SolverArg(_),
            ..
        }
    )
}

fn missing_argument_dependency() -> ConstrainError {
    ConstrainError::NotCompiledYet(
        "a value that is one type for every earlier argument, related to a type that reads \
         an earlier argument,"
            .to_string(),
    )
}

/// On a singleton domain both a join and a meet are substitution.
fn singleton_exit(name: &Name, domain: &Type) -> Option<Subst> {
    let value = crate::ccl::ty::singleton_term(domain)?;
    (!crate::ccl::ccl_utils::is_free(name, value))
        .then(|| Subst::discharge(name.clone(), value.clone_preserving_ids()))
}

/// A transparent local can carry its definition. Only the remaining
/// inputs require a join.
fn binder_exit(solver: &Solver, name: Name, domain: Option<&Type>) -> Subst {
    if let Some(exit) = domain.and_then(|ty| singleton_exit(&name, ty)) {
        exit
    } else if let Some(definition) = solver.source_definition(&name) {
        Subst::let_exit(name, Rc::clone(definition))
    } else {
        Subst::join(name)
    }
}

/// The binders of the functions whose codomain edges the descent is inside that `bound` carries
/// out of the context it is recorded in ([`Bound::reachable_gaps`]): the type reads one, or a
/// variable it holds outside a function type is in one's scope. The holder is one type for every
/// value of each, so a lower bound reaches it as the join over their values ([`Subst::join`]).
fn crossed_scoped_binders(
    solver: &mut Solver,
    holder: &InferVar,
    bound: &Bound,
    cache: &ConstrainCache,
) -> Vec<Name> {
    if cache.scoped_binders.is_empty() {
        return Vec::new();
    }
    let gaps = bound.reachable_gaps(solver, holder);
    let mut crossed: Vec<Name> = Vec::new();
    for b in &cache.scoped_binders {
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
    let mode = if cache.probing.is_some() {
        Membership::Check
    } else {
        mode
    };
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
/// An unresolved `d` that is already named by `k` is admitted by equality. Otherwise it records
/// `k` on its variable, drawing no bound; materialization decides it ([`admits_resolved`]). The
/// coalesce pass decides a membership on a suspension, which no tree position holds. In
/// [`Membership::Check`] an unresolved variable abstains.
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
    if let Some((keys, frame)) = keys_view(solver, d) {
        let frame = Subst::then(solver, &frame, sl);
        if matches!(keys, Type::Infer(_)) {
            return admits(solver, &keys, k, &frame, sr, lhs, rhs, cache, scope, mode);
        }
        let keys = frame.apply_type_in(solver, &keys);
        return admits(
            solver,
            &keys,
            k,
            &Subst::id(),
            sr,
            lhs,
            rhs,
            cache,
            scope,
            mode,
        );
    }
    let not_of_kind = || ConstrainError::NotOfKind {
        found: d.clone(),
        type_kind: k.clone(),
    };
    // Each side is read in its own frame, through the edge's substitutions: two candidates
    // spelling a binder each side names differently are one candidate
    // ([`crate::ccl::ty::alpha_eq`]).
    let mut listed = |k: &TypeKind| match k {
        TypeKind::Enumerated(sups) => {
            let d = sl.apply_type_in(solver, d);
            sups.iter().any(|s| {
                let s = sr.apply_type_in(solver, s);
                crate::ccl::ty::alpha_eq(&s, &d)
            })
        }
        _ => false,
    };
    let filtered = !d.standalone_refinements().is_empty();
    // A projection under type `let`s is admitted as the projection is, its range read under
    // the `let`s, as [`witness_range`] reads it.
    let (lets, shape) = if projection_under_lets(d.peel_refinements()) {
        crate::ccl::ty::TypeLet::peel(d.peel_refinements())
    } else {
        (Vec::new(), d.peel_refinements())
    };
    let range = match shape {
        Type::Infer(v) => {
            if cache.proof.is_some() {
                return Err(not_of_kind());
            }
            if mode == Membership::Check {
                return Ok(());
            }
            // Membership in a singleton gives an invariant comparison. Record both
            // bounds on a variable naming the whole candidate, and still retain the
            // membership for exact equality when the candidate materializes.
            if matches!(d, Type::Infer(_))
                && let TypeKind::Enumerated(candidates) = k
                && let [candidate] = candidates.as_slice()
            {
                constrain_go(solver, d, candidate, sl, sr, cache, scope)?;
                cache.swapped(|cache| constrain_go(solver, candidate, d, sr, sl, cache, scope))?;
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
            // An enumeration containing this exact type establishes membership already.
            // Compare in the recorded frame, where a different instance has its own handle.
            if matches!(d, Type::Infer(_))
                && matches!(&k, TypeKind::Enumerated(candidates) if candidates.iter().any(|t|
                    matches!(t, Type::Infer(candidate) if Rc::ptr_eq(candidate, &held))))
            {
                return Ok(());
            }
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
        Type::CollectionProjection(p) => match p.witness() {
            Some(w) => Some(
                w.type_kind()
                    .map_children(|c| crate::ccl::ty::TypeLet::innermost_each(&lets, c.clone())),
            ),
            None if mode == Membership::Check => {
                return if filtered && matches!(k, TypeKind::UIntRanges) {
                    Err(not_of_kind())
                } else {
                    Ok(())
                };
            }
            None if cache.proof.is_some() => return Err(not_of_kind()),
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
    // Membership in a singleton is equality. If its only member is an
    // inference variable, it can carry the same membership in the other direction.
    if mode == Membership::Solve
        && let TypeKind::Enumerated(candidates) = k
        && let [candidate @ Type::Infer(_)] = candidates.as_slice()
    {
        let singleton = TypeKind::Enumerated(vec![d.clone()]);
        return cache.swapped(|cache| {
            admits(
                solver, candidate, &singleton, sr, sl, rhs, lhs, cache, scope, mode,
            )
        });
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

/// Record a kinding premise through the ordinary membership rule.
pub(in crate::ccl::infer) fn constrain_membership(
    solver: &mut Solver,
    ty: &Type,
    kind: &TypeKind,
    cache: &mut ConstrainCache,
    scope: &dyn ScopeEnv,
) -> Result<(), ConstrainError> {
    let id = Subst::id();
    admits(
        solver,
        ty,
        kind,
        &id,
        &id,
        ty,
        ty,
        cache,
        scope,
        Membership::Solve,
    )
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
    let t = t.peel_refinements();
    is_witness(t) || matches!(t, Type::Infer(_))
}

/// What the witness `t` ranges over: a reference's binder as `gamma` classifies it, a
/// projection's binder as the projected term's sum states it. `None` where neither states it,
/// which fails the edge comparing `t`: a projection whose term's type is not yet a sum, as one a
/// scheme's binder carries into a variable before the term's sum is solved, has no range to
/// compare against.
pub(super) fn witness_range(t: &Type, gamma: &crate::ccl::ty::WitnessContext) -> Option<TypeKind> {
    // A held projection's range is its projection's, under the `let`s it reads.
    if let Type::Let(_) = t {
        let (lets, projection) = crate::ccl::ty::TypeLet::peel(t);
        return witness_range(projection, gamma).map(|range| {
            range.map_children(|c| crate::ccl::ty::TypeLet::innermost_each(&lets, c.clone()))
        });
    }
    match t {
        Type::WitnessRef(w) => gamma.type_kind_of(w),
        Type::CollectionProjection(p) => match p.witness() {
            Some(w) => Some(w.type_kind()),
            // A term planning erased to a plain collection carries no witness: erasing a
            // determined sum leaves the collection over its one candidate, which is the
            // projection's one member.
            None => match p.term.ty.lets_distributed().peel_refinements() {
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
fn acting_side<'s>(solver: &mut Solver, t: &Type, s: &'s Subst) -> Cow<'s, Subst> {
    match t {
        Type::Infer(v) => s.acting_on(solver, v),
        _ => Cow::Borrowed(s),
    }
}

/// A bound from the value's side of the edge that would put a binder outside its scope on a
/// variable standing for a type chosen outside it ([`crate::ccl::infer_var::StandsFor`]): a
/// user error rather than a missing discharge, since nothing can discharge a value's dependence
/// on the binder (`docs/chl-spec.md`, "Family parameters"). `bound_is_value` says whether the
/// bound is on the value's side ([`ConstrainCache::value_on_right`]).
///
/// A bound from the demand's side reads a binder the value does not: the variable is bounded
/// by the demand at every value of the binder. [`scoped_binder_gap`] reports the gap for a
/// comparison binder. Every other gap stays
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
    if cache.proof.is_some() && (!proof_type_node(lhs) || !proof_type_node(rhs)) {
        // A projection can expose a live variable behind a rigid parameter.
        // A failed proof keeps the premise. Rendering an error at the
        // substituted types would create a suspension on that variable.
        return Err(ConstrainError::Mismatch {
            lhs: Box::new(lhs.clone()),
            rhs: Box::new(rhs.clone()),
        });
    }
    // Checked *before* the short-circuit, deliberately: the case the two
    // disagree on is `𝑡 <: 𝑡` itself, which the short-circuit would answer and
    // return before any arm looked at the keys.
    debug_assert_unique_product_keys(lhs);
    debug_assert_unique_product_keys(rhs);

    // **A variable's side of an edge keeps only what can act on it** (`Subst::acting_on`): a
    // binder outside the variable's telescope, a witness no scope of it may bind, and an
    // `Map` relating to none of its scopes leave its content unchanged, so the edge is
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
    // A one-shot comparison sees the caller's inputs. A live comparison
    // can still acquire an input, so it waits with the other open bounds.
    let result_at = |solver: &mut Solver, app: &crate::ccl::ty::FamilyApp| {
        if let Some(known) = app.known_lookup(solver) {
            return Some(known);
        }
        let (collection, key) = app.lookup_arguments()?;
        if cache.pending.is_some() || !matches!(collection.ty, Type::Infer(_)) {
            return None;
        }
        let ty = crate::ccl::infer::solve::value_type(solver, &collection.ty)?;
        crate::ccl::ty::collection_result_at_in(solver, &ty, Some(collection), key)
    };
    if let Type::FamilyApp(app) = lhs
        && let Some(result) = result_at(solver, app)
    {
        return constrain_go(solver, &result, rhs, sl, sr, cache, scope);
    }
    if let Type::FamilyApp(app) = rhs
        && let Some(result) = result_at(solver, app)
    {
        return constrain_go(solver, lhs, &result, sl, sr, cache, scope);
    }

    if cache.pending.is_some() && [lhs,rhs].iter().any(|ty| {
        matches!(ty, Type::FamilyApp(app) if app.lookup_arguments().is_some_and(|(c,_)| matches!(c.ty, Type::Infer(_))))
    }) {
        return cache.defer(solver, (lhs, sl, rhs, sr), scope);
    }
    if let Some((keys, frame)) = keys_view(solver, lhs) {
        let sl = Subst::then(solver, &frame, sl);
        return constrain_go(solver, &keys, rhs, &sl, sr, cache, scope);
    }
    if let Some((keys, frame)) = keys_view(solver, rhs) {
        let sr = Subst::then(solver, &frame, sr);
        return constrain_go(solver, lhs, &keys, sl, &sr, cache, scope);
    }

    // A key of a formal collection is a requirement on the call. Do
    // not write a bound naming that formal on a slot outside its scope.
    if cache.pending.is_some()
        && let Type::CollectionProjection(p) = rhs
        && p.part == crate::ccl::ty::CollectionPart::Keys
        && let crate::ccl::TypedExprNode::Var(name) = &p.term.node
        && cache.scoped_binders.contains(name)
        && (matches!(&p.term.ty, Type::Infer(v) if v.bounds(solver).lower().is_empty())
            || matches!(&p.term.ty, Type::Param(_)))
    {
        return cache.defer(solver, (lhs, sl, rhs, sr), scope);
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

/// The domain's view under the definitions held by the projection.
pub(super) fn keys_view(solver: &mut Solver, ty: &Type) -> Option<(Type, Subst)> {
    let (lets, shape) = crate::ccl::ty::TypeLet::peel(ty);
    let Type::CollectionProjection(p) = shape else {
        return None;
    };
    let (keys, mut frame) = p.key_view(solver)?;
    for l in lets.iter().rev() {
        let exit = Subst::let_exit(l.name.clone(), Rc::clone(&l.definition));
        frame = Subst::then(solver, &frame, &exit);
    }
    Some((keys, frame))
}

/// The projection `ty` becomes under `s`, where `s` is not the identity: the projection's term
/// substituted. A projection binds no witness, so nothing else in `s` reaches it.
///
/// A `let` exit is held: the projection reading `𝑥` under the exit `[𝑥 ↦ 𝑒]` becomes
/// `let 𝑥 = 𝑒 in σ(𝑥)` ([`projection_under_lets`]), the spelling compaction gives it too. A held
/// projection is a projection to every arm, and compares as the projection with the definition
/// discharged.
fn substituted_projection(solver: &mut Solver, ty: &Type, s: &Subst) -> Option<Type> {
    if !is_projection(ty) || s.is_id() {
        return None;
    }
    Some(s.apply_type_in(solver, ty))
}

/// Whether `ty` is a projection under type `let`s ([`substituted_projection`]).
fn projection_under_lets(ty: &Type) -> bool {
    matches!(ty, Type::Let(_))
        && matches!(
            crate::ccl::ty::TypeLet::peel(ty).1,
            Type::CollectionProjection(_)
        )
}

/// Whether `ty` is a projection, bare or under type `let`s.
fn is_projection(ty: &Type) -> bool {
    matches!(ty, Type::CollectionProjection(_)) || projection_under_lets(ty)
}

/// Carry the definition when a bound on an outer variable reads a local
/// collection. A projection is already in the comparison's term scope.
fn close_projection(solver: &mut Solver, holder: &InferVar, bound: &Bound) -> Option<Type> {
    if !is_projection(&bound.ty) {
        return None;
    }
    bound
        .scope_gaps(solver, holder)
        .into_iter()
        .find_map(|name| {
            let definition = solver.source_definition(&name)?;
            crate::ccl::ccl_utils::is_free_in_type(&name, &bound.ty).then(|| {
                Type::Let(Rc::new(crate::ccl::ty::TypeLet::new(
                    name,
                    Rc::clone(definition),
                    bound.ty.clone(),
                )))
            })
        })
}

/// Whether an existing bound on the variable already establishes this projection at
/// the requested arguments. An invertible holder side holds throughout the holder's
/// scope. Applying the new holder substitution to that fact gives its instance.
fn implies_projection(solver: &mut Solver, bounds: &[Bound], asked: &Bound) -> bool {
    if !is_projection(&asked.ty) {
        return false;
    }
    solver.read(|solver| {
        let requested = asked.ty_subst.apply_type_in(solver, &asked.ty);
        bounds.iter().filter(|b| is_projection(&b.ty)).any(|b| {
            b.instance_subst(solver, &asked.self_subst)
                .is_some_and(|at| {
                    let known = at.apply_type_in(solver, &b.ty);
                    projections_equal(solver, &known, &requested)
                })
        })
    })
}

pub(super) fn projections_equal(solver: &Solver, l: &Type, r: &Type) -> bool {
    let mut reading = RefinementScope::default();
    l == r
        || crate::ccl::ty::type_eq_under_definitions(
            &reading.read_atom(l.clone()),
            &reading.read_atom(r.clone()),
            &|name| solver.source_definition(name).map(|d| d.term()),
        )
}

/// Whether `ty` is a witness: a reference, or a projection bare or under type `let`s.
fn is_witness(ty: &Type) -> bool {
    matches!(ty, Type::WitnessRef(_)) || is_projection(ty)
}

/// The type a witness reference `ty` becomes under `s`, where `s` discharges it rather than
/// renaming it. A projection of a local collection needs the `let` exits on the same substitution.
fn discharged_witness(solver: &mut Solver, ty: &Type, s: &Subst) -> Option<Type> {
    let Type::WitnessRef(_) = ty else {
        return None;
    };
    match s.apply_type_in(solver, ty) {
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
            if matches!(fun_kind, FunKind::Data(None) | FunKind::Compute) {
                return Some((ty.clone(), rest));
            }
            let parts = rest.project_witnesses_through(solver, fun_kind, &term);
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

/// An index moved into another binder's scope takes its type there.
fn index_type(solver: &mut Solver, value: &crate::ccl::ty::HeldTerm, scope: &dyn ScopeEnv) -> Type {
    if let crate::ccl::TypedExprNode::Var(name) = &value.node
        && let Some(ty) = scope.binder_type(solver, name)
    {
        return ty;
    }
    value.ty.clone()
}

/// A premise supplies evidence only at an index already known to inhabit its domain.
pub(crate) fn check_index_domain(
    solver: &mut Solver,
    value: &crate::ccl::ty::HeldTerm,
    domain: &Type,
    scope: &dyn ScopeEnv,
) -> Option<()> {
    let mut ty = index_type(solver, value, scope);
    if !domain.refinements().is_empty() {
        ty = super::smt::defined_as(solver, ty, value);
    }
    if crate::ccl::ty::cmp_type_for_term(&ty, domain).is_ne() {
        // A premise can supply evidence only from facts already established.
        // In particular do not constrain a live variable to make it apply.
        if ty.holds_type(&|t| !proof_type_node(t)) || domain.holds_type(&|t| !proof_type_node(t)) {
            return None;
        }
        constrain_go(
            solver,
            &ty,
            domain,
            &Subst::id(),
            &Subst::id(),
            &mut ConstrainCache::for_derivation(Derivation::PostPass),
            scope,
        )
        .ok()?;
    }
    Some(())
}

/// Consumers of one family bound can use a scoped comparison when
/// the applicable comparisons determine one bound at these indices.
pub(crate) fn scoped_family_bound_at(
    solver: &mut Solver,
    app: &crate::ccl::ty::FamilyApp,
) -> Option<Type> {
    let bounds = solver.family_bounds.get(&app.param.id)?.clone();
    let mut applicable = bounds
        .iter()
        .filter_map(|bound| scoped_family_upper(solver, bound, app, &super::smt::NoScope));
    let first = applicable.next()?;
    applicable
        .all(|b| crate::ccl::ty::cmp_type_for_term(&b, &first).is_eq())
        .then_some(first)
}

/// Use a quantified upper bound only where the application supplies a value
/// of every quantified type. Check in the caller's coordinates, so a discharge
/// like `k ↦ 0` can justify a bound that would fail for an arbitrary `k: Int`.
fn scoped_family_upper(
    solver: &mut Solver,
    bound: &crate::ccl::ty::SubtypeRequirement,
    actual: &crate::ccl::ty::FamilyApp,
    scope: &dyn ScopeEnv,
) -> Option<Type> {
    let binders = bound.pointwise_binders()?;
    let Type::FamilyApp(formal) = &bound.lower else {
        return None;
    };
    let mut terms = vec![None; binders.len()];
    crate::ccl::ty::match_family_indices(binders, &mut terms, formal, actual)?;
    // A later argument's type can supply earlier indices. For example,
    // matching y: V(k) against a value of type V(x) supplies k = x.
    for (i, (_, domain)) in binders.iter().enumerate().rev() {
        let Some(value) = terms[i].clone() else {
            continue;
        };
        let ty = index_type(solver, &value, scope);
        if let (Type::FamilyApp(formal), Type::FamilyApp(actual)) = (domain.former(), ty.former())
            && formal.param == actual.param
        {
            crate::ccl::ty::match_family_indices(binders, &mut terms, formal, actual)?;
        }
    }
    let mut names = Vec::new();
    let mut args = Vec::new();
    for ((name, domain), value) in binders.iter().zip(terms) {
        let value = value?;
        let domain = crate::ccl::subst::discharge_binders(solver, &names, domain, &args);
        check_index_domain(solver, &value, &domain, scope)?;
        names.push(name.clone());
        args.push(value);
    }
    Some(crate::ccl::subst::discharge_binders(
        solver,
        &names,
        &bound.upper,
        &args,
    ))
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
    // The trivial-equality short-circuit is sound where both sides are read under one
    // morphism, the identity or the scope's `let` exits on both: under different morphisms
    // `lhs` and `rhs` live in different contexts even when structurally equal.
    if (sl.is_id() && sr.is_id()) || std::ptr::eq(sl, sr) || sl == sr {
        // A rigid parameter's stated edges are axioms, not new evidence for an
        // inference variable the statement names. In particular a nested
        // parameter bounded by an enclosing variable proves this edge without
        // recording the nested parameter outside its scope.
        let stated = match (lhs, rhs) {
            (Type::Param(param), _) => {
                param.bound.as_ref() == Some(rhs)
                    || param.upper.iter().any(|(upper, _)| upper == rhs)
            }
            _ => false,
        } || match (lhs, rhs) {
            (_, Type::Param(param)) => param.lower.iter().any(|(lower, _)| lower == lhs),
            _ => false,
        };
        let follows = if cache.proof.is_some() {
            crate::ccl::ty::cmp_type_for_term(lhs, rhs).is_eq()
        } else {
            lhs == rhs || stated
        };
        if follows {
            return Ok(());
        }
    }

    if let Some(proof) = cache.proof
        && (lhs.applied_parameter().is_some() || rhs.applied_parameter().is_some())
    {
        // A detached parameter has no bounds to extend. Read both sides in the
        // same coordinates and use the existing quantified premises instead.
        if sl.is_term_substitution() && sr.is_term_substitution() {
            let lower = sl.apply_type_in(solver, lhs);
            let upper = sr.apply_type_in(solver, rhs);
            if crate::ccl::ty::cmp_type_for_term(&lower, &upper).is_eq()
                || proof.comparison(solver, &lower, &upper, scope)
            {
                return Ok(());
            }
        }
        return Err(mismatch(solver, lhs, rhs, sl, sr));
    }

    // Cycle-break: only constraints involving variables can recur.
    // Non-variable structural types are regular trees; their constraints
    // bottom out without revisiting themselves. Key by value — identity at
    // `Infer` is by `uid`, so this is cycle-safe. The side morphisms ARE part
    // of the visited state: the same pair under different morphisms is a
    // different constraint (see `ConstrainCache`).
    use super::levels::{Placement, placement};
    let left_level = recording_level(solver, lhs, rhs);
    let right_level = recording_level(solver, rhs, lhs);
    let left_placement = left_level.map(|level| placement(solver, rhs, level));
    let right_placement = right_level.map(|level| placement(solver, lhs, level));
    let left_fits = matches!(left_placement, Some(Placement::Fits));
    let right_fits = matches!(right_placement, Some(Placement::Fits));
    // Extrusion can change solver state that lattice equality omits. Record a visited
    // edge only after it fits the recording variable's level.
    // Cache ordinary bounds after crossing binders. The same result can
    // be compared to the same variable at two different inputs.
    let cache_after_exit = cache.probing.is_none()
        && if left_fits {
            is_ordinary_var(lhs) && !matches!(rhs, Type::Infer(_))
        } else {
            right_fits && is_ordinary_var(rhs)
        };
    if (left_fits || right_fits) && !cache_after_exit && cache.revisited(lhs, sl, rhs, sr) {
        return Ok(());
    }
    if cache.probing.is_some() && (matches!(lhs, Type::Infer(_)) || matches!(rhs, Type::Infer(_))) {
        cache.probing = Some(Probe::Open);
        // Extrusion and barrier resolution belong to the selected edge.
        // Until then only an ordinary variable's opposite bounds can refute it.
        match (lhs, rhs) {
            (Type::Infer(v), _) if left_fits && !v.is_barrier() => {
                let lows = Rc::clone(v.bounds(solver).lower());
                return close_bounds(solver, v, (rhs, sr, sl), &lows, false, cache, scope)?
                    .finish(cache);
            }
            (_, Type::Infer(v)) if right_fits && !v.is_barrier() => {
                let ups = Rc::clone(v.bounds(solver).upper());
                return close_bounds(solver, v, (lhs, sl, sr), &ups, true, cache, scope)?
                    .finish(cache);
            }
            (Type::Infer(_), _) | (_, Type::Infer(_)) => return Ok(()),
            _ => {}
        }
    }

    match (lhs, rhs) {
        // A type a finished run determined nothing about imposes nothing on a run reading it
        // later, a check of the typed tree or planning, and nothing that run relates it to
        // is read back into it (`src/ccl/design/type-inference.md`, "A run closes what it
        // hands back").
        (Type::Undetermined(_), _) | (_, Type::Undetermined(_)) => Ok(()),
        // A type `let` stands for its body with the definition held: the body is read under
        // the `let`'s exit, composed ahead of its side's morphism, as compaction reads it, so a
        // bound recorded below keeps the exit on its edge.
        (Type::Let(l), _) if !projection_under_lets(lhs) => {
            let sl = sl.under_type_let(solver, l);
            constrain_go(solver, &l.body, rhs, &sl, sr, cache, scope)
        }
        (_, Type::Let(r)) if !projection_under_lets(rhs) => {
            let sr = sr.under_type_let(solver, r);
            constrain_go(solver, lhs, &r.body, sl, &sr, cache, scope)
        }
        // **Two projections are one witness where their terms are one value**, a projection
        // reading a type `let`'s definition and the projection with the definition discharged among
        // them (`Type`'s `==`).
        (l, r) if is_projection(l) && is_projection(r) => {
            if projections_equal(solver, l, r) {
                Ok(())
            } else {
                Err(mismatch(solver, lhs, rhs, sl, sr))
            }
        }
        // Leaf types match by structural equality.
        (Type::Base(a), Type::Base(b)) if a == b => Ok(()),
        // `0..𝑛` is the `UInt`s below `𝑛`, so a range is below every range that includes it and
        // below `UInt`. A data domain stays invariant: the function edge relates two data
        // domains in both directions, and inclusion both ways is equality.
        (Type::UIntRange(a), Type::UIntRange(b)) if a <= b => Ok(()),
        (Type::UIntRange(_), Type::Base(BaseType::UInt)) => Ok(()),
        // The bound `0..𝑛` puts on a `UInt` is a refinement the bases carry, so a
        // refinement-blind edge relates the two by the `UInt` they refine. A proven lookup's
        // key, erased to `UInt`, meets its list's domain `0..𝑛` this way.
        (Type::Base(BaseType::UInt) | Type::UIntRange(_), Type::UIntRange(_))
            if cache.refinement_blind() =>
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
            let l = sl.apply_type_in(solver, lhs);
            let r = sr.apply_type_in(solver, rhs);
            let mut reading = RefinementScope::default();
            if l == r || reading.read_atom(l) == reading.read_atom(r) {
                Ok(())
            } else {
                Err(mismatch(solver, lhs, rhs, sl, sr))
            }
        }
        // A commit domain is equal to its own realm's alone, and incomparable to every other
        // type (the catch-all `Mismatch` below). Its realm is concrete, so equality decides.
        (Type::Txn(a), Type::Txn(b)) if a == b => Ok(()),

        // Two applications of one nominal type relate argument by argument, as each
        // parameter's variance requires. A contravariant edge swaps both the types and their
        // substitutions. Both directions of an invariant or bipolar argument use each side's
        // substitution, so a later bound on a variable in the argument reads the definitions
        // from that instance. Bound closure relates the two views where they meet
        // (`bridge_holder_gap`).
        (Type::Nominal(d0, a0), Type::Nominal(d1, a1)) if d0 == d1 => {
            for ((x, y), v) in a0.iter().zip(a1).zip(&d0.body().variances) {
                match v {
                    Variance::Covariant => constrain_go(solver, x, y, sl, sr, cache, scope)?,
                    Variance::Contravariant => {
                        cache.swapped(|cache| constrain_go(solver, y, x, sr, sl, cache, scope))?
                    }
                    Variance::Invariant | Variance::Bipolar => {
                        let ((xi, xo), (yi, yo)) = if *v == Variance::Bipolar {
                            (sides(x), sides(y))
                        } else {
                            ((x, x), (y, y))
                        };
                        constrain_go(solver, xo, yo, sl, sr, cache, scope)?;
                        cache
                            .swapped(|cache| constrain_go(solver, yi, xi, sr, sl, cache, scope))?;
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
            if cache.probing.is_some()
                && matches!((k0, k1), (FunKind::Var(_), _) | (_, FunKind::Var(_)))
            {
                if k0.resolved_in(solver).join(k1.resolved_in(solver)) == KindPin::Conflict {
                    return Err(mismatch(solver, lhs, rhs, sl, sr));
                }
            } else {
                constrain_fun_kind(solver, k0, k1, lhs, rhs, sl, sr)?;
            }
            // **A parameter list's length is part of the type**: a function of two parameters
            // is not a function of one pair, nor of three (`docs/chl-spec.md`, "Parameter
            // lists").
            if n0.parameter_count() != n1.parameter_count() {
                return Err(mismatch(solver, lhs, rhs, sl, sr));
            }
            if !constrain_capabilities(solver, e0, e1, sl, sr, cache) {
                return Err(mismatch(solver, lhs, rhs, sl, sr));
            }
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
            let named_left = crate::ccl::subst::named_binder(n0);
            if cache.derivation == Derivation::LiveSolve && cache.probing.is_none() {
                for (binder, domain) in [(&named_left, &**d0), (n1, &**d1)] {
                    if binder
                        .names()
                        .any(|name| !solver.binder_domains.contains_key(name))
                    {
                        // The codomain comparison can put either binder into a recorded bound.
                        let scope = crate::ccl::subst::binder_scope(
                            solver,
                            binder,
                            domain,
                            crate::ccl::Ids::Fresh,
                        );
                        for (name, domain) in scope {
                            solver.binder_domains.entry(name).or_insert(domain);
                        }
                    }
                }
            }
            // The result is checked for an arbitrary input of the demanded
            // domain. Live variables record bounds in their own telescopes. A
            // pair of closed results instead shares fresh names, as in the
            // family rule, so opening an index cannot capture a free name
            // that happens to match a display label.
            let reads_left = crate::ccl::subst::references_enclosing_function(c0);
            let reads_right = crate::ccl::subst::references_enclosing_function(c1);
            debug_assert!(!n0.is_none() || !reads_left);
            debug_assert!(!n1.is_none() || !reads_right);
            let named_read = |binder: &FunBinder, body: &Type| {
                binder
                    .names()
                    .any(|name| crate::ccl::ccl_utils::is_free_in_type(name, body))
            };
            let closed = (reads_left || reads_right)
                && !cache.derivation.opens_live_pair(c0, c1)
                && (reads_left || !named_read(n0, c0))
                && (reads_right || !named_read(n1, c1));
            let shared = (closed && !scope.is_skip_smt()).then(|| match n1.parameter_count() {
                Some(count) => {
                    crate::ccl::subst::named_binder(&FunBinder::Parameters(vec![None; count]))
                }
                None => FunBinder::Whole(Name::solver_arg(None)),
            });
            let mut open = |binder: &FunBinder, domain: &Type, result: &Type, reads: bool| {
                (reads && (!closed || shared.is_some())).then(|| {
                    crate::ccl::subst::open_at_binder_in(
                        solver,
                        shared.as_ref().unwrap_or(binder),
                        domain,
                        result,
                        crate::ccl::Ids::Fresh,
                    )
                })
            };
            let c0_opened = open(&named_left, d0, c0, reads_left);
            let c1_opened = open(n1, d1, c1, reads_right);
            let parameter = shared
                .as_ref()
                .unwrap_or(if n1.is_none() { &named_left } else { n1 });
            let cod_sl = if closed {
                sl.clone()
            } else {
                sl.aligned_binders(n0, n1)
            };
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
            // Constraining a parameter can deliver a bound through a use
            // in the body. That use can mention any of the parameters.
            let names = n0.names().chain(n1.names()).cloned();
            cache.under(&b0, &b1, names, |cache| {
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
                                key_join_error(d0, sl).or_else(|| key_join_error(d1, sr)) =>
                            {
                                Err(joined)
                            }
                            // Each read under its side's substitution, as [`mismatch`] reads
                            // the two sides: a type `let`'s exit is there.
                            _ => Err(ConstrainError::DataDomainMismatch {
                                lhs: Box::new(sl.apply_type_in(solver, d0)),
                                rhs: Box::new(sr.apply_type_in(solver, d1)),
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
                let body_scope;
                let scope = if cache.proof.is_some() || c0_opened.is_some() || c1_opened.is_some() {
                    body_scope = ScopeWithBinders {
                        outer: scope,
                        declared: true,
                        bindings: crate::ccl::subst::binder_scope(
                            solver,
                            parameter,
                            d1,
                            crate::ccl::Ids::Kept,
                        )
                        .into_iter()
                        .map(|(name, domain)| (name, domain, sr.clone()))
                        .collect(),
                    };
                    &body_scope as &dyn ScopeEnv
                } else {
                    scope
                };
                constrain_go(
                    solver,
                    c0_opened.as_ref().map_or(&**c0, |c| c),
                    c1_opened.as_ref().map_or(&**c1, |c| c),
                    &cod_sl,
                    sr,
                    cache,
                    scope,
                )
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
            for (t0, t1) in a.iter().zip(b) {
                constrain_go(solver, t0, t1, sl, sr, cache, scope)?;
            }
            Ok(())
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
            let names: Vec<Name> = a
                .iter()
                .map(|(n, _)| n.clone().unwrap_or_else(|| Name::fresh("__component")))
                .collect();
            let opened = crate::ccl::subst::open_tuple_components(
                solver,
                a,
                |j, _| crate::ccl::subst::Mapping::Rename(names[j].clone()),
                crate::ccl::Ids::Fresh,
            );
            for (i, t1) in b.iter().enumerate() {
                let joined = names[..i].iter().fold(Subst::id(), |s, n| {
                    Subst::then(solver, &s, &Subst::join_arm(n.clone()))
                });
                let opened_i = joined.apply_type_in(solver, &opened[i]);
                constrain_go(solver, &opened_i, t1, sl, sr, cache, scope)?;
            }
            Ok(())
        }
        (Type::Tuple(a) | Type::OpenTuple(a), Type::OpenTuple(b)) => {
            for (i, t1) in b.iter().enumerate() {
                match a.get(i) {
                    Some(t0) => constrain_go(solver, t0, t1, sl, sr, cache, scope)?,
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
        }

        // Dependent tuple: component by component. A component reads the ones before it by
        // index, the way a codomain reads its function's binder, so the component names are
        // spellings and take no part (`src/ccl/design/type-inference.md`, "4.8 Dependent
        // tuples").
        //
        // During inference a component reads the ones before it by **name**, as a codomain reads
        // its function's binder, so each side's names are aligned onto the other's for the
        // components after them, as the function arm aligns a codomain (`sl.aligned`). A
        // side closed to indices opens at its names where the other side is live, for the
        // reason the function arm opens a closed codomain: only a live side records bounds,
        // and a dangling index would land in one.
        //
        // A plain tuple is the dependent tuple whose components read none before them, so it
        // meets one as that, its components unnamed: a product comprehension's domain,
        // flattened to a dependent tuple, meets the tuple of its generators' domains.
        (Type::Tuple(a), Type::DepTuple(b)) if a.len() == b.len() => {
            let unnamed = Type::DepTuple(a.iter().map(|t| (None, t.clone())).collect());
            constrain_go(solver, &unnamed, rhs, sl, sr, cache, scope)
        }
        (Type::DepTuple(a), Type::Tuple(b)) if a.len() == b.len() => {
            let unnamed = Type::DepTuple(b.iter().map(|t| (None, t.clone())).collect());
            constrain_go(solver, lhs, &unnamed, sl, sr, cache, scope)
        }
        (Type::DepTuple(a), Type::DepTuple(b)) if a.len() == b.len() => {
            // Whether a side's component reads an earlier one by index.
            let reads = |cs: &[(Option<Name>, Type)]| {
                cs.iter()
                    .enumerate()
                    .any(|(k, (_, t))| crate::ccl::subst::references_binder_within(t, k as u32))
            };
            let (a_reads, b_reads) = (reads(a), reads(b));
            let open_pair = (a_reads || b_reads)
                && (a_reads != b_reads || cache.derivation.opens_live_pair(lhs, rhs));
            let mut opened = |cs: &[(Option<Name>, Type)], reads: bool| {
                if open_pair && reads {
                    crate::ccl::subst::open_tuple_components(
                        solver,
                        cs,
                        |j, _| {
                            let name = cs[j].0.clone().unwrap_or_else(|| {
                                panic!(
                                    "component {j}, which a later one reads by index, names \
                                         a binder: {}",
                                    Type::DepTuple(cs.to_vec())
                                )
                            });
                            crate::ccl::subst::Mapping::Rename(name)
                        },
                        crate::ccl::Ids::Fresh,
                    )
                } else {
                    cs.iter().map(|(_, t)| t.clone()).collect()
                }
            };
            let (a_opened, b_opened) = (opened(a, a_reads), opened(b, b_reads));
            let mut aligned = sl.clone();
            // A later component is judged with the earlier ones bound at the value's component
            // types, under the names the right side reads them by.
            let mut bound = ScopeWithBinders {
                outer: scope,
                bindings: Vec::new(),
                declared: cache.proof.is_some(),
            };
            cache.with_scoped_binders([], |cache| {
                for (k, (t0, t1)) in a_opened.iter().zip(&b_opened).enumerate() {
                    constrain_go(solver, t0, t1, &aligned, sr, cache, &bound)
                        .map_err(|error| bound.mismatch_at_values(solver, error))?;
                    let (left, right) = (&a[k].0, &b[k].0);
                    aligned = aligned.aligned(left, right);
                    cache
                        .scoped_binders
                        .extend(left.iter().chain(right).cloned());
                    if let Some(name) = right.clone().or_else(|| left.clone()) {
                        bound.bindings.push((name, t0.clone(), aligned.clone()));
                    }
                }
                Ok(())
            })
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
            let live = cache.derivation.opens_live_pair(lhs, rhs);
            let open_closed = !live
                && !scope.is_skip_smt()
                && [a_body, b_body]
                    .iter()
                    .any(|body| crate::ccl::subst::references_binder_within(body, a.len() as u32));
            // A live body has variables standing under its own names. A closed pair that
            // reads its indices opens at fresh shared names for a refinement proof, so a
            // display label cannot capture an outer reference.
            let common: Vec<_> = a
                .iter()
                .zip(b)
                .map(|((left, _), (right, _))| {
                    if open_closed {
                        Some(Name::fresh("__family_index"))
                    } else {
                        right.clone().or_else(|| left.clone())
                    }
                })
                .collect();
            let mut opened = |binders: &[(Option<Name>, Type)], body: &Type| -> Type {
                if live {
                    crate::ccl::subst::opened_family_body(
                        solver,
                        binders,
                        body,
                        crate::ccl::Ids::Fresh,
                    )
                    .unwrap_or_else(|| body.clone())
                } else if open_closed {
                    crate::ccl::subst::open_family_body(
                        solver,
                        binders,
                        body,
                        |j| {
                            crate::ccl::subst::Mapping::Rename(
                                common[j]
                                    .as_ref()
                                    .expect("a closed family comparison names every binder")
                                    .clone(),
                            )
                        },
                        crate::ccl::Ids::Fresh,
                    )
                } else {
                    body.clone()
                }
            };
            let (a_opened, b_opened) = (opened(a, a_body), opened(b, b_body));
            let aligned = if !open_closed {
                a.iter()
                    .zip(b)
                    .fold(sl.clone(), |s, ((n0, _), (n1, _))| s.aligned(n0, n1))
            } else {
                sl.clone()
            };
            let mut bound = ScopeWithBinders {
                outer: scope,
                bindings: Vec::new(),
                declared: cache.proof.is_some(),
            };
            let mut frame = sr.clone();
            for (name, (old, domain)) in common.into_iter().zip(b) {
                if let Some(name) = name {
                    bound
                        .bindings
                        .push((name.clone(), domain.clone(), frame.clone()));
                    frame = frame.aligned(old, &Some(name));
                }
            }
            constrain_go(solver, &a_opened, &b_opened, &aligned, sr, cache, &bound)
        }

        // Record: named width-subtyping. rhs's fields must all appear in lhs.
        (Type::Record(a), Type::Record(b)) => {
            for (name, t1) in b {
                match a.iter().find(|(n, _)| n == name) {
                    Some((_, t0)) => constrain_go(solver, t0, t1, sl, sr, cache, scope)?,
                    None => {
                        cache.note_failure_with(None, name.projection().map(Origin::Node));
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
        (witness, other) if is_witness(witness) && !is_witness_or_var(other) => {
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
        (other, witness) if is_witness(witness) && !is_witness_or_var(other) => {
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
        (Type::Infer(barrier), rhs) if barrier.is_barrier() && left_fits => {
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
        (lhs, Type::Infer(barrier)) if barrier.is_barrier() && right_fits => {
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
        (Type::Infer(lv), _) if !lv.is_barrier() && left_fits => {
            // The content side keeps what can act on `rhs` (`Subst::acting_on_type`).
            let sr = &sr.acting_on_type(rhs);
            let lows = {
                let bound = Bound::edge(solver, sl.clone(), rhs.clone(), sr.clone())
                    .with_origin(cache.origins.1);
                if let Some(closed) = close_projection(solver, lv, &bound) {
                    return constrain_go(solver, lhs, &closed, sl, sr, cache, scope);
                }
                // A demand outside the holder's scope must hold for every
                // input. Substitute only a declared singleton, never the
                // contributions that have reached a live domain so far.
                if cache_after_exit && !cache.scoped_binders.is_empty() {
                    for name in bound.scope_gaps(solver, lv) {
                        if cache.scoped_binders.contains(&name)
                            && let Some(domain) = scope.comparison_domain(solver, &name)
                            && let Some(exit) = singleton_exit(&name, &domain)
                        {
                            let composed = Subst::then(solver, sr, &exit).acting_on_type(rhs);
                            if !composed.eq_modulo_ty_slots(sr) {
                                return constrain_go(solver, lhs, rhs, sl, &composed, cache, scope);
                            }
                        }
                    }
                }
                if cache_after_exit && cache.revisited(lhs, sl, rhs, sr) {
                    return Ok(());
                }
                if let Some(e) = param_reads_binder(solver, lv, &bound, cache.value_on_right) {
                    return Err(e);
                }
                if let Some(e) = scoped_binder_gap(solver, lv, &bound, cache) {
                    let uppers = Rc::clone(lv.bounds(solver).upper());
                    if implies_projection(solver, &uppers, &bound) {
                        return Ok(());
                    }
                    return Err(e);
                }
                crate::ccl::infer_var::enforce_bound_scope(solver, lv, "upper", &bound);
                let s = lv.bounds_mut(solver);
                s.upper_mut().push(bound);
                #[cfg(test)]
                bounds_probe::record();
                let lows = Rc::clone(s.lower());
                // The content edge belongs to its source. Its receiving variable records
                // adjacency only when both frames agree and the variables stand at one level.
                if let Type::Infer(rv) = rhs
                    && !rv.is_barrier()
                    && rv.level(solver) == lv.level(solver)
                    && sl.is_id()
                    && sr.is_id()
                {
                    rv.record_incoming_variable(solver, Rc::clone(lv));
                }
                record_type_bound_kinds(solver, (lv, lhs), (rhs, sr), false);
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
            if let Some(error) = data_domain_conflict(solver, lv, &lows) {
                return Err(error);
            }
            // A var-var edge carries the watch downward (see `link_watches`); the
            // closure below only re-offers `lv`'s lowers to `rhs` when the levels let
            // this arm run, which is precisely what a `let` RHS breaks.
            if let Type::Infer(rv) = rhs {
                let into = edge_into_holder(solver, lhs, sl, sr);
                link_watches(solver, lv, rv, &into, cache)?;
            }
            let not_compiled = close_bounds(solver, lv, (rhs, sr, sl), &lows, false, cache, scope)?;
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
        (_, Type::Infer(rv)) if !rv.is_barrier() && right_fits => {
            // The content side keeps what can act on `lhs` (`Subst::acting_on_type`).
            let sl = &sl.acting_on_type(lhs);
            let ups = {
                let bound = Bound::edge(solver, sr.clone(), lhs.clone(), sl.clone())
                    .with_origin(cache.origins.0);
                if let Some(closed) = close_projection(solver, rv, &bound) {
                    return constrain_go(solver, &closed, rhs, sl, sr, cache, scope);
                }
                // **A lower bound leaving a comparison binder's scope is joined over it.** The
                // edge's content side gains the join, so compaction keeps what holds at every
                // value of the binder by the polarity of each position: a refinement reading it
                // is dropped at a covariant position, and reported at a contravariant one and
                // in a data domain (`src/ccl/design/type-inference.md`, "The invariant").
                let mut crossed = crossed_scoped_binders(solver, rv, &bound, cache);
                if !solver.lexical_definitions.is_empty() {
                    for name in bound.scope_gaps(solver, rv) {
                        if !crossed.contains(&name) && solver.source_definition(&name).is_some() {
                            crossed.push(name);
                        }
                    }
                }
                if !crossed.is_empty() {
                    // A live type edge must propagate its shape immediately.
                    // A determined contribution can wait for the input domains
                    // before losing an index to a join.
                    let domains: Vec<_> = crossed
                        .iter()
                        .map(|name| scope.comparison_domain(solver, name))
                        .collect();
                    if cache.pending.is_some()
                        && domains.iter().any(|ty| matches!(ty, Some(Type::Infer(_))))
                        && lhs.names_no_variable()
                        && let Some(typed) = crossed
                            .iter()
                            .zip(&domains)
                            .map(|(name, domain)| Some((name.clone(), domain.clone()?)))
                            .collect::<Option<_>>()
                    {
                        return cache.defer_over(solver, (lhs, sl, rhs, sr), scope, typed);
                    }
                    let join = crossed.iter().zip(&domains).rev().fold(
                        Subst::id(),
                        |acc, (name, domain)| {
                            let edge = binder_exit(solver, name.clone(), domain.as_ref());
                            Subst::then(solver, &acc, &edge)
                        },
                    );
                    // A join erases the mapping to the crossed binder. Read a
                    // family at the actual index first, so its pointwise bounds
                    // are checked on the domain being joined.
                    if matches!(lhs, Type::FamilyApp(_))
                        && let Some((indices, rest)) = sl.split_before_join(&crossed)
                    {
                        let at = indices.apply_type_in(solver, lhs);
                        let composed = Subst::then(solver, &rest, &join);
                        return constrain_go(solver, &at, rhs, &composed, sr, cache, scope);
                    }
                    let composed = Subst::then(solver, sl, &join);
                    // A data domain is invariant. Report a key that cannot
                    // survive this join while we can still name both the
                    // parameter and the binder in its declaration.
                    if let Type::Fun {
                        fun_kind, domain, ..
                    } = lhs.former()
                        && fun_kind.resolved_in(solver).is_data()
                        && let Some(chosen) = rv.stands_for(solver)
                        && let Some((_, binders)) = joined_keys(domain, &composed)
                        && let Some(binder) = binders
                            .iter()
                            .map(|name| sl.renamed(name).unwrap_or(name))
                            .find(|name| crossed.contains(name))
                    {
                        return Err(ConstrainError::ParamReadsBinder {
                            chosen,
                            binder: binder.clone(),
                        });
                    }
                    return constrain_go(solver, lhs, rhs, &composed, sr, cache, scope);
                }
                if cache_after_exit && cache.revisited(lhs, sl, rhs, sr) {
                    return Ok(());
                }
                // A family result leaving the scope of its indices can flow at
                // its declared upper bound. Apply the actual indices before
                // looking up the bound. The new edge still has to pass the same
                // scope check, including on a proxy for the chosen parameter.
                if matches!(lhs, Type::FamilyApp(_))
                    && !cache.in_data_domains
                    && !bound.scope_gaps(solver, rv).is_empty()
                    && let Type::FamilyApp(actual) = sl.apply_type_in(solver, lhs)
                    && let Some(upper) = crate::ccl::subst::family_bound_at(solver, &actual)
                {
                    return constrain_go(solver, &upper, rhs, &Subst::id(), sr, cache, scope);
                }
                if let Some(e) = param_reads_binder(solver, rv, &bound, !cache.value_on_right) {
                    return Err(e);
                }
                if let Some(error) = scoped_binder_gap(solver, rv, &bound, cache) {
                    return Err(error);
                }
                crate::ccl::infer_var::enforce_bound_scope(solver, rv, "lower", &bound);
                let s = rv.bounds_mut(solver);
                s.lower_mut().push(bound);
                #[cfg(test)]
                bounds_probe::record();
                let ups = Rc::clone(s.upper());
                record_type_bound_kinds(solver, (rv, rhs), (lhs, sl), true);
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
            if let Type::FamilyApp(_) = lhs.former() {
                let into = edge_into_holder(solver, lhs, sl, sr);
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
                    let into = edge_into_holder(solver, lhs, sl, sr);
                    link_watches(solver, lv, rv, &into, cache)?
                }
                // A refinement offers what its base does, so the watch follows the edge down to
                // a refined variable as to a bare one: a map loop's positions are its key
                // variable refined by membership.
                Type::Refinement(inner, _) => {
                    if let Type::Infer(lv) = &**inner {
                        let into = edge_into_holder(solver, inner, sl, sr);
                        link_watches(solver, lv, rv, &into, cache)?;
                    }
                }
                // A barrier variable's lowers are not closed against `rv`'s uppers, and
                // `notify_lower` offers nothing for it, so the watch follows the edge
                // down as it does for a var-var edge.
                _ => {}
            }
            let mut not_compiled =
                close_bounds(solver, rv, (lhs, sl, sr), &ups, true, cache, scope)?;
            let guarded = rv.bounds(solver).guarded_upper.clone();
            if !guarded.is_empty() && cache.checks_guarded {
                let low = Bound::edge(solver, sr.clone(), lhs.clone(), sl.clone())
                    .with_origin(cache.origins.0);
                for entry in &guarded {
                    let closed = close_guarded(solver, rv, &low, entry, true, cache, scope);
                    not_compiled.check(closed, cache)?;
                }
            }
            not_compiled.finish(cache)
        }

        // Level mismatch: variable's level is below the other side's.
        // Lift the other side down via extrude and retry. A type parameter cannot be
        // lifted: below its level no use has substituted for it, so carrying one
        // down is the parameter escaping its definition.
        (Type::Infer(_), _) if let Some(level) = left_level => {
            if let Some(Placement::Escapes(param)) = left_placement {
                return Err(ConstrainError::TypeParamEscapes { param });
            }
            let new_rhs = extrude(solver, rhs, false, level);
            debug_assert!(
                matches!(placement(solver, &new_rhs, level), Placement::Fits),
                "extrusion must place the upper bound at its recording variable's level"
            );
            constrain_go(solver, lhs, &new_rhs, sl, sr, cache, scope)
        }
        (_, Type::Infer(_)) if let Some(level) = right_level => {
            if let Some(Placement::Escapes(param)) = right_placement {
                return Err(ConstrainError::TypeParamEscapes { param });
            }
            let new_lhs = extrude(solver, lhs, true, level);
            debug_assert!(
                matches!(placement(solver, &new_lhs, level), Placement::Fits),
                "extrusion must place the lower bound at its recording variable's level"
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
        // A type the `requires` clause states below a parameter is below it, and so is whatever
        // is below that type (`src/ccl/design/type-parameters.md`, "Subtyping with a type
        // parameter"). Competing lower bounds follow the same rule as upper bounds.
        // A parameter on the left can also reach `𝑃` through its own bound chain.
        (_, Type::Param(param))
            if !param.lower.is_empty() && !matches!(lhs.former(), Type::Param(p) if p == param) =>
        {
            if let Some(Ok(())) = through_bounds(
                solver,
                (lhs, sl, rhs, sr),
                param.lower.iter().map(|(l, _)| (lhs, sl, l, sr)),
                cache,
                scope,
            ) {
                return Ok(());
            }
            match lhs {
                Type::Param(_) | Type::FamilyApp(_) => {
                    above_param(solver, lhs, rhs, sl, sr, cache, scope)
                }
                _ => Err(mismatch(solver, lhs, rhs, sl, sr)),
            }
        }
        // A lower family bound applies at the same arguments as the family it bounds.
        (_, Type::FamilyApp(app))
            if !app.param.lower.is_empty() && {
                let bounds: Vec<_> = app
                    .param
                    .lower
                    .iter()
                    .filter(|(t, _)| matches!(t, Type::Family { .. }))
                    .map(|(t, _)| crate::ccl::subst::family_at_terms(solver, t, &app.args))
                    .collect();
                matches!(
                    through_bounds(
                        solver,
                        (lhs, sl, rhs, sr),
                        bounds.iter().map(|l| (lhs, sl, l, sr)),
                        cache,
                        scope
                    ),
                    Some(Ok(()))
                )
            } =>
        {
            Ok(())
        }
        (Type::Param(param), _) if !matches!(rhs.former(), Type::Param(q) if q == param) => {
            above_param(solver, lhs, rhs, sl, sr, cache, scope)
        }
        // A whole-family bound always applies. A quantified comparison
        // retains its own domains and needs evidence for this application.
        (Type::FamilyApp(app), _) if !matches!(rhs.former(), Type::FamilyApp(b) if b.param == app.param) => {
            above_param(solver, lhs, rhs, sl, sr, cache, scope)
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
            // Each side's refinements are forced through its own morphism into the ambient
            // frame before comparing (`sl(S₁)` vs `sr(S₂)`), each in its normal form
            // ([`normal_refinement_in`]), which is what refinement equality compares and what
            // the SMT encoder can read, under the type `let`s the morphism holds ([`Ambient`]).
            let lrefs_in_ambient = Ambient::forced(solver, sl, lhs.refinements(), cache);
            constrain_refined(
                solver,
                lhs,
                lbase,
                lrefs_in_ambient,
                &Ambient::default(),
                rhs,
                sl,
                sr,
                cache,
                scope,
            )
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
    lrefs_in_ambient: Ambient,
    guard: &Ambient,
    rhs: &Type,
    sl: &Subst,
    sr: &Subst,
    cache: &mut ConstrainCache,
    scope: &dyn ScopeEnv,
) -> Result<(), ConstrainError> {
    let (rbase, rrefs) = (rhs.peel_refinements(), rhs.refinements());
    // Transported, unlike `deficit`'s members: `smt_sub` below reads both
    // sides' predicates as terms of one formula, so a name has to mean the
    // same thing on both. It is also what makes the entailment decidable at
    // all here — an untransported lhs predicate mentions the `let` binder a
    // discharge edge on `sl` replaces with the bound term.
    let mut lrefs_in_ambient = lrefs_in_ambient;
    let mut rrefs_in_ambient = Ambient::forced(solver, sr, rrefs, cache);
    let mut guard = if cache.scoped_binders.is_empty() || solver.lexical_definitions.is_empty() {
        Cow::Borrowed(guard)
    } else {
        // Closing a bound can bring more binders into the comparison than its
        // original premise names. Read a definition only where its binder stands
        // in the active comparison scope.
        let read = |name: &Name| {
            solver
                .lexical_definitions
                .get(name)
                .filter(|_| cache.scoped_binders.contains(name))
                .map(|definition| Rc::clone(definition.held()))
        };
        lrefs_in_ambient.read_scope(read);
        rrefs_in_ambient.read_scope(read);
        let mut shared_guard = guard.clone();
        shared_guard.read_scope(read);
        Cow::Owned(shared_guard)
    };
    if cache.in_data_domains {
        // A structural elements call reads the same collection as its receiver. Read its
        // settled answer before comparing the detached definitions of the key predicates.
        let mut reading = RefinementScope::default();
        lrefs_in_ambient.read_collection_definitions(&mut reading);
        rrefs_in_ambient.read_collection_definitions(&mut reading);
        if !guard.lets.is_empty() {
            guard.to_mut().read_collection_definitions(&mut reading);
        }
    }
    let guard = guard.as_ref();
    let rrefs_in_ambient = rrefs_in_ambient.apart_from(&lrefs_in_ambient, guard);
    // The refinements rhs requires that no transported lhs layer matches (by `Refinement`'s
    // structural `PartialEq`, each side's read of a type `let`'s binder compared as the
    // definition). The deficit keeps the *untransported* rhs refinements, since the recursive
    // constraint below carries `sr` for them.
    let deficit: RefinementSet = rrefs
        .iter()
        .zip(&rrefs_in_ambient.refinements)
        .filter(|(_, forced)| {
            !lrefs_in_ambient.holds(forced, &rrefs_in_ambient.lets)
                && !guard.holds(forced, &rrefs_in_ambient.lets)
        })
        .map(|(r, _)| r.clone())
        .collect();
    // `0..𝑛` is the `UInt`s below `𝑛`, so a refined `UInt` or wider range is below it
    // exactly when its refinements entail the bound. That bound is a demand the bases
    // carry rather than a refinement layer, so no deficit records it and only the
    // solver decides it. An unrefined pair never reaches this arm: no predicate bounds
    // it, so the base arm's mismatch is already the answer.
    let range_demand = match (lbase, rbase) {
        (Type::Base(BaseType::UInt), Type::UIntRange(_)) => true,
        (Type::UIntRange(a), Type::UIntRange(b)) => a > b,
        _ => false,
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
        && !lrefs_in_ambient.refinements.is_empty()
        && !rrefs.is_empty()
    {
        return Ok(());
    }
    if deficit.is_empty() && !range_demand {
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
        if cache.in_data_domains || cache.probing.is_some() {
            return Ok(());
        }
        let guard = lrefs_in_ambient.with(guard);
        record_guarded_upper(solver, lv, &guard, rhs, sl, sr, cache, scope)
    } else if scope.is_skip_smt() {
        Err(mismatch(solver, lhs, rhs, sl, sr))
    } else if range_demand {
        // Both bases are leaves, so the entailment is the whole edge.
        let assumptions = lrefs_in_ambient.with(guard);
        let scope = super::smt::UnderLets::of(scope, &[&assumptions, &rrefs_in_ambient]);
        let answer = super::smt::smt_sub_at(
            solver,
            lbase,
            rbase,
            &assumptions.refinements,
            &rrefs_in_ambient.refinements,
            &scope,
        );
        if entailed(solver, answer, lhs, rhs, sl, sr)? {
            Ok(())
        } else {
            Err(mismatch(solver, lhs, rhs, sl, sr))
        }
    } else {
        let answer = super::smt::smt_sub_guarded(
            solver,
            lbase,
            &lrefs_in_ambient.refinements,
            &guard.refinements,
            &rrefs_in_ambient.refinements,
            &super::smt::UnderLets::of(scope, &[&lrefs_in_ambient, guard, &rrefs_in_ambient]),
        );
        if entailed(solver, answer, lhs, rhs, sl, sr)? {
            constrain_go(solver, lbase, rbase, sl, sr, cache, scope)
        } else {
            Err(mismatch(solver, lhs, rhs, sl, sr))
        }
    }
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
    guard: &Ambient,
    rhs: &Type,
    sl: &Subst,
    sr: &Subst,
    cache: &mut ConstrainCache,
    scope: &dyn ScopeEnv,
) -> Result<(), ConstrainError> {
    // An upper bound sits at or below its holder's level, as the upper-bound arm keeps it.
    use super::levels::{Placement, placement};
    let rhs = match placement(solver, rhs, lv.level(solver)) {
        Placement::Fits => rhs.clone(),
        Placement::Extrude => extrude(solver, rhs, false, lv.level(solver)),
        Placement::Escapes(param) => return Err(ConstrainError::TypeParamEscapes { param }),
    };
    let entry = GuardedBound {
        guard: guard.as_guard(),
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
        let closed = close_guarded(solver, lv, low, &entry, false, cache, scope);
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
    incoming_lower: bool,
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
    let low_subst = Subst::then_on_type(solver, &low.ty_subst, &tau_l, &low.ty);
    let upper_subst = Subst::then_on_type(solver, &entry.bound.ty_subst, &tau_u, &entry.bound.ty);
    let lrefs_in_ambient = Ambient::forced(solver, &low_subst, low.ty.refinements(), cache);
    let guard = Ambient::of_guard(solver, &entry.guard, &tau_u, cache)
        .apart_from(&lrefs_in_ambient, &Ambient::default())
        .without_held_by(&lrefs_in_ambient);
    let into = if incoming_lower { &tau_l } else { &tau_u };
    cache.with_origins((low.origin, entry.bound.origin), |cache| {
        under_renamed_comparison(solver, cache, scope, into, |solver, cache, scope| {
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

/// Refinements in the ambient frame where two sides of an edge meet, each forced through its
/// side's morphism in its normal form ([`normal_refinement_in`]), and the type `let`s they read,
/// outermost first. A morphism's `let` exit is held ([`Subst::force_refinement_holding`]): a
/// refinement keeps reading the binder, a comparison reads the read as the definition
/// ([`crate::ccl::ty::refinement_eq_under_lets`]), and the solver assumes the binder equals it
/// ([`super::smt::UnderLets`]).
#[derive(Clone, Debug, Default)]
pub(super) struct Ambient {
    pub(super) refinements: Vec<Refinement>,
    pub(super) lets: Vec<crate::ccl::ty::TypeLetExit>,
}

impl Ambient {
    /// `refinements` forced through `s`.
    fn forced(
        solver: &mut Solver,
        s: &Subst,
        refinements: &[Refinement],
        cache: &ConstrainCache,
    ) -> Ambient {
        let s = cache.refinement_subst(s);
        let bare = s.without_lets();
        let refinements: Vec<Refinement> = refinements
            .iter()
            .map(|r| {
                let forced = bare.force_refinement(solver, r);
                normal_refinement_in(solver, &forced)
            })
            .collect();
        let lets = if s.has_lets() {
            s.lets_read_by(
                refinements
                    .iter()
                    .flat_map(|r| crate::ccl::ccl_utils::free_names(&r.predicate)),
            )
        } else {
            Vec::new()
        };
        Ambient { refinements, lets }
    }

    fn read_scope(
        &mut self,
        definition_of: impl Fn(&Name) -> Option<Rc<crate::ccl::ty::HeldTerm>>,
    ) {
        let reads = self
            .refinements
            .iter()
            .flat_map(|r| crate::ccl::ccl_utils::free_names(&r.predicate));
        let definitions = super::held::read_definitions(
            reads,
            crate::ccl::free_names::EVERY_READ,
            |name| {
                self.lets
                    .iter()
                    .find(|(n, _)| n == name)
                    .map(|(_, term)| Rc::clone(term))
            },
            definition_of,
        );
        self.lets.extend(definitions);
    }

    fn read_collection_definitions(&mut self, reading: &mut RefinementScope) {
        for (_, definition) in &mut self.lets {
            reading.read_collection_calls(definition);
        }
    }

    /// The refinements a guarded bound's guard states ([`Self::as_guard`]), moved through `s`.
    fn of_guard(solver: &mut Solver, guard: &Type, s: &Subst, cache: &ConstrainCache) -> Ambient {
        let s = cache.refinement_subst(s);
        let moved = if s.is_id() {
            guard.clone()
        } else {
            s.apply_type_in(solver, guard)
        };
        let (lets, under) = crate::ccl::ty::TypeLet::peel(&moved);
        Ambient {
            refinements: under
                .refinements()
                .iter()
                .map(|r| normal_refinement_in(solver, r))
                .collect(),
            lets: lets
                .iter()
                .map(|l| (l.name.clone(), Rc::clone(&l.definition)))
                .collect(),
        }
    }

    /// These refinements as the type a guarded bound stores, `let 𝐿 in {_ | 𝑅}`
    /// ([`GuardedBound::guard`]).
    fn as_guard(&self) -> Type {
        let lets: Vec<crate::ccl::ty::TypeLet> = self
            .lets
            .iter()
            .map(|(n, d)| crate::ccl::ty::TypeLet::new(n.clone(), Rc::clone(d), Type::Hole))
            .collect();
        let lets: Vec<&crate::ccl::ty::TypeLet> = lets.iter().collect();
        crate::ccl::ty::TypeLet::innermost_each(
            &lets,
            Type::refined(Type::Hole, self.refinements.iter().cloned().collect()),
        )
    }

    /// Whether `r`, read under `lets`, is one of these refinements.
    fn holds(&self, r: &Refinement, lets: &[crate::ccl::ty::TypeLetExit]) -> bool {
        self.refinements
            .iter()
            .any(|l| crate::ccl::ty::refinement_eq_under_lets(l, &self.lets, r, lets))
    }

    /// These refinements and `other`'s, under both's `let`s, each refinement once.
    fn with(mut self, other: &Ambient) -> Ambient {
        for r in &other.refinements {
            if !self.holds(r, &other.lets) {
                self.refinements.push(r.clone());
            }
        }
        for l in &other.lets {
            if !self.lets.iter().any(|(n, _)| *n == l.0) {
                self.lets.push(l.clone());
            }
        }
        self
    }

    /// These refinements without the ones `other` holds.
    fn without_held_by(mut self, other: &Ambient) -> Ambient {
        let lets = self.lets.clone();
        self.refinements.retain(|r| !other.holds(r, &lets));
        self
    }

    /// These refinements with each `let` binder that `a` or `b` binds to another definition
    /// renamed apart, so one name means one definition across the three, as the solver reads
    /// them in one query. Copies of a `let` whose definition a substitution rewrote bind one
    /// name to two definitions.
    fn apart_from(self, a: &Ambient, b: &Ambient) -> Ambient {
        let clashes = |n: &Name, d: &Rc<crate::ccl::ty::HeldTerm>| {
            a.lets.iter().chain(&b.lets).any(|(m, e)| {
                m == n && !Rc::ptr_eq(d, e) && !crate::ccl::eq_term_modulo_ty_slots(d, e)
            })
        };
        let renames: Vec<(Name, Name)> = self
            .lets
            .iter()
            .filter(|(n, d)| clashes(n, d))
            .map(|(n, _)| (n.clone(), Name::fresh_like(n)))
            .collect();
        if renames.is_empty() {
            return self;
        }
        let rename = |e: &crate::ccl::TypedExpr| {
            renames
                .iter()
                .fold(e.clone_preserving_ids(), |e, (from, to)| {
                    Subst::rename(from.clone(), to.clone()).apply_expr(&e)
                })
        };
        Ambient {
            refinements: self
                .refinements
                .iter()
                .map(|r| {
                    Refinement::born(crate::ccl::ty::HeldTerm::derived(
                        rename(&r.predicate),
                        &r.predicate,
                    ))
                })
                .collect(),
            lets: self
                .lets
                .iter()
                .map(|(n, d)| {
                    let n = renames
                        .iter()
                        .find(|(from, _)| from == n)
                        .map_or_else(|| n.clone(), |(_, to)| to.clone());
                    (n, crate::ccl::ty::HeldTerm::new(rename(d)))
                })
                .collect(),
        }
    }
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

/// The level at which `holder` may record an edge carrying `content`. A barrier and an
/// ordinary variable record on the ordinary one, so only that variable can demand extrusion.
fn recording_level(solver: &Solver, holder: &Type, content: &Type) -> Option<Level> {
    if let Type::Infer(v) = holder
        && (!v.is_barrier() || !is_ordinary_var(content))
    {
        Some(v.level(solver))
    } else {
        None
    }
}

/// `ty` as seen from `target_level`: each solver variable deeper than it replaced by its proxy
/// there, related to it on the side its position stands on under `pol` ([`Extruding`]).
pub fn extrude(solver: &mut Solver, ty: &Type, pol: bool, target_level: Level) -> Type {
    transport(
        solver,
        ty,
        Side::of(pol),
        &mut Extruding {
            level: target_level,
        },
    )
}

/// Extrusion as a mode of the walk every copy uses ([`super::transport`]): each solver variable
/// deeper than `level` stands as its proxy there, related to the original on the side its
/// position stands on ([`proxy_of`]), and every name stays, since a proxy is its original read at
/// a shallower level.
pub(crate) struct Extruding {
    pub(crate) level: Level,
}

impl Transport for Extruding {
    fn level_summary<'a>(
        &mut self,
        solver: &Solver,
        ty: &'a Type,
    ) -> super::levels::LevelSummary<'a> {
        super::levels::LevelSummary::new(solver, ty, super::levels::Purpose::Bound)
    }

    fn reaches(&mut self, _ty: &Type, level: Level) -> bool {
        level > self.level
    }

    fn reaches_held_term(&mut self, _solver: &Solver, _term: &crate::ccl::ty::HeldTerm) -> bool {
        false
    }

    fn var(&mut self, solver: &mut Solver, v: &Rc<InferVar>, side: Side) -> Type {
        match side {
            Side::Pos | Side::Neg if v.is_barrier() => {
                barrier_proxy(solver, v, side == Side::Pos, self.level)
            }
            _ => Type::Infer(proxy_of(solver, v, side.directions(), self.level)),
        }
    }

    fn kind(
        &mut self,
        solver: &mut Solver,
        k: &Rc<crate::ccl::ty::FunKindVar>,
        side: Side,
    ) -> Rc<crate::ccl::ty::FunKindVar> {
        proxy_of(solver, k, side.directions(), self.level)
    }

    fn capability_var(
        &mut self,
        solver: &mut Solver,
        v: &Rc<crate::ccl::capabilities::CapabilityVar>,
        side: Side,
    ) -> Rc<crate::ccl::capabilities::CapabilityVar> {
        let directions = side.directions();
        let proxy = proxy_of(solver, v, directions, self.level);
        // Extrusion exposes the proxy in a type. Record each judgment
        // even if propagation already created its link.
        if proxy.uid != v.uid {
            for &positive in directions {
                let (target, source) = if positive { (&proxy, v) } else { (v, &proxy) };
                target.remember_flow(solver, source, Filter::default());
            }
        }
        proxy
    }

    // An ordering requirement's proof state is its run's, which a proxy reads where the
    // original stands.
    fn ordering(
        &mut self,
        _solver: &mut Solver,
        r: &crate::ccl::capabilities::Requirement,
    ) -> crate::ccl::capabilities::Requirement {
        r.clone()
    }

    fn raised(
        &mut self,
        raised: &crate::ccl::capabilities::Raised,
        ty: Type,
    ) -> crate::ccl::capabilities::Raised {
        crate::ccl::capabilities::Raised {
            ty,
            ..raised.clone()
        }
    }

    fn label(&mut self, name: &Name) -> Name {
        name.clone()
    }

    fn witness(&mut self, w: &crate::ccl::ty::WitnessId) -> crate::ccl::ty::WitnessId {
        *w
    }

    // A channel's level does not take part in its identity ([`crate::ccl::ChanLevel`]): the
    // proxy reads the same channel.
    fn chan_dom(&mut self, _solver: &mut Solver, ty: &Type) -> Type {
        ty.clone()
    }

    // `constrain_go` refuses an edge carrying a parameter below its level before it extrudes
    // (`placement`), so a parameter extrusion reaches is one the target may name.
    fn param(&mut self, _solver: &mut Solver, ty: &Type) -> Type {
        ty.clone()
    }

    fn family_app(&mut self, solver: &mut Solver, ty: &Type) -> Type {
        let Type::FamilyApp(app) = ty else {
            unreachable!("a family application")
        };
        Type::FamilyApp(crate::ccl::ty::FamilyApp::new(
            Rc::clone(&app.param),
            super::transport::transport_family_args(solver, app, self),
        ))
    }

    fn poly(
        &mut self,
        solver: &mut Solver,
        ty: &Type,
        summary: &super::levels::LevelSummary<'_>,
    ) -> Type {
        let Type::Poly(poly) = ty else {
            unreachable!("a polymorphic type")
        };
        Type::Poly(Rc::new(poly.map_types(|ty| {
            super::transport::transport_at(solver, ty, Side::Both, self, summary)
        })))
    }

    // A family's domains are index types and stand on both sides, as an invariant argument does;
    // the body stands on the family's side, its binders staying its own.
    fn family(
        &mut self,
        solver: &mut Solver,
        ty: &Type,
        side: Side,
        summary: &super::levels::LevelSummary<'_>,
    ) -> Type {
        let Type::Family { binders, body } = ty else {
            unreachable!("a family")
        };
        Type::Family {
            binders: binders
                .iter()
                .map(|(name, t)| {
                    (
                        name.clone(),
                        super::transport::transport_at(solver, t, Side::Both, self, summary),
                    )
                })
                .collect(),
            body: Box::new(super::transport::transport_at(
                solver, body, side, self, summary,
            )),
        }
    }
}

/// A barrier variable's proxy at `target_level` on `pol`'s side.
///
/// A barrier variable's proxy is a barrier variable at the target level over the
/// original's bounds, each extruded at `pol`, standing where the original does. Both
/// lists extrude at the same polarity: a positive extrusion widens the lowers, so the
/// resolution can only grow, and widens the uppers it is checked against with it; a
/// negative one narrows both. An ordinary proxy would close the original's lowers,
/// refinements naming its opaque binders included, against what it flows into.
///
/// The proxy is linked to the original through a fresh variable `?v` at the target
/// level: `B <: ?v <: B'` at a positive extrusion, `B' <: ?v <: B` at a negative one.
/// A bound reaching `B` after a positive extrusion then reaches `B'` through the
/// barrier checks: `B`'s resolution is checked against `?v`, which records it as a
/// lower bound of `?v`, and compacting `B'` reads the lower bounds of `?v`, one of its
/// own lowers. A negative extrusion mirrors it with `B` and `B'` exchanged.
fn barrier_proxy(
    solver: &mut Solver,
    barrier: &Rc<InferVar>,
    pol: bool,
    target_level: Level,
) -> Type {
    if let Some(existing) = solver
        .proxies
        .get(barrier.held_key(), target_level, pol)
        .and_then(<Rc<InferVar> as HeldKind>::from_held)
        .cloned()
    {
        return Type::Infer(existing);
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
    solver.proxies.insert(
        barrier.held_key(),
        target_level,
        pol,
        Rc::clone(&fresh).into_held(),
    );
    // Snapshot bounds before recursing, as the `Infer` arm does.
    let lows = Rc::clone(barrier.bounds(solver).lower());
    let ups = barrier.barrier_uppers(solver);
    let extrude_bound = |solver: &mut Solver, b: &Bound| Bound {
        origin: b.origin,
        self_subst: b.self_subst.clone(),
        ty: extrude(solver, &b.ty, pol, target_level),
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

/// Place `proxy`, standing for `original` at `target_level`, under what `original` is placed
/// under, each kind deeper than the target through its proxy there: a proxy names nothing deeper
/// than itself. A kind's proxy binds that kind's binders, so the names the proxy may read are the
/// original's.
fn inherit_placement_at(
    solver: &mut Solver,
    original: &InferVar,
    proxy: &InferVar,
    target_level: Level,
) {
    let mut proxies = HashMap::new();
    for kind in original.witness_scope_kinds(solver) {
        if kind.home().is_some() && kind.level(solver) > target_level {
            let p = proxy_of(solver, &kind, &[true, false], target_level);
            proxies.insert(kind.uid, p);
        }
    }
    proxy.inherit_witness_placement_renamed(
        solver,
        original,
        |k| proxies.get(&k.uid).cloned().unwrap_or_else(|| Rc::clone(k)),
        |w| *w,
    );
}

/// A sort of solver variable that crosses levels through proxies ([`proxy_of`]).
///
/// A proxy is a fresh variable at the shallower level related to its original by an edge,
/// across which what the original knows on the edge's side reaches the proxy: a positive proxy
/// (`original <: proxy`) holds what flows into the original, and a negative one
/// (`proxy <: original`) what the original demands. A sort says how its variable is minted and
/// what crossing the edge gives the proxy, now and as the original learns more; finding,
/// reusing and registering proxies is [`proxy_of`]'s, one rule for every sort.
pub(crate) trait Proxied: HeldKind + Clone {
    /// The level the variable stands at.
    fn standing(&self, solver: &Solver) -> Level;
    /// Whether a run owns the variable: one lowering minted is the program's, at level 0.
    fn owned(&self) -> bool;
    /// A new variable at `level` to stand for `original`, related to nothing yet. `directions`
    /// are those the proxy is minted for.
    fn mint(solver: &mut Solver, original: &Self, directions: &[bool], level: Level) -> Self;
    /// What the proxy holds whichever way it is related, once it is registered, so a cycle back
    /// to the original reaches the proxy.
    fn furnish(_solver: &mut Solver, _original: &Self, _proxy: &Self, _level: Level) {}
    /// Relate `proxy` to `original` in `positive`'s direction, giving it what the original
    /// holds on that side.
    fn link(solver: &mut Solver, original: &Self, proxy: &Self, positive: bool, level: Level);
}

/// `original` as seen from `level`: itself where it stands at or below `level`, and otherwise
/// its proxy there, related to it in each of `directions`.
///
/// One proxy stands for an original at a level in a direction while the scope that minted it is
/// live ([`super::proxies::Proxies`]). An existing proxy for one of `directions` serves them all:
/// the directions it lacks are added to it rather than minting another. Every sort crosses by
/// this one rule; what crossing gives the proxy is the sort's ([`Proxied`]).
pub(crate) fn proxy_of<P: Proxied>(
    solver: &mut Solver,
    original: &P,
    directions: &[bool],
    level: Level,
) -> P {
    if !original.owned() || original.standing(solver) <= level {
        return original.clone();
    }
    // A proxy's link extrudes what the original holds on its side, which reaches other variables'
    // proxies in turn, so a chain of bounds is a chain of frames: grow on demand, as a copy does.
    stacker::maybe_grow(512 * 1024, 1024 * 1024, || {
        mint_or_reuse_proxy(solver, original, directions, level)
    })
}

/// [`proxy_of`] for an original deeper than `level`.
fn mint_or_reuse_proxy<P: Proxied>(
    solver: &mut Solver,
    original: &P,
    directions: &[bool],
    level: Level,
) -> P {
    let key = original.held_key();
    let existing = directions.iter().find_map(|d| {
        solver
            .proxies
            .get(key, level, *d)
            .and_then(P::from_held)
            .cloned()
    });
    let proxy = match existing {
        Some(proxy) => proxy,
        None => {
            let proxy = P::mint(solver, original, directions, level);
            // Registered for its first direction before anything is read from the original, so
            // a cycle back to the original finds the proxy.
            solver
                .proxies
                .insert(key, level, directions[0], proxy.clone().into_held());
            P::furnish(solver, original, &proxy, level);
            proxy
        }
    };
    link_proxy(solver, original, &proxy, directions, level);
    proxy
}

/// Relate `proxy`, standing for `original` at `level`, in each of `directions` it is not yet
/// related in ([`Proxied::link`]), registering it for each.
fn link_proxy<P: Proxied>(
    solver: &mut Solver,
    original: &P,
    proxy: &P,
    directions: &[bool],
    level: Level,
) {
    let key = original.held_key();
    for &positive in directions {
        if solver
            .proxies
            .linked(key, level, positive, &proxy.held_key())
        {
            continue;
        }
        solver
            .proxies
            .insert(key, level, positive, proxy.clone().into_held());
        solver.proxies.mark_linked(key, level, positive);
        P::link(solver, original, proxy, positive, level);
    }
}

impl Proxied for Rc<InferVar> {
    fn standing(&self, solver: &Solver) -> Level {
        self.level(solver)
    }

    fn owned(&self) -> bool {
        self.home().is_some()
    }

    fn mint(solver: &mut Solver, tv: &Self, directions: &[bool], level: Level) -> Self {
        // Each field of the original, and what the proxy makes of it.
        let crate::ccl::infer_var::InferVarFields {
            // The proxy's own.
            uid: (),
            // The target level.
            level: (),
            // Minted by this solver.
            home: (),
            // The original's: the bounds copied across the link close against the same scope.
            telescope: (),
            // None: a barrier variable extrudes in its own arm.
            opaque: (),
            // Related to the original, and the side each direction reads copied ([`Self::link`]).
            bounds: (),
            // The proxy of the original's funkind variable, in the same directions.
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
            // `inherit_placement_at`.
            witness_scopes: (),
            // None: a barrier variable extrudes in its own arm.
            barrier: (),
        } = tv.fields(solver);
        // The proxy stands over its original's kind's proxy, which holds what that kind knows
        // on each direction's side and binds its binders.
        let kind = proxy_of(solver, tv.fun_kind(), directions, level);
        let nvs = InferVar::fresh_over(solver, level, &tv.telescope, kind);
        inherit_placement_at(solver, tv, &nvs, level);
        nvs.inherit_stands_for(solver, tv);
        if tv.names_domain(solver) {
            nvs.mark_named_domain(solver);
        }
        copy_watches(solver, tv, &nvs);
        nvs
    }

    fn furnish(solver: &mut Solver, tv: &Self, nvs: &Self, level: Level) {
        // Kinding constraints ride along whichever way the proxy is related. The proxy stands in
        // for the original wherever the outer scope reads it, and "must inhabit 𝐾" is a property
        // of what that resolves to, not of a direction of flow: a one-sided copy would let a
        // scope boundary launder the constraint away. The kind's own type children cross as an
        // invariant position does.
        let kinds = tv.bounds(solver).type_kinds.clone();
        let carried: Vec<_> = kinds
            .iter()
            .map(|k| k.map_children(|t| extrude_invariant(solver, t, level)))
            .collect();
        nvs.bounds_mut(solver).type_kinds = carried;
    }

    fn link(solver: &mut Solver, tv: &Self, nvs: &Self, positive: bool, level: Level) {
        // The kinds are related in the same direction.
        link_proxy(solver, tv.fun_kind(), nvs.fun_kind(), &[positive], level);
        // The side of the original's bounds the direction reads, without the link to this
        // proxy itself, which a reused proxy's other direction may have put there.
        let not_proxy = |b: &Bound| !matches!(&b.ty, Type::Infer(v) if v.uid == nvs.uid);
        if positive {
            // `tv <: proxy`: the proxy holds what flows into the original.
            let lows: Vec<Bound> = tv
                .bounds(solver)
                .lower()
                .iter()
                .filter(|b| not_proxy(b))
                .cloned()
                .collect();
            tv.bounds_mut(solver)
                .upper_mut()
                .push(Bound::conc(Type::Infer(Rc::clone(nvs))));
            // Each bound's substitutions are kept as the original's bound holds them
            // (`src/ccl/design/type-inference.md`, "Copying solver state").
            let new_lows: Vec<_> = lows
                .iter()
                .map(|b| Bound {
                    origin: b.origin,
                    self_subst: b.self_subst.clone(),
                    ty: extrude(solver, &b.ty, true, level),
                    ty_subst: b.ty_subst.clone(),
                    rendered: Default::default(),
                })
                .collect();
            nvs.bounds_mut(solver).lower_mut().extend(new_lows);
            let incoming = tv.bounds(solver).incoming_variables().to_vec();
            for other in incoming {
                let other = proxy_of(solver, &other, &[true], level);
                if other.level(solver) == level {
                    nvs.record_incoming_variable(solver, other);
                }
            }
        } else {
            // `proxy <: tv`: the proxy holds what the original demands, its guarded bounds too.
            let ups: Vec<Bound> = tv
                .bounds(solver)
                .upper()
                .iter()
                .filter(|b| not_proxy(b))
                .cloned()
                .collect();
            tv.bounds_mut(solver)
                .lower_mut()
                .push(Bound::conc(Type::Infer(Rc::clone(nvs))));
            let new_ups: Vec<_> = ups
                .iter()
                .map(|b| Bound {
                    origin: b.origin,
                    self_subst: b.self_subst.clone(),
                    ty: extrude(solver, &b.ty, false, level),
                    ty_subst: b.ty_subst.clone(),
                    rendered: Default::default(),
                })
                .collect();
            nvs.bounds_mut(solver).upper_mut().extend(new_ups);
            let guarded = extrude_guarded(solver, tv, false, level);
            nvs.bounds_mut(solver).guarded_upper.extend(guarded);
        }
    }
}

impl Proxied for Rc<crate::ccl::ty::FunKindVar> {
    fn standing(&self, solver: &Solver) -> Level {
        self.level(solver)
    }

    fn owned(&self) -> bool {
        self.home().is_some()
    }

    fn mint(solver: &mut Solver, kind: &Self, _directions: &[bool], level: Level) -> Self {
        // Binding the original's binders ([`crate::ccl::ty::FunKindVar::proxy`]): the parts of
        // the function type it stands in name them, and so do the telescopes of the variables in
        // those parts, which a proxy variable inherits.
        crate::ccl::ty::FunKindVar::proxy(solver, level, kind)
    }

    fn link(solver: &mut Solver, kind: &Self, proxy: &Self, positive: bool, _level: Level) {
        // `original <: proxy` for a positive link and `proxy <: original` for a negative one,
        // stored on the original, the deeper end, as every edge to a shallower kind is.
        kind.record(solver, FunKind::Var(Rc::clone(proxy)), !positive);
    }
}

impl Proxied for Rc<crate::ccl::capabilities::CapabilityVar> {
    fn standing(&self, solver: &Solver) -> Level {
        self.level(solver)
    }

    fn owned(&self) -> bool {
        self.home().is_some()
    }

    fn mint(solver: &mut Solver, original: &Self, _directions: &[bool], level: Level) -> Self {
        crate::ccl::capabilities::CapabilityVar::fresh(solver, level, &original.telescope)
    }

    fn link(solver: &mut Solver, original: &Self, proxy: &Self, positive: bool, _level: Level) {
        // The edge itself carries what crosses: an edge out of the deeper original pushes what
        // it holds, now and as it arrives, and one into it is read where it is resolved and
        // gives the proxy what the original demands of what arrives, as a type variable's
        // negative link gives its upper bounds ([`crate::ccl::capabilities::relate`]).
        let filter = Filter::default();
        if positive {
            proxy.flow(solver, original, filter);
        } else {
            // What flows into the original at the lower level flows into the proxy: an input
            // each use supplies to it is supplied to the proxy.
            original.link_input_proxy(solver, proxy);
            original.flow(solver, proxy, filter);
        }
    }
}

/// `kind` as seen from `target_level`, a part of what a kind proxy holds: a variable deeper than
/// it through its own proxy on `positive`'s side, and a sum's candidates on both sides.
fn extrude_kind_part(
    solver: &mut Solver,
    kind: &FunKind,
    positive: bool,
    target_level: Level,
) -> FunKind {
    transport_fun_kind(
        solver,
        kind,
        Side::of(positive),
        &mut Extruding {
            level: target_level,
        },
    )
}

pub(super) struct KindRangeDelivery {
    source: Rc<crate::ccl::ty::FunKindVar>,
    receiver: Rc<crate::ccl::ty::FunKindVar>,
    lower: bool,
}

/// Install a scheme's copied bounds before extrusion reads any of its copied variables.
pub(in crate::ccl::infer) fn with_deferred_kind_delivery<T>(
    solver: &mut Solver,
    install: impl FnOnce(&mut Solver) -> T,
) -> T {
    if solver.deferred_kind_deliveries.is_some() {
        return install(solver);
    }
    solver.deferred_kind_deliveries = Some(Default::default());
    let result = install(solver);
    let pending = solver
        .deferred_kind_deliveries
        .take()
        .expect("the copy owns its pending deliveries");
    for KindRangeDelivery {
        source,
        receiver,
        lower,
    } in pending
    {
        deliver_kind_bounds(solver, &source, &receiver, lower);
    }
    result
}

/// Deliver the still-unread bounds on one side of a deeper kind to the receiver.
pub(crate) fn deliver_kind_bounds(
    solver: &mut Solver,
    source: &Rc<crate::ccl::ty::FunKindVar>,
    receiver: &Rc<crate::ccl::ty::FunKindVar>,
    lower: bool,
) {
    let level = receiver.level(solver);
    if source.level(solver) <= level {
        return;
    }
    if !Rc::ptr_eq(source.binders_owner(), receiver.binders_owner())
        && !kind_range_stays_in_scope(solver, source, receiver, lower)
    {
        return;
    }
    if let Some(pending) = &mut solver.deferred_kind_deliveries {
        pending.push(KindRangeDelivery {
            source: Rc::clone(source),
            receiver: Rc::clone(receiver),
            lower,
        });
        return;
    }
    for bound in receiver.take_kind_range_bounds(solver, source, lower) {
        let part = extrude_kind_part(solver, &bound.other, lower, level);
        receiver.record_bound(solver, bound.with_kind(part), lower);
    }
}

/// An incidence can cross levels after lowering. Its bounds can reach the receiver
/// directly if the edge is in the same scope and no intervening proxy carries them.
fn kind_range_stays_in_scope(
    solver: &Solver,
    source: &Rc<crate::ccl::ty::FunKindVar>,
    receiver: &crate::ccl::ty::FunKindVar,
    lower: bool,
) -> bool {
    source.telescope.iter().eq(receiver.telescope.iter())
        && source.recorded_bounds(solver, !lower).iter().any(|edge| {
            matches!(&edge.other, FunKind::Var(k) if k.uid == receiver.uid) && edge.frame().is_id()
        })
        && receiver.recorded_bounds(solver, lower).iter().all(|edge| {
            !matches!(&edge.other, FunKind::Var(k)
                if Rc::ptr_eq(k.binders_owner(), source.binders_owner()))
        })
}

/// A lower fact crosses to the kinds above the original and an upper fact to those below it.
pub(crate) fn push_kind_bounds(
    solver: &mut Solver,
    original: &Rc<crate::ccl::ty::FunKindVar>,
    lower: bool,
) {
    for proxy in kind_receivers(solver, original, lower) {
        deliver_kind_bounds(solver, original, &proxy, lower);
    }
}

fn kind_receivers(
    solver: &Solver,
    original: &crate::ccl::ty::FunKindVar,
    lower: bool,
) -> Vec<Rc<crate::ccl::ty::FunKindVar>> {
    let level = original.level(solver);
    original
        .recorded_bounds(solver, !lower)
        .iter()
        .filter_map(|bound| match &bound.other {
            FunKind::Var(p) if p.home().is_some() && p.level(solver) < level => Some(Rc::clone(p)),
            _ => None,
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
    use super::held::{HeldRewriter, HoldsSolverState, rewrite_held_term};
    struct Channels<'a> {
        level: Level,
        memo: &'a crate::ccl::ccl_utils::PredMemo,
    }
    impl HeldRewriter for Channels<'_> {
        fn type_node(&mut self, ty: &mut Type) -> bool {
            if let Type::ChanDom(_, at) = ty
                && at.0 > self.level
            {
                at.0 = self.level;
                true
            } else {
                false
            }
        }

        fn held_term(&mut self, held: &mut dyn crate::ccl::ty::TermHolder) -> bool {
            let memo = self.memo;
            rewrite_held_term(memo, held, |term| term.rewrite_held(self))
        }
    }
    let memo = crate::ccl::ccl_utils::PredMemo::replacing();
    ty.rewrite_held(&mut Channels { level, memo: &memo });
}

fn lower_var_levels(solver: &mut Solver, ty: &Type, level: Level) {
    use super::held::{Held, HoldsSolverState};
    use super::levels::LowerHandles;

    let mut walk = LowerHandles::default();
    let mut lowered_kinds = Vec::new();
    ty.walk_held(&mut walk);
    while let Some(held) = walk.pending.pop() {
        if held.level(solver).is_none_or(|at| at <= level) {
            continue;
        }
        match held {
            Held::Infer(v) => {
                // Lowering an inference variable also lowers its kind. Visit that kind's
                // recorded state before the level change can hide it from the worklist.
                lower_kind_levels(solver, v.fun_kind(), level, &mut walk, &mut lowered_kinds);
                v.lower_level(solver, level);
                let deeper: std::collections::HashSet<_> = v
                    .bounds(solver)
                    .incoming_variables()
                    .iter()
                    .filter(|u| u.level(solver) > level)
                    .map(|u| u.uid)
                    .collect();
                if !deeper.is_empty() {
                    v.bounds_mut(solver)
                        .retain_incoming(|u| !deeper.contains(&u.uid));
                }
                let bounds = v.bounds(solver);
                for b in bounds
                    .lower()
                    .iter()
                    .chain(bounds.upper().iter())
                    .chain(bounds.guarded_upper.iter().map(|g| &g.bound))
                {
                    b.ty.walk_held(&mut walk);
                    b.self_subst.walk_held_payloads(&mut walk);
                    b.ty_subst.walk_held_payloads(&mut walk);
                }
                for guarded in &bounds.guarded_upper {
                    guarded.guard.walk_held(&mut walk);
                }
                for kind in &bounds.type_kinds {
                    for child in kind.children() {
                        child.walk_held(&mut walk);
                    }
                }
            }
            Held::FunKind(k) => lower_kind_levels(solver, &k, level, &mut walk, &mut lowered_kinds),
            Held::Capability(v) => {
                if v.is_quantified() {
                    continue;
                }
                v.lower_level(solver, level);
                v.walk_recorded_held(solver, &mut walk);
            }
            Held::Ordering(_) | Held::Obligation(_) => unreachable!("not a level-bearing variable"),
        }
    }
    // A kind reached from an incoming source may have lowered along with the receiver.
    // Deliver after the walk settles their relative levels.
    for receiver in lowered_kinds {
        for (source, lower) in receiver.incoming_kind_deliveries(solver) {
            deliver_kind_bounds(solver, &source, &receiver, lower);
        }
    }
}

fn lower_kind_levels(
    solver: &mut Solver,
    kind: &Rc<crate::ccl::ty::FunKindVar>,
    level: Level,
    walk: &mut super::levels::LowerHandles,
    lowered_kinds: &mut Vec<Rc<crate::ccl::ty::FunKindVar>>,
) {
    use super::held::HoldsSolverState;
    if kind.is_quantified() || kind.level(solver) <= level {
        return;
    }
    kind.lower_level(solver, level);
    lowered_kinds.push(Rc::clone(kind));
    for (other, subst) in kind
        .lower_edges(solver)
        .into_iter()
        .chain(kind.upper_edges(solver))
    {
        other.walk_held(walk);
        subst.walk_held_payloads(walk);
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
) -> Vec<GuardedBound> {
    let guarded = tv.bounds(solver).guarded_upper.clone();
    guarded
        .into_iter()
        .map(|g| GuardedBound {
            guard: g.guard,
            bound: Bound {
                origin: g.bound.origin,
                self_subst: g.bound.self_subst.clone(),
                ty: extrude(solver, &g.bound.ty, pol, target_level),
                ty_subst: g.bound.ty_subst.clone(),
                rendered: Default::default(),
            },
        })
        .collect()
}

/// Extrusion for an invariant position, a history's function and a sum's candidates: every
/// variable `ty` holds deeper than `target_level` crosses through a proxy related to it in both
/// directions ([`Extruding`]).
fn extrude_invariant(solver: &mut Solver, ty: &Type, target_level: Level) -> Type {
    transport(
        solver,
        ty,
        Side::Both,
        &mut Extruding {
            level: target_level,
        },
    )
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
    use crate::ccl::infer::solver::test_helpers::{record, refined, variant};
    use crate::ccl::infer::solver::{coalesce_compact, compact_type, fresh_var, fun, prim};
    use crate::ccl::subst::Subst;
    use crate::ccl::{
        BaseType, BinOpKind, CompareKind, Lit, Name, Refinement, Type, TypedExpr, TypedExprNode,
    };

    #[test]
    fn premise_scope_assumes_only_a_binders_positive_type() {
        let solver = &mut Solver::new();
        let name = Name::fresh("x");
        let variable = Type::Infer(InferVar::fresh(solver, 0));
        let range = Type::UIntRange(3);
        let mut cache = ConstrainCache::new();
        constrain_subtype(solver, &variable, &range, &mut cache).unwrap();
        let scope = ScopeWithBinders {
            outer: &super::super::smt::NoScope,
            bindings: vec![(name.clone(), variable.clone(), Subst::id())],
            declared: false,
        };
        assert_eq!(scope.binder_type(solver, &name), None);

        constrain_subtype(solver, &range, &variable, &mut cache).unwrap();
        assert_eq!(scope.binder_type(solver, &name), Some(range));
    }

    #[test]
    fn codomain_bounds_read_the_binders_of_the_instance() {
        use crate::ccl::infer_var::Telescope;
        use crate::ccl::ty::{CollectionProjection, HeldTerm};

        let solver = &mut Solver::new();
        let index = Name::raw("index");
        let actual = Name::raw("actual");
        let holder = InferVar::fresh_in(solver, 1, &Telescope::empty().extended(index.clone()));
        let arg = TypedExpr::var(actual.clone());
        let projection = Type::CollectionProjection(CollectionProjection::witness_at(
            HeldTerm::new(arg.clone_preserving_ids()),
            0,
        ));
        let mut cache = ConstrainCache::new();
        cache.scoped_binders.push(actual.clone());

        let applied = Bound::edge(
            solver,
            Subst::discharge(index, arg),
            projection.clone(),
            Subst::id(),
        );
        assert!(crossed_scoped_binders(solver, &holder, &applied, &cache).is_empty());
        assert!(scoped_binder_gap(solver, &holder, &applied, &cache).is_none());

        let whole = Bound::conc(projection);
        assert_eq!(
            crossed_scoped_binders(solver, &holder, &whole, &cache),
            [actual]
        );
        assert!(scoped_binder_gap(solver, &holder, &whole, &cache).is_some());
    }

    #[rstest::rstest]
    #[case::ordinary(false)]
    #[case::indexed(true)]
    fn a_chain_of_demands_propagates_between_alternatives_in_any_order(#[case] indexed: bool) {
        use crate::ccl::ty::{FamilyApp, HeldTerm, SubtypeContext, SubtypeRequirement, TypeParam};

        let permutations = [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ];
        for declarations in permutations {
            for demands in permutations {
                let solver = &mut Solver::new();
                let mut cache = ConstrainCache::for_emission();
                let types = [
                    BaseType::Int,
                    BaseType::String,
                    BaseType::Bool,
                    BaseType::UInt,
                ]
                .map(prim);
                let arrows = declarations.map(|i| fun(types[i].clone(), types[i + 1].clone()));
                let supplied = if indexed {
                    let domain = prim(BaseType::Int);
                    let param = TypeParam::opened_family("F", 1, None, None, vec![domain.clone()]);
                    let at = |term: TypedExpr| {
                        Type::FamilyApp(FamilyApp::new(
                            Rc::clone(&param),
                            vec![HeldTerm::new(term.with_ty(domain.clone()))],
                        ))
                    };
                    let key = Name::fresh("k");
                    let bounds = arrows
                        .into_iter()
                        .map(|arrow| {
                            let mut r = SubtypeRequirement::new(at(TypedExpr::var(&key)), arrow);
                            r.context = Some(Box::new(SubtypeContext {
                                lexical: Vec::new(),
                                binders: vec![(key.clone(), domain.clone())],
                                lower: Subst::id(),
                                upper: Subst::id(),
                                guard: None,
                            }));
                            Rc::new(r)
                        })
                        .collect();
                    solver.family_bounds.insert(param.id, bounds);
                    at(TypedExpr::lit(Lit::int(0)))
                } else {
                    let mut param = TypeParam::opened("F", 1, None, None);
                    TypeParam::set_stated(&mut param, vec![], arrows.map(|a| (a, None)).into());
                    Type::Param(param)
                };
                let holder = fresh_var(solver, 1);
                let mut results = [0, 1, 2, 3].map(|_| fresh_var(solver, 1));
                results[0] = types[0].clone();
                for i in demands {
                    let demand = fun(results[i].clone(), results[i + 1].clone());
                    constrain_subtype(solver, &holder, &demand, &mut cache).unwrap();
                }
                constrain_subtype(solver, &supplied, &holder, &mut cache).unwrap();
                cache.settle_bounds(solver, 0, None).unwrap();
                for (result, expected) in results.iter().zip(&types).skip(1) {
                    let Type::Infer(var) = result else {
                        unreachable!()
                    };
                    let bounds = var.bounds(solver);
                    assert_eq!(bounds.lower().len(), 1);
                    assert_eq!(&bounds.lower()[0].ty, expected);
                    assert!(bounds.upper().iter().all(|b| &b.ty == expected));
                }
            }
        }
    }

    #[test]
    fn competing_parameter_bounds_wait_for_the_argument() {
        use crate::ccl::ty::TypeParam;

        for upper in [true, false] {
            let solver = &mut Solver::new();
            let argument = InferVar::fresh(solver, 1);
            let x = Type::Infer(Rc::clone(&argument));
            let demand = fun(x.clone(), prim(BaseType::Int));
            let mut parameter = TypeParam::opened("F", 1, None, None);
            let bounds = [BaseType::Int, BaseType::String]
                .map(|domain| (fun(prim(domain), prim(BaseType::Int)), None));
            let (lhs, rhs) = if upper {
                TypeParam::set_stated(&mut parameter, vec![], bounds.into());
                (Type::Param(parameter), demand)
            } else {
                TypeParam::set_stated(&mut parameter, bounds.into(), vec![]);
                (demand, Type::Param(parameter))
            };
            let mut cache = ConstrainCache::for_emission();
            constrain_subtype(solver, &lhs, &rhs, &mut cache).unwrap();
            assert_eq!(cache.pending_bounds(), 1);
            assert!(argument.bounds(solver).lower().is_empty());
            assert!(argument.bounds(solver).upper().is_empty());

            let string = prim(BaseType::String);
            let (lhs, rhs) = if upper { (&string, &x) } else { (&x, &string) };
            constrain_subtype(solver, lhs, rhs, &mut cache).unwrap();
            cache.settle_bounds(solver, 0, None).unwrap();
            assert_eq!(cache.pending_bounds(), 0);
            let bounds = argument.bounds(solver);
            for side in [bounds.lower(), bounds.upper()] {
                assert_eq!(side.len(), 1);
                assert_eq!(side[0].ty, string);
            }
        }
    }

    #[test]
    fn rejected_parameter_bounds_leave_no_edges() {
        use crate::ccl::ty::TypeParam;

        for upper in [true, false] {
            let solver = &mut Solver::new();
            let argument = InferVar::fresh(solver, 1);
            let demand = fun(Type::Infer(argument.clone()), prim(BaseType::Int));
            let mut parameter = TypeParam::opened("F", 1, None, None);
            // The domain comparison reaches the variable before the
            // codomain comparison rules out the first function.
            let bounds = vec![
                (fun(prim(BaseType::String), prim(BaseType::String)), None),
                (fun(prim(BaseType::Int), prim(BaseType::Int)), None),
            ];
            let (lhs, rhs) = if upper {
                TypeParam::set_stated(&mut parameter, vec![], bounds);
                (Type::Param(parameter), demand)
            } else {
                TypeParam::set_stated(&mut parameter, bounds, vec![]);
                (demand, Type::Param(parameter))
            };
            let mut cache = ConstrainCache::new();
            constrain_subtype(solver, &lhs, &rhs, &mut cache).unwrap();
            let stored = argument.bounds(solver);
            let side = if upper {
                stored.upper()
            } else {
                stored.lower()
            };
            assert_eq!(side.len(), 1);
            assert_eq!(side[0].ty, prim(BaseType::Int));
            assert!(cache.failure.is_none());
            // Reusing the cache must still reject an incompatible value.
            let string = prim(BaseType::String);
            let arg = Type::Infer(argument);
            let (lhs, rhs) = if upper { (string, arg) } else { (arg, string) };
            assert!(constrain_subtype(solver, &lhs, &rhs, &mut cache).is_err());
        }
    }

    #[test]
    fn a_rigid_parameters_stated_edges_do_not_write_an_enclosing_variable() {
        use crate::ccl::ty::TypeParam;
        let solver = &mut Solver::new();
        let enclosing = InferVar::fresh(solver, 1);
        let outer = Type::Infer(Rc::clone(&enclosing));
        let mut nested = TypeParam::opened("T", 2, Some(outer.clone()), None);
        TypeParam::set_stated(&mut nested, vec![(outer.clone(), None)], Vec::new());
        let nested = Type::Param(nested);
        let mut cache = ConstrainCache::new();
        constrain_subtype(solver, &nested, &outer, &mut cache).unwrap();
        constrain_subtype(solver, &outer, &nested, &mut cache).unwrap();
        let bounds = enclosing.bounds(solver);
        assert!(bounds.lower().is_empty() && bounds.upper().is_empty());
        let unrelated = fresh_var(solver, 1);
        assert!(matches!(
            constrain_subtype(solver, &nested, &unrelated, &mut cache),
            Err(ConstrainError::TypeParamEscapes { .. })
        ));
    }

    #[test]
    fn a_nominal_arguments_later_bound_reads_the_definitions_at_its_edge() {
        use super::super::smt::defined_as;
        use crate::ccl::infer_var::Telescope;
        use crate::ccl::nominal::{NominalCtor, NominalDecl};
        use crate::ccl::ty::{HeldTerm, TypeLet, TypeParam};

        let span = chl_parser::ast::Span::new(chl_parser::FileId::ROOT, 0, 0);
        let int = Type::Base(BaseType::Int);
        let parameter = TypeParam::declared("T");
        let t = Type::Param(Rc::clone(&parameter));
        for (variance, payload) in [
            (Variance::Invariant, Type::data_fun(t.clone(), int.clone())),
            (Variance::Bipolar, Type::fun(t.clone(), t.clone())),
        ] {
            let decl = NominalDecl::declared("N".into(), vec![Rc::clone(&parameter)], span, false);
            decl.define(vec![NominalCtor::unwritten(
                "new".into(),
                span,
                vec![(None, payload)],
            )])
            .unwrap();
            assert_eq!(decl.body().variances, [variance]);
            let nominal = |argument| Type::Nominal(Rc::clone(&decl), vec![argument]);
            let solver = &mut Solver::new();
            let mut cache = ConstrainCache::new();
            let name = Name::fresh("key");
            let argument = Type::Infer(InferVar::fresh_in(
                solver,
                0,
                &Telescope::empty().extended(name.clone()),
            ));
            let lit = |n: i64| TypedExpr::lit(Lit::int(n)).with_ty(int.clone());
            for n in [7, 8] {
                let demand = nominal(defined_as(solver, int.clone(), &lit(n)));
                let produced = Type::Let(Rc::new(TypeLet::new(
                    name.clone(),
                    HeldTerm::new(lit(n)),
                    nominal(argument.clone()),
                )));
                constrain_subtype(solver, &produced, &demand, &mut cache).unwrap();
            }
            // In both instances the bound equals the local key, which has a different value
            // in each. An unconditional 7 would violate the second instance.
            let bound = defined_as(
                solver,
                int.clone(),
                &TypedExpr::var(name).with_ty(int.clone()),
            );
            constrain_subtype(solver, &bound, &argument, &mut cache).unwrap();
            let different = defined_as(solver, int.clone(), &lit(7));
            assert!(matches!(
                constrain_subtype(solver, &different, &argument, &mut cache),
                Err(ConstrainError::Mismatch { .. })
            ));
        }
    }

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
            data_domain_conflict(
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
        assert!(data_domain_conflict(solver, &holder, &[a, b]).is_none());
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
        assert!(data_domain_conflict(solver, &holder, &[a, b]).is_some());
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
        assert!(data_domain_conflict(solver, &holder, &[own, on_instance]).is_some());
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
        assert!(data_domain_conflict(solver, &holder, &lows).is_none());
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

    #[test]
    fn extrusion_of_a_type_keeps_a_held_term_with_no_deep_annotations() {
        let solver = &mut Solver::new();
        let held =
            crate::ccl::ty::HeldTerm::new(TypedExpr::var("p").with_ty(Type::Base(BaseType::Bool)));
        let ty = Type::refined_one(
            Type::Infer(InferVar::fresh(solver, 2)),
            Refinement::sharing(&held),
        );
        let low = extrude(solver, &ty, true, 0);
        let [refinement] = low.refinements() else {
            panic!("the refinement survives extrusion");
        };
        assert!(Rc::ptr_eq(&refinement.predicate, &held));
        assert_eq!(type_level(solver, &low), 0);
    }

    #[test]
    fn only_a_uniform_projection_bound_implies_its_instance() {
        use crate::ccl::ty::{CollectionProjection, HeldTerm};
        let solver = &mut Solver::new();
        let int = |n| TypedExpr::lit(Lit::int(n)).with_ty(Type::Base(BaseType::Int));
        let projection = |term, index| {
            Type::CollectionProjection(CollectionProjection::witness_at(HeldTerm::new(term), index))
        };
        let uniform = Bound::conc(projection(
            TypedExpr::var("c").with_ty(Type::Base(BaseType::Int)),
            0,
        ));
        let at = |solver: &mut Solver, value, witness, index| {
            Bound::edge(
                solver,
                Subst::discharge("c", int(value)),
                projection(int(witness), index),
                Subst::id(),
            )
        };
        let first = at(solver, 1, 1, 0);
        let second = at(solver, 2, 1, 0);
        let other_projection = at(solver, 1, 1, 1);
        assert!(implies_projection(
            solver,
            std::slice::from_ref(&uniform),
            &first
        ));
        assert!(!implies_projection(solver, &[uniform], &other_projection));
        assert!(!implies_projection(solver, &[first], &second));
    }

    #[test]
    fn a_projection_keeps_the_definition_frame_of_its_annotation() {
        use crate::ccl::ty::{CollectionProjection, HeldTerm};
        let solver = &mut Solver::new();
        let held = InferVar::fresh(solver, 2);
        let projection = Type::CollectionProjection(CollectionProjection::witness_at(
            HeldTerm::new(TypedExpr::lit(Lit::int(1)).with_ty(Type::Infer(Rc::clone(&held)))),
            0,
        ));
        let target = InferVar::fresh(solver, 0);
        assert_eq!(type_level(solver, &projection), 0);
        assert_eq!(super::super::levels::copy_level(solver, &projection), 2);
        constrain_subtype(
            solver,
            &projection,
            &Type::Infer(Rc::clone(&target)),
            &mut ConstrainCache::new(),
        )
        .unwrap();
        let bounds = target.bounds(solver).lower();
        assert_eq!(bounds.len(), 1);
        let Type::CollectionProjection(bound) = &bounds[0].ty else {
            panic!("the projection itself belongs in the bound");
        };
        let Type::Infer(annotation) = &bound.term.ty else {
            panic!("the projection's annotation is a variable");
        };
        assert!(Rc::ptr_eq(annotation, &held));
        assert_eq!(held.level(solver), 2);
    }

    #[test]
    fn monomorphic_levels_include_a_predicates_type_slots() {
        let solver = &mut Solver::new();
        let held = InferVar::fresh(solver, 2);
        let predicate = TypedExpr::lit(Lit::int(1)).with_ty(Type::Infer(Rc::clone(&held)));
        let ty = Type::refined_one(
            prim(BaseType::Int),
            Refinement::born(crate::ccl::ty::HeldTerm::new(predicate)),
        );
        assert_eq!(type_level(solver, &ty), 0);
        assert_eq!(super::super::levels::copy_level(solver, &ty), 2);
        lower_levels(solver, &ty, 0);
        assert_eq!(held.level(solver), 0);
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
                    extrude_invariant(solver, &function, 0)
                } else {
                    extrude(solver, &function, true, 0)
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

    #[rstest::rstest]
    #[case::lower_before(true, true)]
    #[case::lower_after(true, false)]
    #[case::upper_before(false, true)]
    #[case::upper_after(false, false)]
    fn a_kind_delivers_its_range_across_level_lowering(#[case] lower: bool, #[case] before: bool) {
        use crate::ccl::infer_var::Telescope;
        use crate::ccl::ty::{FunKindVar, TypeKind, Witness};

        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let source = FunKindVar::fresh(solver, 2, &scope);
        let receiver = FunKindVar::proxy(solver, 2, &source);
        source.record(solver, FunKind::Var(Rc::clone(&receiver)), !lower);
        let function = Type::fun_binding(
            FunBinder::None,
            Type::Base(BaseType::UInt),
            Type::Base(BaseType::Int),
            FunKind::Var(Rc::clone(&receiver)),
        );
        let range = TypeKind::Enumerated(vec![Type::UIntRange(3)]);
        let supply = |solver: &mut Solver| {
            let sum = FunKind::Data(Some(Rc::new(vec![Witness::mint(range.clone())])));
            source.record(solver, sum, lower);
        };
        if before {
            supply(solver);
        }
        lower_levels(solver, &function, 1);
        assert_eq!(source.level(solver), 2);
        assert_eq!(receiver.level(solver), 1);
        if !before {
            supply(solver);
        }
        lower_levels(solver, &function, 0);
        let bounds = if lower {
            receiver.lower_edges(solver)
        } else {
            receiver.upper_edges(solver)
        };
        let [(kind, _)] = bounds.as_slice() else {
            panic!("expected the range to be delivered once");
        };
        assert_eq!(kind.witnesses()[0].type_kind(), range);
    }

    #[test]
    fn capability_exclusions_cross_levels_with_their_types() {
        use super::super::held::{Held, HeldKey, HoldsSolverState};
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
            solver.proxies.close_from(0);
            let copy = extrude(solver, &function, positive, 0);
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
            let proxy = |var, side| solver.proxies.get(HeldKey::Infer(var), 0, side);
            let Some(Held::Infer(raised_proxy)) = proxy(raised.uid, positive) else {
                panic!("the raised payload has a proxy in the requested direction");
            };
            assert!(proxy(raised.uid, !positive).is_none());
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
            let (Some(Held::Infer(excluded_proxy)), Some(Held::Infer(negative_proxy))) =
                (proxy(excluded.uid, true), proxy(excluded.uid, false))
            else {
                panic!("the excluded payload has a proxy in both directions");
            };
            assert!(Rc::ptr_eq(excluded_proxy, negative_proxy));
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
    #[case(Side::Pos)]
    #[case(Side::Neg)]
    #[case(Side::Both)]
    fn capability_extrusion_preserves_each_requested_direction(#[case] side: Side) {
        use crate::ccl::capabilities::CapabilityVar;
        let directions = side.directions();
        let solver = &mut Solver::new();
        let original = CapabilityVar::fresh(solver, 2, &crate::ccl::infer_var::Telescope::empty());
        original.set_open_input(solver, true);
        let proxy = proxy_of(solver, &original, directions, 0);
        assert_ne!(proxy.uid, original.uid);
        assert_eq!(proxy.level(solver), 0);
        assert_eq!(original.level(solver), 2);
        for positive in [true, false] {
            assert_eq!(
                solver
                    .proxies
                    .linked(original.held_key(), 0, positive, &proxy.held_key()),
                directions.contains(&positive)
            );
        }
        if directions.contains(&false) {
            assert!(proxy.open_input(solver));
        }
        assert!(original.generating_flows(solver).is_empty());
        let exposed = Extruding { level: 0 }.capability_var(solver, &original, side);
        assert_eq!(exposed.uid, proxy.uid);
        let flows = original.generating_flows(solver);
        assert_eq!(flows.len(), directions.len());
        for &positive in directions {
            let (from, to) = if positive {
                (&original, &proxy)
            } else {
                (&proxy, &original)
            };
            assert!(
                flows
                    .iter()
                    .any(|f| f.source.uid == from.uid && f.target.uid == to.uid)
            );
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
                extrude_invariant(solver, &ty, 0)
            } else {
                extrude(solver, &ty, true, 0)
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

    #[rstest::rstest]
    #[case::visible_source(0)]
    #[case::projected_source(2)]
    fn a_kind_proxy_shares_the_substitution_on_its_witness_range(#[case] source_level: Level) {
        use crate::ccl::infer_var::Telescope;
        use crate::ccl::ty::FunKindVar;

        let solver = &mut Solver::new();
        let x = Name::fresh("source_index");
        let y = Name::fresh("target_index");
        let source = FunKindVar::fresh(
            solver,
            source_level,
            &Telescope::empty().extended(x.clone()),
        );
        let original = FunKindVar::fresh(solver, 3, &Telescope::empty().extended(y.clone()));
        let frame = Subst::rename(&x, &y);
        original.record_under(
            solver,
            FunKind::Var(Rc::clone(&source)),
            true,
            frame.clone(),
        );
        let proxy = proxy_of(solver, &original, &[true], 1);
        let [bound] = original.recorded_bounds(solver, true) else {
            panic!("expected the original's lower bound");
        };
        let [projected] = proxy.recorded_bounds(solver, true) else {
            panic!("expected the proxy's lower bound");
        };
        assert_eq!(projected.frame().as_ref(), &frame);
        assert!(std::ptr::eq(
            bound.frame().as_ref(),
            projected.frame().as_ref()
        ));
        let FunKind::Var(projected_source) = &projected.other else {
            panic!("expected the source kind at the proxy's level");
        };
        assert_eq!(projected_source.level(solver), source_level.min(1));
        assert!(Rc::ptr_eq(projected_source.binders_owner(), &source));
    }

    #[test]
    fn a_pointwise_relation_uses_the_types_of_its_quantified_binders() {
        let solver = &mut Solver::new();
        let uint = prim(BaseType::UInt);
        let equal_to = |name: &Name| {
            let pred = TypedExpr::binop(
                TypedExpr::var(Name::elem()).with_ty(uint.clone()),
                BinOpKind::Compare(CompareKind::Equals),
                TypedExpr::var(name.clone()).with_ty(uint.clone()),
            )
            .with_ty(prim(BaseType::Bool));
            Type::refined_one(
                uint.clone(),
                Refinement::born(crate::ccl::ty::HeldTerm::new(pred)),
            )
        };
        for range in [3, 4] {
            let x = Name::fresh("x");
            let y = Name::fresh("y");
            // The inner index's type reads the outer index. Both are in scope at
            // the comparison of the bodies.
            let lower_body = equal_to(&y);
            let inner = Type::family(solver, vec![(y.clone(), equal_to(&x))], lower_body);
            let lower = Type::family(solver, vec![(x.clone(), Type::UIntRange(range))], inner);
            let upper_inner = Type::family(solver, vec![(y, equal_to(&x))], Type::UIntRange(3));
            let upper = Type::family(solver, vec![(x, Type::UIntRange(range))], upper_inner);
            assert_eq!(
                constrain_subtype_in(
                    solver,
                    &lower,
                    &upper,
                    &mut ConstrainCache::new(),
                    &super::super::smt::NoScope,
                )
                .is_ok(),
                range == 3
            );
        }
    }

    #[test]
    fn family_mismatches_report_the_substituted_sides() {
        use crate::ccl::ty::{FamilyApp, TypeParam};
        let solver = &mut Solver::new();
        let family = Type::FamilyApp(FamilyApp::new(
            TypeParam::declared_family("V", 1),
            vec![crate::ccl::HeldTerm::new(TypedExpr::var("n"))],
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
                &SkipSmtScope,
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
            vec![crate::ccl::HeldTerm::new(TypedExpr::var("n"))],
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
                Refinement::born(crate::ccl::ty::HeldTerm::new(TypedExpr::binop(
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
            let out = extrude(solver, &Type::Infer(Rc::clone(&fresh)), pol, 0);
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
            let out = extrude(solver, &b, pol, 0);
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

    /// `{UInt | __elem == 𝑛}`, with an encodable predicate.
    fn uint_eq(n: i64) -> Type {
        let pred = TypedExpr::binop(
            TypedExpr::var(Name::elem()).with_ty(prim(BaseType::UInt)),
            BinOpKind::Compare(CompareKind::Equals),
            TypedExpr::lit(Lit::int(n)).with_ty(prim(BaseType::Int)),
        )
        .with_ty(prim(BaseType::Bool));
        Type::Refinement(
            Box::new(prim(BaseType::UInt)),
            Refinement::born(crate::ccl::ty::HeldTerm::new(pred)).into(),
        )
    }

    /// `0..𝑚 <: 0..𝑛` for `𝑚 ≤ 𝑛`, and `0..𝑛 <: UInt`, hold structurally; the converses do not.
    #[test]
    fn a_range_is_below_uint_and_every_range_including_it() {
        let solver = &mut Solver::new();
        let mut cache = ConstrainCache::new();
        let uint = prim(BaseType::UInt);
        let (narrow, wide) = (Type::UIntRange(3), Type::UIntRange(4));
        assert!(constrain_subtype(solver, &narrow, &uint, &mut cache).is_ok());
        assert!(constrain_subtype(solver, &uint, &narrow, &mut cache).is_err());
        assert!(constrain_subtype(solver, &narrow, &wide, &mut cache).is_ok());
        assert!(constrain_subtype(solver, &wide, &narrow, &mut cache).is_err());
    }

    /// A refined `UInt` is below `0..𝑛` exactly when the solver proves its refinements entail
    /// the bound, and a caller that skips the solver gets the structural mismatch.
    #[test]
    fn a_refined_uint_is_below_a_range_it_is_proven_inside() {
        let solver = &mut Solver::new();
        let range = Type::UIntRange(3);
        let mut cache = ConstrainCache::new();
        let mut proven = |lhs: &Type, cache: &mut ConstrainCache| {
            constrain_subtype_in(solver, lhs, &range, cache, &super::super::smt::NoScope)
        };
        assert!(proven(&uint_eq(1), &mut cache).is_ok());
        assert!(proven(&uint_eq(3), &mut cache).is_err());
        assert!(constrain_subtype(solver, &uint_eq(1), &range, &mut cache).is_err());
    }

    #[test]
    fn a_subtype_premise_uses_its_guard_to_prove_a_range() {
        use crate::ccl::ty::{SubtypeContext, SubtypeRequirement};

        let solver = &mut Solver::new();
        let mut premise = SubtypeRequirement::new(prim(BaseType::UInt), Type::UIntRange(3));
        for (value, expected) in [(1, true), (3, false)] {
            premise.context = Some(Box::new(SubtypeContext {
                lexical: Vec::new(),
                binders: Vec::new(),
                lower: Subst::id(),
                upper: Subst::id(),
                guard: Some(Type::refined(
                    Type::Hole,
                    uint_eq(value).refinements().iter().cloned().collect(),
                )),
            }));
            let result = constrain_subtype_premise(
                solver,
                &premise,
                &mut ConstrainCache::new(),
                &super::super::smt::NoScope,
            );
            assert_eq!(result.is_ok(), expected);
        }
    }

    /// A refined range is below a narrower range exactly when the solver proves its
    /// refinements entail the narrower bound.
    #[test]
    fn a_refined_range_is_below_a_narrower_range_it_is_proven_inside() {
        let solver = &mut Solver::new();
        let range = Type::UIntRange(3);
        let within = |n: i64| {
            let Type::Refinement(_, refinements) = uint_eq(n) else {
                unreachable!("uint_eq builds a refinement")
            };
            Type::Refinement(Box::new(Type::UIntRange(9)), refinements)
        };
        let mut cache = ConstrainCache::new();
        let mut proven = |lhs: &Type, cache: &mut ConstrainCache| {
            constrain_subtype_in(solver, lhs, &range, cache, &super::super::smt::NoScope)
        };
        assert!(proven(&within(1), &mut cache).is_ok());
        assert!(proven(&within(3), &mut cache).is_err());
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
                Refinement::born(crate::ccl::ty::HeldTerm::new(TypedExpr::lit(Lit::Bool(
                    true,
                )))),
            )
        };
        let lhs = mk();
        let rhs = mk();
        let mut cache = ConstrainCache::new();
        assert!(constrain_subtype(solver, &lhs, &rhs, &mut cache).is_ok());
    }

    #[test]
    fn data_domains_compare_contributed_values_at_their_keys() {
        let solver = &mut Solver::new();
        let (a, b) = (Name::fresh("a"), Name::fresh("b"));
        let range = Type::UIntRange(3);
        let collection = |name: &Name| {
            let domain = Type::refined_one(
                range.clone(),
                Refinement::born(crate::ccl::ty::HeldTerm::new(TypedExpr::binop(
                    TypedExpr::var(Name::elem()).with_ty(range.clone()),
                    BinOpKind::Compare(CompareKind::Equals),
                    TypedExpr::var(name.clone()).with_ty(range.clone()),
                ))),
            );
            Type::data_fun(domain, prim(BaseType::Int))
        };
        let at = |name: &Name, k| {
            Subst::join_at_key(name, TypedExpr::lit(Lit::int(k)).with_ty(range.clone()))
        };
        let (left, right) = (collection(&a), collection(&b));
        let check = |solver: &mut Solver, key| {
            constrain_go(
                solver,
                &left,
                &right,
                &at(&a, 1),
                &at(&b, key),
                &mut ConstrainCache::new(),
                &SkipSmtScope,
            )
        };

        assert!(check(solver, 1).is_ok());
        assert!(matches!(
            check(solver, 2),
            Err(ConstrainError::DataDomainMismatch { .. })
        ));
    }

    #[test]
    fn a_data_domain_relates_only_to_itself() {
        let solver = &mut Solver::new();
        // A data domain is invariant (`design/type-inference.md`, "Data domains are
        // invariant"), so a data function relates to another only when the domains
        // are the same domain — pinned in all four directions, base and refinement.
        // Two collections that differ are not ordered either way; their join is a Σ,
        // not one of them.
        use crate::ccl::{Lit, TypedExpr};
        let refined_dom = || {
            Type::refined_one(
                Type::UIntRange(3),
                Refinement::born(crate::ccl::ty::HeldTerm::new(TypedExpr::lit(Lit::Bool(
                    true,
                )))),
            )
        };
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
                Refinement::born(crate::ccl::ty::HeldTerm::new(TypedExpr::lit(Lit::Bool(
                    true,
                )))),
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
            Refinement::born(crate::ccl::ty::HeldTerm::new(TypedExpr::lit(Lit::Bool(
                false,
            )))),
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
                    Type::refined(
                        prim(BaseType::Int),
                        g.guard.refinements().iter().cloned().collect(),
                    ),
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
        // A later lower bound {Int | r} carries neither, so `{Int | r, q} <: {Int | p}` fails.
        let (p, q, r) = (1, 2, 3);
        let a = fresh_var(solver, 0);
        let mut cache = ConstrainCache::new();
        constrain_subtype(solver, &refined(prim(BaseType::Int), p), &a, &mut cache).unwrap();
        let rhs = refined(prim(BaseType::Int), p);
        constrain_subtype(solver, &refined(a.clone(), q), &rhs, &mut cache).unwrap();
        assert!(matches!(
            constrain_subtype(solver, &refined(prim(BaseType::Int), r), &a, &mut cache),
            Err(ConstrainError::Mismatch { .. })
        ));
    }

    #[test]
    fn a_guarded_bound_reaches_a_lower_bound_recorded_before_it() {
        let solver = &mut Solver::new();
        // {Int | r} <: ?a first: recording {?a | q} <: {Int | p} checks it at once.
        let (p, q, r) = (1, 2, 3);
        let a = fresh_var(solver, 0);
        let mut cache = ConstrainCache::new();
        constrain_subtype(solver, &refined(prim(BaseType::Int), r), &a, &mut cache).unwrap();
        assert!(matches!(
            constrain_subtype(
                solver,
                &refined(a.clone(), q),
                &refined(prim(BaseType::Int), p),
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
        let (p, q, r) = (1, 2, 3);
        let (a, b) = (fresh_var(solver, 0), fresh_var(solver, 0));
        let mut cache = ConstrainCache::new();
        constrain_subtype(solver, &b, &a, &mut cache).unwrap();
        constrain_subtype(
            solver,
            &refined(a.clone(), q),
            &refined(prim(BaseType::Int), p),
            &mut cache,
        )
        .unwrap();
        assert!(matches!(
            constrain_subtype(solver, &refined(prim(BaseType::Int), r), &b, &mut cache),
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
            constrain_go(
                solver,
                &int,
                &v,
                &Subst::id(),
                path,
                &mut cache,
                &SkipSmtScope,
            )
            .unwrap();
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
    fn adjacency_is_not_a_content_bound_and_survives_copying() {
        use super::super::scheme::{FreshenCache, FreshenLevel, freshen_above};
        let solver = &mut Solver::new();
        let u = InferVar::fresh(solver, 2);
        let v = InferVar::fresh(solver, 2);
        constrain_subtype(
            solver,
            &Type::Infer(Rc::clone(&u)),
            &Type::Infer(Rc::clone(&v)),
            &mut ConstrainCache::new(),
        )
        .unwrap();
        assert!(v.bounds(solver).lower().is_empty());
        assert_eq!(v.bounds(solver).incoming_variables(), &[Rc::clone(&u)]);
        assert_eq!(u.bounds(solver).upper()[0].ty, Type::Infer(Rc::clone(&v)));

        let mut cache = FreshenCache::new();
        let Type::Infer(copied) = freshen_above(
            solver,
            0,
            &Type::Infer(Rc::clone(&v)),
            FreshenLevel::At(1),
            &mut cache,
        ) else {
            unreachable!()
        };
        let source = cache.copy_of(&u).expect("the incoming variable was copied");
        assert!(copied.bounds(solver).lower().is_empty());
        assert_eq!(
            copied.bounds(solver).incoming_variables(),
            &[Rc::clone(&source)]
        );
        assert_eq!(source.bounds(solver).upper()[0].ty, Type::Infer(copied));

        let Type::Infer(proxy) = extrude(solver, &Type::Infer(v), true, 0) else {
            unreachable!()
        };
        let incoming = proxy.bounds(solver).incoming_variables();
        assert_eq!(incoming.len(), 1);
        assert_eq!(incoming[0].level(solver), 0);
        assert_ne!(incoming[0].uid, u.uid);
        assert!(proxy.bounds(solver).lower().is_empty());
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
    fn an_edge_between_a_deeper_barrier_and_an_ordinary_variable_extrudes_the_barrier() {
        for barrier_on_left in [true, false] {
            let solver = &mut Solver::new();
            let barrier = InferVar::barrier(
                solver,
                1,
                &crate::ccl::infer_var::Telescope::empty(),
                Rc::from(Vec::new()),
            );
            let barrier_ty = Type::Infer(Rc::clone(&barrier));
            let ordinary = InferVar::fresh(solver, 0);
            let ordinary_ty = Type::Infer(Rc::clone(&ordinary));
            let (lhs, rhs) = if barrier_on_left {
                (&barrier_ty, &ordinary_ty)
            } else {
                (&ordinary_ty, &barrier_ty)
            };
            constrain_subtype(solver, lhs, rhs, &mut ConstrainCache::new())
                .expect("the ordinary variable records the edge");
            let bounds = ordinary.bounds(solver);
            let edges = if barrier_on_left {
                bounds.lower()
            } else {
                bounds.upper()
            };
            assert_eq!(edges.len(), 1);
            let Type::Infer(proxy) = &edges[0].ty else {
                panic!("the recorded bound must be the barrier's proxy");
            };
            assert!(proxy.is_barrier());
            assert_ne!(proxy.uid, barrier.uid);
            assert_eq!(proxy.level(solver), 0);
        }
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
        let out = extrude(solver, &Type::Infer(Rc::clone(&barrier)), true, 0);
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
        let out = extrude(solver, &Type::Infer(Rc::clone(&barrier)), false, 0);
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
        let extruded = extrude(solver, &Type::Infer(Rc::clone(&barrier)), true, 0);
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
        let extruded = extrude(solver, &Type::Infer(Rc::clone(&barrier)), false, 0);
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
        let out = extrude(solver, &h, true, 0);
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
    fn an_invariant_position_adds_the_missing_direction_to_a_polar_proxy() {
        let solver = &mut Solver::new();
        // The same variable appears in BOTH a polar position and an invariant
        // (`Feed` value) payload within one type. The structural walk extrudes
        // the polar occurrence first, minting a *one-way* proxy registered for
        // that direction, then reaches the `Feed` value, whose
        // `extrude_invariant` finds it (`proxy_of`). The proxy must be given the
        // other direction too; otherwise the invariant payload silently loses one
        // bound direction across the level boundary.
        let v1 = fresh_var(solver, 1);
        let Type::Infer(orig) = &v1 else {
            unreachable!("fresh_var yields Type::Infer");
        };
        // Tuple element 0 (covariant, polar) extrudes before element 1's `Feed`
        // value (invariant), so the one-way polar proxy is registered first and
        // the `Feed` extrusion is the reuse under test.
        let ty = Type::Tuple(vec![v1.clone(), feed_ty(Type::UIntRange(3), v1.clone())]);
        let out = extrude(solver, &ty, true, 0);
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
        // Both bound directions must survive the reuse.
        let proxy_ty = Type::Infer(Rc::clone(feed_proxy));
        let bounds = orig.bounds(solver);
        assert!(
            bounds.upper().iter().any(|b| b.ty == proxy_ty),
            "original is missing the upper (positive) link to its proxy"
        );
        assert!(
            bounds.lower().iter().any(|b| b.ty == proxy_ty),
            "original is missing the lower (negative) link after the reuse"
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
        constrain_subtype(solver, &prim(BaseType::UInt), &d1, &mut cache).unwrap();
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
        let m = mut_ty(prim(BaseType::UInt), prim(BaseType::Int));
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
        Refinement::born(crate::ccl::ty::HeldTerm::new(pred))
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

        let lows: Vec<_> = (vv.bounds(solver).lower().iter()).cloned().collect();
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
    fn an_enumeration_naming_its_candidate_needs_no_membership_record() {
        use crate::ccl::infer::solver::smt::NoScope;

        let solver = &mut Solver::new();
        let candidate = InferVar::fresh(solver, 0);
        let ty = Type::Infer(Rc::clone(&candidate));
        let kinds = TypeKind::Enumerated(vec![Type::UIntRange(3), ty.clone()]);
        constrain_membership(solver, &ty, &kinds, &mut ConstrainCache::new(), &NoScope)
            .expect("the enumeration already names the candidate");
        assert!(candidate.bounds(solver).type_kinds.is_empty());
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
