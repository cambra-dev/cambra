//! Inference type variables: the [`InferVarId`] identity machinery, the [`InferVar`] handle,
//! and the subtyping [`Bound`] / [`InferBounds`] state the run's solver holds for each one
//! (`src/ccl/design/type-inference.md`, "3.2 The solver: who owns inference variables").

use std::{
    borrow::Cow,
    cell::RefCell,
    fmt,
    rc::Rc,
    sync::atomic::{AtomicU32, Ordering},
};

use std::collections::{BTreeSet, HashMap};

use crate::ccl::infer::solver::state::Solver;
use crate::ccl::infer::solver::var::{Solved, SolverVar, VarState};
use crate::ccl::{Name, Type, subst};

/// A unique identifier for an inference type variable.
///
/// Every [`Type::Infer`] carries one of these, assigned monotonically by
/// [`fresh_infer_var_id`]. Uniqueness is global across the process so that
/// variables created in different parts of the tree never alias.
///
/// The inner `u32` is `pub(crate)` to prevent external code from constructing
/// arbitrary `InferVarId` values. Use [`fresh_infer_var_id`] instead.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct InferVarId(pub(crate) u32);

impl fmt::Display for InferVarId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

/// Identity of a **Σ's own binder** — what its [`crate::ccl::Type::WitnessRef`]
/// occurrences point back at.
///
/// A binder needs an identity for the same reason a Pi binder has a `Name`: when a pass
/// decomposes a Σ-typed term, the witness occurrences scatter across the pieces, and
/// *which binder they belong to* has to survive that. Anonymity can only express it by
/// nesting position, which does not survive a term being taken apart.
///
/// Globally unique, and preserved by every copy — the same Barendregt discipline
/// `uniquify` gives term binders, and what makes derived structural equality still work
/// for two types descending from one derivation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct WitnessBinderId(pub(crate) u32);

impl fmt::Display for WitnessBinderId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

impl WitnessBinderId {}

/// Global counter for [`WitnessBinderId`] allocation.
static WITNESS_BINDER_COUNTER: AtomicU32 = AtomicU32::new(0);

/// Allocate a fresh, globally-unique [`WitnessBinderId`] — one per Σ built.
pub fn fresh_witness_binder_id() -> WitnessBinderId {
    WitnessBinderId(WITNESS_BINDER_COUNTER.fetch_add(1, Ordering::Relaxed))
}

/// Global counter for [`InferVarId`] allocation.
static INFER_VAR_COUNTER: AtomicU32 = AtomicU32::new(0);

/// Allocate a fresh, globally-unique [`InferVarId`].
///
/// Called by [`Type::infer`] (test helper) and
/// [`crate::ccl::infer::solver::coalesce`] (which mints fresh ids for
/// any inference variable that survives simplification).
pub(crate) fn fresh_infer_var_id() -> InferVarId {
    InferVarId(INFER_VAR_COUNTER.fetch_add(1, Ordering::Relaxed))
}

/// The id the next variable minted will take: every variable already minted has a smaller one.
#[cfg(any(debug_assertions, test))]
pub(crate) fn next_infer_var_id() -> InferVarId {
    InferVarId(INFER_VAR_COUNTER.load(Ordering::Relaxed))
}

/// Reset the inference variable counter to zero.
///
/// For use in tests that need predictable `InferVarId` values in output.
/// Not safe to call concurrently — run such tests with `--test-threads=1`
/// or use `serial_test` if order matters.
#[cfg(test)]
pub fn reset_infer_var_counter() {
    INFER_VAR_COUNTER.store(0, Ordering::Relaxed);
}

/// Polymorphism scope level. Larger = more deeply nested. We currently keep
/// every variable at level 0 (monomorphic `let`); the field is threaded
/// through for a future let-poly extension.
pub type Level = u32;

/// Where a bound, or a demand, came from: the source position a diagnostic's
/// secondary label points at (`src/ccl/design/diagnostics.md`, "Secondary labels").
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Origin {
    /// The expression whose typing rule recorded it.
    Node(crate::ccl::provenance::NodeId),
    /// A bound or a requirement written in a polymorphic type, which is not an
    /// expression and has no node.
    Written(chl_parser::ast::Span),
}

/// A single subtyping bound on an [`InferVar`], stored as the constraint's
/// **native two-sided form** — each side keeps its own context morphism, and
/// neither is inverted at record time.
///
/// An entry in a variable `V`'s *upper* list reads `V‹self_subst› <:
/// ty‹ty_subst›`; in its *lower* list, `ty‹ty_subst› <: V‹self_subst›`. Both
/// substitutions are `Subst::id()` for ordinary monomorphic bounds; a *rename*
/// arises from a Pi-binder correspondence and a *discharge* from a dependent
/// application (design §3.5).
///
/// Why two-sided: the tempting alternative — normalize every entry into the
/// holder's context — requires inverting the edge morphism when recording an
/// upper bound. That is exact for renames, but a **discharge has no
/// inverse**: it degrades to the identity at record time, and any later
/// attempt to recover the forward morphism by inverting again yields `id`,
/// silently dropping the discharge whenever a consumer edge is recorded
/// before the producer's content arrives (the opaque/higher-order
/// application order). Storing the native direction keeps the closure a pure
/// forward composition; the only inversions anywhere are of renames, which
/// round-trip losslessly.
#[derive(Debug, Clone)]
pub struct Bound {
    /// Where the bounding side came from: for a lower bound, the expression the value
    /// flowing in came from; for an upper bound, what demanded it
    /// (`src/ccl/design/diagnostics.md`, "Secondary labels"). `None` for a bound no
    /// source position accounts for, such as one drawn between two types a pass built.
    pub origin: Option<Origin>,
    /// Morphism on the **holder's** side of the edge (`Subst::id()` unless
    /// the constraint reached the holder under a suspended morphism — e.g. a
    /// dependent application's discharge riding a transitive closure step).
    pub self_subst: subst::Subst,
    /// The bounding type (a concrete type, or a `Type::Infer` for a
    /// variable-to-variable edge), expressed in its own source context.
    pub ty: Type,
    /// Morphism on the bound type's side of the edge.
    pub ty_subst: subst::Subst,
    /// [`render_subst`](Self::render_subst), computed once: compaction reads it at each bound
    /// it follows, once per walk, and composing it applies the holder side to every term the
    /// content side's range holds.
    pub rendered: RenderedSubst,
}

/// The memo of a [`Bound`]'s [`render_subst`](Bound::render_subst). A bound's two
/// substitutions are fixed once it is built, so the composite is too. Empty in a newly built
/// bound, and filled on the first render.
#[derive(Debug, Clone, Default)]
pub struct RenderedSubst(std::cell::OnceCell<subst::Subst>);

impl Bound {
    /// `ty` with the **witness** half of `s` already applied, and `s` with that half
    /// removed — a bound is stored in its own scope with the morphism alongside, but a
    /// change of *witness* scope is a pure α-conversion with nothing to wait for, so
    /// suspending it only lets the reference reach a position still spelled in the scope
    /// it left. The binder half stays suspended: a discharge's term is not known yet.
    fn force_witnesses<'a>(
        solver: &mut Solver,
        ty: Cow<'a, Type>,
        s: Cow<'a, subst::Subst>,
    ) -> (Cow<'a, Type>, Cow<'a, subst::Subst>) {
        // A closed atom has no binder, witness or variable for a substitution to act on.
        // Retaining a scope exit here would keep its definition reachable through this edge.
        if ty.is_closed_atom() {
            return (ty, Cow::Owned(subst::Subst::id()));
        }
        match s.without_witnesses() {
            Some(rest) => (Cow::Owned(s.apply_witnesses(solver, &ty)), Cow::Owned(rest)),
            None => (ty, s),
        }
    }

    /// A concrete bound with identity morphisms on both sides — the ordinary,
    /// non-dependent case. Behaviourally a bare `Type` until a non-identity
    /// substitution rides the edge.
    pub fn conc(ty: Type) -> Self {
        Bound {
            origin: None,
            self_subst: subst::Subst::id(),
            ty,
            ty_subst: subst::Subst::id(),
            rendered: RenderedSubst::default(),
        }
    }

    /// A bound whose *content* side carries an explicit morphism (holder side
    /// identity) — e.g. the dependent application's `result‹[x ↦ arg]›` lower
    /// edge.
    pub fn with_subst(solver: &mut Solver, ty: Type, ty_subst: subst::Subst) -> Self {
        let (ty, ty_subst) = Self::force_witnesses(solver, Cow::Owned(ty), Cow::Owned(ty_subst));
        Bound {
            origin: None,
            self_subst: subst::Subst::id(),
            ty: ty.into_owned(),
            ty_subst: ty_subst.into_owned(),
            rendered: RenderedSubst::default(),
        }
    }

    /// The bound a substitution suspended on the unresolved variable `v` takes: `v` under the
    /// whole of `s`, witness half included. Forcing that half applies `s` to `v`, which is the
    /// substitution being suspended, so it waits with the binder half until `v` resolves.
    pub fn suspended_on(v: &Rc<InferVar>, s: subst::Subst) -> Self {
        Bound {
            origin: None,
            self_subst: subst::Subst::id(),
            ty: Type::Infer(Rc::clone(v)),
            ty_subst: s,
            rendered: RenderedSubst::default(),
        }
    }

    /// A fully general two-sided edge.
    pub fn edge(
        solver: &mut Solver,
        self_subst: subst::Subst,
        ty: Type,
        ty_subst: subst::Subst,
    ) -> Self {
        let (ty, ty_subst) = Self::force_witnesses(solver, Cow::Owned(ty), Cow::Owned(ty_subst));
        Bound {
            origin: None,
            self_subst,
            ty: ty.into_owned(),
            ty_subst: ty_subst.into_owned(),
            rendered: RenderedSubst::default(),
        }
    }

    /// The variable at the other endpoint of a subtype relation, independently of its frame.
    pub(crate) fn variable(&self) -> Option<&Rc<InferVar>> {
        match &self.ty {
            Type::Infer(v) => Some(v),
            _ => None,
        }
    }

    pub(crate) fn same_scope(&self) -> bool {
        self.self_subst.is_id() && self.ty_subst.is_id()
    }

    pub(crate) fn same_scope_variable(&self) -> Option<&Rc<InferVar>> {
        self.variable().filter(|_| self.same_scope())
    }

    /// This bound, recording where its bounding side came from.
    pub fn with_origin(mut self, origin: Option<Origin>) -> Self {
        self.origin = origin;
        self
    }

    /// The morphism that renders this entry's content in its holder's
    /// context — what the coalesce walk composes onto its accumulator, and
    /// what a direct read applies.
    ///
    /// `ty_subst` applies to the content directly. The holder-side
    /// `self_subst` is transported by inversion where it is invertible; a
    /// non-invertible holder side is **factored** (`Subst::split_renames`):
    /// its rename part is inverted (lossless), and its term (discharge) part
    /// acts as the identity — exact because the content lives in the
    /// *post*-discharge context and cannot mention the discharged binders
    /// (debug-asserted). Falling to the identity *wholesale* would silently
    /// drop the rename part of a mixed composite, mis-naming binders in the
    /// rendered content. An elimination the holder side performs does have an
    /// inverse on what the content can say of the holder: its read-back
    /// (`subst::Elim::ReadBack`).
    pub fn render_subst(&self, solver: &mut Solver) -> subst::Subst {
        if self.self_subst.is_id() {
            return self.ty_subst.clone();
        }
        self.rendered
            .0
            .get_or_init(|| {
                Self::render_in_holder(solver, &self.self_subst, &self.ty, &self.ty_subst)
            })
            .clone()
    }

    /// Render a comparison's content in the holder's scope before recording a bound.
    pub(crate) fn render_comparison(
        solver: &mut Solver,
        holder: &subst::Subst,
        ty: &Type,
        frame: &subst::Subst,
    ) -> subst::Subst {
        if holder.is_id() && frame.is_id() {
            return subst::Subst::id();
        }
        let (ty, frame) = Self::force_witnesses(solver, Cow::Borrowed(ty), Cow::Borrowed(frame));
        Self::render_in_holder(solver, holder, &ty, &frame)
    }

    fn render_in_holder(
        solver: &mut Solver,
        holder: &subst::Subst,
        ty: &Type,
        frame: &subst::Subst,
    ) -> subst::Subst {
        if holder.is_id() {
            return frame.clone();
        }
        let inverse = Self::holder_inverse(solver, holder, ty, frame);
        subst::Subst::then_on_type(solver, frame, &inverse, ty)
    }

    /// The substitution a walk reading this bound's holder under `acc` carries into the bound's
    /// type: the rendering ([`Self::render_subst`]), then `acc` without its entries for the
    /// binders the holder side discharges. Where the holder side discharges a binder, the bound
    /// is a fact about an instance, whose context holds the binder's image and not the binder
    /// ([`subst::Subst::instance_telescope`]), so `acc` has nothing there to act on. A binder
    /// the holder side renames, itself included, is still in that context, and `acc` acts on it.
    pub(crate) fn reading_subst(&self, solver: &mut Solver, acc: &subst::Subst) -> subst::Subst {
        let rendered = self.render_subst(solver);
        let acc =
            if !self.self_subst.is_id() && acc.binders().any(|k| self.self_subst.discharges(k)) {
                Cow::Owned(acc.without_binders(|k| self.self_subst.discharges(k)))
            } else {
                Cow::Borrowed(acc)
            };
        if rendered.is_id() || acc.is_id() {
            return subst::Subst::then(solver, &rendered, &acc);
        }
        // The accumulator reads the scope the edge maps into. A binder redirected
        // by the edge cannot also read an accumulator entry for its old name.
        subst::Subst::then_on_type(solver, &rendered, &acc, &self.ty)
    }

    /// Read a bound that holds throughout its variable's scope at particular arguments.
    pub(crate) fn instance_subst(
        &self,
        solver: &mut Solver,
        at: &subst::Subst,
    ) -> Option<subst::Subst> {
        self.self_subst.invert()?;
        Some(self.reading_subst(solver, at))
    }

    /// Read back a comparison's content in the holder's scope.
    fn holder_inverse(
        solver: &mut Solver,
        holder: &subst::Subst,
        _ty: &Type,
        _frame: &subst::Subst,
    ) -> subst::Subst {
        match holder.invert() {
            Some(inv) => inv,
            None => {
                let (ren, _term) = holder.split_renames();
                // A non-injective rename part also lands here and falls to the
                // identity — the very "silently drop the rename part" the doc
                // above warns about. That branch is assert-guarded, not
                // impossible: the debug check below demands the content not
                // mention any untransported binder, which covers it.
                let inv = ren.invert().unwrap_or_else(subst::Subst::id);
                #[cfg(debug_assertions)]
                {
                    // Binders the inversion does NOT transport (the term part,
                    // plus a non-injective rename remainder) must be absent
                    // from the content after both the content's frame and the inverse
                    // renames have acted. A rename can carry the name of an auxiliary
                    // type let back to a formal binder of the holder.
                    let transported: BTreeSet<_> = if inv.is_id() {
                        Default::default()
                    } else {
                        ren.binders().collect()
                    };
                    // Reading the content's names walks every discharge term, and this runs on
                    // each `rendered_names`, so it is read only when some binder is untransported.
                    let untransported: Vec<_> = holder
                        .binders()
                        .filter(|b| !transported.contains(b))
                        .collect();
                    if !untransported.is_empty() {
                        let fv = inv.names_after(_frame.names_after(subst::type_free_vars(_ty)));
                        debug_assert!(
                            untransported.iter().all(|b| !fv.contains(*b)),
                            "non-invertible holder side: bound content must not mention \
                             the untransported binders (post-discharge context)",
                        );
                    }
                }
                // **An elimination's inverse is its read-back.** The content is in the frame
                // the holder side eliminates into, where a witness the holder's function binds
                // is `σᵢ(𝑐)`; in the holder's own frame it is the binder. `𝑐` is spelled in the
                // content's frame, so the read-back goes ahead of the renames' inverse, which
                // respells it as it respells the content.
                {
                    let read_backs = holder.read_backs(solver);
                    subst::Subst::then(solver, &read_backs, &inv)
                }
            }
        }
    }

    /// The term names this bound puts in its holder: the free names of its type as the edge's
    /// substitutions leave them ([`render_subst`](Self::render_subst)).
    ///
    /// Where the edge's content side has only binder mappings and the holder side reads nothing
    /// back, the names are read name by name and nothing is applied
    /// ([`subst::Subst::names_after`]). Otherwise the substitution is applied to the type, as
    /// an elimination's term and a read-back's projection name what only applying shows. That
    /// application can reach an inference variable the type holds, and then it suspends on the
    /// variable and pushes onto its `suspensions` ([`subst::Subst::suspended`]), so a scope
    /// check on that path changes solver state.
    pub(crate) fn rendered_names(&self, solver: &mut Solver) -> BTreeSet<Name> {
        let names = self.content_names(solver);
        Self::holder_inverse(solver, &self.self_subst, &self.ty, &self.ty_subst).names_after(names)
    }

    /// [`rendered_names`](Self::rendered_names) before the holder side is inverted: the names
    /// the bound's type names in the edge's frame, once its own substitution and the holder
    /// side's read-backs have acted.
    pub(crate) fn content_names(&self, solver: &mut Solver) -> BTreeSet<Name> {
        let read_back = self.self_subst.read_backs(solver);
        if read_back.is_id() && !self.ty_subst.has_witnesses() {
            self.ty_subst.names_after(subst::type_free_vars(&self.ty))
        } else {
            subst::type_free_vars(
                &subst::Subst::then(solver, &self.ty_subst, &read_back)
                    .apply_type_in(solver, &self.ty),
            )
        }
    }

    /// The term names this bound can put in its edge's frame, including the names in the
    /// scope of each variable it holds outside a function type.
    /// Read name by name ([`subst::Subst::names_after`]), so nothing is applied and no variable
    /// is suspended on; a witness half the edge carries is not read.
    ///
    /// A variable inside a function type is not followed. A collection's domain reads a key
    /// through a witness projection on a term, a join leaves that term's occurrences in place
    /// ([`subst::Mapping::Join`]), and compaction checks a joined binder in a data domain only
    /// on refinements.
    pub(crate) fn reachable_names(&self, solver: &mut Solver) -> BTreeSet<Name> {
        let names = self.reachable_content_names();
        Self::holder_inverse(solver, &self.self_subst, &self.ty, &self.ty_subst).names_after(names)
    }

    /// [`reachable_names`](Self::reachable_names) before the holder side is inverted: in the
    /// edge's frame, as [`content_names`](Self::content_names) reads them.
    fn reachable_content_names(&self) -> BTreeSet<Name> {
        fn scopes(ty: &Type, out: &mut BTreeSet<Name>) {
            match ty {
                Type::Infer(v) => v.telescope.extend_with_accounted(out),
                Type::Fun { .. } => {}
                _ => ty.walk_children(|c| scopes(c, out)),
            }
        }
        let mut names = subst::type_free_vars(&self.ty);
        scopes(&self.ty, &mut names);
        self.ty_subst.names_after(names)
    }

    /// The names this bound puts where it is recorded that the context there does not account
    /// for: the gap set of the record-time closure check (`src/ccl/design/type-inference.md`,
    /// "The invariant"). A bound on its holder is read in the holder's frame against its
    /// telescope ([`bound_scope_gaps`]). A bound on an instance of its holder
    /// ([`subst::Subst::states_an_instance_of`]) is read in the edge's frame
    /// ([`content_names`](Self::content_names)) against the instance's context
    /// ([`subst::Subst::instance_context`]).
    pub(crate) fn scope_gaps(&self, solver: &mut Solver, holder: &InferVar) -> BTreeSet<Name> {
        bound_scope_gaps(solver, holder, self)
    }

    /// The names this bound can put where it is recorded
    /// ([`reachable_names`](Self::reachable_names)) that the context there does not account for,
    /// read as [`scope_gaps`](Self::scope_gaps) reads the names it puts there now.
    pub(crate) fn reachable_gaps(&self, solver: &mut Solver, holder: &InferVar) -> BTreeSet<Name> {
        if self.self_subst.states_an_instance_of(solver, holder) {
            self.instance_gaps(self.reachable_content_names(), holder)
        } else {
            self.reachable_names(solver)
                .into_iter()
                .filter(|n| !holder.telescope.contains(n))
                .collect()
        }
    }

    /// `names`, in the edge's frame, that the context of the instance this bound is on does not
    /// account for. The context is read name by name, and only where there is a name to ask
    /// about.
    fn instance_gaps(&self, names: BTreeSet<Name>, holder: &InferVar) -> BTreeSet<Name> {
        if names.is_empty() {
            return names;
        }
        let context = self.self_subst.instance_context(holder);
        names.into_iter().filter(|n| !context.contains(n)).collect()
    }

    /// The bound type expressed in the holder's context — see
    /// [`render_subst`](Self::render_subst).
    #[cfg(test)]
    pub fn materialize(&self, solver: &mut Solver) -> Type {
        self.render_subst(solver).apply_type_in(solver, &self.ty)
    }
}

/// The mutable bound lists of an [`InferVar`].
///
/// The lower bounds are types that flow *into* the variable (`L <: α`); the
/// upper bounds are types it must flow into (`α <: U`). The solver appends to
/// these in place via the variable's [`RefCell`]; coalescing reads them to
/// materialize a concrete [`Type`]. Each entry is a [`Bound`] carrying the
/// substitution on its constraint edge.
///
/// Each list sits behind an [`Rc`] so a *reader* can take it away from the
/// `RefCell` without copying it. Materialization does exactly that, once per
/// variable visit, and a `Bound` owns a whole [`Type`] and a `Subst` — so the
/// copy is deep, and on a bound-graph walk it is most of the work.
///
/// The lists are private because that read/write asymmetry is the whole point:
/// every write goes through [`lower_mut`](Self::lower_mut) /
/// [`set_lower`](Self::set_lower), so "mutation is copy-on-write" is checked by
/// the compiler rather than by convention.
///
/// Writing while a reader holds the list is not hypothetical: the transitive
/// closure in `constrain_go` walks a snapshot of one bound list while the
/// recursion under it records edges on the same variable, and a push that lands
/// on the held list forks it. What makes that cheap is the ratio, not the
/// absence — a fork costs one copy per *push*, so forks are bounded by the
/// number of edges recorded, while the copies they replace were one per
/// *visit*, and visits outnumber edges by orders of magnitude.
#[derive(Debug, Clone)]
pub struct InferBounds {
    lower: Rc<Vec<Bound>>,
    upper: Rc<Vec<Bound>>,
    // Incoming same-level variable relations whose content is already propagated.
    incoming_variables: Option<Rc<Vec<Rc<InferVar>>>>,
    /// **Kinding** constraints — `α :: 𝐾`, the kinds whatever this variable resolves
    /// to must inhabit.
    ///
    /// A third kind of constraint rather than a bound, because it is not a relation to
    /// a type: no `T` satisfies "`α <: T` iff `α` is a range". It is what a
    /// [`TypeKind`](crate::ccl::ty::TypeKind) membership predicate needs and cannot get
    /// while the variable has no shape, so it is recorded here and read once the
    /// variable's position resolves.
    ///
    /// Unlike `lower`/`upper` these carry **no polarity of their own** — a kinding
    /// constraint asserts what the variable must resolve to, which is one fact wherever
    /// the variable occurs — so merging two variables' constraints is a plain conjunction
    /// and extrusion carries them at both polarities. They do reach negative positions: an
    /// annotation is a demand, so `r: List(Int) = box(…)` records `UIntRanges` on the
    /// domain variable there.
    pub type_kinds: Vec<crate::ccl::ty::TypeKind>,
    /// **Guarded upper bounds** — `{α | 𝑔} <: 𝑈`, an upper bound on the values of `α` that
    /// satisfy the guard `𝑔`, stored as the edge was written.
    ///
    /// A refined variable meeting a refinement it lacks, `{α | 𝑝} <: {𝑇 | 𝑞}`, constrains
    /// only the part of `α` that `𝑝` keeps. No upper bound on the whole of `α` states that:
    /// `α <: {𝑇 | 𝑞}` narrows the values outside `𝑝` too, and the exact whole-variable form,
    /// `α <: {𝑇 | 𝑝 ⇒ 𝑞}`, is a predicate no refinement comparison reads. So the edge is kept
    /// in its native form, as [`Bound`] keeps its holder-side morphism rather than inverting
    /// it, and each lower bound `𝐿` of `α` is checked as `{𝐿 | 𝑔} <: 𝑈`
    /// (`src/ccl/design/type-inference.md`, "A variable base takes a guarded bound").
    ///
    /// Apart from the bounds because compaction does not read them: they decide which values
    /// may reach `α`, and say nothing about the type `α` stands for.
    pub guarded_upper: Vec<GuardedBound>,
}

/// One of [`InferBounds::guarded_upper`]: `{α | guard}‹bound.self_subst› <: bound.ty‹bound.ty_subst›`.
/// The guard is stored transported through the holder side's morphism, in the frame where the
/// two sides meet, as the refinement arm compares predicates: a refinement type over a hole,
/// `let 𝐿 in {_ | 𝑅}`, holding the type `let`s its predicates read.
#[derive(Debug, Clone)]
pub struct GuardedBound {
    pub guard: Type,
    pub bound: Bound,
}

thread_local! {
    /// One shared empty bound list, so a fresh variable costs no allocation.
    ///
    /// `Rc<Vec<_>>::default()` would allocate a control block per list, and a run
    /// mints hundreds of thousands of variables — most of which never take a bound
    /// at all. Handing every empty list the same `Rc` keeps that at zero; the first
    /// write copies out of it, which is a `Vec` clone of nothing.
    static NO_BOUNDS: Rc<Vec<Bound>> = Rc::new(Vec::new());
}

impl Default for InferBounds {
    fn default() -> Self {
        NO_BOUNDS.with(|empty| InferBounds {
            lower: Rc::clone(empty),
            upper: Rc::clone(empty),
            incoming_variables: None,
            type_kinds: Vec::new(),
            guarded_upper: Vec::new(),
        })
    }
}

impl InferBounds {
    /// The lower bounds — `L <: α`, unioned at positive (output) positions.
    ///
    /// Handed out as the `Rc` itself: a walk clones it to read the list outside
    /// the `RefCell` borrow, which is a refcount bump.
    pub fn lower(&self) -> &Rc<Vec<Bound>> {
        &self.lower
    }

    /// The upper bounds — `α <: U`, intersected at negative (input) positions.
    /// Shared like [`lower`](Self::lower).
    pub fn upper(&self) -> &Rc<Vec<Bound>> {
        &self.upper
    }

    /// Variables below this variable whose content has already been propagated to it.
    pub(crate) fn incoming_variables(&self) -> &[Rc<InferVar>] {
        self.incoming_variables
            .as_deref()
            .map_or(&[], Vec::as_slice)
    }

    fn record_incoming(&mut self, other: Rc<InferVar>) {
        let entries = self
            .incoming_variables
            .get_or_insert_with(|| Rc::new(Vec::new()));
        if !entries.iter().any(|v| v.uid == other.uid) {
            Rc::make_mut(entries).push(other);
        }
    }

    /// Remove adjacency entries that now cross the receiving variable's level.
    pub(crate) fn retain_incoming(&mut self, keep: impl FnMut(&Rc<InferVar>) -> bool) {
        if let Some(entries) = &mut self.incoming_variables {
            Rc::make_mut(entries).retain(keep);
            if entries.is_empty() {
                self.incoming_variables = None;
            }
        }
    }

    /// The lower bounds, for mutation — copy-on-write against any reader still
    /// holding the list.
    pub fn lower_mut(&mut self) -> &mut Vec<Bound> {
        Rc::make_mut(&mut self.lower)
    }

    /// The upper bounds, for mutation — see [`lower_mut`](Self::lower_mut).
    pub fn upper_mut(&mut self) -> &mut Vec<Bound> {
        Rc::make_mut(&mut self.upper)
    }

    /// Install a freshly built lower-bound list, discarding the old one.
    ///
    /// Distinct from [`lower_mut`](Self::lower_mut): the caller already owns the
    /// whole list, so there is nothing to copy out of a shared `Rc` and nothing
    /// of the old list to preserve.
    pub fn set_lower(&mut self, bounds: Vec<Bound>) {
        self.lower = Rc::new(bounds);
    }

    /// Install a freshly built upper-bound list — see
    /// [`set_lower`](Self::set_lower).
    pub fn set_upper(&mut self, bounds: Vec<Bound>) {
        self.upper = Rc::new(bounds);
    }

    /// Retarget adjacency in a reduced scheme, keeping one edge per other variable.
    pub(crate) fn map_incoming(
        &mut self,
        mut map: impl FnMut(&Rc<InferVar>) -> Option<Rc<InferVar>>,
        owner: InferVarId,
    ) {
        if let Some(entries) = &mut self.incoming_variables {
            let mut seen = std::collections::HashSet::new();
            Rc::make_mut(entries).retain_mut(|entry| {
                let Some(mapped) = map(entry) else {
                    return false;
                };
                *entry = mapped;
                entry.uid != owner && seen.insert(entry.uid)
            });
            if entries.is_empty() {
                self.incoming_variables = None;
            }
        }
    }

    /// Conjoin the stored bounds of two variables identified by a scheme reduction.
    pub(crate) fn conjoin(&mut self, other: &Self) {
        self.lower_mut().extend(other.lower().iter().cloned());
        self.upper_mut().extend(other.upper().iter().cloned());
        self.type_kinds.extend(other.type_kinds.iter().cloned());
        self.guarded_upper
            .extend(other.guarded_upper.iter().cloned());
        for var in other.incoming_variables() {
            self.record_incoming(Rc::clone(var));
        }
    }
}

/// The binders a bound recorded on an inference variable may close against:
/// the ones in scope at the variable's creation, innermost first. See
/// `src/ccl/design/type-inference.md`, "Scoped inference variables: a stored bound
/// closes against a telescope".
///
/// The lexical half is a persistent cons list: extending shares the tail, so
/// every variable minted under one scope holds the same nodes and entering a
/// binder costs one allocation, not a copy per variable. Entries are binder
/// [`Name`](Name)s — uniquified, so membership is a name lookup; a shadowing
/// binder is a separate entry with a distinct uid and shadows nothing here.
///
/// An [opaque](crate::ccl::BindingTransparency::Opaque) binder is entered where its function
/// body's walk starts, not at its `let` ([`body_opaque_binders`]).
#[derive(Clone, Default)]
pub struct Telescope {
    lexical: Option<Rc<TelescopeNode>>,
}

struct TelescopeNode {
    binder: Name,
    /// The number of lexical entries from this one outward, itself included.
    depth: usize,
    parent: Telescope,
}

/// Visits shared lexical entries once across telescopes. Retains the visited entries so their
/// allocation identities remain distinct for the duration of the walk.
#[derive(Default)]
pub(crate) struct TelescopeEntries(HashMap<*const TelescopeNode, Rc<TelescopeNode>>);

impl TelescopeEntries {
    pub(crate) fn visit(&mut self, telescope: &Telescope, mut binder: impl FnMut(&Name)) {
        let mut current = &telescope.lexical;
        while let Some(node) = current {
            let std::collections::hash_map::Entry::Vacant(entry) = self.0.entry(Rc::as_ptr(node))
            else {
                break;
            };
            entry.insert(Rc::clone(node));
            binder(&node.binder);
            current = &node.parent.lexical;
        }
    }
}

/// Copied scopes keyed by the allocation of their innermost entry. The original remains live
/// while its key is cached.
#[derive(Default)]
pub(crate) struct CopiedTelescopes(HashMap<*const TelescopeNode, (Telescope, Telescope)>);

impl CopiedTelescopes {
    fn key(original: &Telescope) -> *const TelescopeNode {
        original
            .lexical
            .as_ref()
            .map_or(std::ptr::null(), Rc::as_ptr)
    }

    pub(crate) fn get(&self, original: &Telescope) -> Option<Telescope> {
        self.0
            .get(&Self::key(original))
            .map(|(_, copy)| copy.clone())
    }

    pub(crate) fn record(&mut self, original: &Telescope, copy: &Telescope) {
        self.0
            .insert(Self::key(original), (original.clone(), copy.clone()));
    }
}

impl Telescope {
    /// The empty scope, with no binders. What test-minted and solver-internal placeholder
    /// variables carry.
    pub fn empty() -> Self {
        Telescope::default()
    }

    /// This scope with `binder` entered — the innermost lexical entry of the
    /// result.
    pub fn extended(&self, binder: Name) -> Self {
        Telescope {
            lexical: Some(Rc::new(TelescopeNode {
                binder,
                depth: self.depth() + 1,
                parent: self.clone(),
            })),
        }
    }

    /// A clause can name its function's parameter slots in access keys.
    /// A type inferred for a clause operand can depend only on lexical binders.
    pub(crate) fn without_parameter_references(&self) -> &Self {
        let mut scope = self;
        while let Some(node) = &scope.lexical
            && node.binder.pi_bound_index().is_some()
        {
            scope = &node.parent;
        }
        scope
    }

    /// Whether `name` is one of this scope's binders.
    pub fn contains(&self, name: &Name) -> bool {
        self.iter().any(|binder| binder == name)
    }

    /// Add to `out` every name [`contains`](Self::contains) answers for.
    pub fn extend_with_accounted(&self, out: &mut BTreeSet<Name>) {
        out.extend(self.iter().cloned());
    }

    /// This scope cut at `binder`'s entry: the scope whose innermost lexical entry is
    /// `binder`, and the lexical entries entered after it, innermost first. `None` when
    /// `binder` is not a lexical entry.
    pub fn split_at(&self, binder: &Name) -> Option<(Telescope, Vec<Name>)> {
        let mut after = Vec::new();
        let mut cur = self;
        loop {
            let node = cur.lexical.as_ref()?;
            if node.binder == *binder {
                return Some((cur.clone(), after));
            }
            after.push(node.binder.clone());
            cur = &node.parent;
        }
    }

    /// This scope without the lexical entries `dropped` names, with `added` entered innermost
    /// (each that is not already an entry).
    pub fn rescoped(
        &self,
        dropped: impl Fn(&Name) -> bool,
        added: impl IntoIterator<Item = Name>,
    ) -> Telescope {
        let mut kept: Vec<Name> = self.iter().filter(|n| !dropped(n)).cloned().collect();
        kept.reverse();
        kept.into_iter()
            .fold(Telescope::empty(), |t, n| t.extended(n))
            .entered(added)
    }

    /// This scope with `added` entered innermost, in order, each that is not already an entry.
    /// The result extends this scope's own nodes.
    pub fn entered(&self, added: impl IntoIterator<Item = Name>) -> Telescope {
        added.into_iter().fold(
            self.clone(),
            |t, n| if t.contains(&n) { t } else { t.extended(n) },
        )
    }

    /// This scope with `other`'s lexical entries entered innermost, outermost first, each that
    /// is not already an entry: [`entered`](Self::entered) over `other`'s entries.
    ///
    /// The two scopes share their outer nodes when both extend one walk's scope. Every entry at
    /// or below the innermost shared node is an entry of `self`, so only the entries `other`
    /// holds above that node are looked up. Finding the node walks each scope down from its
    /// innermost entry to the node's depth.
    pub fn entered_from(&self, other: &Telescope) -> Telescope {
        self.entered_from_as(other, |n| n.clone())
    }

    /// [`entered_from`](Self::entered_from), entering each of `other`'s entries under the name
    /// `name` gives it: an instance of a definition binds its own copy of each binder the
    /// definition binds.
    pub fn entered_from_as(
        &self,
        other: &Telescope,
        mut name: impl FnMut(&Name) -> Name,
    ) -> Telescope {
        let mut ours = self.lexical.as_ref();
        let mut theirs = other.lexical.as_ref();
        let mut above = Vec::new();
        while let Some(node) = theirs {
            match ours {
                Some(mine) if Rc::ptr_eq(mine, node) => break,
                Some(mine) if mine.depth > node.depth => ours = mine.parent.lexical.as_ref(),
                _ => {
                    above.push(name(&node.binder));
                    theirs = node.parent.lexical.as_ref();
                }
            }
        }
        above.reverse();
        self.entered(above)
    }

    /// The number of lexical entries.
    fn depth(&self) -> usize {
        self.lexical.as_ref().map_or(0, |node| node.depth)
    }

    /// The lexical binders, innermost first.
    pub fn iter(&self) -> impl Iterator<Item = &Name> {
        let mut cur = &self.lexical;
        std::iter::from_fn(move || {
            let node = cur.as_ref()?;
            cur = &node.parent.lexical;
            Some(&node.binder)
        })
    }
}

impl fmt::Debug for Telescope {
    /// The binders, innermost first.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

/// A walk carrying a [`Telescope`] as it descends: the emission and check walks,
/// whose `scoped` / `scoped_let` enter a binder around a sub-walk.
///
/// Entering owns the restore. A site that extends the scope and returns without
/// restoring it leaves every later variable recording a scope it does not sit in,
/// and the closure check then admits a bound that references a binder out of scope.
/// One implementation of the save/restore is one place that can get it wrong.
pub(crate) trait TelescopeWalk {
    /// The walk's live scope.
    fn telescope_mut(&mut self) -> &mut Telescope;

    /// Run `f` with `binder` entered, restoring the scope on the way out.
    fn under_binder<R>(&mut self, binder: &Name, f: impl FnOnce(&mut Self) -> R) -> R
    where
        Self: Sized,
    {
        let extended = self.telescope_mut().extended(binder.clone());
        let saved = std::mem::replace(self.telescope_mut(), extended);
        let r = f(self);
        *self.telescope_mut() = saved;
        r
    }

    /// Run `f` with each of `binders` entered, outermost first, restoring the scope on the way
    /// out.
    fn under_binders<R>(&mut self, binders: &[Name], f: impl FnOnce(&mut Self) -> R) -> R
    where
        Self: Sized,
    {
        let extended = binders
            .iter()
            .fold(self.telescope_mut().clone(), |t, b| t.extended(b.clone()));
        let saved = std::mem::replace(self.telescope_mut(), extended);
        let r = f(self);
        *self.telescope_mut() = saved;
        r
    }
}

/// The opaque binders `body` binds outside every function inside it: the binders a function
/// body, or a run's top level, binds for the whole of itself.
///
/// An opaque binder carries no definiens, so a type lifted past its `let` keeps the name
/// (`Typing::close_let_type`), and a variable minted earlier in the body can receive a bound
/// naming it. The body's walk enters each of these binders where it starts, so every variable
/// minted in the body stands under them; a type naming one outside the function is out of
/// scope there. Each function body is a scope of its own, so a nested function's opaque
/// binders are its own.
pub(crate) fn body_opaque_binders(body: &crate::ccl::TypedExpr) -> Vec<Name> {
    fn go(e: &crate::ccl::TypedExpr, out: &mut Vec<Name>) {
        match &e.node {
            crate::ccl::TypedExprNode::Lambda { .. } => {}
            crate::ccl::TypedExprNode::Let { binding, .. }
                if binding.transparency == crate::ccl::BindingTransparency::Opaque =>
            {
                out.push(binding.name.clone());
                e.walk_children(|c| go(c, out));
            }
            _ => e.walk_children(|c| go(c, out)),
        }
    }
    let mut out = Vec::new();
    go(body, &mut out);
    out
}

/// The free term names a bound reads outside the scope of its holder. A bound on a discharged
/// instance is checked in that instance's context. A bound on the holder itself is rendered
/// in the holder's telescope before it is checked ([`Bound::rendered_names`]).
///
/// The gap set of the record-time closure check
/// (`src/ccl/design/type-inference.md`, "The invariant"), and every member is
/// an error. A program source is never one: a source reference is a
/// [`crate::ccl::TypedExprNode::Source`] node, so it is not a term variable and
/// [`subst::type_free_vars`] does not report it.
pub(crate) fn bound_scope_gaps(
    solver: &mut Solver,
    holder: &InferVar,
    bound: &Bound,
) -> BTreeSet<Name> {
    if bound.self_subst.states_an_instance_of(solver, holder) {
        let context = bound.self_subst.instance_context(holder);
        return bound
            .content_names(solver)
            .into_iter()
            .filter(|n| !context.contains(n))
            .collect();
    }
    bound
        .rendered_names(solver)
        .into_iter()
        .filter(|n| !holder.telescope.contains(n))
        .collect()
}

/// Reject a recorded bound whose free references escape the holder or its instance.
///
/// Runs at every recorded bound rather than once per pass, so the blame is a
/// variable and a name rather than a tree walked after the fact. The cost is one
/// [`subst::type_free_vars`] walk per edge, measured at ~4% of debug-build
/// inference time; it allocates only for a bound whose type carries a refinement,
/// since an empty `BTreeSet` does not allocate. Narrowing it to a pass boundary is
/// what `check_scope_valid` already does, and what this check exists to precede.
///
/// The term-name check is enforced in every build, at the cost measured above. Holding only
/// under `debug_assertions` would make two compilers: a release build would accept a tree a
/// debug build rejects, and the trees it accepted would be exactly the ones carrying a
/// reference some pass failed to rewrite. The witness check runs only under
/// `debug_assertions`; after coalescing, `check_scope_valid` checks witness scope in every
/// build.
pub(crate) fn enforce_bound_scope(
    solver: &mut Solver,
    holder: &InferVar,
    side: &'static str,
    bound: &Bound,
) {
    // The record-time closure invariant, as an internal error (see
    // `src/ccl/design/type-inference.md`, "The invariant"). Every gap is an
    // error: the names a bound puts in its holder are the telescope's entries, and a
    // program source is not among them because a source reference is a
    // [`crate::ccl::TypedExprNode::Source`] node rather than a variable.
    let instance = bound.self_subst.states_an_instance_of(solver, holder);
    // The witness half of the same invariant: a reference to a witness is free only on a
    // variable placed under witness binders, since anywhere else it has left its binder. A
    // bound on an instance may name the witnesses the instance may name.
    if cfg!(debug_assertions) {
        let context = instance.then(|| bound.self_subst.instance_context(holder));
        let free: Vec<_> = crate::ccl::ty::free_witness_refs_in(solver, &bound.ty, &[])
            .into_iter()
            .filter(|w| {
                !bound.ty_subst.maps_witness(w)
                    && !match &context {
                        Some(context) => context.may_name_witness(solver, w),
                        None => holder.may_name_witness(solver, w),
                    }
            })
            .collect();
        assert!(
            free.is_empty(),
            "a bound naming witness(es) {free:?} free was recorded on ?{}, which no binder of \
             theirs scopes over: `{:?}` ({side})",
            holder.uid,
            bound.ty,
        );
    }
    let gaps = bound.scope_gaps(solver, holder);
    if let Some(open) = gaps.iter().next() {
        if instance {
            panic!(
                "open bound recorded on an instance of ?{}: `{open:?}` is free in the {side} bound \
                 `{:?}` and is not in the instance's context {:?}",
                holder.uid,
                bound.ty,
                bound.self_subst.instance_context(holder).telescope(),
            );
        }
        panic!(
            "open bound recorded on ?{}: `{open:?}` is free in the {side} bound `{:?}` once \
             the edge's substitutions act, and is not in the holder's telescope {:?} — the \
             bound left its binder's scope without a mediating discharge (see \
             type-inference.md, \"The invariant\")",
            holder.uid, bound.ty, holder.telescope,
        );
    }
}

/// A type chosen once, outside every binder of the type around it, that an inference variable
/// stands for: a bound that reads such a binder on the variable is a user error, since nothing
/// discharges a value's dependence on one (`docs/chl-spec.md`, "Family parameters").
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StandsFor {
    /// A declared type parameter, by its spelling.
    Param(smol_str::SmolStr),
    /// A hole in the constant family given for the family parameter of this spelling.
    ConstantFamily(smol_str::SmolStr),
}

/// A type inference variable: an unknown type the solver pins down by accumulating subtyping
/// bounds. Carried by [`Type::Infer`]. Its identity, home, level and scope are every solver
/// variable's ([`SolverVar`]); its funkind variable and opaque binders are its sort's
/// ([`TypeVarFixed`]). Besides what the run records ([`InferVar::bounds`]), only the level
/// changes, and only downward ([`SolverVar::lower_level`]).
pub type InferVar = SolverVar<Type>;

impl Solved for Type {
    type Id = InferVarId;
    type Fixed = TypeVarFixed;
    fn next_id() -> InferVarId {
        fresh_infer_var_id()
    }
    fn key(id: InferVarId) -> u32 {
        id.0
    }
    fn fmt_var(id: InferVarId, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "?{id}")
    }
}

/// What an inference variable carries besides what every solver variable has, fixed where it is
/// minted.
pub struct TypeVarFixed {
    /// **The kind of the function this variable may turn out to be.**
    ///
    /// A variable can stand for a function, and a function has a kind — so it carries one,
    /// created with it and recorded on wherever a function-shaped bound lands here. Nothing
    /// decides whether the variable *is* a function: a kind no function reached stays
    /// unpinned and no reader consults it, which is what keeps this from being a dispatch on
    /// a fact the recording site does not have.
    ///
    /// It is what gives a *join* of collections a kind. Two conditional arms flowing in are
    /// two sums recorded below this one variable's kind, so the position they meet at is over
    /// one binder — its own — rather than over two binders with nothing to relate them.
    fun_kind: Rc<crate::ccl::ty::FunKindVar>,
    /// For a **barrier** variable, the opaque binders its lower bounds may name and its
    /// resolution does not: those the lambda body it annotates binds
    /// (`src/ccl/design/type-inference.md`, "A lambda's codomain drops the body's opaque
    /// binders"). It stands under them, so its telescope holds them. Its lower bounds are not
    /// closed against its upper bounds: it resolves to their join with opaque-dependent positive
    /// refinements removed, and `solver::barrier::solve_barrier_vars` checks each upper
    /// bound against that resolution. `None` for every other variable.
    opaque: Option<Rc<[Name]>>,
}

impl TypeVarFixed {
    /// A type variable over the funkind variable `fun_kind`, a barrier variable under the binders
    /// `opaque` when it is `Some`.
    pub(crate) fn new(
        fun_kind: Rc<crate::ccl::ty::FunKindVar>,
        opaque: Option<Rc<[Name]>>,
    ) -> Self {
        TypeVarFixed { fun_kind, opaque }
    }
}

/// What a run has recorded on an [`InferVar`], held by the run's
/// [`Solver`](crate::ccl::infer::solver::state::Solver).
#[derive(Default)]
pub(crate) struct InferState {
    /// The lower and upper bounds.
    pub(crate) bounds: InferBounds,
    /// Trait obligations this variable is an operand of, with the position it
    /// occupies in each. Every lower bound recorded here is delivered to them by
    /// `notify_lower` (`src/ccl/infer/solver/traits.rs`), which is how an operator's
    /// requirement is resolved incrementally rather than by a pass that goes
    /// looking for obligations once solving has stopped.
    pub(crate) watches: Vec<(Rc<crate::ccl::infer::solver::traits::TraitObligation>, u8)>,
    /// The variables standing for this one under a substitution, one per substitution
    /// (`Subst::suspended`): `𝛼[σ]` is one type, so every occurrence of `𝛼` under `σ` is
    /// the one variable. Two variables for it would each take their own bounds and could
    /// resolve apart.
    pub(crate) suspensions: Vec<(subst::Subst, Rc<InferVar>)>,
    /// Whether the variable **names one data domain**: it was minted for a
    /// [`Type::SharedHole`] written as a function annotation's domain, which is how lowering
    /// claims that the positions annotated with that id are one domain. A data domain is
    /// invariant, so the claim is an equation: a function edge whose domain is this variable
    /// draws its domain in both directions even while neither kind is known
    /// (`constrain_go`'s invariant-domain arm). Set once, at minting, so the edge an equation
    /// takes does not depend on when it is drawn.
    named_domain: bool,
    /// The type chosen outside every binder that this variable stands for ([`StandsFor`]): what
    /// a bound naming a binder outside the variable's scope is reported against
    /// ([`InferVar::stands_for`]). A variable minted for a type parameter is marked at minting,
    /// a hole in a constant family when normalization reads the annotation that writes the
    /// family (`mark_constant_family_holes`), and a proxy or suspension when it is minted, with
    /// its original's mark.
    stands_for: Option<StandsFor>,
    /// **The witness binders this variable sits under**: the functions it was minted as a part
    /// of, by their kind, or the one it copies was.
    ///
    /// A part of a function can name that function's witnesses free, and nothing else can —
    /// anywhere else the reference would have left its binder — so a substitution's witness half
    /// suspends only on a variable some scope here may bind the mapped witness for
    /// ([`subst::Subst`]). Placed where the variable is minted, like the
    /// [`telescope`](InferVar::telescope) the name half reads; [`enforce_bound_scope`] rejects a
    /// bound naming a witness free that no scope here binds.
    witness_scopes: WitnessScopes,
    /// What a barrier variable's checks read and record ([`InferVar::opaque`]).
    barrier: BarrierRecord,
}

/// What [`solver::barrier::solve_barrier_vars`](crate::ccl::infer::solver::barrier::solve_barrier_vars)
/// reads and records on a barrier variable.
#[derive(Default)]
pub(crate) struct BarrierRecord {
    /// The report of each upper bound, by its index among the variable's upper bounds: the
    /// error the edge that recorded it raises when it fails as it is drawn
    /// ([`BarrierUpper::report`]).
    reports: Vec<Option<Rc<crate::ccl::infer::solver::barrier::EdgeReport>>>,
    /// What the last check found: `None` before the first check. A record of the checking,
    /// which no cached answer reads, so a cell that recording moves no count in
    /// ([`crate::ccl::infer::solver::state::Revisions`]).
    checked: RefCell<Option<BarrierCheck>>,
}

/// A function a variable is a part of, as what binds its witnesses: a funkind variable, whose
/// binders exist once its arity does, or a written sum's binders.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum WitnessScope {
    Kind(Rc<crate::ccl::ty::FunKindVar>),
    Binders(Vec<crate::ccl::ty::WitnessId>),
}

impl WitnessScope {
    /// The scope of a function of kind `kind`, where its kind may bind witnesses.
    pub fn of_kind(kind: &crate::ccl::ty::FunKind) -> Option<Self> {
        match kind {
            crate::ccl::ty::FunKind::Var(k) => Some(WitnessScope::Kind(Rc::clone(k))),
            crate::ccl::ty::FunKind::Data(Some(ws)) => {
                Some(WitnessScope::Binders(ws.iter().map(|w| *w.id()).collect()))
            }
            _ => None,
        }
    }

    pub(crate) fn may_bind(&self, solver: &Solver, w: &crate::ccl::ty::WitnessId) -> bool {
        match self {
            WitnessScope::Kind(k) => k.may_bind(solver, w),
            WitnessScope::Binders(ws) => ws.contains(w),
        }
    }

    /// Whether the scope can bind any witnesses.
    pub(crate) fn may_bind_any(&self, solver: &Solver) -> bool {
        use crate::ccl::ty::KindPin;
        match self {
            WitnessScope::Kind(kind) => {
                !matches!(kind.resolved_in(solver), KindPin::Plain | KindPin::Compute)
            }
            WitnessScope::Binders(binders) => !binders.is_empty(),
        }
    }
}

/// A variable's distinct witness scopes in registration order. A concrete scope keeps its
/// binders together so a suspension can leave the entire scope when it discharges a binder.
#[derive(Clone, Default)]
struct WitnessScopes(Vec<WitnessScope>);

impl WitnessScopes {
    fn iter(&self) -> impl Iterator<Item = &WitnessScope> {
        self.0.iter()
    }

    fn insert(&mut self, scope: WitnessScope) {
        if !self.0.contains(&scope) {
            self.0.push(scope);
        }
    }

    fn retain_cloned(&self, keep: impl Fn(&WitnessScope) -> bool) -> Self {
        Self(self.0.iter().filter(|scope| keep(scope)).cloned().collect())
    }

    fn extend(&mut self, other: Self) {
        if self.0.is_empty() {
            *self = other;
        } else {
            for scope in other.0 {
                self.insert(scope);
            }
        }
    }
}

/// The recorded memberships in recording order, which is the order the coalesce pass decides
/// them in, indexed by the suspension each is recorded on: an instantiation looks up every
/// variable it copies.
#[derive(Default)]
pub(crate) struct SuspendedMemberships {
    recorded: Vec<SuspendedMembership>,
    by_var: HashMap<InferVarId, Vec<usize>>,
}

/// A membership recorded on a **suspension** `𝑣‹𝑠›`: a fact about `𝑣` under `𝑠`, which no tree
/// position holds, so the coalesce pass decides it on the suspension itself, under the witness
/// context of the edge that recorded it (`src/ccl/design/type-inference.md`, "Membership is
/// decided at materialization").
pub(crate) struct SuspendedMembership {
    pub var: Rc<InferVar>,
    pub kind: crate::ccl::ty::TypeKind,
    pub witnesses: crate::ccl::ty::WitnessContext,
    pub origin: Option<Origin>,
}

/// Record a membership on a suspension, for the coalesce pass to decide.
pub(crate) fn record_suspended_membership(solver: &mut Solver, m: SuspendedMembership) {
    let ms = &mut solver.suspended_memberships;
    let at = ms.recorded.len();
    ms.by_var.entry(m.var.uid).or_default().push(at);
    ms.recorded.push(m);
}

/// The memberships recorded on the suspension `original`, for an instantiation to record on
/// its copy: a copy of a suspension stands at no tree position either, so the coalesce pass
/// decides its kinds as it decides the original's.
pub(crate) fn suspended_memberships_of(
    solver: &Solver,
    original: &InferVar,
) -> Vec<SuspendedMembership> {
    let ms = &solver.suspended_memberships;
    let Some(at) = ms.by_var.get(&original.uid) else {
        return Vec::new();
    };
    at.iter()
        .map(|&i| {
            let m = &ms.recorded[i];
            SuspendedMembership {
                var: Rc::clone(&m.var),
                kind: m.kind.clone(),
                witnesses: m.witnesses.clone(),
                origin: m.origin,
            }
        })
        .collect()
}

/// The kinds recorded on the suspensions of `v`, `𝑣‹𝑠›`: each is `𝑣` read through a
/// substitution, a bound of the suspension stands at `𝑣`, and a membership there is a demand on
/// `𝑣`'s base type, which the substitution leaves as it is. A suspension at an outer level reads
/// `𝑣` from outside a definition generalized over it, where each use is its own demand, so only
/// those at `𝑣`'s level count.
pub(crate) fn suspended_kinds_over(solver: &Solver, v: &InferVar) -> Vec<crate::ccl::ty::TypeKind> {
    let level = v.level(solver);
    solver
        .suspended_memberships
        .recorded
        .iter()
        .filter(|m| m.var.level(solver) >= level)
        .filter(|m| {
            let bounds = m.var.bounds(solver);
            bounds
                .lower()
                .iter()
                .chain(bounds.upper().iter())
                .any(|b| matches!(&b.ty, Type::Infer(u) if u.uid == v.uid))
        })
        .map(|m| m.kind.clone())
        .collect()
}

/// Is a membership recorded on the suspension `var`?
pub(crate) fn has_suspended_memberships(solver: &Solver, var: &InferVar) -> bool {
    solver.suspended_memberships.by_var.contains_key(&var.uid)
}

/// The memberships recorded on suspensions so far this run.
pub(crate) fn take_suspended_memberships(solver: &mut Solver) -> Vec<SuspendedMembership> {
    std::mem::take(&mut solver.suspended_memberships).recorded
}

impl InferVar {
    /// Whether a type other than an inference variable flows into this one.
    /// An edge from an unresolved variable is not a value contribution.
    pub(crate) fn receives_a_value(&self, solver: &Solver) -> bool {
        if self.bounds(solver).lower().is_empty() {
            return false;
        }
        use std::collections::HashSet;
        let mut seen = HashSet::new();
        let mut pending = vec![self];
        while let Some(variable) = pending.pop() {
            if seen.insert(variable.uid) {
                // A mirror's values reach the variable along the edge's near end.
                for bound in variable.bounds(solver).lower().iter() {
                    let Type::Infer(lower) = bound.ty.peel_refinements() else {
                        return true;
                    };
                    pending.push(lower);
                }
            }
        }
        false
    }

    /// Mint a fresh, unconstrained inference variable at `level`, owned by `solver`.
    ///
    /// Scope-free: the telescope is empty. For test minting and
    /// solver-internal placeholders with no lexical position; a variable
    /// proxying or freshening an existing one inherits that one's telescope
    /// via [`fresh_in`](Self::fresh_in), and emission mints through
    /// `InferCtx::fresh`, which passes the live scope.
    pub fn fresh(solver: &mut Solver, level: Level) -> Rc<InferVar> {
        Self::fresh_in(solver, level, &Telescope::empty())
    }

    /// Mint a fresh variable carrying `telescope` as its scope, over a fresh kind.
    pub fn fresh_in(solver: &mut Solver, level: Level, telescope: &Telescope) -> Rc<InferVar> {
        let kind = crate::ccl::ty::FunKindVar::fresh(solver, level, telescope);
        Self::fresh_over(solver, level, telescope, kind)
    }

    /// Mint a fresh variable over a **given** kind, for a copy of an existing one.
    ///
    /// A variable's kind holds the edges relating it to the kinds of the function types
    /// that reached it, so a copy over a fresh kind is a copy of the bounds with nothing
    /// left saying they are this variable's. Freshening passes the copy of the original's
    /// kind ([`crate::ccl::infer::solver::scheme`]), which shares the instantiation's cache
    /// with the copied bounds and so relates to the same positions the original did.
    pub fn fresh_over(
        solver: &mut Solver,
        level: Level,
        telescope: &Telescope,
        fun_kind: Rc<crate::ccl::ty::FunKindVar>,
    ) -> Rc<InferVar> {
        InferVar::mint(
            solver,
            level,
            telescope.clone(),
            TypeVarFixed {
                fun_kind,
                opaque: None,
            },
            InferState::default(),
        )
    }

    /// Mint the view of `self` under a substitution. Its two bounds are the same
    /// substituted source. They belong to the initial state, so creating a view
    /// during a read does not revise the graph the reader is checking.
    pub(crate) fn suspension(
        self: &Rc<Self>,
        solver: &mut Solver,
        telescope: Telescope,
        fun_kind: Rc<crate::ccl::ty::FunKindVar>,
        substitution: subst::Subst,
        keep: impl Fn(&Solver, &WitnessScope) -> bool,
    ) -> Rc<InferVar> {
        let source = solver.infer_state(self);
        let bound = Rc::new(vec![Bound::suspended_on(self, substitution)]);
        let state = InferState {
            bounds: InferBounds {
                lower: Rc::clone(&bound),
                upper: bound,
                ..InferBounds::default()
            },
            stands_for: source.stands_for.clone(),
            witness_scopes: source
                .witness_scopes
                .retain_cloned(|scope| keep(solver, scope)),
            ..InferState::default()
        };
        Self::mint(
            solver,
            self.level(solver),
            telescope,
            TypeVarFixed {
                fun_kind,
                opaque: None,
            },
            state,
        )
    }

    /// Mint a barrier variable at `level`, standing in `telescope` with the binders `opaque`
    /// entered: its lower bounds may name them, and its resolution does not
    /// ([`InferVar::opaque`]).
    pub fn barrier(
        solver: &mut Solver,
        level: Level,
        telescope: &Telescope,
        opaque: Rc<[Name]>,
    ) -> Rc<InferVar> {
        let fun_kind = crate::ccl::ty::FunKindVar::fresh(solver, level, telescope);
        Self::barrier_over(solver, level, telescope, fun_kind, opaque)
    }

    /// [`InferVar::barrier`] over the kind `fun_kind`, as [`InferVar::fresh_over`] mints an
    /// ordinary variable over one.
    pub fn barrier_over(
        solver: &mut Solver,
        level: Level,
        telescope: &Telescope,
        fun_kind: Rc<crate::ccl::ty::FunKindVar>,
        opaque: Rc<[Name]>,
    ) -> Rc<InferVar> {
        InferVar::mint(
            solver,
            level,
            telescope.entered(opaque.iter().cloned()),
            TypeVarFixed {
                fun_kind,
                opaque: Some(opaque),
            },
            InferState::default(),
        )
    }

    /// The kind of the function this variable may turn out to be ([`TypeVarFixed`]).
    pub fn fun_kind(&self) -> &Rc<crate::ccl::ty::FunKindVar> {
        &self.fixed.fun_kind
    }

    /// The opaque binders of a barrier variable ([`TypeVarFixed`]); `None` for any other.
    pub fn opaque(&self) -> Option<&Rc<[Name]>> {
        self.fixed.opaque.as_ref()
    }

    /// Whether this is a barrier variable ([`TypeVarFixed`]).
    pub fn is_barrier(&self) -> bool {
        self.fixed.opaque.is_some()
    }

    /// A barrier variable's upper bounds, each with its report ([`BarrierRecord::reports`]).
    pub fn barrier_uppers(&self, solver: &Solver) -> Vec<BarrierUpper> {
        let state = solver.infer_state(self);
        state
            .bounds
            .upper()
            .iter()
            .enumerate()
            .map(|(i, bound)| BarrierUpper {
                bound: bound.clone(),
                report: state.barrier.reports.get(i).cloned().flatten(),
            })
            .collect()
    }

    /// Give a barrier variable's upper bound at `index` the report its edge raises.
    pub(crate) fn report_upper(
        &self,
        solver: &mut Solver,
        index: usize,
        report: Rc<crate::ccl::infer::solver::barrier::EdgeReport>,
    ) {
        let reports = &mut solver.infer_state_mut(self).barrier.reports;
        if reports.len() <= index {
            reports.resize(index + 1, None);
        }
        reports[index] = Some(report);
    }

    /// What the last check of this barrier variable found ([`BarrierRecord::checked`]).
    pub fn checked(&self, solver: &Solver) -> Option<BarrierCheck> {
        solver.infer_state(self).barrier.checked.borrow().clone()
    }

    /// Record what a check of this barrier variable found.
    pub fn record_check(&self, solver: &Solver, check: BarrierCheck) {
        *solver.infer_state(self).barrier.checked.borrow_mut() = Some(check);
    }
}

/// One entry per field of an [`InferVar`] and of the [`InferState`] a run holds for it, for a
/// copy of a variable to name each field it carries or leaves, with why ([`InferVar::fields`]).
/// A field added to either fails to compile in `fields`, and then at every copy that
/// destructures this.
pub(crate) struct InferVarFields {
    pub(crate) uid: (),
    pub(crate) level: (),
    pub(crate) telescope: (),
    pub(crate) opaque: (),
    pub(crate) bounds: (),
    pub(crate) fun_kind: (),
    pub(crate) home: (),
    pub(crate) watches: (),
    pub(crate) suspensions: (),
    pub(crate) named_domain: (),
    pub(crate) stands_for: (),
    pub(crate) witness_scopes: (),
    pub(crate) barrier: (),
}

impl InferVar {
    /// [`InferVarFields`], listed by destructuring this variable and its state in `solver`
    /// exhaustively. `level` stands for the initial level and the level a binding lowered it to.
    pub(crate) fn fields(&self, solver: &Solver) -> InferVarFields {
        let SolverVar {
            uid: _,
            home: _,
            initial_level: _,
            telescope: _,
            fixed:
                TypeVarFixed {
                    fun_kind: _,
                    opaque: _,
                },
        } = self;
        let VarState {
            lowered_to: _,
            own: _,
        } = solver.var_state(self);
        let InferState {
            bounds: _,
            watches: _,
            suspensions: _,
            named_domain: _,
            stands_for: _,
            witness_scopes: _,
            barrier: _,
        } = solver.infer_state(self);
        InferVarFields {
            uid: (),
            level: (),
            telescope: (),
            opaque: (),
            bounds: (),
            fun_kind: (),
            home: (),
            watches: (),
            suspensions: (),
            named_domain: (),
            stands_for: (),
            witness_scopes: (),
            barrier: (),
        }
    }
    /// The lower and upper bounds recorded on this variable.
    pub fn bounds<'s>(&self, solver: &'s Solver) -> &'s InferBounds {
        &solver.infer_state(self).bounds
    }

    /// The bounds, for recording more.
    pub fn bounds_mut<'s>(&self, solver: &'s mut Solver) -> &'s mut InferBounds {
        solver.note_bounds_write(self);
        &mut solver.infer_state_mut(self).bounds
    }

    /// Record the incoming adjacency of a same-level variable relation. A content bound is
    /// recorded separately on its source, or delivered through the original's proxy.
    pub(crate) fn record_incoming_variable(&self, solver: &mut Solver, other: Rc<InferVar>) {
        assert!(
            !self.is_barrier() && !other.is_barrier(),
            "only ordinary variables have adjacency"
        );
        assert_eq!(
            self.level(solver),
            other.level(solver),
            "adjacency is recorded at one level"
        );
        if self.uid != other.uid {
            self.bounds_mut(solver).record_incoming(other);
        }
    }

    /// The trait obligations watching this variable ([`InferState::watches`]).
    pub fn watches<'s>(
        &self,
        solver: &'s Solver,
    ) -> &'s [(Rc<crate::ccl::infer::solver::traits::TraitObligation>, u8)] {
        &solver.infer_state(self).watches
    }

    /// The watching obligations, for adding one.
    pub fn watches_mut<'s>(
        &self,
        solver: &'s mut Solver,
    ) -> &'s mut Vec<(Rc<crate::ccl::infer::solver::traits::TraitObligation>, u8)> {
        &mut solver.infer_state_mut(self).watches
    }

    /// The variables standing for this one under a substitution ([`InferState::suspensions`]).
    pub fn suspensions<'s>(&self, solver: &'s Solver) -> &'s [(subst::Subst, Rc<InferVar>)] {
        &solver.infer_state(self).suspensions
    }

    /// The suspensions, for appending one. Annotation diagnostics retain the earlier prefix.
    pub fn suspensions_mut<'s>(
        &self,
        solver: &'s mut Solver,
    ) -> &'s mut Vec<(subst::Subst, Rc<InferVar>)> {
        solver.note_bounds_write(self);
        &mut solver.infer_state_mut(self).suspensions
    }

    /// Whether a witness binder this variable sits under may bind `w`.
    pub fn may_name_witness(&self, solver: &Solver, w: &crate::ccl::ty::WitnessId) -> bool {
        solver
            .infer_state(self)
            .witness_scopes
            .iter()
            .any(|s| s.may_bind(solver, w))
    }

    /// Whether this variable is a part of a function whose scope satisfies `f`.
    pub fn in_witness_scope(
        &self,
        solver: &Solver,
        f: impl Fn(&Solver, &WitnessScope) -> bool,
    ) -> bool {
        solver
            .infer_state(self)
            .witness_scopes
            .iter()
            .any(|s| f(solver, s))
    }

    /// The witness binders (declared or kind-dependent) that a variable may read.
    pub(crate) fn witness_scopes<'s>(&self, solver: &'s Solver) -> &'s [WitnessScope] {
        &solver.infer_state(self).witness_scopes.0
    }

    /// The funkind variables whose functions this variable is a part of.
    pub fn witness_scope_kinds(&self, solver: &Solver) -> Vec<Rc<crate::ccl::ty::FunKindVar>> {
        solver
            .infer_state(self)
            .witness_scopes
            .iter()
            .filter_map(|s| match s {
                WitnessScope::Kind(k) => Some(Rc::clone(k)),
                WitnessScope::Binders(_) => None,
            })
            .collect()
    }

    /// Whether the constraints retained on this variable are all subtype bounds.
    pub(crate) fn has_only_subtype_bounds(
        &self,
        solver: &Solver,
        mut retain_watch: impl FnMut(&crate::ccl::infer::solver::traits::TraitObligation) -> bool,
    ) -> bool {
        let InferState {
            bounds,
            watches,
            suspensions: _,
            named_domain: _,
            stands_for: _,
            witness_scopes: _,
            barrier: _,
        } = solver.infer_state(self);
        !self.is_barrier()
            && !watches.iter().any(|(watch, _)| retain_watch(watch))
            && !has_suspended_memberships(solver, self)
            && bounds.type_kinds.is_empty()
            && bounds.guarded_upper.is_empty()
    }

    /// Equalities of the form `self = source[terms]` with no change of
    /// witness scope. Follow only older sources, so a chain terminates
    /// even when the solver also records the reverse equality.
    pub(crate) fn term_views<'a>(
        &self,
        solver: &'a Solver,
    ) -> impl Iterator<Item = (&'a Rc<InferVar>, &'a subst::Subst)> {
        let bounds = self.bounds(solver);
        bounds.lower().iter().filter_map(move |lower| {
            let source = lower.variable()?;
            (source.uid < self.uid
                && source.fun_kind().uid == self.fun_kind().uid
                && source.has_same_witness_scope(solver, self)
                && lower.self_subst.is_id()
                && !lower.ty_subst.is_id()
                && lower.ty_subst.is_term_substitution()
                && bounds.upper().iter().any(|upper| {
                    upper.self_subst.is_id()
                        && lower.ty == upper.ty
                        && lower.ty_subst == upper.ty_subst
                }))
            .then_some((source, &lower.ty_subst))
        })
    }

    /// Whether both variables allow the same free witness binders in their bounds.
    pub(crate) fn has_same_witness_scope(&self, solver: &Solver, other: &Self) -> bool {
        solver.infer_state(self).witness_scopes.0 == solver.infer_state(other).witness_scopes.0
    }

    /// Place a freshly minted variable under `scope`'s binders: it is a part of that function.
    pub fn place_under(&self, solver: &mut Solver, scope: WitnessScope) {
        solver.infer_state_mut(self).witness_scopes.insert(scope);
    }

    /// Place every variable occurring in `ty` under the binders of a function of kind `kind`:
    /// `ty` is a part of that function, as built by a pass that copies such a function's type
    /// (an instantiation, an annotation's normalization).
    pub fn place_parts_under(solver: &mut Solver, ty: &Type, kind: &crate::ccl::ty::FunKind) {
        Self::place_parts_under_where(solver, ty, kind, &|_| true);
    }

    /// Place only variables accepted by `keep` under the function's witness scope. A copy
    /// uses this to preserve captured variables' placement while assigning its fresh parts.
    pub fn place_parts_under_where(
        solver: &mut Solver,
        ty: &Type,
        kind: &crate::ccl::ty::FunKind,
        keep: &impl Fn(&InferVar) -> bool,
    ) {
        let Some(scope) = WitnessScope::of_kind(kind) else {
            return;
        };
        ty.walk_infer_vars(&mut |v| {
            if keep(v) {
                v.place_under(solver, scope.clone());
            }
        });
    }

    /// Carry `original`'s placement onto `self`, a copy of it at the same position (a proxy,
    /// a suspension).
    pub fn inherit_witness_placement(&self, solver: &mut Solver, original: &InferVar) {
        let scopes = solver.infer_state(original).witness_scopes.clone();
        solver.infer_state_mut(self).witness_scopes.extend(scopes);
    }

    /// [`Self::inherit_witness_placement`] for a copy whose kinds and witnesses were renamed
    /// (a freshened copy): each scope through `kind` and `witness`.
    pub fn inherit_witness_placement_renamed(
        &self,
        solver: &mut Solver,
        original: &InferVar,
        kind: impl Fn(&Rc<crate::ccl::ty::FunKindVar>) -> Rc<crate::ccl::ty::FunKindVar>,
        witness: impl Fn(&crate::ccl::ty::WitnessId) -> crate::ccl::ty::WitnessId,
    ) {
        let mut scopes = WitnessScopes::default();
        for scope in solver.infer_state(original).witness_scopes.iter() {
            scopes.insert(match scope {
                WitnessScope::Kind(k) => WitnessScope::Kind(kind(k)),
                WitnessScope::Binders(ws) => {
                    WitnessScope::Binders(ws.iter().map(&witness).collect())
                }
            });
        }
        solver.infer_state_mut(self).witness_scopes.extend(scopes);
    }

    /// Whether the variable names one data domain ([`InferState::named_domain`]).
    pub fn names_domain(&self, solver: &Solver) -> bool {
        solver.infer_state(self).named_domain
    }

    /// Mark the variable as naming one data domain ([`InferState::named_domain`]).
    pub(crate) fn mark_named_domain(&self, solver: &mut Solver) {
        solver.infer_state_mut(self).named_domain = true;
    }

    /// The type chosen outside every binder that this variable stands for
    /// ([`InferState::stands_for`]).
    pub fn stands_for(&self, solver: &Solver) -> Option<StandsFor> {
        solver.infer_state(self).stands_for.clone()
    }

    /// Record that the variable stands for `chosen` ([`InferState::stands_for`]).
    pub(crate) fn mark_stands_for(&self, solver: &mut Solver, chosen: StandsFor) {
        solver.infer_state_mut(self).stands_for = Some(chosen);
    }

    /// Stand for what `original` stands for, if anything: for a variable that proxies or
    /// suspends on it, which resolves to what `original` does.
    pub(crate) fn inherit_stands_for(&self, solver: &mut Solver, original: &InferVar) {
        if let Some(chosen) = original.stands_for(solver) {
            self.mark_stands_for(solver, chosen);
        }
    }
}

/// A barrier variable over `lowers` and `uppers`, outside the binders `opaque`, at the highest
/// level a bound reaches: what a unit test builds directly where inference would mint one at an
/// output annotation.
#[cfg(test)]
pub(crate) fn test_barrier(
    solver: &mut Solver,
    opaque: Rc<[Name]>,
    lowers: Vec<Bound>,
    uppers: Vec<BarrierUpper>,
) -> Rc<InferVar> {
    let level = lowers
        .iter()
        .chain(uppers.iter().map(|u| &u.bound))
        .map(|b| crate::ccl::infer::solver::type_level(solver, &b.ty))
        .max()
        .unwrap_or(0);
    let barrier = InferVar::barrier(solver, level, &Telescope::empty(), opaque);
    barrier.bounds_mut(solver).set_lower(lowers);
    barrier
        .bounds_mut(solver)
        .set_upper(uppers.iter().map(|u| u.bound.clone()).collect());
    for (i, u) in uppers.iter().enumerate() {
        if let Some(report) = &u.report {
            barrier.report_upper(solver, i, Rc::clone(report));
        }
    }
    barrier
}

/// An upper bound of a barrier variable ([`InferVar::opaque`]), with the error a failed check
/// of it reports.
#[derive(Debug, Clone)]
pub struct BarrierUpper {
    pub bound: Bound,
    /// The error the edge that recorded the bound raises when it fails as it is drawn,
    /// given by that edge's caller after the edge
    /// ([`ConstrainCache::report_recorded`](crate::ccl::infer::solver::ConstrainCache::report_recorded)).
    /// `None` for a bound whose caller gives none, such as an extrusion's link.
    pub report: Option<Rc<crate::ccl::infer::solver::barrier::EdgeReport>>,
}

impl BarrierUpper {
    /// `bound`, with no report yet.
    pub fn unreported(bound: Bound) -> Self {
        BarrierUpper {
            bound,
            report: None,
        }
    }
}

/// The state [`InferVar::checked`] records after a check of a barrier variable.
#[derive(Debug, Clone)]
pub enum BarrierCheck {
    /// `resolution` was checked against the first `uppers` upper bounds, each
    /// successfully. `resolution` is `None` when there was nothing to check it
    /// against, or when it did not materialize.
    Passed {
        resolution: Option<Type>,
        uppers: usize,
    },
    /// The check reported an error. A failed variable is not checked again: a
    /// re-check would report the same failure.
    Failed,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::BaseType;

    #[test]
    fn entered_from_matches_entering_every_lexical_entry() {
        let root = Telescope::empty();
        let shared = root.extended(Name::raw("a"));
        let left = shared.extended(Name::raw("b"));
        let right = shared.extended(Name::raw("c"));
        let deep = right.extended(Name::raw("b"));
        let independent = Telescope::empty().extended(Name::raw("a"));
        let scopes = [root, shared, left, right, deep, independent];

        for site in &scopes {
            for original in &scopes {
                let mut entries: Vec<_> = original.iter().cloned().collect();
                entries.reverse();
                let expected = site.entered(entries);
                let actual = site.entered_from(original);
                assert!(
                    actual.iter().eq(expected.iter()),
                    "site {site:?}, original {original:?}"
                );
            }
        }
    }

    /// A telescope is a scope path: membership sees every enclosing entry, a
    /// shadowing binder is a separate entry, and extension shares the tail
    /// rather than copying it.
    #[test]
    fn telescope_membership_and_sharing() {
        use Name;
        let outer = Telescope::empty().extended(Name::raw("k"));
        let inner = outer.extended(Name::raw("n"));
        assert!(inner.contains(&Name::raw("k")));
        assert!(inner.contains(&Name::raw("n")));
        assert!(!outer.contains(&Name::raw("n")));
        assert!(!inner.contains(&Name::raw("m")));
        assert_eq!(
            inner.iter().map(|n| n.to_string()).collect::<Vec<_>>(),
            ["n", "k"],
            "innermost first"
        );
    }

    #[test]
    fn telescope_walk_visits_shared_entries_once() {
        let outer = Telescope::empty().extended(Name::raw("outer"));
        let left = outer.extended(Name::raw("left"));
        let right = outer.extended(Name::raw("right"));
        let mut entries = TelescopeEntries::default();
        let mut visited = Vec::new();
        for telescope in [&left, &right, &left, &outer] {
            entries.visit(telescope, |name| visited.push(name.clone()));
        }
        assert_eq!(visited, ["left", "outer", "right"].map(Name::raw));
    }

    #[test]
    fn witness_placement_preserves_distinct_scopes_through_copying() {
        use crate::ccl::ty::WitnessId;

        let solver = &mut Solver::new();
        let original = InferVar::fresh(solver, 0);
        let a = WitnessId(fresh_witness_binder_id());
        let b = WitnessId(fresh_witness_binder_id());
        let c = WitnessId(fresh_witness_binder_id());
        let first = WitnessScope::Binders(vec![a, b]);
        let second = WitnessScope::Binders(vec![a, c]);
        original.place_under(solver, first.clone());
        original.place_under(solver, second.clone());
        original.place_under(solver, first.clone());

        let stored = &solver.infer_state(&original).witness_scopes.0;
        assert!(stored.as_slice() == [first, second]);

        let Type::Infer(filtered) = subst::Subst::discharge_witness(&b, &Type::Base(BaseType::Int))
            .apply_type_in(solver, &Type::Infer(Rc::clone(&original)))
        else {
            panic!("a substituted variable suspends")
        };
        assert!(filtered.may_name_witness(solver, &a));
        assert!(filtered.may_name_witness(solver, &c));
        assert!(!filtered.may_name_witness(solver, &b));

        let renamed = InferVar::fresh(solver, 0);
        renamed.inherit_witness_placement_renamed(solver, &original, Rc::clone, |id| {
            if *id == c { b } else { *id }
        });
        renamed.inherit_witness_placement(solver, &filtered);
        assert!(
            solver.infer_state(&renamed).witness_scopes.0.as_slice()
                == [
                    WitnessScope::Binders(vec![a, b]),
                    WitnessScope::Binders(vec![a, c])
                ]
        );
    }

    /// The record-time closure check: what a bound names once its edge's substitutions act
    /// must be covered by the holder's telescope, and anything else is a gap.
    /// [`enforce_bound_scope`] rejects a bound with a non-empty gap set.
    #[test]
    fn bound_scope_gaps_reads_the_bound_as_its_edge_leaves_it() {
        let solver = &mut Solver::new();
        use crate::ccl::{Lit, Name, Refinement, TypedExpr, subst::Subst};

        let dep = |referenced: &str| {
            Type::refined_one(
                Type::Base(BaseType::Int),
                Refinement::born(crate::ccl::ty::HeldTerm::new(TypedExpr::binop(
                    TypedExpr::var(Name::elem()),
                    crate::ccl::BinOpKind::Compare(crate::ccl::CompareKind::Equals),
                    TypedExpr::var(Name::raw(referenced)),
                ))),
            )
        };
        let scope = Telescope::empty().extended(Name::raw("k"));
        let holder = InferVar::fresh_in(solver, 0, &scope);

        // Covered by the telescope.
        assert!(bound_scope_gaps(solver, &holder, &Bound::conc(dep("k"))).is_empty());
        // Covered by the edge substitution: it discharges `x` to a term naming nothing.
        let discharged = Bound::with_subst(
            solver,
            dep("x"),
            Subst::discharge(Name::raw("x"), TypedExpr::lit(Lit::int(7))),
        );
        assert!(bound_scope_gaps(solver, &holder, &discharged).is_empty());
        // Discharged to a term naming a binder the holder cannot name: what lands in the holder
        // is `y`.
        let to_a_name = Bound::with_subst(
            solver,
            dep("x"),
            Subst::discharge(Name::raw("x"), TypedExpr::var(Name::raw("y"))),
        );
        assert_eq!(
            bound_scope_gaps(solver, &holder, &to_a_name)
                .iter()
                .map(|n| n.to_string())
                .collect::<Vec<_>>(),
            ["y"]
        );
        // Covered by neither: the open bound the design retires.
        let gaps = bound_scope_gaps(solver, &holder, &Bound::conc(dep("y")));
        assert_eq!(
            gaps.iter().map(|n| n.to_string()).collect::<Vec<_>>(),
            ["y"]
        );
        // Renamed onto a binder the holder cannot name: the edge's domain covers `y`, but what
        // lands in the holder is `z`.
        let renamed = Bound::with_subst(
            solver,
            dep("y"),
            Subst::rename(Name::raw("y"), Name::raw("z")),
        );
        let gaps = bound_scope_gaps(solver, &holder, &renamed);
        assert_eq!(
            gaps.iter().map(|n| n.to_string()).collect::<Vec<_>>(),
            ["z"]
        );
        // A holder side that renames `k` to `j` reads `j` in the content as the holder's `k`,
        // which the telescope holds; a content `j` standing for the holder's `m` is not held.
        let through_the_holder = Bound::edge(
            solver,
            Subst::rename(Name::raw("k"), Name::raw("j")),
            dep("j"),
            Subst::id(),
        );
        assert!(bound_scope_gaps(solver, &holder, &through_the_holder).is_empty());
        let through_the_holder = Bound::edge(
            solver,
            Subst::rename(Name::raw("m"), Name::raw("j")),
            dep("j"),
            Subst::id(),
        );
        assert_eq!(
            bound_scope_gaps(solver, &holder, &through_the_holder)
                .iter()
                .map(|n| n.to_string())
                .collect::<Vec<_>>(),
            ["m"]
        );
    }

    #[test]
    fn a_holder_can_rename_its_formal_to_a_type_let() {
        use crate::ccl::ty::HeldTerm;
        use crate::ccl::{Expr, Lit, Name, Refinement, subst::Subst};

        let solver = &mut Solver::new();
        let formal = Name::fresh("formal");
        let temporary = Name::fresh("temporary");
        let argument = Name::fresh("argument");
        let holder = InferVar::fresh_in(solver, 0, &Telescope::empty().extended(formal.clone()));
        let boolean = Type::Base(BaseType::Bool);
        let value = Expr::apply(
            Expr::lit(Lit::Bool(true)).with_ty(boolean.clone()),
            Expr::var(Name::fresh("callback")).with_ty(Type::fun(boolean.clone(), boolean.clone())),
        )
        .with_ty(boolean.clone());
        let holder_frame =
            Subst::let_exit(&temporary, HeldTerm::new(value)).extended_rename(&formal, &temporary);
        assert!(holder_frame.invert().is_none());
        let bound = Bound::edge(
            solver,
            holder_frame,
            Type::refined_one(
                boolean.clone(),
                Refinement::born(HeldTerm::new(Expr::var(&argument).with_ty(boolean))),
            ),
            Subst::rename(&argument, &temporary),
        );
        assert_eq!(bound.reachable_names(solver), BTreeSet::from([formal]));
        assert!(bound.reachable_gaps(solver, &holder).is_empty());
    }

    /// A function body's opaque binders are its own `let`s', a definiens' included, and not a
    /// nested function's, which binds its own.
    #[test]
    fn a_body_binds_the_opaque_binders_outside_its_nested_functions() {
        use crate::ccl::{BindingTransparency, Lit, Occurrence, TypedBinding, TypedExpr};
        let opaque_let = |name: &Name, bound: TypedExpr, body: TypedExpr| {
            let mut binding = TypedBinding::new_unannotated(name.clone(), Occurrence::mint());
            binding.transparency = BindingTransparency::Opaque;
            TypedExpr::let_in(binding, bound, body)
        };
        let (outer, in_definiens, nested) = (
            Name::fresh("outer"),
            Name::fresh("in_definiens"),
            Name::fresh("nested"),
        );
        let lambda = TypedExpr::lambda(
            Name::fresh("y"),
            Occurrence::mint(),
            Type::Hole,
            opaque_let(
                &nested,
                TypedExpr::lit(Lit::int(1)),
                TypedExpr::var(nested.clone()),
            ),
        );
        let definiens = opaque_let(
            &in_definiens,
            TypedExpr::lit(Lit::int(2)),
            TypedExpr::var(in_definiens.clone()),
        );
        let body = opaque_let(&outer, definiens, lambda);
        assert_eq!(body_opaque_binders(&body), vec![outer, in_definiens]);
    }

    /// The record-time closure invariant is an internal error on the live
    /// solve: recording a bound whose free reference is a *uniquified* name
    /// covered by neither the holder's telescope nor the edge's substitutions
    /// panics.
    #[test]
    #[should_panic(expected = "open bound recorded")]
    fn recording_an_open_bound_is_an_internal_error() {
        let solver = &mut Solver::new();
        use crate::ccl::{Name, Refinement, TypedExpr};

        let dep = Type::refined_one(
            Type::Base(BaseType::Int),
            Refinement::born(crate::ccl::ty::HeldTerm::new(TypedExpr::var(Name::fresh(
                "escaped",
            )))),
        );
        let holder = InferVar::fresh(solver, 0);
        enforce_bound_scope(solver, &holder, "lower", &Bound::conc(dep));
    }

    /// A [`Name::Raw`] gap is an internal error like any other. The form does
    /// not excuse it: a source reference is a
    /// [`crate::ccl::TypedExprNode::Source`] node rather than a variable, so a
    /// raw gap is a reference some pass failed to rewrite — the dangling refinement
    /// this check exists to catch.
    #[test]
    #[should_panic(expected = "open bound recorded")]
    fn a_raw_gap_is_an_internal_error() {
        let solver = &mut Solver::new();
        use crate::ccl::{Name, Refinement, TypedExpr};

        let dep = Type::refined_one(
            Type::Base(BaseType::Int),
            Refinement::born(crate::ccl::ty::HeldTerm::new(TypedExpr::var(Name::raw(
                "a",
            )))),
        );
        let holder = InferVar::fresh(solver, 0);
        enforce_bound_scope(solver, &holder, "lower", &Bound::conc(dep));
    }

    #[rstest::rstest]
    #[case("lower")]
    #[case("upper")]
    fn an_instance_bound_checks_its_own_context(#[case] side: &'static str) {
        use crate::ccl::{Name, Refinement, TypedExpr};
        let solver = &mut Solver::new();
        let x = Name::fresh("x");
        let y = Name::fresh("y");
        let holder = InferVar::fresh_in(solver, 0, &Telescope::empty().extended(x.clone()));
        let subst = subst::Subst::discharge(x, TypedExpr::var(y.clone()));
        let dep = |n| {
            Type::refined_one(
                Type::Base(BaseType::Int),
                Refinement::born(crate::ccl::ty::HeldTerm::new(TypedExpr::var(n))),
            )
        };
        let bound = Bound::edge(solver, subst.clone(), dep(y), subst::Subst::id());
        enforce_bound_scope(solver, &holder, side, &bound);
        let bound = Bound::edge(
            solver,
            subst,
            dep(Name::fresh("outside")),
            subst::Subst::id(),
        );
        let rejected = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            enforce_bound_scope(solver, &holder, side, &bound);
        }));
        assert!(rejected.is_err());
    }

    #[test]
    fn an_eliminated_instance_bound_checks_its_own_context() {
        use crate::ccl::{Name, TypedExpr};
        let solver = &mut Solver::new();
        let collection = Name::fresh("collection");
        let holder = InferVar::fresh(solver, 0);
        let subst = subst::Subst::eliminating(crate::ccl::ty::HeldTerm::new(TypedExpr::var(
            collection.clone(),
        )));
        let projected = |name| {
            Type::CollectionProjection(crate::ccl::ty::CollectionProjection::witness_at(
                crate::ccl::ty::HeldTerm::new(TypedExpr::var(name)),
                0,
            ))
        };
        let bound = Bound::edge(
            solver,
            subst.clone(),
            projected(collection),
            subst::Subst::id(),
        );
        assert!(bound_scope_gaps(solver, &holder, &bound).is_empty());
        let outsider = Name::fresh("outside");
        let bound = Bound::edge(
            solver,
            subst,
            projected(outsider.clone()),
            subst::Subst::id(),
        );
        assert_eq!(
            bound_scope_gaps(solver, &holder, &bound),
            BTreeSet::from([outsider])
        );
    }

    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "bound naming witness")]
    fn an_instance_bound_cannot_name_an_unscoped_witness() {
        use crate::ccl::{Name, TypedExpr};
        let solver = &mut Solver::new();
        let x = Name::fresh("x");
        let holder = InferVar::fresh_in(solver, 0, &Telescope::empty().extended(x.clone()));
        let bound = Bound::edge(
            solver,
            subst::Subst::discharge(x, TypedExpr::var(Name::fresh("y"))),
            Type::WitnessRef(crate::ccl::ty::WitnessId(fresh_witness_binder_id())),
            subst::Subst::id(),
        );
        enforce_bound_scope(solver, &holder, "lower", &bound);
    }

    /// A fresh variable's lists are the shared empty one, so minting costs no
    /// allocation; the first write copies out of it.
    #[test]
    fn a_fresh_variable_shares_the_empty_bound_list() {
        let bounds = InferBounds::default();
        NO_BOUNDS.with(|empty| {
            assert!(Rc::ptr_eq(bounds.lower(), empty));
            assert!(Rc::ptr_eq(bounds.upper(), empty));
        });
    }
}
