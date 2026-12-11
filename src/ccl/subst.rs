//! Capture-avoiding substitutions over term binders — the context-morphism
//! machinery for dependent refinements (Pi types).
//!
//! This is the load-bearing distinction from the internal design proposal
//! for dependent refinements via Pi types (§3.5) and its executable
//! substitution-prototype model:
//!
//! * A **context** annotates a type or metavariable — the binders it may
//!   legitimately mention. It is a *checking* device only (free vars ⊆ context);
//!   it transforms nothing. See [`scope_gaps`], which reports what a context
//!   does not account for.
//! * A **substitution** ([`Subst`]) is a context morphism `Γ_src → Γ_dst` that
//!   rides on a constraint edge and *rewrites* a term/type as it propagates.
//!   Two flavours:
//!     - a **rename** `[k ↦ x]` (a bijection on binders) is **invertible**;
//!     - a **discharge** `[x ↦ arg]` (plug an argument in for a binder) is
//!       **one-way** (no inverse).
//!
//! A [`Subst`] maps *term* binders — `TypedExprNode::Var(name)` references — to
//! replacement [`TypedExpr`]s. It is deliberately **not** a type-variable
//! substitution: it never relabels a [`Type::Infer`] (those belong to
//! freshening, a separate mechanism). Applying a substitution traverses terms
//! and types uniformly — refinement *predicates* are terms, and every node's
//! type slots are reached in the same pass — shadowing the binder of any
//! enclosing lambda / `let` / Pi it passes under. Under the Barendregt
//! convention capture cannot occur, and the engine asserts that rather than
//! α-renaming (see [`Subst::under_binder`]).
//!
//! Predicates are immutable (`Rc<TypedExpr>`), so a rewrite always *rebuilds* a
//! new predicate term — it never mutates one in place. The one engine drives
//! two modes that differ only in what *else* they touch:
//!
//! * **Transport** ([`Subst::apply_expr`] / [`Subst::apply_type`]) builds new
//!   terms/types, used where a substitution rides a constraint edge: a changed
//!   predicate gets a fresh `Rc` ([`Subst::force_refinement`]) while a vacuous
//!   one keeps sharing the source's `Rc` (pointer-equal, so the source context
//!   stays intact and the common case allocates nothing).
//! * **In-place rewrite** ([`Subst::rewrite_expr`]) mutates the *term tree* the
//!   caller owns (lambda elimination, inlining, channelization, lowering's
//!   uncurrying, and the mutability-elimination phases' read-your-writes
//!   environments — see [`Subst::discharge_env_in_place`]). A predicate the
//!   substitution actually touches is rebuilt as a
//!   fresh `Rc`; one it doesn't — no substituted binder free in it — keeps its
//!   `Rc`, exactly as transport mode does.
//!
//! Both modes share the same discipline: a
//! [`PredMemo`](crate::ccl::ccl_utils::PredMemo) re-points every occurrence that
//! shared one predicate term at the *same* result, so one rewrite is observed
//! uniformly across the aliases and occurrences that entered sharing one `Rc` leave
//! sharing one `Rc`. Its context (`C`) is **the active substitution**: an entry is
//! reused only for an occurrence under the same one, so a rebuild made outside a
//! scope that rebinds a substituted variable is never served to an occurrence
//! inside it. That is what makes threading a single memo across binder crossings
//! correct — acting differently in different scopes is the whole job of a
//! substitution, so scope cannot be left out of the key.
//!
//! TODO: The `Subst` structure repeatedly duplicates the rhs of
//! nested let-bindings when inlining, such that a chain of `n` nested
//! let-bindings produces an `n^2`-sized `Subst`. This has a
//! measurable impact on compile times, especially when
//! A-normalization runs before type inference.
//!
//! To illustrate, for an original expression:
//!
//! ```text
//! x = 1 + 2 + 3 + 4 + 5
//! ```
//!
//! The A-normalized form is:
//!
//! ```text
//! x0 = 1 + 2
//! x1 = x0 + 3
//! x2 = x1 + 4
//! x = x2 + 5
//! ```
//!
//! And the result `Subst` looks like:
//!
//! ```text
//! {
//!     x0 -> 1 + 2,
//!     x1 -> 1 + 2 + 3,
//!     x2 -> 1 + 2 + 3 + 4,
//!     x -> 1 + 2 + 3 + 4 + 5
//! }
//! ```

use crate::ccl::infer::solver::Closed;
use crate::ccl::infer::solver::Solver;
use crate::ccl::infer::solver::Vars;
use crate::ccl::ty::HeldTerm;
use std::borrow::Cow;
use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use crate::ccl::ccl_utils::{
    PredMemo, free_among, is_free, is_free_in_type, strip_iterate_markers,
};
use crate::ccl::provenance::NodeId;
use crate::ccl::scope::{ScopedItemMut, for_each_scoped_item_mut};
use crate::ccl::{
    Branch, FunBinder, Name, PredicateId, Type, TypedBinding, TypedExpr, TypedExprNode,
};
use crate::ccl::{Duplicate, Ids};

/// A term binder name.
pub type Binder = Name;

/// A single mapping target: a **rename** to another binder (invertible) or a
/// **discharge** to a term (one-way).
///
/// The variant is the morphism's *species*, assigned at construction —
/// provenance, not target shape reconstructed by inspecting terms. This is
/// what lets [`Subst::invert`] and [`Subst::split_renames`] be exact by
/// construction: inversion legality is type-enforced, and "the rename part"
/// means precisely the entries constructed as correspondences.
#[derive(Debug, Clone, PartialEq)]
pub enum Mapping {
    /// `binder ↦ other binder` — a correspondence between frames. Invertible.
    Rename(Binder),
    /// `binder ↦ argument` — discharge a binder to a value term or a lent place. No inverse.
    /// A place argument reads as a value in `Var` positions and prefixes a path in place positions.
    ///
    /// The payload is shared: it is a template, never a tree node, and is cloned afresh at
    /// every read ([`Mapping::as_expr`] / [`as_expr_preserving`](Mapping::as_expr_preserving)),
    /// which is where a sibling is minted, once per occurrence filled. So a copy of the
    /// substitution copies no term and mints nothing. Minting on a copy would record a
    /// `Copy` against a type-domain term the provenance table never saw, which the pane fold
    /// reports as [`Leak::DanglingParent`](crate::ccl::provenance::Leak::DanglingParent). And
    /// the solver copies substitutions constantly (`Bound::render_subst`, [`Subst::then`],
    /// `compact`, `constrain`), while a payload grows with the `let`s nested around it.
    ///
    /// [`Subst::for_each_discharge_term_mut`] copies the payload when its allocation is shared.
    Discharge(Rc<TypedExpr>),
    /// `binder ↦ term` where a transparent `let` binds `binder` to `term`, at the `let`'s scope
    /// exit. A type the substitution acts on holds the definition once, as
    /// `let binder = term in 𝑇` ([`crate::ccl::ty::TypeLet`]), rather than a copy of `term` at
    /// each read; see `src/ccl/design/type-inference.md`, "A type `let`".
    ///
    /// The payload is the allocation the types holding the `let` share ([`HeldTerm`]).
    Let(Rc<HeldTerm>),
    /// `binder ↦` the join over every value the binder takes. A type leaving the
    /// binder's scope this way keeps what holds for every value: a refinement naming the
    /// binder is dropped where it states a value, and where it states a collection's
    /// domain there is no join (`src/ccl/design/type-inference.md`, "A contribution
    /// crosses the binders after its target"). Term walks leave an occurrence in place, and
    /// the decision is made per refinement.
    ///
    /// The term, where there is one, is the binder's value at the target's key: a loop
    /// variable a feed crosses is `𝑘 ▷ source` at the channel's key `𝑘`. A collection's
    /// domain naming the binder then has an answer, the domain with the binder discharged to
    /// that term ([`Subst::in_data_domain`]); a value's refinement is still dropped
    /// (`src/ccl/design/type-inference.md`, "A history's value may depend on its position").
    ///
    /// The [`JoinSite`] names the construct whose values are joined, for the diagnostic a
    /// join with no answer gets.
    Join(Option<Rc<TypedExpr>>, JoinSite),
}

pub(super) enum DischargeSlot<'a> {
    Template(&'a mut Rc<TypedExpr>),
    Held(&'a mut Rc<HeldTerm>),
}

impl DischargeSlot<'_> {
    fn term(&self) -> &TypedExpr {
        match self {
            Self::Template(term) => term,
            Self::Held(term) => term.term(),
        }
    }

    /// Edit an owned template in place. A shared term needs a new allocation
    /// only if the edit changes it.
    pub(super) fn edit(mut self, f: impl FnOnce(&mut TypedExpr) -> bool) {
        if let Self::Template(template) = &mut self
            && let Some(term) = Rc::get_mut(template)
        {
            f(term);
            return;
        }
        let mut term = self.term().clone_preserving_ids();
        if f(&mut term) {
            self.replace(term);
        }
    }

    fn replace(self, term: TypedExpr) {
        match self {
            Self::Template(slot) => *slot = Rc::new(term),
            Self::Held(slot) => *slot = HeldTerm::derived(term, slot),
        }
    }
}

/// The construct a [`Mapping::Join`] joins the values of. Composition keeps it
/// ([`Subst::then`]), so compaction reports a join with no answer as the construct's own
/// ([`crate::ccl::infer::solver::compact::JoinViolation`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum JoinSite {
    /// A contribution to a feed or mutable variable crossing the binders after its target,
    /// or a lower bound leaving the scope of a function's binder.
    Contribution,
    /// A `match` arm's result leaving the scope of the arm's pattern binder.
    Arm,
}

/// A substitution's entries by what their images read ([`Subst::image_table`]).
pub(crate) struct ImageTable {
    names: BTreeMap<Binder, BTreeSet<Name>>,
    witnesses:
        BTreeMap<crate::ccl::ty::WitnessId, (BTreeSet<Name>, BTreeSet<crate::ccl::ty::WitnessId>)>,
}

impl ImageTable {
    /// What a type reading `names` and `witnesses` reads once the substitution has acted on it:
    /// a mapped name or witness reads what its image reads, and any other reads itself.
    pub(crate) fn image(
        &self,
        names: &BTreeSet<Name>,
        witnesses: &BTreeSet<crate::ccl::ty::WitnessId>,
    ) -> (BTreeSet<Name>, BTreeSet<crate::ccl::ty::WitnessId>) {
        let mut out_names = BTreeSet::new();
        for n in names {
            match self.names.get(n) {
                Some(image) => out_names.extend(image.iter().cloned()),
                None => {
                    out_names.insert(n.clone());
                }
            }
        }
        let mut out_witnesses = BTreeSet::new();
        for w in witnesses {
            match self.witnesses.get(w) {
                Some((n, ws)) => {
                    out_names.extend(n.iter().cloned());
                    out_witnesses.extend(ws.iter().copied());
                }
                None => {
                    out_witnesses.insert(*w);
                }
            }
        }
        (out_names, out_witnesses)
    }
}

/// What a substitution does to a **witness** binder — the witness-sort counterpart of
/// [`Mapping`], and the same two species for the same reason.
///
/// A witness binder is substituted exactly as a term binder is: renamed when two scopes are
/// being related, discharged when a sum is instantiated at one of its candidates. Spelling
/// them as one enum is what keeps the two from growing separate traversals — the walk that
/// applies a rename is the walk that applies a discharge.
#[derive(Debug, Clone, PartialEq)]
pub enum WitnessMapping {
    /// `binder ↦ other binder` — a change of scope. Invertible.
    Rename(crate::ccl::ty::WitnessId),
    /// `binder ↦ domain` — instantiate the sum at one of its candidates. No inverse.
    ///
    /// Discharging a witness **opens** the sum that binds it: the binder leaves the slot,
    /// because a binder whose occurrences have been answered quantifies nothing. That is
    /// the witness-sort analogue of opening a Pi
    /// ([`open_pi_binder`]), and it happens wherever the binding sum is found rather than
    /// only at the root — a type slot reached from outside may still hold the whole sum.
    Discharge(Type),
}

/// Reject a Hole-typed replacement when the occurrence has a non-Hole type.
/// This is an unconditional assertion, including release builds. It does not
/// check full type compatibility or reject every unresolved type variant.
/// Pre-inference Hole occurrences impose no requirement here.
#[track_caller]
fn assert_preserves_typedness(replacement: &TypedExpr, occurrence_ty: &Type) {
    assert!(
        matches!(occurrence_ty, Type::Hole) || !matches!(replacement.ty, Type::Hole),
        "substitution dropped the type of a replaced occurrence: `{}` had type `{occurrence_ty}`, \
         replacement `{}` is untyped",
        crate::ccl::symbolic::symbolic(replacement),
        crate::ccl::symbolic::symbolic(replacement),
    );
}

/// Whether `n` is a term name a type can read. A refinement element index can be free in a
/// type slot inside the predicate and is in scope there after the predicate is stored.
fn is_read_name(n: &Name) -> bool {
    n.pi_bound_index().is_none()
}

/// The variable `t` is, when it is a bare variable.
fn var_name(t: &TypedExpr) -> Option<Binder> {
    match &t.node {
        TypedExprNode::Var(n) => Some(n.clone()),
        _ => None,
    }
}

impl Mapping {
    fn value_argument(&self) -> Option<&TypedExpr> {
        match self {
            Mapping::Discharge(term)
                if term.ty.peel_refinements().history_parts().is_none() && !term.ty.is_place() =>
            {
                Some(term)
            }
            _ => None,
        }
    }

    /// The names a type names where this mapping acts on its binder: the target of a rename, the
    /// free names of a discharged binder's term or of a keyed join's term, and none for a
    /// binder joined with no term.
    fn image(&self) -> BTreeSet<Name> {
        match self {
            Mapping::Rename(to) => BTreeSet::from([to.clone()]),
            Mapping::Discharge(t) | Mapping::Join(Some(t), _) => {
                crate::ccl::ccl_utils::free_names(t)
            }
            Mapping::Let(t) => crate::ccl::ccl_utils::free_names(t),
            Mapping::Join(None, _) => BTreeSet::new(),
        }
    }

    fn extend_image_of(&self, binder: &Binder, out: &mut BTreeSet<Binder>) {
        match self {
            Mapping::Rename(to) => {
                out.insert(to.clone());
            }
            Mapping::Discharge(term) => out.extend(crate::ccl::ccl_utils::free_names(term)),
            Mapping::Let(term) => out.extend(crate::ccl::ccl_utils::free_names(term)),
            // The occurrence stays in place. A keyed join can also read the term at its key.
            Mapping::Join(term, _) => {
                out.insert(binder.clone());
                if let Some(term) = term {
                    out.extend(crate::ccl::ccl_utils::free_names(term));
                }
            }
        }
    }

    /// The variable this mapping sends its binder to, when it sends it to a bare variable:
    /// a rename's target, or a discharge whose term is a variable.
    fn var_target(&self) -> Option<Binder> {
        match self {
            Mapping::Rename(to) => Some(to.clone()),
            Mapping::Discharge(t) => var_name(t),
            Mapping::Let(t) => var_name(t),
            Mapping::Join(..) => None,
        }
    }

    /// Materialize a replacement, its copy's ids as `ids` says.
    /// Rename retains the occurrence type; Discharge copies the template's type
    /// and value. The typedness assertion applies to every result.
    fn as_expr(&self, occurrence_ty: &Type, ids: Ids) -> TypedExpr {
        let out = match self {
            // A renamed occurrence retains its type, including inside predicates.
            Mapping::Rename(to) => TypedExpr::var(to.clone()).with_ty(occurrence_ty.clone()),
            Mapping::Discharge(t) => placed_copy(
                match &t.node {
                    TypedExprNode::Borrow(place) => place.read_term(&t.ty, ids),
                    _ => (**t).copied(ids),
                },
                ids,
            ),
            Mapping::Let(_) => unreachable!("{LET_IN_A_TERM}"),
            Mapping::Join(..) => {
                unreachable!("a joined binder has no term; its occurrence stays")
            }
        };
        assert_preserves_typedness(&out, occurrence_ty);
        out
    }

    /// Materialize at the replaced occurrence's root ID. Rename constructs directly
    /// at that ID; Discharge copies the interior as `ids` says.
    /// The root therefore retains use-site attribution without an unused root mint.
    fn as_expr_preserving(&self, node_id: NodeId, occurrence_ty: &Type, ids: Ids) -> TypedExpr {
        let out = match self {
            // See [`as_expr`]: the rename keeps the occurrence's type.
            Mapping::Rename(to) => TypedExpr::preserve(node_id, TypedExprNode::Var(to.clone()))
                .with_ty(occurrence_ty.clone()),
            Mapping::Discharge(t) => placed_copy(
                match &t.node {
                    TypedExprNode::Borrow(place) => {
                        place.read_term(&t.ty, ids).copied_at(node_id, Ids::Kept)
                    }
                    _ => t.copied_at(node_id, ids),
                },
                ids,
            ),
            Mapping::Let(_) => unreachable!("{LET_IN_A_TERM}"),
            Mapping::Join(..) => {
                unreachable!("a joined binder has no term; its occurrence stays")
            }
        };
        assert_preserves_typedness(&out, occurrence_ty);
        out
    }
}

/// Whether a `let`'s definition is a term no larger than a read of its binder: a literal, or a
/// path of projections of a variable named in a scope ([`crate::ccl::ty::atomic_definition`]).
/// A path from a function's binder by index or from a refinement's element is not one here:
/// it reads differently under another binder.
fn is_atomic_definition(term: &TypedExpr) -> bool {
    matches!(
        crate::ccl::ty::atomic_definition(term),
        Some(crate::ccl::ty::AtomicRoot::Name | crate::ccl::ty::AtomicRoot::Literal)
    )
}

/// Why no `let` exit reaches a term walk ([`Mapping::Let`]).
const LET_IN_A_TERM: &str = "a `let` exit reached a term: a type holding the term holds the \
     definition (`Subst::lets_over`), and a reader taking a predicate whole holds the exits it \
     reads beside it (`Subst::force_refinement_holding`)";

/// A discharge's term as placed at one occurrence: a copy binding names of its own
/// (`src/ccl/design/type-inference.md`, "Every binder is bound in one place").
fn placed_copy(mut copy: TypedExpr, ids: Ids) -> TypedExpr {
    crate::ccl::scope::freshen_bound_names(&mut copy, ids);
    copy
}

/// `domain`, taken from a `Compose`'s head, spelled in the **composition's own**
/// witness binders.
///
/// A composition's domain is its head's domain, so the two types name one index — under
/// two binders, because a binder is minted where a scope needs one
/// (`src/ccl/design/type-inference.md`, "A binder is minted where a scope needs one").
/// The composition's binder is the one every type above the node references, so the
/// head's spelling is renamed into it and nothing above changes. Position by position:
/// a Σ's binder slot is ordered by the domain positions it names.
///
/// Without it, a discharge that replaces the head with a term bound elsewhere leaves
/// the node holding a binder from its own type and a domain from the replacement's, and
/// a `WitnessRef` outside its binder means nothing at all
/// (`crate::ccl::infer::api::debug_assert_no_free_witness`).
fn at_own_witnesses(domain: Type, own: &Type, head: &Type) -> Type {
    let (Some(here), Some(there)) = (own.sum(), head.sum()) else {
        return domain;
    };
    // A length disagreement is not a scope change — the two types are not the same sum
    // — and is left for whatever comparison follows to report.
    if here.len() != there.len() {
        return domain;
    }
    let renaming: crate::ccl::ty::WitnessRenaming = there
        .iter()
        .zip(here)
        .map(|(from, to)| (*from.id(), *to.id()))
        .collect();
    domain.rename_witnesses(&renaming)
}

/// A [`Subst`] domain is free names. A [`Name::PiBound`] is a *bound* reference
/// to an enclosing function, so nothing substitutes for one: the conversions in
/// this module remove it, at a binder crossing or at an application. The
/// invariant is stated in [`Name::PiBound`]'s docs and asserted here, at the two
/// constructors that build a domain.
fn debug_assert_no_pi_bound(binder: &Name) {
    debug_assert!(
        binder.pi_bound_index().is_none(),
        "a `PiBound` is never a substitution's domain binder: it is bound by a \
         function the type carries, and `open_pi_binder` is what removes it",
    );
}

/// A witness half: each binder it maps, to a binder or a domain.
type WitnessMap = BTreeMap<crate::ccl::ty::WitnessId, WitnessMapping>;

/// A simultaneous substitution `{binder ↦ mapping, …}`. An absent binder maps
/// to itself (the identity). The empty map is [`Subst::id`].
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Subst {
    binders: BTreeMap<Binder, Mapping>,
    /// Witness binders this substitution renames — the **scope change** between two sums.
    ///
    /// A sum's body is written in its own binder's scope, so relating it to anything
    /// outside means bringing it into that scope, and an edge between two functions records
    /// the map rather than trying to make the two binders one object. Bounds already carry
    /// the edge's morphisms, so a reference recorded on a variable arrives already spelled
    /// in the holder's scope.
    witnesses: WitnessMap,
    /// The **eliminations of sums through terms** this substitution performs, in order
    /// ([`Elim`]). The outermost elimination leaves a plain collection, so there is at most
    /// one `Top` in this substitution. Eliminations act on type structure only: a term's
    /// type slots are what the term says.
    elims: Vec<Elim>,
    /// What the terms this substitution copies do with their ids ([`Ids`]): the substitutions
    /// `src/ccl/design/provenance.md`, "Duplication", lists keep them, and every other one
    /// duplicates. A substitution derived from this one copies as this one does.
    ids: Ids,
}

/// **A sum read through a term**: what `unbox(𝑐)` does to `𝑐`'s collection type. Each of the
/// sum's binders `σᵢ` becomes `σᵢ(𝑐)`, the witness the value carries, and the function is
/// plain. A plain collection is the sum over no binders, so it is unchanged. See
/// `src/ccl/design/collections.md`, "Projecting a sum's witness".
#[derive(Clone, Debug, PartialEq)]
pub enum Elim {
    /// Not yet at a function: it acts on the outermost function of whatever it is applied to.
    Top(Rc<HeldTerm>),
    /// Inside a function whose funkind is the variable `κ`: each of `κ`'s binders `σᵢ` is
    /// `σᵢ(𝑐)` wherever it occurs. Which ids those are is `κ`'s to say once its arity is
    /// known, so the entry names the kind rather than ids.
    Kind(Rc<crate::ccl::ty::FunKindVar>, Rc<HeldTerm>),
    /// The inverse of [`Elim::Kind`], where `κ`'s arity is known: each `σᵢ(𝑐)` is `κ`'s binder
    /// `σᵢ`. What a bound recorded on a variable read through `𝑐` says of the variable itself,
    /// which is a part of a function of kind `κ` and so names that function's binders, never
    /// the witnesses one value carries ([`crate::ccl::infer_var::Bound::render_subst`]). Like
    /// every elimination it acts after the substitution's binders, so `𝑐` is spelled in the
    /// frame they produce.
    ReadBack(Rc<crate::ccl::ty::FunKindVar>, Rc<HeldTerm>),
    /// **Onto `κ`'s binders**: a binder of a sum related to `κ` by kind edges is `κ`'s binder at
    /// its position ([`crate::ccl::ty::FunKindVar::binder_position`]). What an edge between two
    /// functions over variable kinds carries for the Σ rule: the position is read where the
    /// reference stands, so the entry is the same whether or not the kinds' arities are known
    /// yet, and names no binder a kind never binds. Not an elimination, but it acts where one
    /// does, on a kind's binders, so it is ordered among them.
    Onto(Rc<crate::ccl::ty::FunKindVar>),
    /// A witness half acting after the entries before it ([`Subst::then`]). A substitution's own
    /// witness half acts first. Composition places a later map here when an earlier operation can
    /// respell or eliminate the witness that map would read.
    Map(Rc<WitnessMap>),
}

impl Elim {
    fn kind(&self) -> Option<&Rc<crate::ccl::ty::FunKindVar>> {
        match self {
            Elim::Kind(k, _) | Elim::ReadBack(k, _) | Elim::Onto(k) => Some(k),
            Elim::Top(_) | Elim::Map(_) => None,
        }
    }

    fn term(&self) -> Option<&Rc<HeldTerm>> {
        match self {
            Elim::Top(c) | Elim::Kind(_, c) | Elim::ReadBack(_, c) => Some(c),
            Elim::Onto(_) | Elim::Map(_) => None,
        }
    }

    fn map_term(&self, f: impl FnOnce(&TypedExpr) -> TypedExpr) -> Elim {
        match self {
            Elim::Top(c) => Elim::Top(HeldTerm::derived(f(c), c)),
            Elim::Kind(k, c) => Elim::Kind(Rc::clone(k), HeldTerm::derived(f(c), c)),
            Elim::ReadBack(k, c) => Elim::ReadBack(Rc::clone(k), HeldTerm::derived(f(c), c)),
            Elim::Onto(_) | Elim::Map(_) => self.clone(),
        }
    }
}

/// `first`, then `second`, as one witness half: a rename lands where `second` sends its target,
/// and a discharge's domain is read under `second`.
fn compose_witness_maps(
    vars: &mut dyn Vars,
    first: &WitnessMap,
    second: &WitnessMap,
) -> WitnessMap {
    let after = Subst {
        witnesses: second.clone(),
        ..Subst::id()
    };
    let mut out: WitnessMap = first
        .iter()
        .map(|(from, to)| {
            let to = match to {
                WitnessMapping::Rename(w) => {
                    second.get(w).cloned().unwrap_or(WitnessMapping::Rename(*w))
                }
                WitnessMapping::Discharge(d) => {
                    WitnessMapping::Discharge(after.apply_type_in(vars, d))
                }
            };
            (*from, to)
        })
        .collect();
    for (from, to) in second {
        out.entry(*from).or_insert_with(|| to.clone());
    }
    out.retain(|from, to| !matches!(to, WitnessMapping::Rename(to) if from == to));
    out
}

/// Each rename in `map` preserves the witness position in `kind`'s name class.
fn preserves_witness_positions(
    vars: &dyn Vars,
    kind: &crate::ccl::ty::FunKindVar,
    map: &WitnessMap,
) -> bool {
    map.iter().all(|(from, to)| match to {
        WitnessMapping::Rename(to) => {
            from == to
                || kind
                    .binder_position(vars, from)
                    .is_some_and(|position| kind.binder_position(vars, to) == Some(position))
        }
        WitnessMapping::Discharge(_) => false,
    })
}

/// Whether a witness projected from `a` is the one projected from `b`, by the equality
/// projections compare by: the terms' normal forms.
fn projects_alike(a: &Rc<HeldTerm>, b: &Rc<HeldTerm>) -> bool {
    crate::ccl::ty::CollectionProjection::witness_at(Rc::clone(a), 0)
        == crate::ccl::ty::CollectionProjection::witness_at(Rc::clone(b), 0)
}

impl Subst {
    /// The identity substitution — a perfect no-op. `apply_*` on it returns the
    /// input structurally unchanged.
    pub fn id() -> Self {
        Subst {
            binders: BTreeMap::new(),
            witnesses: BTreeMap::new(),
            elims: Vec::new(),
            ids: Ids::Fresh,
        }
    }

    /// `unbox(𝑐)`'s action on `𝑐`'s collection type ([`Elim`]).
    pub fn eliminating(term: Rc<HeldTerm>) -> Self {
        Subst {
            elims: vec![Elim::Top(term)],
            ..Subst::id()
        }
    }

    /// The term an [`Elim::Top`] reads its sum through, and this substitution without it.
    /// The first [`Elim::Top`], with the rest of this substitution: an elimination inside a
    /// kind acts on references wherever they are, so it does not stand in front of one that
    /// waits for a function.
    pub(crate) fn top_elim(&self) -> Option<(Rc<HeldTerm>, Subst)> {
        let i = self.elims.iter().position(|e| matches!(e, Elim::Top(_)))?;
        let Elim::Top(c) = &self.elims[i] else {
            unreachable!("found an Elim::Top at {i}")
        };
        let mut rest = self.clone();
        rest.elims.remove(i);
        Some((Rc::clone(c), rest))
    }

    /// The term that supplies the outer witnesses when the rest is a term substitution.
    pub(crate) fn top_elimination_term(&self) -> Option<&Rc<HeldTerm>> {
        match self.elims.as_slice() {
            [Elim::Top(term)] if self.witnesses.is_empty() && !self.has_joined_binders() => {
                Some(term)
            }
            _ => None,
        }
    }

    /// The respelling onto `kind`'s binders alone ([`Elim::Onto`]).
    pub(crate) fn onto(kind: &Rc<crate::ccl::ty::FunKindVar>) -> Subst {
        Subst {
            elims: vec![Elim::Onto(Rc::clone(kind))],
            ..Subst::id()
        }
    }

    /// The kind whose scope this substitution respells into, when that is its only action.
    pub(crate) fn respelling_target(&self) -> Option<&Rc<crate::ccl::ty::FunKindVar>> {
        match self.elims.as_slice() {
            [Elim::Onto(kind)] if self.binders.is_empty() && self.witnesses.is_empty() => {
                Some(kind)
            }
            _ => None,
        }
    }

    /// A scoped witness operation over a kind with zero binders has no input.
    /// An outermost elimination still has to find the function it acts on.
    pub(crate) fn normalize_witness_operations(&mut self, vars: &dyn Vars) {
        self.elims.retain_mut(|elim| {
            let Some(kind) = elim.kind() else { return true };
            if kind.arity(vars) == Some(0) {
                return false;
            }
            if let Elim::Onto(kind) = elim {
                let owner = kind.shared_binders_owner(vars);
                if !Rc::ptr_eq(kind, owner) {
                    *kind = Rc::clone(owner);
                }
            }
            true
        });
    }

    /// The elimination of the sum over `kind`'s binders through `term` alone ([`Elim::Kind`]).
    pub(crate) fn kind_elim(kind: &Rc<crate::ccl::ty::FunKindVar>, term: &Rc<HeldTerm>) -> Subst {
        Subst {
            elims: vec![Elim::Kind(Rc::clone(kind), Rc::clone(term))],
            ..Subst::id()
        }
    }

    /// The term this frame reads `kind`'s witnesses through, when that is its sole action.
    pub(crate) fn kind_elimination_term(
        &self,
        kind: &crate::ccl::ty::FunKindVar,
    ) -> Option<&Rc<HeldTerm>> {
        let (source, term) = self.kind_elimination()?;
        (source.uid == kind.uid).then_some(term)
    }

    pub(crate) fn kind_elimination(
        &self,
    ) -> Option<(&Rc<crate::ccl::ty::FunKindVar>, &Rc<HeldTerm>)> {
        if self.binders.is_empty() {
            self.kind_elimination_with_renaming()
        } else {
            None
        }
    }

    /// One kind's witness projection and ordinary renaming of the surrounding
    /// term binders. This preserves a suspension's function kind and its
    /// witness placement ([`Self::suspended`]).
    pub(crate) fn kind_elimination_with_renaming(
        &self,
    ) -> Option<(&Rc<crate::ccl::ty::FunKindVar>, &Rc<HeldTerm>)> {
        match self.elims.as_slice() {
            [Elim::Kind(kind, term)]
                if self.witnesses.is_empty()
                    && self
                        .binders
                        .values()
                        .all(|mapping| matches!(mapping, Mapping::Rename(_))) =>
            {
                Some((kind, term))
            }
            _ => None,
        }
    }

    /// Project a function's witnesses through `term` after applying the parts' correspondence.
    /// A variable kind supplies its witness positions once its arity is known.
    pub(crate) fn project_witnesses_through(
        self,
        vars: &mut dyn Vars,
        kind: &crate::ccl::ty::FunKind,
        term: &Rc<HeldTerm>,
    ) -> Subst {
        use crate::ccl::ty::FunKind;

        match kind {
            FunKind::Data(Some(witnesses)) => self.discharged_through(witnesses, term),
            FunKind::Var(kind) => Self::then(vars, &self, &Self::kind_elim(kind, term)),
            FunKind::Data(None) | FunKind::Compute => self,
        }
    }

    /// This substitution without its elimination: what acts on a held term's type slots.
    fn without_elim(&self, vars: &mut dyn Vars) -> Cow<'_, Subst> {
        if self.elims.is_empty() {
            return Cow::Borrowed(self);
        }
        // A witness half placed among the eliminations still acts on a term's type slots, in
        // its order; the eliminations and respellings between do not.
        let witnesses = self
            .elims
            .iter()
            .filter_map(|e| match e {
                Elim::Map(m) => Some(m),
                _ => None,
            })
            .fold(self.witnesses.clone(), |acc, m| {
                compose_witness_maps(vars, &acc, m)
            });
        Cow::Owned(Subst {
            binders: self.binders.clone(),
            witnesses,
            elims: Vec::new(),
            ids: self.ids,
        })
    }

    /// This substitution, its copies of terms copied as `ids` says ([`Subst::ids`]).
    pub(crate) fn copying(mut self, ids: Ids) -> Self {
        self.ids = ids;
        self
    }

    /// A substitution on term binders alone — the ordinary case, no scope change between
    /// sums.
    fn of_binders(mut binders: BTreeMap<Binder, Mapping>) -> Self {
        // Record a type-preserving identity application as its argument so repeatedly
        // transporting a bound cannot build distinct views of the same argument.
        for mapping in binders.values_mut() {
            let Mapping::Discharge(term) = mapping else {
                continue;
            };
            let mut value = term.as_ref();
            while let TypedExprNode::Apply { function, argument } = &value.node
                && crate::ccl::ccl_utils::is_builtin(function, crate::ccl::Builtin::Id)
                && value.user_annotation.is_none()
                && value.ty == argument.ty
            {
                value = argument;
            }
            if !std::ptr::eq(term.as_ref(), value) {
                *term = Rc::new(value.clone_preserving_ids());
            }
        }
        Subst {
            binders,
            witnesses: BTreeMap::new(),
            elims: Vec::new(),
            ids: Ids::Fresh,
        }
    }

    /// This substitution extended by the witness scope change `[from ↦ to]`.
    ///
    /// What an edge between a sum and the function consuming it records: the sum's body names
    /// its own binder, the function names the one it indexes by, and the two are related by
    /// this map rather than by being the same object.
    pub fn extended_witness_rename(
        &self,
        from: &crate::ccl::ty::WitnessId,
        to: &crate::ccl::ty::WitnessId,
    ) -> Subst {
        let mut out = self.clone();
        out.insert_witness_rename(from, to);
        out
    }

    pub(crate) fn insert_witness_rename(
        &mut self,
        from: &crate::ccl::ty::WitnessId,
        to: &crate::ccl::ty::WitnessId,
    ) {
        self.witnesses.insert(*from, WitnessMapping::Rename(*to));
    }

    /// This substitution extended by the discharge `[binder ↦ candidate]` — a sum
    /// instantiated at one of the domains its witness ranges over.
    ///
    /// The sum binding `binder` is opened by the same application: see
    /// [`WitnessMapping::Discharge`].
    pub fn extended_witness_discharge(
        &self,
        binder: &crate::ccl::ty::WitnessId,
        candidate: &Type,
    ) -> Subst {
        let mut out = self.clone();
        out.witnesses
            .insert(*binder, WitnessMapping::Discharge(candidate.clone()));
        out
    }

    /// This substitution extended by discharging each of a sum's `binders`, outermost first,
    /// to its projection `σᵢ(term)`: the sum read through `term`. See
    /// `src/ccl/design/type-inference.md`, "An elimination reads a sum through a term".
    pub(crate) fn discharged_through(
        mut self,
        binders: &[crate::ccl::ty::Witness],
        term: &Rc<HeldTerm>,
    ) -> Subst {
        for (i, w) in binders.iter().enumerate() {
            self.witnesses.insert(
                *w.id(),
                WitnessMapping::Discharge(Type::CollectionProjection(
                    crate::ccl::ty::CollectionProjection::witness_at(Rc::clone(term), i),
                )),
            );
        }
        self
    }

    /// The discharge `[binder ↦ candidate]` alone.
    pub fn discharge_witness(binder: &crate::ccl::ty::WitnessId, candidate: &Type) -> Subst {
        Subst::id().extended_witness_discharge(binder, candidate)
    }

    /// The rename `[from ↦ to]` on witnesses alone.
    pub fn rename_witness(
        from: &crate::ccl::ty::WitnessId,
        to: &crate::ccl::ty::WitnessId,
    ) -> Subst {
        Subst::id().extended_witness_rename(from, to)
    }

    /// This substitution without its witness half, or `None` if it has none — with the
    /// pair [`apply_witnesses`](Self::apply_witnesses), for splitting the α-conversion
    /// (which can be forced now) from the binder half (which cannot).
    pub fn without_witnesses(&self) -> Option<Subst> {
        if self.witnesses.is_empty() {
            return None;
        }
        // The respellings and the witness halves among the eliminations are the α-conversion
        // [`Self::apply_witnesses`] applies with it; one applied twice is not one applied once.
        Some(Subst {
            binders: self.binders.clone(),
            witnesses: BTreeMap::new(),
            elims: self
                .elims
                .iter()
                .filter(|e| !matches!(e, Elim::Onto(_) | Elim::Map(_)))
                .cloned()
                .collect(),
            ids: self.ids,
        })
    }

    /// `ty` with only this substitution's witness renaming applied.
    pub fn apply_witnesses(&self, vars: &mut dyn Vars, ty: &Type) -> Type {
        // An elimination inside a kind acts on that kind's binders, as a witness mapping does.
        let kind_elims: Vec<Elim> = self
            .elims
            .iter()
            .filter(|e| matches!(e, Elim::Kind(..) | Elim::Onto(_) | Elim::Map(_)))
            .cloned()
            .collect();
        if self.witnesses.is_empty() && kind_elims.is_empty() {
            return ty.clone();
        }
        Subst {
            binders: BTreeMap::new(),
            witnesses: self.witnesses.clone(),
            elims: kind_elims,
            ids: self.ids,
        }
        .apply_type_in(vars, ty)
    }

    /// The witness half, rendered `from -> to` per entry. Diagnostic only.
    pub fn render_witnesses(&self) -> String {
        let render = |m: &WitnessMap| {
            m.iter()
                .map(|(from, to)| match to {
                    WitnessMapping::Rename(w) => format!("{from:?} -> {w:?}"),
                    WitnessMapping::Discharge(d) => format!("{from:?} := {d}"),
                })
                .collect::<Vec<_>>()
                .join(", ")
        };
        std::iter::once(render(&self.witnesses))
            .chain(self.elims.iter().filter_map(|e| match e {
                Elim::Map(m) => Some(format!("then [{}]", render(m))),
                _ => None,
            }))
            .filter(|r| !r.is_empty())
            .collect::<Vec<_>>()
            .join("; ")
    }

    /// Is this the identity? Callers fast-path the common (non-dependent) case
    /// on this so that ordinary code paths are byte-identical to a world
    /// without substitutions.
    pub fn is_id(&self) -> bool {
        self.binders.is_empty() && self.witnesses.is_empty() && self.elims.is_empty()
    }

    /// A rename `[from ↦ to]` — a bijection on binders, hence invertible.
    pub fn rename(from: impl Into<Name>, to: impl Into<Name>) -> Self {
        let from = from.into();
        debug_assert_no_pi_bound(&from);
        Self::id().extended_rename(from, to)
    }

    /// A discharge `[binder ↦ term]` — plug `term` in for `binder`. One-way,
    /// **unconditionally**: the species is the caller's declared intent, even
    /// when `term` happens to be a bare variable reference. `[x ↦ k0]` from a
    /// dependent application `g(k0)` is fiber *selection* — inverting it
    /// would be fiber→family generalization, an overclaim in general, so no
    /// consumer reads a discharge as a correspondence. A caller that *means*
    /// a frame correspondence (relabeling, inversion-safe) says so with
    /// [`Subst::rename`].
    ///
    /// `term` is shared where the caller holds it in an `Rc`: a template is read, never
    /// rewritten in place.
    pub fn discharge(binder: impl Into<Name>, term: impl Into<Rc<TypedExpr>>) -> Self {
        let binder = binder.into();
        debug_assert_no_pi_bound(&binder);
        let mut m = BTreeMap::new();
        m.insert(binder, Mapping::Discharge(term.into()));
        Subst::of_binders(m)
    }

    /// `[binder ↦ term]` at the scope exit of the transparent `let` binding `binder` to `term`
    /// ([`Mapping::Let`]).
    ///
    /// A definition that is a literal or a path of projections of a variable is discharged
    /// instead ([`Self::discharge`]): written at each read it is about the size of the binder,
    /// so holding it saves nothing, and an alias A-normalization introduced then reads as the
    /// value it names.
    pub fn let_exit(binder: impl Into<Name>, term: Rc<HeldTerm>) -> Self {
        let binder = binder.into();
        if is_atomic_definition(&term) {
            return Subst::discharge(binder, term.clone_preserving_ids());
        }
        debug_assert_no_pi_bound(&binder);
        let mut m = BTreeMap::new();
        m.insert(binder, Mapping::Let(term));
        Subst::of_binders(m)
    }

    /// Substitute a family's actual arguments in parallel, omitting identities.
    /// The arguments already belong to this instance and retain their node ids.
    pub(crate) fn family_arguments<'a>(
        names: impl IntoIterator<Item = &'a Name>,
        args: &[crate::ccl::ty::FamilyArg],
    ) -> Self {
        Self::discharging(
            names.into_iter().zip(args).filter_map(|(formal, arg)| {
                if matches!(&arg.term.node, TypedExprNode::Var(actual) if actual == formal) {
                    return None;
                }
                Some((formal, &**arg.term))
            }),
            Ids::Kept,
        )
    }

    /// The discharge of every binding in `env` at once: [`discharge`](Self::discharge) per entry,
    /// with no composition between them, so a term in the range is plugged in as it stands.
    ///
    /// The terms, and every copy the substitution makes of them, are copied as `ids` says.
    pub fn discharging<'a>(
        env: impl IntoIterator<Item = (&'a Name, &'a TypedExpr)>,
        ids: Ids,
    ) -> Self {
        Subst::of_binders(
            env.into_iter()
                .map(|(name, term)| {
                    debug_assert_no_pi_bound(name);
                    (name.clone(), Mapping::Discharge(Rc::new(term.copied(ids))))
                })
                .collect(),
        )
        .copying(ids)
    }

    /// `[binder ↦ join]`: the type leaves `binder`'s scope as the join over every value
    /// it takes ([`Mapping::Join`]).
    pub fn join(binder: impl Into<Name>) -> Self {
        Self::join_from(binder, JoinSite::Contribution)
    }

    /// [`Self::join`] for a `match` arm's result leaving the scope of its pattern binder
    /// ([`JoinSite::Arm`]).
    pub fn join_arm(binder: impl Into<Name>) -> Self {
        Self::join_from(binder, JoinSite::Arm)
    }

    fn join_from(binder: impl Into<Name>, site: JoinSite) -> Self {
        let binder = binder.into();
        debug_assert_no_pi_bound(&binder);
        let mut m = BTreeMap::new();
        m.insert(binder, Mapping::Join(None, site));
        Subst::of_binders(m)
    }

    /// `[binder ↦ join]` where the target's key determines the binder as `at_key`
    /// ([`Mapping::Join`]).
    pub fn join_at_key(binder: impl Into<Name>, at_key: TypedExpr) -> Self {
        let binder = binder.into();
        debug_assert_no_pi_bound(&binder);
        let mut m = BTreeMap::new();
        m.insert(
            binder,
            Mapping::Join(Some(Rc::new(at_key)), JoinSite::Contribution),
        );
        Subst::of_binders(m)
    }

    /// The frame only forgets values at a scope exit.
    pub(crate) fn is_unkeyed_join(&self) -> bool {
        !self.has_witnesses()
            && !self.binders.is_empty()
            && self
                .binders
                .values()
                .all(|m| matches!(m, Mapping::Join(None, _)))
    }

    /// The binders this substitution joins over with no term at the key ([`Mapping::Join`]).
    pub fn unkeyed_joined_binders(&self) -> impl Iterator<Item = &Binder> {
        self.binders
            .iter()
            .filter(|(_, m)| matches!(m, Mapping::Join(None, _)))
            .map(|(k, _)| k)
    }

    /// Whether a binder this substitution joins over occurs free in `e`.
    pub fn joins_in(&self, e: &TypedExpr) -> bool {
        self.binders
            .iter()
            .any(|(k, m)| matches!(m, Mapping::Join(..)) && is_free(k, e))
    }

    /// Whether a binder this substitution joins over with no term at the key occurs free
    /// in `e`.
    pub fn joins_unkeyed_in(&self, e: &TypedExpr) -> bool {
        self.binders
            .iter()
            .any(|(k, m)| matches!(m, Mapping::Join(None, _)) && is_free(k, e))
    }

    /// The binders this substitution joins over that occur free in `e`, with or without a term
    /// at the key: the ones a position other than a collection's domain has no answer for.
    pub fn joined_over_in(&self, e: &TypedExpr) -> Vec<Name> {
        self.binders
            .iter()
            .filter(|(k, m)| matches!(m, Mapping::Join(..)) && is_free(k, e))
            .map(|(k, _)| k.clone())
            .collect()
    }

    /// The binders this substitution joins over with no term at the key that occur free in
    /// `e`: the ones a collection's domain naming them has no answer for.
    pub fn joined_in(&self, e: &TypedExpr) -> Vec<Name> {
        self.binders
            .iter()
            .filter(|(k, m)| matches!(m, Mapping::Join(None, _)) && is_free(k, e))
            .map(|(k, _)| k.clone())
            .collect()
    }

    /// Whether `r`'s predicate names a binder this substitution joins over, other than
    /// the refinement's own element.
    pub fn joins_refinement(&self, r: &crate::ccl::Refinement) -> bool {
        self.shadow(&Name::elem()).joins_in(&r.predicate)
    }

    /// Whether `r`'s predicate names a binder this substitution joins over with no term at
    /// the key, other than the refinement's own element.
    pub fn joins_unkeyed_refinement(&self, r: &crate::ccl::Refinement) -> bool {
        self.shadow(&Name::elem()).joins_unkeyed_in(&r.predicate)
    }

    /// This substitution without its [`Mapping::Join`] entries: what applies inside a
    /// position where a joined binder's refinement is kept for the caller to report
    /// rather than dropped.
    pub fn without_joins(&self) -> Cow<'_, Subst> {
        if !self
            .binders
            .values()
            .any(|m| matches!(m, Mapping::Join(..)))
        {
            return Cow::Borrowed(self);
        }
        Cow::Owned(Subst {
            binders: self
                .binders
                .iter()
                .filter(|(_, m)| !matches!(m, Mapping::Join(..)))
                .map(|(k, m)| (k.clone(), m.clone()))
                .collect(),
            witnesses: self.witnesses.clone(),
            elims: self.elims.clone(),
            ids: self.ids,
        })
    }

    /// Whether this substitution holds a `let`'s scope exit ([`Mapping::Let`]).
    pub(crate) fn has_lets(&self) -> bool {
        self.binders.values().any(|m| matches!(m, Mapping::Let(_)))
    }

    pub(crate) fn let_binders(&self) -> impl Iterator<Item = &Name> {
        self.let_definitions().map(|(name, _)| name)
    }

    pub(crate) fn let_definitions(&self) -> impl Iterator<Item = (&Name, &Rc<HeldTerm>)> {
        self.binders
            .iter()
            .filter_map(|(name, mapping)| match mapping {
                Mapping::Let(term) => Some((name, term)),
                _ => None,
            })
    }

    /// Drop unused exits, borrowing the original unless the frame strictly shrinks.
    /// Other mappings and eliminations can still read a requested exit.
    pub(crate) fn omit_let_binders(&self, omitted: &HashSet<Name>) -> Cow<'_, Self> {
        if omitted.is_empty() || !self.let_binders().any(|name| omitted.contains(name)) {
            return Cow::Borrowed(self);
        }
        let kept = self.without_binders(|name| {
            omitted.contains(name) && matches!(self.binders.get(name), Some(Mapping::Let(_)))
        });
        if kept.binders.len() == self.binders.len() {
            Cow::Borrowed(self)
        } else {
            Cow::Owned(kept)
        }
    }

    /// `kept`, entries of this substitution, with the `let` exits that what they put in place
    /// reads, and that the terms of `elims` read: a kept term reading a type `let`'s binder needs the
    /// exit holding it ([`Self::lets_read_by`]).
    fn with_lets_read<'a>(
        &self,
        mut kept: BTreeMap<Binder, Mapping>,
        elims: impl IntoIterator<Item = &'a Elim>,
    ) -> BTreeMap<Binder, Mapping> {
        if !self.has_lets() {
            return kept;
        }
        let mut reads: BTreeSet<Name> = kept.values().flat_map(Mapping::image).collect();
        for e in elims {
            if let Some(t) = e.term() {
                reads.extend(crate::ccl::ccl_utils::free_names(t));
            }
        }
        for (name, definition) in self.lets_read_by(reads) {
            kept.entry(name).or_insert(Mapping::Let(definition));
        }
        kept
    }

    /// Read each mapping's image through the substitution's held `let` definitions.
    /// A substitution going on to compose with another must also keep
    /// what an argument's unresolved type slots can come to read.
    fn image_reader(
        &self,
        argument_reads: crate::ccl::free_names::Reads,
    ) -> impl Fn(&Mapping) -> BTreeSet<Name> + '_ {
        let has_lets = self.has_lets();
        move |m| {
            let image = match m {
                Mapping::Discharge(term) => crate::ccl::free_names::names(term, argument_reads),
                _ => m.image(),
            };
            if !has_lets {
                return image;
            }
            let mut out = BTreeSet::new();
            let mut seen = BTreeSet::new();
            let mut reads: Vec<Name> = image.into_iter().collect();
            while let Some(n) = reads.pop() {
                match self.binders.get(&n) {
                    Some(Mapping::Let(definition)) => {
                        if seen.insert(n) {
                            reads.extend(crate::ccl::ccl_utils::free_names(definition));
                        }
                    }
                    _ => {
                        out.insert(n);
                    }
                }
            }
            out
        }
    }

    /// This substitution's `let` exits that `b` composed after it joins over
    /// ([`Self::then`]): each whose definition names a binder `b` joins, or another such exit's
    /// binder, as a discharge of its definition with those exits discharged.
    fn lets_joined_by(&self, vars: &mut dyn Vars, b: &Subst) -> Subst {
        let mut joined: BTreeMap<Binder, Mapping> = BTreeMap::new();
        if !self.has_lets() || !b.binders.values().any(|m| matches!(m, Mapping::Join(..))) {
            return Subst::of_binders(joined);
        }
        let all: Vec<Name> = self
            .binders
            .iter()
            .filter(|(_, m)| matches!(m, Mapping::Let(_)))
            .map(|(k, _)| k.clone())
            .collect();
        for (name, definition) in self.lets_read_by(all) {
            let reads_joined = joined.keys().any(|k| is_free(k, &definition));
            if !reads_joined && !b.joins_in(&definition) {
                continue;
            }
            let definition = if reads_joined {
                Subst::of_binders(joined.clone())
                    .copying(self.ids)
                    .apply_expr_in(vars, &definition)
            } else {
                definition.clone_preserving_ids()
            };
            joined.insert(name, Mapping::Discharge(Rc::new(definition)));
        }
        Subst::of_binders(joined).copying(self.ids)
    }

    /// Whether a `let` exit of this substitution names a binder free in `e`.
    fn lets_act_on(&self, e: &TypedExpr) -> bool {
        self.binders
            .iter()
            .any(|(k, m)| matches!(m, Mapping::Let(_)) && is_free(k, e))
    }

    /// This substitution without its `let` exits: what acts on a term a type holds. The term
    /// keeps reading each type `let`'s binder by name, and the type holding it holds the definition
    /// ([`Self::lets_over`]).
    pub(crate) fn without_lets(&self) -> Cow<'_, Subst> {
        if !self.has_lets() {
            return Cow::Borrowed(self);
        }
        Cow::Owned(Subst {
            binders: self
                .binders
                .iter()
                .filter(|(_, m)| !matches!(m, Mapping::Let(_)))
                .map(|(k, m)| (k.clone(), m.clone()))
                .collect(),
            ..self.clone()
        })
    }

    /// The definitions still held after the term substitution has been applied.
    pub(crate) fn only_lets(&self) -> Self {
        Self {
            binders: self
                .binders
                .iter()
                .filter(|(_, mapping)| matches!(mapping, Mapping::Let(_)))
                .map(|(name, mapping)| (name.clone(), mapping.clone()))
                .collect(),
            ids: self.ids,
            ..Self::id()
        }
    }

    /// The `let` exits of this substitution whose binders `names` read, with the exits their
    /// definitions read in turn, outermost first: a definition reading another exit's binder
    /// comes after that exit.
    ///
    /// A definition reads an exit's binder only as the `let` around it binds it. Composition
    /// leaves a definition as written where a later exit binds what it reads ([`Self::then`]),
    /// and every binder is bound in one place, so no definition reads a binder of the target
    /// scope by that name.
    pub(crate) fn lets_read_by(
        &self,
        names: impl IntoIterator<Item = Name>,
    ) -> Vec<(Name, Rc<HeldTerm>)> {
        fn visit(
            subst: &Subst,
            name: &Name,
            seen: &mut BTreeSet<Name>,
            out: &mut Vec<(Name, Rc<HeldTerm>)>,
        ) {
            let Some(Mapping::Let(definition)) = subst.binders.get(name) else {
                return;
            };
            if !seen.insert(name.clone()) {
                return;
            }
            for read in crate::ccl::ccl_utils::free_names(definition) {
                visit(subst, &read, seen, out);
            }
            out.push((name.clone(), Rc::clone(definition)));
        }
        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        for name in names {
            visit(self, &name, &mut seen, &mut out);
        }
        out
    }

    /// `ty`, a type this substitution produced, holding each of its `let` exits that `ty` reads,
    /// each at the innermost position holding its reads ([`crate::ccl::ty::TypeLet::innermost`]).
    ///
    /// Each definition is the copy the run's types share ([`Solver::type_let_names`]).
    pub(crate) fn lets_over(&self, vars: &mut dyn Vars, ty: Type) -> Type {
        if !self.has_lets() {
            return ty;
        }
        let lets = self.lets_read_by(type_free_vars(&ty));
        lets.into_iter().rev().fold(ty, |ty, (name, definition)| {
            let definition = vars.type_let_names_mut().shared(&definition);
            crate::ccl::ty::TypeLet::innermost(name, definition, ty)
        })
    }

    /// `term` under this substitution ([`Self::apply_expr_in`]), one allocation for every
    /// application of this substitution to `term` the reads in progress make ([`ReadMemo`]).
    pub(crate) fn apply_expr_shared(
        &self,
        solver: &mut Solver,
        term: &Rc<HeldTerm>,
    ) -> Rc<HeldTerm> {
        if !solver.is_reading() || !self.witnesses.is_empty() {
            return HeldTerm::derived(self.apply_expr_in(solver, term), term);
        }
        let key = (EntriesKey::of(self), Rc::as_ptr(term));
        if let Some((_, _, out)) = solver.read_memo.terms.get(&key) {
            return Rc::clone(out);
        }
        let out = HeldTerm::derived(self.apply_expr_in(solver, term), term);
        solver
            .read_memo
            .terms
            .insert(key, (self.clone(), Rc::clone(term), Rc::clone(&out)));
        out
    }

    /// `ty` under this substitution ([`Self::apply_type_in`]), the same for every application of
    /// this substitution to a projection of `ty`'s term at `ty`'s position the reads in progress
    /// make ([`ReadMemo`]). Any other type is substituted directly.
    pub(crate) fn apply_projection_shared(&self, solver: &mut Solver, ty: &Type) -> Type {
        let Type::CollectionProjection(p) = ty else {
            return self.apply_type_in(solver, ty);
        };
        if !solver.is_reading() || !self.witnesses.is_empty() {
            return self.apply_type_in(solver, ty);
        }
        let key = (EntriesKey::of(self), Rc::as_ptr(&p.term), p.part);
        if let Some((_, _, out)) = solver.read_memo.projections.get(&key) {
            return out.clone();
        }
        let out = self.apply_type_in(solver, ty);
        solver
            .read_memo
            .projections
            .insert(key, (self.clone(), Rc::clone(&p.term), out.clone()));
        out
    }

    /// The binder this substitution renames `binder` to, when it renames it.
    pub fn renamed(&self, binder: &Name) -> Option<&Binder> {
        match self.binders.get(binder)? {
            Mapping::Rename(to) => Some(to),
            Mapping::Discharge(_) | Mapping::Let(_) | Mapping::Join(..) => None,
        }
    }

    /// The variable supplied for this binder. A held definition
    /// keeps its own name until its scope is left.
    pub(crate) fn variable_target(&self, name: &Name) -> Option<Name> {
        match self.binders.get(name)? {
            Mapping::Let(_) => None,
            mapping => mapping.var_target(),
        }
    }

    /// Isolate just the arguments whose target a join would erase. Applying
    /// those first preserves their types and leaves all other mappings for
    /// the comparison after the join.
    pub(crate) fn split_before_join(&self, crossed: &[Name]) -> Option<(Self, Self)> {
        let mut indices = BTreeMap::new();
        for (name, mapping) in &self.binders {
            if self
                .variable_target(name)
                .is_some_and(|n| crossed.contains(&n))
            {
                indices.insert(name.clone(), mapping.clone());
            }
        }
        if indices.is_empty() {
            return None;
        }
        let rest = self.without_binders(|n| indices.contains_key(n));
        Some((Self::of_binders(indices).copying(Ids::Kept), rest))
    }

    pub(crate) fn renames_to_let(&self, binder: &Name) -> bool {
        self.renamed(binder)
            .is_some_and(|target| matches!(self.binders.get(target), Some(Mapping::Let(_))))
    }

    /// This substitution as it acts on a collection's domain, where a join has no answer: a
    /// joined binder with a term at the key is discharged to it, and one without is left in
    /// place for compaction to report ([`Mapping::Join`]).
    pub fn in_data_domain(&self) -> Cow<'_, Subst> {
        if !self
            .binders
            .values()
            .any(|m| matches!(m, Mapping::Join(..)))
        {
            return Cow::Borrowed(self);
        }
        Cow::Owned(Subst {
            binders: self
                .binders
                .iter()
                .filter_map(|(k, m)| match m {
                    Mapping::Join(None, _) => None,
                    Mapping::Join(Some(t), _) => {
                        Some((k.clone(), Mapping::Discharge(Rc::clone(t))))
                    }
                    other => Some((k.clone(), other.clone())),
                })
                .collect(),
            witnesses: self.witnesses.clone(),
            elims: self.elims.clone(),
            ids: self.ids,
        })
    }

    /// The construct joining `binders`, each of which this substitution joins over:
    /// [`JoinSite::Arm`] where there is one and every one leaves a `match` arm, and otherwise
    /// [`JoinSite::Contribution`].
    pub fn join_site<'a>(&self, binders: impl IntoIterator<Item = &'a Name>) -> JoinSite {
        let mut binders = binders.into_iter().peekable();
        let arm = binders.peek().is_some()
            && binders.all(|b| {
                let mapping = self.binders.get(b);
                debug_assert!(
                    matches!(mapping, Some(Mapping::Join(..))),
                    "a join site is asked of `{b}`, which this substitution does not join over"
                );
                matches!(mapping, Some(Mapping::Join(_, JoinSite::Arm)))
            });
        if arm {
            JoinSite::Arm
        } else {
            JoinSite::Contribution
        }
    }

    /// How a term `t` naming a binder this substitution joins over leaves its scope: joined
    /// with no term where `t` names one with none, and otherwise joined with `t` read at the
    /// key. The join keeps `site`, or where none is given takes the site of the joined
    /// binders `t` names ([`Self::join_site`]).
    fn join_through(&self, vars: &mut dyn Vars, t: &TypedExpr, site: Option<JoinSite>) -> Mapping {
        let site = site.unwrap_or_else(|| self.join_site(&self.joined_over_in(t)));
        if self.joins_unkeyed_in(t) {
            Mapping::Join(None, site)
        } else {
            // A binder this substitution holds stays in the term, as in [`Self::then`].
            Mapping::Join(
                Some(Rc::new(
                    self.without_lets().in_data_domain().apply_expr_in(vars, t),
                )),
                site,
            )
        }
    }

    /// `𝛼[σ]` for this substitution `σ` and the variable `𝛼`, which `σ` cannot compute while
    /// `𝛼` is unresolved: a variable carrying `𝛼` under `σ` as its lower and upper bound, so
    /// compaction applies `σ` to whatever `𝛼` resolves to (`src/ccl/design/type-inference.md`,
    /// "A substitution reaching a variable suspends on it"). `𝛼` itself where no entry of `σ`
    /// acts on `𝛼` ([`Self::acting_on`]).
    ///
    /// The suspension duplicates the terms it copies, whatever this substitution does
    /// ([`Subst::ids`]): it is applied to what `𝛼` resolves to, which no template holds.
    fn suspended(&self, solver: &mut Solver, v: &Rc<crate::ccl::infer_var::InferVar>) -> Type {
        if !self.acts_on_var(solver, v) {
            return Type::Infer(Rc::clone(v));
        }
        let stored = self.clone().copying(Ids::Fresh);
        if let Some((_, held)) = v.suspensions(solver).iter().find(|(s, _)| *s == stored) {
            return Type::Infer(Rc::clone(held));
        }
        if let Some((_, held)) = solver
            .read_suspensions
            .get(&v.uid)
            .and_then(|held| held.iter().find(|(s, _)| *s == stored))
        {
            return Type::Infer(Rc::clone(held));
        }
        // A suspension minted by this read has no constraints of its own. Reading it
        // under another substitution is one composed read of its source.
        if let Some((source, before)) = solver.read_memo.suspension_sources.get(&v.uid).cloned() {
            let composed = Self::then_in(solver, &before, &stored, &source.telescope);
            return composed.suspended(solver, &source);
        }
        let telescope = self.instance_telescope(v);
        // A substitution leaves what kind of function a type is alone, so the suspension shares
        // `v`'s kind. An elimination is the exception: it reads the sum out, and what is left
        // is a plain collection whatever `v` turns out to be, so it has a data kind of its own.
        let kind = if self.eliminates_top() {
            let k = crate::ccl::ty::FunKindVar::fresh(solver, v.level(solver), &telescope);
            k.stamp_kind(solver, crate::ccl::ty::KindPin::Plain);
            k
        } else {
            Rc::clone(v.fun_kind())
        };
        // The suspension stands where `v` does, except outside every scope whose binders this
        // substitution discharges: there the witness is a term, not a binder's occurrence.
        let held = v.suspension(solver, telescope, kind, stored.clone(), |solver, scope| {
            !self.witness_mappings().any(|(w, m)| {
                matches!(m, WitnessMapping::Discharge(_)) && scope.may_bind(solver, w)
            })
        });
        // A read keeps what it mints to itself (`Solver::read`); only a write records a
        // suspension on `v`.
        if solver.is_reading() {
            solver
                .read_memo
                .suspension_sources
                .insert(held.uid, (Rc::clone(v), stored.clone()));
            solver
                .read_suspensions
                .entry(v.uid)
                .or_default()
                .push((stored, Rc::clone(&held)));
        } else {
            v.suspensions_mut(solver).push((stored, Rc::clone(&held)));
        }
        // Checking a witness discharge can read this very view again.
        // Publish it to the current read or write before checking its scope.
        let bounds = Rc::clone(held.bounds(solver).lower());
        crate::ccl::infer_var::enforce_bound_scope(solver, &held, "lower and upper", &bounds[0]);
        Type::Infer(held)
    }

    /// The term names a type naming `names` names once this substitution's binder mappings
    /// have acted on it, as [`Mapping::image`] reads them: a renamed binder's target, the free
    /// names of a discharged binder's term or of a keyed join's term at the key, nothing for a
    /// binder joined with no term, and every other name as it is. Read name
    /// by name, so nothing is applied and no variable is suspended on.
    ///
    /// Eliminations and witness mappings act on whatever sum the type holds, which names alone
    /// do not show, so this reads neither: a caller whose substitution has them
    /// ([`has_witnesses`](Self::has_witnesses)) applies it.
    pub fn names_after(&self, names: impl IntoIterator<Item = Name>) -> BTreeSet<Name> {
        let read_image = self.image_reader(crate::ccl::free_names::EVERY_READ);
        let mut out = BTreeSet::new();
        for n in names {
            match self.binders.get(&n) {
                None => {
                    out.insert(n);
                }
                Some(m) => out.extend(read_image(m).into_iter().filter(is_read_name)),
            }
        }
        out
    }

    /// The binders this substitution acts on (its source domain).
    pub fn binders(&self) -> impl Iterator<Item = &Binder> {
        self.binders.keys()
    }

    /// The simultaneous term and witness maps, followed by the ordered eliminations.
    pub(crate) fn parts(&self) -> (&BTreeMap<Binder, Mapping>, &WitnessMap, &[Elim]) {
        (&self.binders, &self.witnesses, &self.elims)
    }

    /// Whether `v[self]` is an instance of `v` rather than `v` respelled: an entry other than a
    /// rename acts on `v` ([`Self::acting_on`]). That is a discharge or join of a binder in `v`'s
    /// telescope, a discharge of a witness `v` may name, or an elimination of the sum `v` may
    /// resolve to. As the variable side of an edge, such a substitution makes the edge a fact about
    /// the instance (`src/ccl/design/type-inference.md`, "An edge through a discharge is a fact
    /// about an instance"). A rename only respells `v`, and the edge's bound is `v`'s own once the
    /// rename is undone.
    pub(crate) fn states_an_instance_of(
        &self,
        solver: &mut Solver,
        v: &crate::ccl::infer_var::InferVar,
    ) -> bool {
        self.binders
            .iter()
            .any(|(k, m)| !matches!(m, Mapping::Rename(_)) && binder_acts_on(k, v))
            || self.witnesses.iter().any(|(w, m)| {
                matches!(m, WitnessMapping::Discharge(_)) && v.may_name_witness(solver, w)
            })
            || self.elims.iter().any(|e| elim_acts_on(solver, e, v))
    }

    /// The free names introduced by the substitution's images, including its witness half.
    /// A type-let exit's image reads through the exits on which it depends.
    fn instance_reads(&self) -> impl Iterator<Item = Name> + '_ {
        self.binders
            .values()
            .flat_map(self.image_reader(crate::ccl::free_names::POSSIBLE_READS))
            .chain(
                // A projection through a held name reads its definition. The binder
                // images above already contribute the definition's free names.
                self.witness_terms()
                    .flat_map(crate::ccl::ccl_utils::free_names)
                    .filter(|name| !matches!(self.binders.get(name), Some(Mapping::Let(_)))),
            )
            .chain(self.witness_types().flat_map(type_free_vars))
            .filter(is_read_name)
    }

    /// The witnesses this substitution's witness half puts where it maps one: a rename's target,
    /// and the witnesses a discharged witness's type names free.
    fn instance_witness_reads(&self) -> BTreeSet<crate::ccl::ty::WitnessId> {
        self.witness_mappings()
            .flat_map(|(_, m)| match m {
                WitnessMapping::Rename(to) => vec![*to],
                WitnessMapping::Discharge(t) => crate::ccl::ty::free_witness_refs(t, &[]),
            })
            .collect()
    }

    fn context_contains(
        &self,
        name: &Binder,
        in_source: impl Fn(&Binder) -> bool,
        reads: &OnceCell<BTreeSet<Name>>,
    ) -> bool {
        (!self.binders.contains_key(name) && in_source(name))
            || reads
                .get_or_init(|| self.instance_reads().collect())
                .contains(name)
    }

    /// The context of `v[self]`: the variable's telescope with the substituted binders removed
    /// and the free names of the substitution's images added.
    pub(crate) fn instance_telescope(
        &self,
        v: &crate::ccl::infer_var::InferVar,
    ) -> crate::ccl::infer_var::Telescope {
        v.telescope
            .rescoped(|n| self.binders.contains_key(n), self.instance_reads())
    }

    /// The context of `v[self]`, read name by name: [`Self::instance_telescope`] without building
    /// the telescope, and the witnesses the instance may name.
    pub(crate) fn instance_context<'a>(
        &'a self,
        v: &'a crate::ccl::infer_var::InferVar,
    ) -> InstanceContext<'a> {
        InstanceContext {
            subst: self,
            holder: v,
            reads: self.instance_reads().collect(),
        }
    }

    /// Whether this substitution renames or discharges any of `names`.
    pub fn maps_any(&self, names: &BTreeSet<Binder>) -> bool {
        self.binders.keys().any(|k| names.contains(k))
    }

    /// The common instance of two instances of one variable, `𝑉[self]` and `𝑉[other]`: the pair
    /// `(τ_self, τ_other)` with `self; τ_self` and `other; τ_other` the same substitution, where
    /// one exists that this reads off the two directly.
    ///
    /// Each side is first factored into its discharges, read in `𝑉`'s frame, followed by its
    /// renames ([`Self::discharges_then_renames`]), and the two discharge parts meet
    /// ([`Self::discharges_meet`]). Each side's renames invert, so its half of the pair undoes them
    /// before taking its share of the meeting: two copies of one definition rename its binders to
    /// their own, and their discharges meet in the frame both renamed from.
    /// One view can also already be an instance of the other ([`Self::transport_discharge_to`]).
    pub fn common_instance(&self, vars: &mut dyn Vars, other: &Subst) -> Option<(Subst, Subst)> {
        let meet = |vars: &mut dyn Vars| {
            let (mine, my_renames_undone) = self.discharges_then_renames(vars)?;
            let (theirs, their_renames_undone) = other.discharges_then_renames(vars)?;
            let (for_mine, for_theirs) = mine.discharges_meet(vars, &theirs)?;
            Some((
                Subst::then(vars, &my_renames_undone, &for_mine),
                Subst::then(vars, &their_renames_undone, &for_theirs),
            ))
        };
        meet(vars)
            .or_else(|| {
                self.transport_discharge_to(vars, other)
                    .map(|into| (into, Subst::id()))
            })
            .or_else(|| {
                other
                    .transport_discharge_to(vars, self)
                    .map(|into| (Subst::id(), into))
            })
    }

    /// Read an instance of these discharges in `target`'s frame. The entries of `target` for
    /// binders this view leaves alone are the transport. Each binder already discharged by
    /// this view must have its target image once that transport acts on its term.
    fn transport_discharge_to(&self, vars: &mut dyn Vars, target: &Subst) -> Option<Subst> {
        if self.has_witnesses()
            || target.has_witnesses()
            || !self.binders.iter().all(|(name, mapping)| {
                matches!(mapping, Mapping::Discharge(_)) && target.binders.contains_key(name)
            })
            || !target
                .binders
                .values()
                .all(|mapping| matches!(mapping, Mapping::Rename(_) | Mapping::Discharge(_)))
        {
            return None;
        }
        let transport = target.without_binders(|name| self.binders.contains_key(name));
        let agrees = |vars: &mut dyn Vars| {
            let before = self.clone().copying(Ids::Kept);
            let after = transport.clone().copying(Ids::Kept);
            let composed = Subst::then(vars, &before, &after);
            self.binders.keys().all(|name| {
                let Some(actual) = composed.binders.get(name) else {
                    return false;
                };
                let expected = &target.binders[name];
                actual == expected
                    || actual
                        .var_target()
                        .is_some_and(|name| expected.var_target().as_ref() == Some(&name))
            })
        };
        let agrees = match vars.run_mut() {
            Some(solver) => solver.read(|solver| agrees(solver)),
            None => agrees(vars),
        };
        agrees.then_some(transport)
    }

    /// This substitution as its discharges followed by its renames: `(𝑑, 𝑟⁻¹)` with `self` equal
    /// to `𝑑; 𝑟`, where `𝑑` maps the binders `self` discharges to their terms read back through
    /// `𝑟⁻¹`. `None` where the renames do not invert, where the discharges carry a witness half or
    /// an elimination, or where reading a term back would capture a name: a rename's target is a
    /// binder this discharges, or a term reads a binder the renames move that is not also a
    /// rename's target.
    fn discharges_then_renames(&self, vars: &mut dyn Vars) -> Option<(Subst, Subst)> {
        let (renames, discharges) = self.split_renames();
        if discharges.has_witnesses() {
            return None;
        }
        if renames.is_id() {
            return Some((discharges, Subst::id()));
        }
        let undone = renames.invert()?;
        let discharged: BTreeSet<Binder> = discharges.binders.keys().cloned().collect();
        let targets: BTreeSet<Binder> = undone.binders.keys().cloned().collect();
        let captured = |n: &Binder| renames.binders.contains_key(n) && !targets.contains(n);
        if !targets.is_disjoint(&discharged)
            || discharges.image_of(&discharged).iter().any(captured)
        {
            return None;
        }
        let read_back = Subst::then(vars, &discharges, &undone).restricted_to(&discharged);
        Some((read_back, undone))
    }

    /// The common instance of two substitutions with no renames, witness half or elimination.
    ///
    /// The two must map disjoint binders. Each then takes the other's entries with its own applied
    /// to their terms: `τ_self` is `other; self` restricted to `other`'s binders, and `τ_other` is
    /// `self; other` restricted to `self`'s. Both composites map each binder of either to its term
    /// with the other's entries applied there, which is one substitution as long as at most one
    /// of the two names the other's binders in its terms. Where neither does, the two commute and
    /// each takes the other as it is. Where each does, a term of each reads what the other maps,
    /// and no such pair is read off them (`None`).
    fn discharges_meet(&self, vars: &mut dyn Vars, other: &Subst) -> Option<(Subst, Subst)> {
        let mine: BTreeSet<Binder> = self.binders.keys().cloned().collect();
        let theirs: BTreeSet<Binder> = other.binders.keys().cloned().collect();
        if !mine.is_disjoint(&theirs) {
            return None;
        }
        let mine_read_theirs = !self.image_of(&mine).is_disjoint(&theirs);
        let theirs_read_mine = !other.image_of(&theirs).is_disjoint(&mine);
        if mine_read_theirs && theirs_read_mine {
            return None;
        }
        let for_self = if theirs_read_mine {
            Subst::then(vars, other, self).restricted_to(&theirs)
        } else {
            other.clone()
        };
        let for_other = if mine_read_theirs {
            Subst::then(vars, self, other).restricted_to(&mine)
        } else {
            self.clone()
        };
        Some((for_self, for_other))
    }

    /// Every witness mapping this substitution performs: its own witness half's, then those of
    /// the witness halves placed among its eliminations ([`Elim::Map`]).
    fn witness_mappings(
        &self,
    ) -> impl Iterator<Item = (&crate::ccl::ty::WitnessId, &WitnessMapping)> {
        self.witnesses.iter().chain(
            self.elims
                .iter()
                .filter_map(|e| match e {
                    Elim::Map(m) => Some(m.iter()),
                    _ => None,
                })
                .flatten(),
        )
    }

    pub(crate) fn witness_types(&self) -> impl Iterator<Item = &Type> {
        self.witness_mappings()
            .filter_map(|(_, mapping)| match mapping {
                WitnessMapping::Discharge(ty) => Some(ty),
                _ => None,
            })
    }

    pub(crate) fn witness_terms(&self) -> impl Iterator<Item = &TypedExpr> {
        self.elims.iter().filter_map(Elim::term).map(|t| t.term())
    }

    pub(crate) fn witness_types_mut(&mut self) -> impl Iterator<Item = &mut Type> {
        self.witnesses
            .values_mut()
            .chain(
                self.elims
                    .iter_mut()
                    .filter_map(|e| match e {
                        Elim::Map(m) => Some(Rc::make_mut(m).values_mut()),
                        _ => None,
                    })
                    .flatten(),
            )
            .filter_map(|mapping| match mapping {
                WitnessMapping::Discharge(ty) => Some(ty),
                _ => None,
            })
    }

    pub(crate) fn for_each_term_type_mut(&mut self, f: &mut impl FnMut(&mut Type)) {
        fn go(term: &mut TypedExpr, f: &mut impl FnMut(&mut Type)) {
            term.walk_type_slots_mut(&mut *f);
            term.walk_children_mut(|child| go(child, f));
        }
        self.for_each_discharge_term_mut(&mut |term| go(term, f));
    }

    /// Each witness name in a substitution's witness maps, including rename targets.
    pub(crate) fn witness_names(&self) -> impl Iterator<Item = crate::ccl::ty::WitnessId> + '_ {
        self.witness_mappings().flat_map(|(from, mapping)| {
            let to = match mapping {
                WitnessMapping::Rename(to) => Some(*to),
                WitnessMapping::Discharge(_) => None,
            };
            std::iter::once(*from).chain(to)
        })
    }

    /// Each kind named by an elimination.
    pub(crate) fn eliminated_kinds(&self) -> impl Iterator<Item = &Rc<crate::ccl::ty::FunKindVar>> {
        self.elims.iter().filter_map(Elim::kind)
    }

    /// Structural order of the action of a native scheme's frame. Provenance
    /// copy policy is not a part of that action; typed term and witness
    /// payloads are.
    pub(crate) fn cmp_for_scheme(&self, other: &Self) -> std::cmp::Ordering {
        use crate::ccl::ty::{cmp_type_for_term, cmp_typed_scheme_terms};
        use std::cmp::Ordering;
        fn seq<A, B>(
            a: impl IntoIterator<Item = A>,
            b: impl IntoIterator<Item = B>,
            mut cmp: impl FnMut(A, B) -> Ordering,
        ) -> Ordering {
            let (mut a, mut b) = (a.into_iter(), b.into_iter());
            loop {
                match (a.next(), b.next()) {
                    (None, None) => return Ordering::Equal,
                    (None, Some(_)) => return Ordering::Less,
                    (Some(_), None) => return Ordering::Greater,
                    (Some(a), Some(b)) => {
                        let order = cmp(a, b);
                        if !order.is_eq() {
                            return order;
                        }
                    }
                }
            }
        }
        fn mapping(a: &Mapping, b: &Mapping) -> Ordering {
            use Mapping::*;
            let rank = |m: &Mapping| match m {
                Rename(_) => 0,
                Discharge(_) => 1,
                Let(_) => 2,
                Join(..) => 3,
            };
            match (a, b) {
                (Rename(a), Rename(b)) => a.cmp(b),
                (Discharge(a), Discharge(b)) => cmp_typed_scheme_terms(a, b),
                (Let(a), Let(b)) => cmp_typed_scheme_terms(a, b),
                (Join(a, ax), Join(b, bx)) => ax
                    .cmp(bx)
                    .then_with(|| seq(a, b, |a, b| cmp_typed_scheme_terms(a, b))),
                _ => rank(a).cmp(&rank(b)),
            }
        }
        fn witnesses(a: &WitnessMap, b: &WitnessMap) -> Ordering {
            seq(a, b, |(ak, a), (bk, b)| {
                ak.cmp(bk).then_with(|| match (a, b) {
                    (WitnessMapping::Rename(a), WitnessMapping::Rename(b)) => a.cmp(b),
                    (WitnessMapping::Discharge(a), WitnessMapping::Discharge(b)) => {
                        cmp_type_for_term(a, b)
                    }
                    (WitnessMapping::Rename(_), WitnessMapping::Discharge(_)) => Ordering::Less,
                    (WitnessMapping::Discharge(_), WitnessMapping::Rename(_)) => Ordering::Greater,
                })
            })
        }
        fn elim(a: &Elim, b: &Elim) -> Ordering {
            use Elim::*;
            let rank = |e: &Elim| match e {
                Top(_) => 0,
                Kind(..) => 1,
                ReadBack(..) => 2,
                Onto(_) => 3,
                Map(_) => 4,
            };
            match (a, b) {
                (Top(a), Top(b)) => cmp_typed_scheme_terms(a, b),
                (Kind(ak, a), Kind(bk, b)) | (ReadBack(ak, a), ReadBack(bk, b)) => ak
                    .uid
                    .cmp(&bk.uid)
                    .then_with(|| cmp_typed_scheme_terms(a, b)),
                (Onto(a), Onto(b)) => a.uid.cmp(&b.uid),
                (Map(a), Map(b)) => witnesses(a, b),
                _ => rank(a).cmp(&rank(b)),
            }
        }
        seq(&self.binders, &other.binders, |(ak, a), (bk, b)| {
            ak.cmp(bk).then_with(|| mapping(a, b))
        })
        .then_with(|| witnesses(&self.witnesses, &other.witnesses))
        .then_with(|| seq(&self.elims, &other.elims, elim))
    }

    /// Report the solver state held in the substitution's images and eliminations.
    pub(crate) fn walk_held_payloads(
        &self,
        v: &mut dyn crate::ccl::infer::solver::held::HeldVisitor,
    ) {
        use crate::ccl::infer::solver::held::HoldsSolverState;
        self.walk_held_metadata(v);
        for ty in self.witness_types() {
            ty.walk_held(v);
        }
    }

    /// Term payloads and kind references; the witness-discharge types are structural children.
    pub(crate) fn walk_held_metadata(
        &self,
        v: &mut dyn crate::ccl::infer::solver::held::HeldVisitor,
    ) {
        use crate::ccl::infer::solver::held::{Held, HoldsSolverState};
        v.substitution(self);
        for mapping in self.binders.values() {
            match mapping {
                Mapping::Discharge(t) | Mapping::Join(Some(t), _) => t.walk_held(v),
                Mapping::Let(t) => {
                    if v.enter_term(t) {
                        t.walk_held(v);
                        v.leave_term(t);
                    }
                }
                Mapping::Rename(_) | Mapping::Join(None, _) => {}
            }
        }
        for elim in &self.elims {
            if let Some(k) = elim.kind() {
                v.held(Held::FunKind(Rc::clone(k)));
            }
            if let Some(t) = elim.term()
                && v.enter_term(t)
            {
                t.walk_held(v);
                v.leave_term(t);
            }
        }
    }

    pub(crate) fn rewrite_held_payloads(
        &mut self,
        m: &mut dyn crate::ccl::infer::solver::held::HeldRewriter,
    ) -> bool {
        use crate::ccl::infer::solver::held::HoldsSolverState;
        let mut changed = self.rewrite_held_metadata(m);
        for ty in self.witness_types_mut() {
            changed |= ty.rewrite_held(m);
        }
        changed
    }

    pub(crate) fn rewrite_held_metadata(
        &mut self,
        m: &mut dyn crate::ccl::infer::solver::held::HeldRewriter,
    ) -> bool {
        use crate::ccl::infer::solver::held::HoldsSolverState;
        let mut changed = false;
        self.visit_discharge_slots(|slot| match slot {
            DischargeSlot::Template(t) => {
                let mut copy = t.clone_preserving_ids();
                if copy.rewrite_held(m) {
                    *t = Rc::new(copy);
                    changed = true;
                }
            }
            DischargeSlot::Held(t) => {
                changed |= m.held_term(t);
            }
        });
        for elim in &mut self.elims {
            match elim {
                Elim::Kind(k, _) | Elim::ReadBack(k, _) | Elim::Onto(k) => {
                    if let Some(to) = m.fun_kind_variable(k)
                        && *k != to
                    {
                        *k = to;
                        changed = true;
                    }
                }
                _ => {}
            }
        }
        changed
    }

    /// Whether this substitution has a witness half: witness mappings, or eliminations of
    /// sums through terms ([`Elim`]). Either acts on whatever sum a variable resolves to, so
    /// no set of names below the variable bounds what it reaches.
    pub fn has_witnesses(&self) -> bool {
        !self.witnesses.is_empty() || !self.elims.is_empty()
    }

    /// The names `names` become under this substitution: a renamed binder its target, a
    /// discharged one the free names of its term, a joined one itself and the free names of
    /// its term at the key, and any other itself. What a
    /// substitution applied *after* this one can act on, of a term whose free names are
    /// `names`.
    pub fn image_of(&self, names: &BTreeSet<Binder>) -> BTreeSet<Binder> {
        let mut out = BTreeSet::new();
        for n in names {
            match self.binders.get(n) {
                Some(mapping) => mapping.extend_image_of(n, &mut out),
                None => {
                    out.insert(n.clone());
                }
            }
        }
        out
    }

    /// The reads of each mapped name through the substitution's held `let` definitions.
    /// A join also retains the original occurrence.
    pub(crate) fn binder_images(&self) -> impl Iterator<Item = (&Binder, BTreeSet<Binder>)> {
        let read_image = self.image_reader(crate::ccl::free_names::EVERY_READ);
        self.binders.iter().map(move |(name, mapping)| {
            let mut image = read_image(mapping);
            if matches!(mapping, Mapping::Join(..)) {
                image.insert(name.clone());
            }
            (name, image)
        })
    }

    pub(super) fn visit_discharge_slots(&mut self, mut visit: impl FnMut(DischargeSlot<'_>)) {
        for m in self.binders.values_mut() {
            match m {
                Mapping::Discharge(t) | Mapping::Join(Some(t), _) => {
                    visit(DischargeSlot::Template(t));
                }
                Mapping::Let(t) => visit(DischargeSlot::Held(t)),
                Mapping::Rename(_) | Mapping::Join(None, _) => {}
            }
        }
        for e in &mut self.elims {
            if let Elim::Top(t) | Elim::Kind(_, t) | Elim::ReadBack(_, t) = e {
                visit(DischargeSlot::Held(t));
            }
        }
    }

    pub fn for_each_discharge_term_mut(&mut self, f: &mut impl FnMut(&mut TypedExpr)) {
        self.visit_discharge_slots(|slot| {
            slot.edit(|term| {
                f(term);
                true
            });
        });
    }

    /// Free name reads in the payloads of the map. The map's source keys belong
    /// to the endpoint's scope.
    pub(crate) fn visit_context_reads(
        &self,
        reads: crate::ccl::free_names::Reads,
        mut visit: impl FnMut(Name),
    ) {
        let mut visit = |name| {
            if !matches!(self.binders.get(&name), Some(Mapping::Let(_))) {
                visit(name);
            }
        };
        let read = |term: &TypedExpr, visit: &mut _| {
            crate::ccl::free_names::names(term, reads)
                .into_iter()
                .for_each(visit);
        };
        for mapping in self.binders.values() {
            match mapping {
                Mapping::Discharge(t) | Mapping::Join(Some(t), _) => read(t, &mut visit),
                Mapping::Let(t) => read(t, &mut visit),
                Mapping::Rename(name) => visit(name.clone()),
                Mapping::Join(None, _) => {}
            }
        }
        for elim in &self.elims {
            if let Some(term) = elim.term() {
                read(term, &mut visit);
            }
        }
        for ty in self.witness_types() {
            crate::ccl::free_names::names_in_type_reading(ty, reads)
                .into_iter()
                .for_each(&mut visit);
        }
    }

    /// Every name this substitution mentions: each key, each rename's target, and each name a
    /// term it carries reads or binds. A captured term is a copy of a subterm, so a binder it
    /// introduces is a binder of the tree it was copied from.
    pub(crate) fn mentioned_names(&self) -> BTreeSet<Name> {
        let mut out = BTreeSet::new();
        self.visit_mentioned_names(|name| {
            out.insert(name);
        });
        out
    }

    pub(crate) fn visit_mentioned_names(&self, mut visit: impl FnMut(Name)) {
        self.binders.keys().cloned().for_each(&mut visit);
        let reads = |t: &TypedExpr, visit: &mut _| {
            crate::ccl::free_names::names(t, crate::ccl::free_names::EVERY_READ)
                .into_iter()
                .chain(crate::ccl::scope::bound_names(t))
                .for_each(visit);
        };
        for m in self.binders.values() {
            match m {
                Mapping::Rename(to) => {
                    visit(to.clone());
                }
                Mapping::Discharge(t) | Mapping::Join(Some(t), _) => reads(t, &mut visit),
                Mapping::Let(t) => reads(t, &mut visit),
                Mapping::Join(None, _) => {}
            }
        }
        for e in &self.elims {
            if let Some(t) = e.term() {
                reads(t, &mut visit);
            }
        }
    }

    /// This substitution with its keys renamed by `renames` and what it maps them to left as it
    /// is: the substitution read from a frame `renames` renames into one it leaves alone.
    pub(crate) fn rename_keys(&self, renames: &crate::ccl::scope::Renames) -> Subst {
        Subst {
            binders: self
                .binders
                .iter()
                .map(|(k, m)| {
                    (
                        renames.get(k).cloned().unwrap_or_else(|| k.clone()),
                        m.clone(),
                    )
                })
                .collect(),
            ..self.clone()
        }
    }

    /// This substitution with what it maps each key to renamed by `renames`, its keys left as
    /// they are: the substitution read from a frame `renames` leaves alone into one it renames.
    pub(crate) fn rename_images(&self, renames: &crate::ccl::scope::Renames, ids: Ids) -> Subst {
        let keys: Vec<Binder> = self.binders.keys().cloned().collect();
        // A type `let`'s binder a term here reads is bound by this substitution's own `let` exit, not
        // named in the target scope, so it keeps the name its key keeps ([`Self::then`]).
        let own_lets: crate::ccl::scope::Renames;
        let renames = if self.has_lets() {
            own_lets = renames
                .iter()
                .filter(|(from, _)| !matches!(self.binders.get(*from), Some(Mapping::Let(_))))
                .map(|(from, to)| (from.clone(), to.clone()))
                .collect();
            &own_lets
        } else {
            renames
        };
        let renamed = self.rename_names(renames, ids);
        let inverse: crate::ccl::scope::Renames = renames
            .iter()
            .map(|(from, to)| (to.clone(), from.clone()))
            .collect();
        let restored = renamed.rename_keys(&inverse);
        debug_assert!(
            restored
                .binders
                .keys()
                .eq(keys.iter().collect::<BTreeSet<_>>()),
            "renaming the images keeps the keys"
        );
        restored
    }

    /// This substitution with every binder `renames` maps renamed: a key, a rename's target, and
    /// each mention in a discharge's term or type. Each binder is bound in one place, so the
    /// rename is the same at every mention ([`crate::ccl::scope::rename_names_in_type`]). An
    /// instance of a definition reads its bounds under the binders the instance gives the
    /// definition's own.
    pub(crate) fn rename_names(&self, renames: &crate::ccl::scope::Renames, ids: Ids) -> Subst {
        self.clone().renaming_names(renames, ids)
    }

    pub(crate) fn renaming_names(self, renames: &crate::ccl::scope::Renames, ids: Ids) -> Subst {
        self.renaming_names_with(renames, &crate::ccl::scope::RenameWork::new(ids))
    }

    pub(crate) fn renaming_names_with(
        mut self,
        renames: &crate::ccl::scope::Renames,
        work: &crate::ccl::scope::RenameWork,
    ) -> Subst {
        let name = |n: &Binder| renames.get(n).cloned().unwrap_or_else(|| n.clone());
        self.binders = std::mem::take(&mut self.binders)
            .into_iter()
            .map(|(k, m)| {
                let m = match m {
                    Mapping::Rename(to) => Mapping::Rename(name(&to)),
                    rest => rest,
                };
                (name(&k), m)
            })
            .collect();
        self.visit_discharge_slots(|slot| slot.edit(|term| work.rename_term(term, renames)));
        (self.witnesses, self.elims) = self.mapped_witness_half(
            |w| *w,
            Rc::clone,
            |t| {
                let mut t = t.clone();
                work.rename_type(&mut t, renames);
                t
            },
        );
        self
    }

    /// This substitution with its witness half rewritten: every binder, a key or a
    /// rename's target, through `binder`, every kind an elimination names through `kind`, and
    /// every discharge's type through `candidate`.
    pub fn map_witness_half(
        &self,
        binder: impl Fn(&crate::ccl::ty::WitnessId) -> crate::ccl::ty::WitnessId,
        kind: impl Fn(&Rc<crate::ccl::ty::FunKindVar>) -> Rc<crate::ccl::ty::FunKindVar>,
        candidate: impl FnMut(&Type) -> Type,
    ) -> Subst {
        let (witnesses, elims) = self.mapped_witness_half(binder, kind, candidate);
        Subst {
            binders: self.binders.clone(),
            witnesses,
            elims,
            ids: self.ids,
        }
    }

    fn mapped_witness_half(
        &self,
        binder: impl Fn(&crate::ccl::ty::WitnessId) -> crate::ccl::ty::WitnessId,
        kind: impl Fn(&Rc<crate::ccl::ty::FunKindVar>) -> Rc<crate::ccl::ty::FunKindVar>,
        mut candidate: impl FnMut(&Type) -> Type,
    ) -> (WitnessMap, Vec<Elim>) {
        let mut map = |mappings: &WitnessMap| {
            mappings
                .iter()
                .map(|(k, v)| {
                    let v = match v {
                        WitnessMapping::Rename(to) => WitnessMapping::Rename(binder(to)),
                        WitnessMapping::Discharge(t) => WitnessMapping::Discharge(candidate(t)),
                    };
                    (binder(k), v)
                })
                .collect()
        };
        let witnesses = map(&self.witnesses);
        let elims = self
            .elims
            .iter()
            .map(|e| match e {
                Elim::Top(_) => e.clone(),
                Elim::Kind(k, c) => Elim::Kind(kind(k), Rc::clone(c)),
                Elim::ReadBack(k, c) => Elim::ReadBack(kind(k), Rc::clone(c)),
                Elim::Onto(k) => Elim::Onto(kind(k)),
                Elim::Map(m) => Elim::Map(Rc::new(map(m))),
            })
            .collect();
        (witnesses, elims)
    }

    /// Whether this discharges a binder to a value: a term whose type is no place, a mutable
    /// variable's or feed's. A place lent to a parameter is the parameter, which a closure may
    /// read as a correspondence; a value is not.
    pub fn discharges_a_value(&self) -> bool {
        self.binders.values().any(|m| m.value_argument().is_some())
    }

    /// The lexical names read by values substituted for parameters.
    pub(crate) fn value_argument_reads(&self) -> impl Iterator<Item = Name> + '_ {
        self.binders
            .values()
            .filter_map(Mapping::value_argument)
            .flat_map(crate::ccl::ccl_utils::free_names)
    }

    /// Split into the rename entries and the discharge entries — a variant
    /// partition, exact by construction (see [`Mapping`]). The two act on
    /// disjoint binders, so the original is their parallel union; this is the
    /// factoring [`crate::ccl::infer::solver`]'s closure bridge uses to
    /// reconcile two composite holder-side morphisms that share their
    /// discharge part but differ in correspondence renames.
    pub fn split_renames(&self) -> (Subst, Subst) {
        let (ren, term): (BTreeMap<_, _>, BTreeMap<_, _>) = self
            .binders
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .partition(|(_, v)| matches!(v, Mapping::Rename(_)));
        // The witness half splits by the same rule: a witness rename with the renames, a
        // witness discharge with the discharges.
        let (witness_ren, witness_term): (BTreeMap<_, _>, BTreeMap<_, _>) = self
            .witnesses
            .iter()
            .map(|(k, v)| (*k, v.clone()))
            .partition(|(_, v)| matches!(v, WitnessMapping::Rename(_)));
        (
            Subst {
                binders: ren,
                witnesses: witness_ren,
                elims: Vec::new(),
                ids: self.ids,
            },
            // An elimination has no inverse, so it goes with the discharges.
            Subst {
                binders: term,
                witnesses: witness_term,
                elims: self.elims.clone(),
                ids: self.ids,
            },
        )
    }

    /// Equality up to the terms' *type slots* — same binders, and each pair
    /// of replacement terms equal by the codebase's type-blind structural
    /// comparison (`eq_term_modulo_ty_slots`, the equality that backs
    /// [`crate::ccl::Refinement`]'s `PartialEq`).
    ///
    /// Why this exists: a discharge captures its argument expression **at emit
    /// time**, with whatever inference-variable slots emission minted — so two
    /// captures of the *same* argument (two syntactic occurrences, or one type
    /// reaching a variable along two propagation paths) carry distinct
    /// `Infer` uids and compare unequal under derived `==` even though they
    /// denote the same term. The closure bridge uses this as its last check
    /// before declaring two morphisms genuinely different: conflating two
    /// same-written, differently-slotted captures is sound wherever the
    /// alternative was refusing to bridge at all. (Caveat, accepted: two
    /// same-named binders from *different* scopes meeting at one variable
    /// would also compare equal here; predicates resolve names lexically at
    /// their introduction site, so this requires two distinct dependent
    /// functions with colliding argument spellings meeting at one position —
    /// the domain-join territory that O1/O4 owns anyway.)
    pub fn eq_modulo_ty_slots(&self, other: &Subst) -> bool {
        // The witness half carries no captured term, so it compares exactly.
        let elims_agree = self.elims.len() == other.elims.len()
            && self.elims.iter().zip(&other.elims).all(|pair| match pair {
                (Elim::Top(a), Elim::Top(b)) => crate::ccl::eq_term_modulo_ty_slots(a, b),
                (Elim::Kind(ka, a), Elim::Kind(kb, b))
                | (Elim::ReadBack(ka, a), Elim::ReadBack(kb, b)) => {
                    Rc::ptr_eq(ka, kb) && crate::ccl::eq_term_modulo_ty_slots(a, b)
                }
                (Elim::Onto(ka), Elim::Onto(kb)) => Rc::ptr_eq(ka, kb),
                (Elim::Map(a), Elim::Map(b)) => a == b,
                _ => false,
            });
        elims_agree
            && self.witnesses == other.witnesses
            && self.binders.len() == other.binders.len()
            && self
                .binders
                .iter()
                .zip(other.binders.iter())
                .all(|((ka, va), (kb, vb))| {
                    ka == kb
                        && match (va, vb) {
                            (Mapping::Rename(a), Mapping::Rename(b)) => a == b,
                            (Mapping::Discharge(a), Mapping::Discharge(b)) => {
                                Rc::ptr_eq(a, b) || crate::ccl::eq_term_modulo_ty_slots(a, b)
                            }
                            (Mapping::Let(a), Mapping::Let(b)) => {
                                Rc::ptr_eq(a, b) || crate::ccl::eq_term_modulo_ty_slots(a, b)
                            }
                            (Mapping::Rename(_), _) | (_, Mapping::Rename(_)) => false,
                            (Mapping::Let(_), _) | (_, Mapping::Let(_)) => false,
                            (Mapping::Join(a, sa), Mapping::Join(b, sb)) => {
                                sa == sb
                                    && match (a, b) {
                                        (None, None) => true,
                                        (Some(a), Some(b)) => {
                                            crate::ccl::eq_term_modulo_ty_slots(a, b)
                                        }
                                        _ => false,
                                    }
                            }
                            (Mapping::Join(..), _) | (_, Mapping::Join(..)) => false,
                        }
                })
    }

    /// This substitution inside a refinement's predicate, where `__elem` is that
    /// refinement's own element: every element reference the substitution acts on or puts in
    /// place is one refinement further out there.
    fn under_element(&self, vars: &mut dyn Vars) -> Subst {
        fn out(n: &Name) -> Option<Name> {
            n.elem_index().map(|up| Name::elem_at(up + 1))
        }
        let mut shifted = |t: &TypedExpr| {
            if free_elem_indices(t).is_empty() {
                None
            } else {
                Some(shift_elems(vars, t, 1, self.ids))
            }
        };
        let mut changed = false;
        let binders = self
            .binders
            .iter()
            .map(|(k, m)| {
                let key = out(k);
                let entry = match m {
                    Mapping::Rename(to) => out(to).map(Mapping::Rename),
                    Mapping::Discharge(t) => shifted(t).map(|t| Mapping::Discharge(Rc::new(t))),
                    Mapping::Let(t) => {
                        shifted(t).map(|shifted| Mapping::Let(HeldTerm::derived(shifted, t)))
                    }
                    Mapping::Join(Some(t), site) => {
                        shifted(t).map(|t| Mapping::Join(Some(Rc::new(t)), *site))
                    }
                    Mapping::Join(None, _) => None,
                };
                changed |= key.is_some() || entry.is_some();
                (
                    key.unwrap_or_else(|| k.clone()),
                    entry.unwrap_or_else(|| m.clone()),
                )
            })
            .collect();
        let mut out = self.clone();
        if changed {
            out.binders = binders;
        }
        out
    }

    /// True if any binder of `self`'s *range* (the replacement terms) contains a
    /// free `name` — i.e. substituting under a binder `name` would capture.
    fn range_mentions(&self, name: &Name) -> bool {
        self.binders.values().any(|m| match m {
            Mapping::Rename(to) => to == name,
            Mapping::Discharge(t) => is_free(name, t),
            Mapping::Let(t) => is_free(name, t),
            Mapping::Join(at_key, _) => at_key.as_ref().is_some_and(|t| is_free(name, t)),
        })
    }

    /// How many term binders it maps.
    pub fn binder_count(&self) -> usize {
        self.binders.len()
    }

    /// This substitution's entries for `names`, without its witness mappings.
    pub fn restricted_to(&self, names: &BTreeSet<Binder>) -> Subst {
        Subst {
            binders: self.with_lets_read(
                self.binders
                    .iter()
                    .filter(|(k, _)| names.contains(*k))
                    .map(|(k, v)| (k.clone(), v.clone()))
                    .collect(),
                &[],
            ),
            witnesses: BTreeMap::new(),
            elims: Vec::new(),
            ids: self.ids,
        }
    }

    /// Compose substitutions on a value standing in `source`. Each half acts only in
    /// its own frame; intermediate entries do not become entries on the source.
    pub(crate) fn then_in(
        vars: &mut dyn Vars,
        a: &Subst,
        b: &Subst,
        source: &crate::ccl::infer_var::Telescope,
    ) -> Subst {
        Self::then_where(vars, a, b, |name| source.contains(name))
    }

    pub(crate) fn then_on_type(solver: &mut Solver, a: &Subst, b: &Subst, ty: &Type) -> Subst {
        match ty {
            Type::Infer(v) => Self::then_in(solver, a, b, &v.telescope),
            ty => Self::then_on_types(solver, a, b, std::slice::from_ref(ty)),
        }
    }

    /// Compose substitutions acting on type positions that share an ambient scope.
    pub(crate) fn then_on_types(
        solver: &mut Solver,
        a: &Subst,
        b: &Subst,
        types: &[Type],
    ) -> Subst {
        if a.is_id() || b.is_id() {
            return Self::then(solver, a, b);
        }
        let mut names = BTreeSet::new();
        for t in types {
            names.extend(a.acting_on_type(t).binders().cloned());
            names.extend(b.acting_on_type(t).binders().cloned());
        }
        Self::then_where(solver, a, b, |name| names.contains(name))
    }

    pub(crate) fn then_where(
        vars: &mut dyn Vars,
        a: &Subst,
        b: &Subst,
        source: impl Fn(&Binder) -> bool,
    ) -> Subst {
        let a = a.binders_where(&source);
        let reads = OnceCell::new();
        let in_scope = |name: &Binder| a.context_contains(name, &source, &reads);
        let b = b.binders_where(in_scope);
        Self::compose(vars, &a, &b, Some(&in_scope))
            .binders_where(source)
            .into_owned()
    }

    /// A term substitution preserves subtyping at every position. Joins and witness
    /// elimination may require conditions on the type they read.
    pub(crate) fn is_term_substitution(&self) -> bool {
        !self.has_witnesses() && !self.has_joined_binders()
    }

    fn has_joined_binders(&self) -> bool {
        self.binders
            .values()
            .any(|m| matches!(m, Mapping::Join(..)))
    }

    /// Compose two morphisms: `then(a, b)` is "apply `a`, then `b`" — the
    /// function `(a;b)(t) = b(a(t))`. The composite records its action on every
    /// binder either map touches (so intermediate correspondence binders are
    /// faithfully carried; design §3.6 "force before combine").
    pub fn then(vars: &mut dyn Vars, a: &Subst, b: &Subst) -> Subst {
        Self::compose(vars, a, b, None)
    }

    fn compose(
        vars: &mut dyn Vars,
        a: &Subst,
        b: &Subst,
        in_scope: Option<&dyn Fn(&Binder) -> bool>,
    ) -> Subst {
        if a.is_id() {
            return b.clone();
        }
        if b.is_id() {
            return a.clone();
        }
        // A discharge in `a` puts a type where its witness stood, and `b` acts on that type,
        // as it acts on a discharged term in the term half below.
        let after_b = |vars: &mut dyn Vars, m: &WitnessMap| -> WitnessMap {
            m.iter()
                .map(|(from, to)| {
                    let to = match to {
                        WitnessMapping::Discharge(candidate) => {
                            WitnessMapping::Discharge(b.apply_type_in(vars, candidate))
                        }
                        rename => rename.clone(),
                    };
                    (*from, to)
                })
                .collect()
        };
        let mut witnesses = after_b(vars, &a.witnesses);
        // A respelling or elimination reads the witness's position in its name class. A later
        // map can change that position or move the witness into or out of the class. Keep a map
        // after those operations, or after any map already placed there ([`Elim::Map`]).
        let placed = !b.witnesses.is_empty()
            && a.elims
                .iter()
                .any(|e| matches!(e, Elim::Kind(..) | Elim::Onto(_) | Elim::Map(_)));
        if !placed {
            // Only images from `a` are read through `b`. A witness introduced by `b`'s domain
            // takes its image directly from `b`'s simultaneous map.
            for to in witnesses.values_mut() {
                if let WitnessMapping::Rename(w) = to
                    && let Some(next) = b.witnesses.get(w)
                {
                    *to = next.clone();
                }
            }
            for (from, to) in &b.witnesses {
                witnesses.entry(*from).or_insert_with(|| to.clone());
            }
            witnesses.retain(|from, to| !matches!(to, WitnessMapping::Rename(to) if from == to));
        }
        let b_terms = b.without_lets();
        // An elimination in `a` reads its sum through a term `b` then acts on; those in `b` act
        // on what `a` produced, so they follow. The term reaches a type only as a witness
        // projection, which is a collection's domain, so `b` acts on it as on a domain: a
        // binder `b` joins over is read at the key ([`Mapping::Join`]).
        //
        // **An elimination and its read-back through one term compose to the later one.** A
        // read-back `b` eliminates again takes `σᵢ(𝑐)` to `σᵢ` and back, so the pair is the
        // elimination; an elimination `b` reads back takes `σᵢ` to `σᵢ(𝑐)` and back, so the pair
        // is the read-back. Kept as the pair, the two would undo each other at every reader.
        let undone_by_b = |e: &Elim| {
            b.elims.iter().any(|later| match (e, later) {
                (Elim::ReadBack(k, c), Elim::Kind(k2, c2))
                | (Elim::Kind(k, c), Elim::ReadBack(k2, c2)) => {
                    Rc::ptr_eq(k, k2) && projects_alike(c, c2)
                }
                _ => false,
            })
        };
        // Each elimination of `a`, read through `b`, then the ones `b` places after, each
        // folded in as it is produced.
        let step = |vars: &mut dyn Vars, out: &mut Vec<Elim>, e: Elim| {
            // A second elimination on the outermost function acts on the plain collection
            // produced by the first and has nothing left to eliminate.
            if matches!(e, Elim::Top(_)) && out.iter().any(|e| matches!(e, Elim::Top(_))) {
                return;
            }
            // A projection uses the first matching read-back. With the same kind and term,
            // either both entries are defined at the projection's position or neither is.
            if let Elim::ReadBack(kind, term) = &e
                && out.iter().any(|prior| {
                    matches!(prior, Elim::ReadBack(other, previous)
                    if Rc::ptr_eq(kind, other) && projects_alike(term, previous))
                })
            {
                return;
            }
            // Eliminating a kind replaces every reference in its name class with a projection.
            // Another elimination of that class has no remaining reference to replace unless
            // an intermediate operation can introduce one.
            if let Elim::Kind(kind, _) = &e {
                for prior in out.iter().rev() {
                    match prior {
                        Elim::Kind(other, _) if kind.same_component(vars, other) => return,
                        Elim::ReadBack(..) | Elim::Map(_) | Elim::Top(_) => break,
                        _ => {}
                    }
                }
            }
            // **Two respellings within one kind component compose to the later.** Each
            // reads the position where the reference stands, and the earlier writes the
            // reference at the position it read, so the later reads the same position
            // either way. Kept, a chain of edges through one component leaves a
            // substitution per path, and each records the same bound again. A map between
            // two respellings onto the same kind can cross the first when every rename keeps
            // its position. The map still acts on the type slots of held terms.
            if let Elim::Onto(k) = &e {
                let mut crossed_map = false;
                for i in (0..out.len()).rev() {
                    match &out[i] {
                        Elim::Map(m) if preserves_witness_positions(vars, k, m) => {
                            crossed_map = true;
                        }
                        Elim::Map(_) => break,
                        Elim::Onto(other)
                            if k.uid == other.uid
                                || (!crossed_map && k.same_component(vars, other)) =>
                        {
                            out.remove(i);
                        }
                        _ if crossed_map && !matches!(&out[i], Elim::Onto(_)) => break,
                        _ => {}
                    }
                }
                if crossed_map {
                    out.dedup_by(|later, earlier| match (later, earlier) {
                        (Elim::Map(later), Elim::Map(earlier)) => {
                            *earlier = Rc::new(compose_witness_maps(vars, earlier, later));
                            true
                        }
                        _ => false,
                    });
                    out.retain(|e| !matches!(e, Elim::Map(m) if m.is_empty()));
                }
            }
            // Two witness halves in a row are one.
            if let (Elim::Map(later), Some(Elim::Map(earlier))) = (&e, out.last()) {
                let composed = compose_witness_maps(vars, earlier, later);
                *out.last_mut().expect("matched a last entry") = Elim::Map(Rc::new(composed));
                return;
            }
            out.push(e);
        };
        let mut elims: Vec<Elim> = Vec::new();
        let b_on_terms = b_terms.without_elim(vars);
        let b_on_terms = b_on_terms.in_data_domain();
        for e in &a.elims {
            let e = match e {
                Elim::Map(m) => Elim::Map(Rc::new(after_b(vars, m))),
                e if b_on_terms.is_id()
                    || e.term().is_none_or(|t| !b_on_terms.acts_on(vars, t)) =>
                {
                    e.clone()
                }
                e => e.map_term(|t| b_on_terms.apply_expr_in(vars, t)),
            };
            if !undone_by_b(&e) {
                step(vars, &mut elims, e);
            }
        }
        // Folding the second half can cancel an elimination whose term would
        // otherwise keep a local definition in scope. A step can merge maps and
        // respellings, but never removes an earlier term.
        let first_terms = elims.iter().filter_map(Elim::term).count();
        for e in placed
            .then(|| Elim::Map(Rc::new(b.witnesses.clone())))
            .into_iter()
            .chain(b.elims.iter().cloned())
        {
            step(vars, &mut elims, e);
        }
        let restricted;
        let b = if let Some(holds) = in_scope
            && b.has_lets()
            && !b.elims.is_empty()
        {
            let remaining = elims
                .iter()
                .filter(|e| e.term().is_some())
                .skip(first_terms);
            restricted = b.binders_for(holds, remaining);
            &*restricted
        } else {
            b
        };
        let mut keys: BTreeSet<Binder> = a.binders.keys().cloned().collect();
        keys.extend(b.binders.keys().cloned());
        // **`b`'s `let` exits stack rather than rewrite.** A term `a` puts in place keeps
        // reading a binder `b` holds, and `b`'s exit stays in the composite, so the composite
        // holds each definition once, as written: `[x ↦ 𝑒]` then `[y ↦ 𝑑]` holds
        // `let y = 𝑑 in let x = 𝑒 in 𝑇` rather than `𝑒[y ↦ 𝑑]` ([`Self::lets_read_by`]).
        // **A type `let`'s definition `b` joins over takes its readers with it.** A term `a` puts in
        // place that reads such a binder reads a value per value of what `b` joins, so the
        // definition is discharged into it first, and the join reaches it as it reaches any term
        // naming a joined binder.
        let joined_lets = a.lets_joined_by(vars, b);
        let discharge_joined = |vars: &mut dyn Vars, t: &TypedExpr| -> Option<TypedExpr> {
            joined_lets
                .binders
                .keys()
                .any(|k| is_free(k, t))
                .then(|| joined_lets.apply_expr_in(vars, t))
        };
        let mut m = BTreeMap::new();
        for k in keys {
            // Species composes from the INPUT species, never from the shape
            // of the composed term — one-way-ness is contagious. Rename∘Rename
            // is a rename; a discharge anywhere in the chain (including a
            // rename whose target `b` discharges) makes the composite a
            // discharge, even if the composed term happens to be a bare
            // variable.
            let joined_payload = match a.binders.get(&k) {
                Some(Mapping::Discharge(t)) => Some(Mapping::Discharge(
                    discharge_joined(vars, t).map_or_else(|| Rc::clone(t), Rc::new),
                )),
                Some(Mapping::Let(t)) => Some(Mapping::Let(
                    discharge_joined(vars, t)
                        .map_or_else(|| Rc::clone(t), |joined| HeldTerm::derived(joined, t)),
                )),
                Some(Mapping::Join(Some(t), site)) => Some(Mapping::Join(
                    Some(discharge_joined(vars, t).map_or_else(|| Rc::clone(t), Rc::new)),
                    *site,
                )),
                _ => None,
            };
            let composed = match joined_payload.as_ref().or_else(|| a.binders.get(&k)) {
                Some(Mapping::Rename(to)) => match b.binders.get(to) {
                    // `to` is held under its own name, by `b`'s exit for it.
                    Some(Mapping::Let(_)) | None => Mapping::Rename(to.clone()),
                    Some(mb) => mb.clone(),
                },
                // A definition naming a binder `b` joins over is itself joined over: it
                // takes a value per value of that binder. Where the key determines every
                // binder it names, so does the key determine it, at its definition read at
                // the key.
                Some(Mapping::Discharge(t)) if b.joins_in(t) => b.join_through(vars, t, None),
                Some(Mapping::Discharge(t)) if !b_terms.acts_on(vars, t) => {
                    Mapping::Discharge(Rc::clone(t))
                }
                Some(Mapping::Discharge(t)) => {
                    Mapping::Discharge(Rc::new(b_terms.apply_expr_in(vars, t)))
                }
                Some(Mapping::Let(t)) if b.joins_in(t) => b.join_through(vars, t, None),
                // Shared where `b` leaves the definition as it is.
                Some(Mapping::Let(t)) if !b_terms.acts_on(vars, t) => Mapping::Let(Rc::clone(t)),
                Some(Mapping::Let(t)) => {
                    Mapping::Let(HeldTerm::derived(b_terms.apply_expr_in(vars, t), t))
                }
                Some(Mapping::Join(None, site)) => Mapping::Join(None, *site),
                Some(Mapping::Join(Some(t), site)) => b.join_through(vars, t, Some(*site)),
                None => match b.binders.get(&k) {
                    Some(mb) => mb.clone(),
                    None => continue,
                },
            };
            // A round trip can land on an outer definition of its original name. The
            // final read still denotes that binder, whether it was renamed or passed
            // as a value. Retain the definition that the read stands under.
            let composed = match (composed, b.binders.get(&k)) {
                (Mapping::Rename(to), Some(exit @ Mapping::Let(_))) if to == k => exit.clone(),
                (Mapping::Discharge(t), Some(exit @ Mapping::Let(_))) if is_var_named(&t, &k) => {
                    exit.clone()
                }
                (composed, _) => composed,
            };
            #[cfg(debug_assertions)]
            assert_one_mapping(a, b, &k, &composed);
            // Drop entries that resolve back to the identity on `k` — for
            // either species: `[x ↦ x]` substitutes a variable for itself.
            let is_identity = match &composed {
                Mapping::Rename(to) => *to == k,
                Mapping::Discharge(t) => is_var_named(t, &k),
                Mapping::Let(t) => is_var_named(t, &k),
                Mapping::Join(..) => false,
            };
            if !is_identity {
                m.insert(k, composed);
            }
        }
        Subst {
            binders: m,
            witnesses,
            elims,
            ids: {
                assert_eq!(
                    a.ids, b.ids,
                    "a composition of substitutions that copy terms differently"
                );
                a.ids
            },
        }
    }

    /// Extend this substitution with a fresh binder correspondence `k ↦ x`
    /// (the Pi-vs-Pi binder alignment derived in the codomain edge). `k` is a
    /// newly scoped binder. The correspondence replaces any entry for `k`.
    /// If the two names coincide, that binder uses the identity.
    pub fn extended_rename(&self, k: impl Into<Name>, x: impl Into<Name>) -> Subst {
        let mut out = self.clone();
        let (from, to) = (k.into(), x.into());
        if from == to {
            out.binders.remove(&from);
        } else {
            out.binders.insert(from, Mapping::Rename(to));
        }
        out
    }

    /// This substitution extended with the [`extended_rename`](Self::extended_rename)
    /// aligning two functions' binders, for a codomain crossing from `from`'s scope
    /// into `to`'s.
    ///
    /// Two functions related at a position have one binder under two names, so a
    /// codomain read out of one and read under the other must be respelled. Unnamed on
    /// either side leaves the substitution alone: there is no binder to align, and a
    /// codomain that does not reference one needs no alignment either way.
    ///
    /// Both users of the rule call this rather than building the rename themselves.
    /// [`constrain_go`](crate::ccl::infer::solver) draws the codomain edge under it;
    /// `complete_annotation` copies an initializer's codomain under an annotation's
    /// binder, and copying it unaligned binds nothing and captures the initializer's
    /// name (`src/ccl/design/type-inference.md`, "The invariant").
    pub fn aligned(&self, from: &Option<Name>, to: &Option<Name>) -> Subst {
        match (from, to) {
            (Some(k), Some(x)) => self.extended_rename(k, x),
            _ => self.clone(),
        }
    }

    /// [`aligned`](Self::aligned) for two functions' binders: a codomain read under `from`
    /// crosses into the scope of `to`, name for name, a whole input's or each parameter's of two
    /// lists of one length. Binders of other shapes share no name: two functions of different
    /// parameter lists do not relate.
    pub fn aligned_binders(&self, from: &FunBinder, to: &FunBinder) -> Subst {
        match (from, to) {
            (FunBinder::Whole(k), FunBinder::Whole(x)) => self.extended_rename(k, x),
            (FunBinder::Parameters(ks), FunBinder::Parameters(xs)) if ks.len() == xs.len() => ks
                .iter()
                .zip(xs)
                .fold(self.clone(), |s, (k, x)| match (k, x) {
                    (Some(k), Some(x)) => s.extended_rename(k, x),
                    _ => s,
                }),
            _ => self.clone(),
        }
    }

    /// Invert a **rename** (every entry a [`Mapping::Rename`], distinct
    /// targets). Returns `None` if any entry is a discharge or the map is not
    /// injective — the discipline that keeps only renames on bidirectional
    /// edges (§3.6). Exact by construction: the variant carries the species,
    /// so no target-shape inspection is involved.
    ///
    /// There is deliberately no invert-or-fall-back-to-identity convenience:
    /// the identity fallback is exact when *rendering* a bound's content in
    /// the holder's frame (post-discharge content cannot mention the
    /// discharged binder), but silently destroys the discharge when
    /// *transporting* bounds across an edge — and one lenient helper serving
    /// both roles cannot tell them apart. Rendering applies the fallback
    /// explicitly at its call sites ([`crate::ccl::Bound::render_subst`]).
    /// Transport never inverts a discharge: where two views of one variable
    /// have no common instance, the closure bridge draws no edge between them
    /// ([`Subst::common_instance`]).
    pub fn invert(&self) -> Option<Subst> {
        if !self.elims.is_empty() {
            return None; // an elimination has no inverse
        }
        let mut m = BTreeMap::new();
        let mut seen = BTreeSet::new();
        for (k, v) in &self.binders {
            let Mapping::Rename(to) = v else {
                return None; // a discharge has no inverse
            };
            if !seen.insert(to.clone()) {
                return None; // not injective
            }
            m.insert(to.clone(), Mapping::Rename(k.clone()));
        }
        // The witness half inverts by the same rule: a rename is a bijection, a discharge
        // has no inverse.
        let mut witnesses = BTreeMap::new();
        let mut seen_witnesses = BTreeSet::new();
        for (k, v) in &self.witnesses {
            let WitnessMapping::Rename(to) = v else {
                return None;
            };
            if !seen_witnesses.insert(*to) {
                return None;
            }
            witnesses.insert(*to, WitnessMapping::Rename(*k));
        }
        Some(Subst {
            binders: m,
            witnesses,
            elims: Vec::new(),
            ids: self.ids,
        })
    }

    /// Whether this is a bijective relabeling of the witnesses a variable
    /// can read. A target that is already in scope must be relabeled too.
    pub(crate) fn is_witness_relabeling(
        &self,
        solver: &Solver,
        variable: &crate::ccl::InferVar,
    ) -> bool {
        self.binders.is_empty()
            && self.invert().is_some_and(|inverse| {
                inverse.witnesses.keys().all(|target| {
                    self.witnesses.contains_key(target)
                        || !variable.may_name_witness(solver, target)
                })
            })
    }

    /// Apply this substitution to a **term**. Capture-avoiding: it shadows the
    /// binder of any lambda / `let` / loop / match-arm it descends under.
    /// The traversal is **uniform over terms and types**: each node's type
    /// slots (`expr.ty`, `user_annotation`, a `Cast`'s `target`) are rewritten
    /// by [`Self::apply_type`] in the same pass, so a substituted binder
    /// occurring inside a type-borne refinement predicate is discharged right
    /// here rather than left dangling for the §6.2 scope-validity check to
    /// catch. (That check accordingly demotes to a debug assert — see
    /// `check_scope_valid`.)
    pub fn apply_expr_in(&self, vars: &mut dyn Vars, e: &TypedExpr) -> TypedExpr {
        debug_assert!(!self.lets_act_on(e), "{LET_IN_A_TERM}");
        if !self.elims.is_empty() {
            return self.without_elim(vars).apply_expr_in(vars, e);
        }
        // Both early returns build a term the caller owns while `e` stays live in
        // whatever tree holds it, so the result is a genuinely new node even
        // though the substitution changed nothing. It freshens and is **recorded**
        // as a copy of `e`, rather than keeping `e`'s ids: preserving would put
        // one id-set on two live terms, which is the defect predicate rebuilding
        // just had to be fixed for.
        //
        // Recording rather than simply freshening is the load-bearing half —
        // with nothing recording, these produced 50 `DanglingParent` on `inner_join`.
        if self.is_id() {
            let _g = crate::ccl::provenance::enter(
                e.node_id(),
                "subst.vacuous",
                crate::ccl::provenance::Nature::Machinery,
            );
            return e.copied(self.ids);
        }
        // No-op short-circuit: if none of the substituted binders occur free
        // in `e` — value or type slots — the substitution does nothing here.
        // The common case (a vacuous discharge `[x ↦ arg]` from a
        // non-dependent application, `x` not occurring in `e`) takes this
        // path, which is what keeps vacuous transport from copying terms or
        // rebuilding predicate terms into fresh `Rc`s.
        if !self.acts_on(vars, e) {
            let _g = crate::ccl::provenance::enter(
                e.node_id(),
                "subst.vacuous",
                crate::ccl::provenance::Nature::Machinery,
            );
            return e.copied(self.ids);
        }
        let mut out = with_transport_memo(vars, |vars| self.apply_expr_inner(vars, e));
        // What `e` did of its own, renamed, the result does too: a term replacing it brings its
        // own besides. Over its rebuilt children it does what they do.
        out.own_capabilities = crate::ccl::capabilities::of_parts_in(
            vars,
            &[
                &out.own_capabilities,
                &self.apply_capabilities(&e.own_capabilities),
            ],
        );
        out.absorb_children_capabilities_in(vars);
        out
    }

    /// [`Self::apply_expr_in`] outside every typing run, through
    /// [`Closed`](crate::ccl::infer::solver::Closed).
    pub fn apply_expr(&self, e: &TypedExpr) -> TypedExpr {
        self.apply_expr_in(&mut Closed::default(), e)
    }

    /// Whether this substitution acts on `e` — the guard both vacuity short-circuits ask.
    ///
    /// **Both halves.** The term half acts through a free reference to a substituted
    /// binder; the witness half acts through a type slot naming a renamed binder, and a
    /// witness rename has no term half at all. Asking only the binders answers "vacuous"
    /// for a pure α-conversion, which is how a predicate keeps a spelling of an index its
    /// own base has since renamed.
    ///
    /// An unresolved variable in one of `e`'s type slots is a place it acts too, where it acts
    /// on the variable ([`Self::acts_on_var`]): what the variable resolves to may name a binder
    /// no free-name walk can see yet.
    fn acts_on(&self, vars: &mut dyn Vars, e: &TypedExpr) -> bool {
        if !self.elims.is_empty() {
            return self.without_elim(vars).acts_on(vars, e);
        }
        if !crate::ccl::free_names::among(
            self.binders.keys(),
            e,
            crate::ccl::free_names::POSSIBLE_READS,
        )
        .is_empty()
            || self
                .binders
                .keys()
                .any(|k| crate::ccl::capabilities::names_in_tree(k, e))
        {
            return true;
        }
        if self.witnesses.is_empty() {
            return false;
        }
        let named = crate::ccl::ccl_utils::free_witnesses(e);
        self.witnesses.keys().any(|w| named.contains(w))
            || self.acts_on_a_var_in_expr(vars, e, &mut HashSet::new())
    }

    // Each predicate is visited once per scan: a predicate shared across type slots, as
    // nested dependent types share their inner levels' predicates, is one term, and a walk
    // that re-entered it at every occurrence would be exponential in the nesting.
    fn acts_on_a_var_in_expr(
        &self,
        vars: &mut dyn Vars,
        e: &TypedExpr,
        visited: &mut HashSet<PredicateId>,
    ) -> bool {
        let mut found = false;
        e.walk_type_slots(|t| found |= !found && self.acts_on_a_var_in_type(vars, t, visited));
        e.walk_children(|c| found |= !found && self.acts_on_a_var_in_expr(vars, c, visited));
        found
    }

    fn acts_on_a_var_in_type(
        &self,
        vars: &mut dyn Vars,
        ty: &Type,
        visited: &mut HashSet<PredicateId>,
    ) -> bool {
        match ty {
            Type::Infer(v) => self.acts_on_var(vars.solver_mut(), v),
            _ => {
                ty.own_refinements()
                    .iter()
                    .map(|r| &r.predicate)
                    .chain(ty.held_terms())
                    .any(|term| {
                        visited.insert(Rc::as_ptr(term))
                            && self.acts_on_a_var_in_expr(vars, term, visited)
                    })
                    || {
                        let mut found = false;
                        ty.walk_children(|c| {
                            found |= !found && self.acts_on_a_var_in_type(vars, c, visited);
                        });
                        found
                    }
            }
        }
    }

    /// This substitution with only the binder entries that act on `ty`: a binder free there, or
    /// one an unresolved variable there may resolve to read. The witness half and the
    /// eliminations are kept whole: the caller asks only whether a term binder's image is
    /// captured under a Pi binder, and only a binder entry puts a term there. An entry acting
    /// on nothing in `ty` puts nothing there, so it captures nothing there, as
    /// [`Self::under_binder`] states for a term.
    pub(crate) fn acting_on_type(&self, ty: &Type) -> Subst {
        if self.binders.is_empty() {
            return self.clone();
        }
        let free = crate::ccl::free_names::possible_among_in_type(self.binders.keys(), ty);
        let mut out = self.clone();
        out.binders.retain(|k, _| free.contains(k));
        out.binders = self.with_lets_read(std::mem::take(&mut out.binders), &out.elims);
        out
    }

    /// Whether this substitution acts on what `v` may resolve to: whether [`Self::acting_on`]
    /// keeps any entry. Where it keeps none, [`Self::suspended`] returns `v` itself.
    fn acts_on_var(&self, solver: &mut Solver, v: &crate::ccl::infer_var::InferVar) -> bool {
        self.binders.keys().any(|k| binder_acts_on(k, v))
            || self.witnesses.keys().any(|w| v.may_name_witness(solver, w))
            || self.elims.iter().any(|e| elim_acts_on(solver, e, v))
    }

    /// Whether this substitution discharges `k`: maps it to a term rather than renaming it.
    pub(crate) fn discharges(&self, k: &Binder) -> bool {
        matches!(
            self.binders.get(k),
            Some(Mapping::Discharge(_) | Mapping::Let(_))
        )
    }

    /// This substitution without its binder entries for the binders `drop` holds. The witness
    /// half and the eliminations are kept.
    pub(crate) fn without_binders(&self, drop: impl Fn(&Binder) -> bool) -> Subst {
        Subst {
            binders: self.with_lets_read(
                self.binders
                    .iter()
                    .filter(|(b, _)| !drop(b))
                    .map(|(b, m)| (b.clone(), m.clone()))
                    .collect(),
                &self.elims,
            ),
            ..self.clone()
        }
    }

    /// This substitution's binder entries for the binders `telescope` holds: the only ones a
    /// variable standing there can read, so a walk reading that variable carries only them. The
    /// witness half and the eliminations are kept.
    pub(crate) fn binders_in(
        &self,
        telescope: &crate::ccl::infer_var::Telescope,
    ) -> Cow<'_, Subst> {
        self.binders_where(|b| telescope.contains(b))
    }

    /// The substitution carried by a bound walk when it reads a variable. The graph's kind
    /// facts are fixed during the walk, so equivalent witness respellings share one context.
    pub(crate) fn for_bound_walk(
        &self,
        solver: &Solver,
        telescope: &crate::ccl::infer_var::Telescope,
    ) -> Cow<'_, Subst> {
        let mut frame = self.binders_in(telescope);
        if frame.elims.iter().any(|elim| elim.kind().is_some()) {
            frame.to_mut().normalize_witness_operations(solver);
        }
        frame
    }

    /// This substitution's binder entries for the binders `holds` answers for, as
    /// [`Self::binders_in`] keeps a telescope's.
    pub(crate) fn binders_where(&self, holds: impl Fn(&Binder) -> bool) -> Cow<'_, Subst> {
        self.binders_for(holds, &self.elims)
    }

    fn binders_for<'a>(
        &self,
        holds: impl Fn(&Binder) -> bool,
        elims: impl IntoIterator<Item = &'a Elim>,
    ) -> Cow<'_, Subst> {
        if self.binders.keys().all(&holds) {
            return Cow::Borrowed(self);
        }
        Cow::Owned(Subst {
            binders: self.with_lets_read(
                self.binders
                    .iter()
                    .filter(|(b, _)| holds(b))
                    .map(|(b, m)| (b.clone(), m.clone()))
                    .collect(),
                elims,
            ),
            ..self.clone()
        })
    }

    /// The entries of this substitution that can change what `v` resolves to.
    ///
    /// `v` resolves to types that name only its telescope's binders and the witnesses its
    /// witness scopes may bind (`src/ccl/design/type-inference.md`, "The invariant"). An entry
    /// for anything else has nothing in `v` to replace, so dropping it leaves `v` read through
    /// this substitution unchanged. For a `v` created inside `def f(a: Int)`, whose telescope is
    /// `{a}`:
    ///
    /// - `a ↦ 5` is kept: it turns `{Int | __elem > a}` into `{Int | __elem > 5}`.
    /// - `n ↦ 3` and `x → x'` are dropped: `v` never names `n` or `x`.
    ///
    /// Each entry is judged by one rule, the same for a rename and a discharge:
    ///
    /// - a binder entry acts when the binder is in `v`'s telescope;
    /// - a witness entry acts when one of `v`'s witness scopes may bind the witness
    ///   ([`InferVar::may_name_witness`](crate::ccl::infer_var::InferVar::may_name_witness));
    /// - an explicit witness map ([`Elim::Map`]) acts when a witness scope of `v` binds one
    ///   of its names or when an earlier entry can introduce such a name;
    /// - a kind respelling or elimination stays on the edge until the type is read, since
    ///   further bounds can establish which witnesses a kind relates.
    ///
    /// The answer reads `v`'s scopes as they stand. Dropping is exact only if an entry is
    /// never dropped from a variable whose scopes later grow to cover it
    /// (`src/ccl/design/type-inference.md`, "Native bound edges and closure"); debug builds
    /// record each dropped entry and check it when the run's solver drops
    /// ([`check_dropped_entries`]).
    ///
    /// Returns `self` borrowed when nothing is dropped.
    pub(crate) fn acting_on(
        &self,
        solver: &mut Solver,
        v: &crate::ccl::infer_var::InferVar,
    ) -> Cow<'_, Subst> {
        if self.binders.keys().all(|k| binder_acts_on(k, v))
            && self.witnesses.keys().all(|w| v.may_name_witness(solver, w))
            && self.elims.iter().all(|e| elim_acts_on(solver, e, v))
        {
            return Cow::Borrowed(self);
        }
        let binders: BTreeMap<Binder, Mapping> = self
            .binders
            .iter()
            .filter(|(k, _)| binder_acts_on(k, v))
            .map(|(k, m)| (k.clone(), m.clone()))
            .collect();
        let witnesses: WitnessMap = self
            .witnesses
            .iter()
            .filter(|(w, _)| v.may_name_witness(solver, w))
            .map(|(w, m)| (*w, m.clone()))
            .collect();
        let mut acted = !binders.is_empty() || !witnesses.is_empty();
        let elims: Vec<Elim> = self
            .elims
            .iter()
            .filter(|e| {
                let acts = acted || elim_acts_on(solver, e, v);
                acted |= acts;
                acts
            })
            .cloned()
            .collect();
        let restricted = Subst {
            binders: self.with_lets_read(binders, &elims),
            witnesses,
            elims,
            ids: self.ids,
        };
        #[cfg(debug_assertions)]
        dropped_entries::record(solver, v, self, &restricted);
        Cow::Owned(restricted)
    }

    /// What each entry's image reads, for carrying many name sets through this substitution
    /// ([`ImageTable::image`]).
    pub(crate) fn image_table(&self) -> ImageTable {
        let read_image = self.image_reader(crate::ccl::free_names::EVERY_READ);
        ImageTable {
            names: self
                .binders
                .iter()
                .map(|(k, m)| (k.clone(), read_image(m)))
                .collect(),
            witnesses: self
                .witness_mappings()
                .map(|(k, m)| {
                    let (names, witnesses) = match m {
                        WitnessMapping::Rename(to) => (BTreeSet::new(), BTreeSet::from([*to])),
                        WitnessMapping::Discharge(t) => (
                            type_free_vars(t),
                            crate::ccl::ty::witness_references(t).into_iter().collect(),
                        ),
                    };
                    (*k, (names, witnesses))
                })
                .collect(),
        }
    }

    /// The witnesses this substitution maps, an elimination's kind's binders included.
    pub(crate) fn mapped_witnesses(
        &self,
        solver: &mut Solver,
    ) -> BTreeSet<crate::ccl::ty::WitnessId> {
        let mut out: BTreeSet<_> = self.witnesses.keys().copied().collect();
        for e in &self.elims {
            match e {
                Elim::Kind(k, _) => out.extend(k.binder_ids(solver)),
                Elim::Onto(k) => out.extend(k.component_binder_ids(solver)),
                Elim::Map(m) => out.extend(m.keys().copied()),
                Elim::Top(_) | Elim::ReadBack(..) => {}
            }
        }
        out
    }

    /// The witness `w` is under this substitution's [`Elim::Kind`] entries, where one of their
    /// kinds binds it: the witness its term carries at that position. A sum related to the
    /// kind by a kind edge binds the same positions, and its binder's occurrences may arrive
    /// before the correspondence respells them ([`crate::ccl::ty::FunKindVar::may_bind`]).
    ///
    /// A respelling ([`Elim::Onto`]) acts in order with them: what reaches an elimination is
    /// the binder the respellings before it put there.
    fn eliminated_witness(
        &self,
        vars: &mut dyn Vars,
        w: &crate::ccl::ty::WitnessId,
    ) -> Option<Type> {
        let mut at = *w;
        for e in &self.elims {
            match e {
                Elim::Kind(k, c) => {
                    if let Some(i) = k.binder_position(vars, &at)
                        && k.arity(vars).is_none_or(|n| i < n)
                    {
                        return Some(Type::CollectionProjection(
                            crate::ccl::ty::CollectionProjection::witness_at(Rc::clone(c), i),
                        ));
                    }
                }
                // A position past the kind's arity is never bound, so a reference there is
                // not one of its binders.
                Elim::Onto(k) => {
                    if let Some(i) = k.binder_position(vars, &at)
                        && k.arity(vars).is_none_or(|n| i < n)
                    {
                        at = k.binder_id_at(vars, i);
                    }
                }
                // A discharge's domain is already read under what follows it ([`Subst::then`]).
                Elim::Map(m) => match m.get(&at) {
                    Some(WitnessMapping::Rename(to)) => at = *to,
                    Some(WitnessMapping::Discharge(d)) => return Some(d.clone()),
                    None => {}
                },
                Elim::Top(_) | Elim::ReadBack(..) => {}
            }
        }
        (at != *w).then_some(Type::WitnessRef(at))
    }

    /// The binder `p` reads back as ([`Elim::ReadBack`]), where an entry reads its term back.
    pub(crate) fn read_back(
        &self,
        vars: &mut dyn Vars,
        p: &crate::ccl::ty::CollectionProjection,
    ) -> Option<Type> {
        let position = p.witness_position()?;
        self.elims.iter().find_map(|e| match e {
            Elim::ReadBack(k, c) if projects_alike(&p.term, c) => k
                .binder_ids(vars)
                .get(position)
                .copied()
                .map(Type::WitnessRef),
            _ => None,
        })
    }

    /// [`Elim::ReadBack`] of every [`Elim::Kind`] this substitution performs whose kind's arity
    /// is known: what reads a type in the frame these eliminations act on back in the frame
    /// they act from.
    pub(crate) fn read_backs(&self, solver: &mut Solver) -> Subst {
        Subst {
            elims: self
                .elims
                .iter()
                .filter_map(|e| match e {
                    Elim::Kind(k, c) if k.arity(solver).is_some() => {
                        Some(Elim::ReadBack(Rc::clone(k), Rc::clone(c)))
                    }
                    _ => None,
                })
                .collect(),
            ..Subst::id()
        }
    }

    /// Whether this substitution eliminates the sum of whatever it reaches ([`Elim::Top`]).
    pub(crate) fn eliminates_top(&self) -> bool {
        self.elims.iter().any(|e| matches!(e, Elim::Top(_)))
    }

    /// Whether this maps a binder or a witness: whether it has an entry besides its eliminations.
    pub(crate) fn maps_a_binder_or_witness(&self) -> bool {
        !self.binders.is_empty() || !self.witnesses.is_empty()
    }

    /// Whether the witness half maps `w`.
    pub(crate) fn maps_witness(&self, w: &crate::ccl::ty::WitnessId) -> bool {
        self.witness_mappings().any(|(k, _)| k == w)
    }

    /// The component `x ▷ .𝑖` is, where `e` is that projection and this substitution discharges
    /// `x` to a tuple former: a template, as a discharge's term is.
    fn discharged_component(&self, e: &TypedExpr) -> Option<TypedExpr> {
        let TypedExprNode::Apply { function, argument } = &e.node else {
            return None;
        };
        let (TypedExprNode::Proj(crate::ccl::ProjKey::Index(i)), TypedExprNode::Var(n)) =
            (&function.node, &argument.node)
        else {
            return None;
        };
        let Some(Mapping::Discharge(term)) = self.binders.get(n) else {
            return None;
        };
        let TypedExprNode::Tuple(parts) = &term.node else {
            return None;
        };
        parts.get(*i).map(TypedExpr::clone_preserving_ids)
    }

    fn apply_expr_inner(&self, vars: &mut dyn Vars, e: &TypedExpr) -> TypedExpr {
        use TypedExprNode::*;
        // Transport mode builds: it returns a new `TypedExpr` rather than editing one already in
        // the tree (that is `rewrite_expr_go`, which takes `&mut` and installs the replacement
        // at the occurrence's own id). A node it builds follows the substitution's `Ids`: under
        // `Ids::Fresh` it is new and recorded as derived from `e`, and under `Ids::Kept` it
        // takes `e`'s id. The recording opens at function entry because the `Var` arm returns
        // early.
        let _g = crate::ccl::provenance::enter(
            e.node_id(),
            "subst.transport",
            crate::ccl::provenance::Nature::Machinery,
        );
        // A projection of a binder discharged to a tuple former is that former's component:
        // a function of several parameters applied to the tuple of its arguments reads each
        // parameter as its argument.
        if let Some(component) = self.discharged_component(e) {
            return Mapping::Discharge(Rc::new(component)).as_expr(&e.ty, self.ids);
        }
        let node = match &e.node {
            Var(n) => match self.binders.get(n) {
                // A renamed reference stands where the occurrence stood, so it takes the
                // occurrence's type under this same substitution: the type can name a binder
                // the substitution discharges at once with the rename.
                Some(repl @ Mapping::Rename(_)) => {
                    return repl.as_expr(&self.apply_type_in(vars, &e.ty), self.ids);
                }
                // A discharged term carries its own type/annotation, so return it wholesale
                // rather than rebuilding `e`.
                Some(repl) if !matches!(repl, Mapping::Join(..)) => {
                    return repl.as_expr(&e.ty, self.ids);
                }
                _ => Var(n.clone()),
            },

            // The cast target is a type slot `map_children` cannot reach;
            // its refinement predicate is a primary anchor.
            Cast { value, target } => Cast {
                value: Box::new(self.apply_expr_in(vars, value)),
                target: target.clone(),
            },

            // The target name is a *use* of the feed-place binder (these
            // nodes exist only pre-channelize; transport runs during inference,
            // but the uniform engine handles them for the pre-inference
            // ports). A var-shaped mapping renames the place; a discharge
            // to a non-variable term has no Feed/Define shape to land in, so
            // the stale place is kept for channelize's own
            // `UnboundDeferPlace` boundary to report (feeding a lambda
            // parameter is user-reachable: `\d, v -> d << v`).
            Feed {
                name_occurrence,
                name,
                value,
                row,
                site,
            } => {
                let (name, value) = self.apply_place_use(vars, name, value);
                Feed {
                    name_occurrence: name_occurrence.copied(self.ids),
                    name,
                    value,
                    row: row.clone(),
                    site: site.clone(),
                }
            }
            Define {
                name_occurrence,
                name,
                value,
            } => {
                let (name, value) = self.apply_place_use(vars, name, value);
                Define {
                    name_occurrence: name_occurrence.copied(self.ids),
                    name,
                    value,
                }
            }
            // The write target is a use of the mutable variable's binding,
            // renamed exactly like a Feed target (a discharge to a
            // non-variable term keeps the stale name for the phase's own
            // residue checks to report).
            MutWrite { place, value } => MutWrite {
                place: self.apply_place_indices(vars, place),
                value: Box::new(self.apply_expr_in(vars, value)),
            },
            Borrow(place) => Borrow(self.apply_place_indices(vars, place)),

            Lambda { params, body } => {
                // Domain refinements ride each param's *type* (a
                // `Type::Refinement`); `apply_type_slots` rewrites those slots
                // below, under the unrestricted substitution.
                let inner = params
                    .iter()
                    .fold(self.clone(), |s, p| s.under_binder(&p.name, body));
                let body = Box::new(inner.apply_expr_in(vars, body));
                let params = params.iter().map(|p| p.copied(self.ids)).collect();
                Lambda { params, body }
            }

            // The loop target binds only in the body; the source sees the
            // outer scope — same discipline as `Lambda`.
            For {
                position,
                target,
                iter,
                body,
            } => {
                let iter = Box::new(self.apply_expr_in(vars, iter));
                let outer = self.under_binder(position, body);
                let inner = outer.under_binder(&target.name, body);
                let body = Box::new(inner.apply_expr_in(vars, body));
                For {
                    position: position.clone(),
                    target: target.copied(self.ids),
                    iter,
                    body,
                }
            }

            Let {
                binding,
                bound_expr,
                body,
            } => {
                let bound_expr = Box::new(self.apply_expr_in(vars, bound_expr));
                let inner = self.under_binder(&binding.name, body);
                let body = Box::new(inner.apply_expr_in(vars, body));
                Let {
                    binding: binding.copied(self.ids),
                    bound_expr,
                    body,
                }
            }

            LetRec { bindings, body } => {
                // Mutual recursion: every group binder is in scope in every
                // binding body AND the letrec body, so all of them shadow the
                // substitution throughout the group.
                let inner = self.shadow_all(bindings.iter().map(|(b, _)| &b.name));
                LetRec {
                    bindings: bindings
                        .iter()
                        .map(|(b, def)| (b.copied(self.ids), inner.apply_expr_in(vars, def)))
                        .collect(),
                    body: Box::new(inner.apply_expr_in(vars, body)),
                }
            }

            Case {
                scrutinee,
                branches,
                refuted,
            } => {
                let scrutinee = scrutinee
                    .as_ref()
                    .map(|s| Box::new(self.apply_expr_in(vars, s)));
                let branches = branches
                    .iter()
                    .map(|b| {
                        // A structural pattern binds its payload name inside the
                        // branch's guard and body; a guard-only branch binds
                        // nothing, which `shadow_all` handles as the empty scope.
                        let inner = self.shadow_all(b.pattern.iter().map(|p| &p.binding.name));
                        Branch {
                            pattern: b.pattern.copied(self.ids),
                            guard: inner.apply_expr_in(vars, &b.guard),
                            body: inner.apply_expr_in(vars, &b.body),
                        }
                    })
                    .collect();
                Case {
                    scrutinee,
                    branches,
                    refuted: refuted.clone(),
                }
            }

            // No binder *crossing* to guard: recurse structurally into child
            // terms. `MutDecl` lands here and does declare a binder, so the
            // binder-type slots are rewritten on the way out like everywhere else.
            _ => {
                let mut child = e.copied(self.ids);
                child.map_children(|c| self.apply_expr_in(vars, &c));
                self.apply_type_slots(vars, &mut child);
                self.apply_staged(vars, &mut child);
                // The copy carries `e`'s own capabilities unsubstituted, and the wrapper adds
                // their substituted form: a key this substitution restates would stay in the
                // old form beside the new one.
                child.own_capabilities = crate::ccl::capabilities::Capabilities::none();
                return child;
            }
        };
        // A binder-introducing node keeps `e`'s id under `Ids::Kept`, as the arm above copies
        // every other node. Under `Ids::Fresh` it is minted through `Expr::new`, so the mint is
        // visible to the recorder: a raw `node_id: NodeId::fresh()` would give the node an
        // identity with no recorded birth, which reads downstream as a node no step produced.
        let mut out = match self.ids {
            Ids::Kept => TypedExpr::preserve(e.node_id, node),
            Ids::Fresh => TypedExpr::new(node),
        }
        .with_ty(e.ty.clone());
        out.user_annotation = e.user_annotation.clone();
        self.apply_type_slots(vars, &mut out);
        match &mut out.node {
            MutWrite { place, .. } | Borrow(place) => {
                self.retarget_place(place);
                out.absorb_children_capabilities_in(vars);
            }
            _ => {}
        }
        out
    }

    /// The conditional `e` stages where it is a realized node ([`TypedExprNode::Realized`]),
    /// under this substitution as its legs are: it reads the binders they read, and normal form
    /// reads the node as it.
    fn apply_staged(&self, vars: &mut dyn Vars, e: &mut TypedExpr) {
        if let TypedExprNode::Realized { staged, .. } = &mut e.node {
            *staged = Rc::new(self.apply_expr_in(vars, staged));
        }
    }

    /// Transport every carried type slot through the same inventory as in-place rewriting.
    /// Child terms have already been transported under their binder crossings.
    fn apply_type_slots(&self, vars: &mut dyn Vars, e: &mut TypedExpr) {
        if self.is_id() {
            return;
        }
        e.walk_ambient_type_slots_mut(|ty| *ty = self.apply_type_in(vars, ty));
        if let TypedExprNode::For {
            position, target, ..
        } = &mut e.node
        {
            let names = || std::iter::once(position.as_ref());
            target.ty = self
                .under_type_names(names(), &target.ty)
                .apply_type_go(vars, &target.ty);
            if let Some(annotation) = &mut target.user_annotation {
                annotation.ty = self
                    .under_type_names(names(), &annotation.ty)
                    .apply_type_go(vars, &annotation.ty);
            }
        }
    }

    fn apply_place_indices(
        &self,
        vars: &mut dyn Vars,
        place: &crate::ccl::place::Place,
    ) -> crate::ccl::place::Place {
        use crate::ccl::place::{Place, Projection};
        Place {
            root: place.root.clone(),
            occurrence: place.occurrence.copied(self.ids),
            root_ty: place.root_ty.clone(),
            path: place
                .path
                .iter()
                .map(|step| match step {
                    Projection::Field { key, occurrence } => Projection::Field {
                        key: key.clone(),
                        occurrence: occurrence.copied(self.ids),
                    },
                    Projection::Index(key) => {
                        Projection::Index(Box::new(self.apply_expr_in(vars, key)))
                    }
                })
                .collect(),
            reads_entry: place.reads_entry,
        }
    }

    /// Apply the root mapping after rewriting the original path's indices. The
    /// substituted prefix is already spelled in the destination scope.
    fn retarget_place(&self, place: &mut crate::ccl::place::Place) {
        if let Some(Mapping::Discharge(term)) = self.binders.get(&place.root)
            && let TypedExprNode::Borrow(prefix) = &term.node
        {
            place.prefix_with(prefix, self.ids);
        } else if let Some(to) = self.retarget(&place.root) {
            place.root = to;
        }
    }

    /// Rewrite a `Feed`/`Define` place use (see the `Feed` arm above for
    /// the non-variable-discharge rationale).
    fn apply_place_use(
        &self,
        vars: &mut dyn Vars,
        name: &Name,
        value: &TypedExpr,
    ) -> (Name, Box<TypedExpr>) {
        (
            self.place_target(name),
            Box::new(self.apply_expr_in(vars, value)),
        )
    }

    /// The name this substitution retargets a *name position* to, or `None` when
    /// it leaves the position alone: an unmapped name, or one mapped to a
    /// non-variable term (a place target or a channel domain can only hold a name, so
    /// a compound discharge has nothing to write there — see the `Feed` arm of
    /// [`Self::apply_expr_inner`]).
    ///
    /// Distinguishing "unchanged" from "changed to the same thing" is what lets
    /// the in-place mode visit every name occurrence in the tree without a
    /// [`Name`] clone per node.
    fn retarget(&self, name: &Name) -> Option<Name> {
        self.binders.get(name)?.var_target()
    }

    /// The place-rename half of [`Self::apply_place_use`], shared with the
    /// type-slot walks: [`Self::retarget`] with the unchanged case spelled out
    /// as the original name, for the rebuilding callers that need a value.
    fn place_target(&self, name: &Name) -> Name {
        self.retarget(name).unwrap_or_else(|| name.clone())
    }

    /// `capabilities` under this substitution ([`Self::retarget_capabilities`]), restated in the
    /// family of a root cell where a parameter is retargeted to one: `Write(p)` becomes
    /// `WriteCell(c)` and a read of `p` a read of the cell's history.
    fn apply_capabilities(
        &self,
        capabilities: &crate::ccl::capabilities::Capabilities,
    ) -> crate::ccl::capabilities::Capabilities {
        let retargeted = self.retarget_capabilities(capabilities);
        let cells: Vec<Name> = self
            .binders
            .values()
            .filter_map(|m| match m {
                Mapping::Discharge(term) => match &term.node {
                    TypedExprNode::Var(x)
                        if term
                            .ty
                            .history_parts()
                            .is_some_and(|(domain, _, _)| domain.is_txn()) =>
                    {
                        Some(x.clone())
                    }
                    TypedExprNode::Borrow(place)
                        if place.root_ty.as_deref().is_some_and(|ty| {
                            ty.history_parts()
                                .is_some_and(|(domain, _, _)| domain.is_txn())
                        }) =>
                    {
                        Some(place.root.clone())
                    }
                    _ => None,
                },
                _ => None,
            })
            .collect();
        if cells.is_empty() {
            retargeted
        } else {
            retargeted.in_cell_family(&|x| cells.contains(x))
        }
    }

    pub(crate) fn footprint_key(&self, name: &Name) -> Option<crate::ccl::place::EvaluatedKey> {
        use crate::ccl::place::EvaluatedKey;
        match self.binders.get(name) {
            None => Some(EvaluatedKey::Value(name.clone())),
            Some(Mapping::Rename(to)) => Some(EvaluatedKey::Value(to.clone())),
            Some(Mapping::Discharge(term)) => EvaluatedKey::of(term),
            Some(Mapping::Let(term)) => EvaluatedKey::of(term),
            Some(Mapping::Join(..)) => None,
        }
    }

    /// `capabilities` under this substitution. A capability names a mutable variable or a feed: one
    /// mapped to a variable or lent path is retargeted to that root. A discharge to a value
    /// eliminates the capability's place, as when `mut_elim` replaces an induction variable by
    /// what it holds.
    fn retarget_capabilities(
        &self,
        capabilities: &crate::ccl::capabilities::Capabilities,
    ) -> crate::ccl::capabilities::Capabilities {
        if !self.binders.keys().any(|k| capabilities.names(k)) {
            return capabilities.clone();
        }
        capabilities.mapped(
            &|name: &Name| match self.binders.get(name) {
                None => Some(name.clone().into()),
                Some(Mapping::Discharge(term)) if matches!(term.node, TypedExprNode::Borrow(_)) => {
                    let TypedExprNode::Borrow(place) = &term.node else {
                        unreachable!()
                    };
                    Some(place.footprint())
                }
                Some(mapping) => mapping.var_target().map(Into::into),
            },
            &|name| self.footprint_key(name),
        )
    }

    /// Apply this substitution to a term **in place** — the pass-level mode
    /// (see module docs). Same traversal and shadowing rules as
    /// [`Self::apply_expr`], but refinement predicates are *rebuilt* (fresh
    /// `Rc`s) rather than mutated; `memo` re-points every occurrence that
    /// shared one predicate term at the same rebuilt term, so the rewrite is
    /// observed uniformly across the tree. `Compose` node types have their
    /// **ends** recomputed from the rewritten elements (substituting a `Var` whose
    /// type was an unresolved placeholder can concretize the element types; the
    /// `Compose.ty == Fun(first_domain, last_codomain)` invariant must follow) —
    /// the function type's `FunKind` and Pi binder are preserved, since those belong to
    /// the composition and not to its elements.
    pub fn rewrite_expr_in(&self, vars: &mut dyn Vars, e: &mut TypedExpr) {
        debug_assert!(!self.lets_act_on(e), "{LET_IN_A_TERM}");
        if !self.elims.is_empty() {
            return self.without_elim(vars).rewrite_expr_in(vars, e);
        }
        if self.is_id() {
            return;
        }
        self.rewrite_expr_go(vars, e, &PredMemo::copying(self.ids));
    }

    /// [`Self::rewrite_expr_in`] outside every typing run, through
    /// [`Closed`](crate::ccl::infer::solver::Closed).
    pub fn rewrite_expr(&self, e: &mut TypedExpr) {
        self.rewrite_expr_in(&mut Closed::default(), e)
    }

    /// Substitute in place only if the binder occurs free. The stored template
    /// preserves IDs; replacing occurrences retain their root IDs and freshen
    /// replacement interiors. A vacuous substitution does not clone the template.
    pub fn discharge_in_place_in(
        vars: &mut dyn Vars,
        e: &mut TypedExpr,
        binder: &Name,
        term: &TypedExpr,
    ) {
        if !is_free(binder, e) {
            return;
        }
        // The template itself is not placed in the tree; each replacement is
        // materialized by as_expr_preserving.
        Subst::discharge(binder.clone(), term.clone_preserving_ids()).rewrite_expr_in(vars, e);
    }

    /// [`Self::discharge_in_place_in`] outside every typing run, through
    /// [`Closed`](crate::ccl::infer::solver::Closed).
    pub fn discharge_in_place(e: &mut TypedExpr, binder: &Name, term: &TypedExpr) {
        Self::discharge_in_place_in(&mut Closed::default(), e, binder, term)
    }

    /// Apply an environment simultaneously in one expression traversal.
    ///
    /// Only free keys are copied into the substitution. Replacements are not
    /// recursively substituted by other entries: `{a ↦ b, b ↦ 0}` maps a to b.
    /// Sequential single-key substitution would have different semantics.
    ///
    /// Occurrence roots retain IDs; replacement interiors are copied as `ids` states.
    /// The typedness and capture assertions remain active in release builds.
    /// See `src/ccl/design/provenance.md`, "Duplication", for placement identities.
    pub fn discharge_env_in_place_in(
        vars: &mut dyn Vars,
        mut e: TypedExpr,
        env: &HashMap<Name, TypedExpr>,
        ids: Ids,
    ) -> TypedExpr {
        let live_names = free_among(env.keys(), &e);
        let live: BTreeMap<Binder, Mapping> = env
            .iter()
            .filter(|(name, _)| live_names.contains(*name))
            .map(|(name, term)| (name.clone(), Mapping::Discharge(Rc::new(term.copied(ids)))))
            .collect();
        Subst::of_binders(live)
            .copying(ids)
            .rewrite_expr_in(vars, &mut e);
        e
    }

    /// [`Self::discharge_env_in_place_in`] outside every typing run, through
    /// [`Closed`](crate::ccl::infer::solver::Closed).
    pub fn discharge_env_in_place(
        e: TypedExpr,
        env: &HashMap<Name, TypedExpr>,
        ids: Ids,
    ) -> TypedExpr {
        Self::discharge_env_in_place_in(&mut Closed::default(), e, env, ids)
    }

    /// Substitute into `ty`, a type standing where `env`'s names are in scope. Include only
    /// environment keys free in it.
    pub fn discharge_env_in_type(
        vars: &mut dyn Vars,
        ty: &Type,
        env: &HashMap<Name, TypedExpr>,
    ) -> Type {
        let free = crate::ccl::free_names::possible_among_in_type(env.keys(), ty);
        if free.is_empty() {
            return ty.clone();
        }
        let live = env.iter().filter(|(name, _)| free.contains(*name));
        Subst::discharging(live, Ids::Fresh).apply_type_in(vars, ty)
    }

    /// Substitute into a detached binding's declared type and optional annotation.
    /// An expression walk cannot reach a binding held separately from its definition.
    /// Both slots are in the enclosing scope, so this does not shadow the binding's
    /// own name. Include only environment keys free in either slot.
    pub fn discharge_env_in_binder_in(
        vars: &mut dyn Vars,
        b: &mut TypedBinding,
        env: &HashMap<Name, TypedExpr>,
    ) {
        let live: BTreeMap<Binder, Mapping> = env
            .iter()
            .filter(|(name, _)| {
                is_free_in_type(name, &b.ty)
                    || b.annotation_ty().is_some_and(|a| is_free_in_type(name, a))
            })
            .map(|(name, term)| (name.clone(), Mapping::Discharge(Rc::new(term.duplicate()))))
            .collect();
        if live.is_empty() {
            return;
        }
        let subst = Subst::of_binders(live);
        b.ty = subst.apply_type_in(vars, &b.ty);
        if let Some(annotation) = &mut b.user_annotation {
            annotation.ty = subst.apply_type_in(vars, &annotation.ty);
        }
    }

    /// [`Self::discharge_env_in_binder_in`] outside every typing run, through
    /// [`Closed`](crate::ccl::infer::solver::Closed).
    pub fn discharge_env_in_binder(b: &mut TypedBinding, env: &HashMap<Name, TypedExpr>) {
        Self::discharge_env_in_binder_in(&mut Closed::default(), b, env)
    }

    fn rewrite_expr_go(&self, vars: &mut dyn Vars, e: &mut TypedExpr, memo: &PredMemo<Subst>) {
        if !self.acts_on(vars, e) {
            return;
        }
        // A projection of a binder discharged to a tuple former is that former's component,
        // built at the projection's own id as a replaced `Var` is.
        if let Some(component) = self.discharged_component(e) {
            *e = Mapping::Discharge(Rc::new(component))
                .as_expr_preserving(e.node_id, &e.ty, self.ids);
            e.absorb_children_capabilities_in(vars);
            return;
        }
        // A mapped `Var` is replaced wholesale (the replacement carries its
        // own type and annotation), so handle it before rewriting `e`'s own
        // slots. An *unmapped* `Var` falls through: its type slots may still
        // carry the substituted binder in a refinement predicate.
        if let TypedExprNode::Var(n) = &e.node
            && let Some(repl) = self.binders.get(n)
            && !matches!(repl, Mapping::Join(..))
        {
            // Root-carry: the replacement ROOT is built at the occurrence's own
            // id — a *preserve*, so the root inherits the occurrence's
            // span/attribution (the use-site), unique per occurrence by
            // construction.
            // A renamed reference takes the occurrence's type under this substitution, as in
            // the transport mode.
            let occurrence_ty = match repl {
                Mapping::Rename(_) => self.apply_type_in(vars, &e.ty),
                _ => e.ty.clone(),
            };
            // The occurrence's read, renamed, stays with what replaces it.
            let own = self.apply_capabilities(&e.own_capabilities);
            *e = repl.as_expr_preserving(e.node_id, &occurrence_ty, self.ids);
            e.own_capabilities =
                crate::ccl::capabilities::of_parts_in(vars, &[&e.own_capabilities, &own]);
            e.absorb_children_capabilities_in(vars);
            return;
        }
        // *Every* type slot the node carries, not just `ty` and the annotation: a
        // `Cast`'s `target` and each binder's declared type hold their own
        // predicate `Rc`s, so rewriting only `ty` leaves those stale against it —
        // the same defect the retype walk had. A binder's own type is in the
        // *enclosing* scope (a binder does not bind in its own type), so the
        // unrestricted substitution is the right one for it, and the binder
        // crossings below still only guard the children.
        e.walk_ambient_type_slots_mut(|ty| self.rewrite_type_go(vars, ty, memo));
        if let TypedExprNode::For {
            position, target, ..
        } = &mut e.node
        {
            let scoped = self.shadow(position);
            scoped.assert_no_capture(position);
            scoped.rewrite_type_go(vars, &mut target.ty, memo);
            if let Some(annotation) = &mut target.user_annotation {
                scoped.rewrite_type_go(vars, &mut annotation.ty, memo);
            }
        }
        e.own_capabilities = self.apply_capabilities(&e.own_capabilities);

        // Capture-avoiding descent, plus the node's own name occurrences. Which
        // children a binder scopes over, and which names a node mentions of its
        // own, are not decided here — `crate::ccl::scope` is the crate's one
        // statement of CCL's binding structure, and folding over it is what
        // keeps a newly-added node from silently escaping both.
        //
        // The restriction and its Barendregt check are per *scope*, not per
        // child: the walk opens a scope once for the whole run of children it
        // covers, so a `LetRec` group of n binders pays n checks rather than
        // n * (n + 1). Each check walks every `Discharge` replacement term, so
        // per-child would be quadratic in the group's width. An ambient scope
        // needs no special case: `shadow_all` borrows and the recursive call is
        // the unrestricted one.
        //
        // Inertness is *not* pre-tested here. The recursive call opens with the
        // same test against the same substitution, so testing it here would walk
        // every child subtree twice — and returning early on it would skip the
        // Barendregt assertion, which is the tripwire for a broken
        // uid-preservation invariant and should fire wherever the binder is
        // crossed, not only where the substitution happens to be live.
        let mut scoped: Cow<'_, Subst> = Cow::Borrowed(self);
        for_each_scoped_item_mut(e, &mut |item| match item {
            ScopedItemMut::Scope(binders) => {
                scoped = self.shadow_all(binders);
                for b in binders {
                    scoped.assert_no_capture(b);
                }
            }
            ScopedItemMut::Child(child) => scoped.rewrite_expr_go(vars, child, memo),
            // A place node's write target is a *use* of the binder that
            // introduced it, so a var-shaped mapping retargets it. (A `Var`
            // occurrence the substitution maps never reaches here — it was
            // replaced wholesale above — and `retarget` leaves an unmapped one
            // alone without so much as a clone.)
            ScopedItemMut::VarRef(name) => {
                if let Some(to) = self.retarget(name) {
                    *name = to;
                }
            }
            ScopedItemMut::PlaceRef(place) => self.retarget_place(place),
            // A mutable variable key is a field label, not a variable occurrence:
            // nothing a term substitution acts on.
            ScopedItemMut::KeyRef(_) => {}
        });
        self.apply_staged(vars, e);
        // A term substituted below brings what it does to every node it now stands under.
        e.absorb_children_capabilities_in(vars);

        // `Compose`'s type is derived from its elements, so rewriting them can
        // concretize it (substituting a `Var` whose type was a placeholder).
        //
        // `fun_like`, not `fun`: only the function type's *ends* are derived from the
        // elements. Its `FunKind` and any Pi binder are properties of the
        // composition itself, and `Type::fun` answers `Compute`/`None` for both —
        // so rebuilding with it silently downgrades a data collection `⤇` to a
        // compute function `⇒` and drops a dependent binder, on every `Compose` a
        // live substitution happens to reach
        // (`src/ccl/design/type-inference.md`, "4.6 Data vs compute functions").
        //
        // A last morphism whose codomain reads its own binder is read at each position, by
        // the rule for chains ([`crate::ccl::ccl_utils::chain_type_of`]).
        if let TypedExprNode::Compose(elts) = &e.node
            && let (Some(first), Some(last)) = (elts.first(), elts.last())
            && let (Some(d), Some(c)) = (first.ty.domain(), last.ty.codomain())
        {
            let stated = Type::fun_like_in(vars, &e.ty, at_own_witnesses(d, &e.ty, &first.ty), c);
            e.ty = crate::ccl::ccl_utils::chain_type_of(vars, elts, stated);
        }
    }

    /// The Barendregt no-capture invariant at a binder crossing (see
    /// [`Self::under_binder`] for why capture is impossible by convention).
    fn assert_no_capture(&self, binder: &Name) {
        #[cfg(test)]
        capture_assert_probe::bump();
        assert!(
            !self.range_mentions(binder),
            "Barendregt violation: substitution range mentions binder `{binder:?}` it passes \
             under — a fresh uid was minted outside lowering, or a copy broke uid preservation"
        );
    }

    fn rewrite_type_go(&self, vars: &mut dyn Vars, ty: &mut Type, memo: &PredMemo<Subst>) {
        match ty {
            Type::BoundedHole(t) => self.rewrite_type_go(vars, t, memo),
            Type::Base(_)
            | Type::UIntRange(_)
            | Type::DataSource(_)
            | Type::Undetermined(_)
            | Type::Txn(_)
            | Type::Hole
            | Type::SharedHole(_)
            // A witness reference is a type-level binder occurrence, never a term
            // binder the substitution acts on.
            | Type::WitnessRef(_)
            // A type parameter names no term binder; its bound is a child of the
            // `Poly` that declares it, reached by the arm below.
            | Type::Param(_)
            | Type::BarrierHole(_) => {}
            // A projected sum and a family's arguments are terms the type holds, each rebuilt
            // once per substitution as a predicate is. They bind no element, so the
            // substitution acts on each whole, and as on a collection's domain, which a witness
            // projection is wherever it stands ([`Self::in_data_domain`]).
            Type::CollectionProjection(_) | Type::FamilyApp(_) => {
                let s = self.in_data_domain();
                for held in ty.held_terms_mut() {
                    memo.rebuild(held, &s, |term| {
                        if !s.acts_on(vars, term) {
                            return false;
                        }
                        s.rewrite_expr_go(vars, term, memo);
                        true
                    });
                }
            }
            Type::Infer(v) => *ty = self.suspended(vars.solver_mut(), v),
            Type::Poly(poly) => Rc::make_mut(poly)
                .types_mut()
                .for_each(|t| self.rewrite_type_go(vars, t, memo)),

            // a nominal channel domain names its defer
            // binder, so a place rename (`x ↦ y` on beta-reduction /
            // alias-inlining) must retarget it exactly like a `Feed` target —
            // otherwise the type slot would keep naming the dead binder.
            Type::ChanDom(name, _) => *name = self.place_target(name),

            // A transient place type (an `Overwrite` erased by the unified phase,
            // a `Feed` by `channelize`): rewrite both children in place. Renaming
            // does not cross the kind — the value and domain are ordinary types.
            Type::History { function, .. } => self.rewrite_type_go(vars, function, memo),

            Type::Fun {
                binder,
                fun_kind,
                domain,
                codomain,
                capabilities,
            } => {
                for w in fun_kind.witnesses_mut() {
                    for t in w.types_mut() {
                        self.rewrite_type_go(vars, t, memo);
                    }
                }
                self.rewrite_type_go(vars, domain, memo);
                let inside = self.under_pi(vars, 1);
                *capabilities = inside.apply_capabilities(capabilities);
                inside.under_type_names(binder.names(), codomain)
                    .rewrite_type_go(vars, codomain, memo);
            }

            // The definition is rewritten once, as a held term, and the body under the binder,
            // which the definition does not read.
            Type::Let(l) => {
                let l = Rc::make_mut(l);
                memo.rebuild(l, self, |term| {
                    if !self.acts_on(vars, term) {
                        return false;
                    }
                    self.rewrite_expr_go(vars, term, memo);
                    true
                });
                // A type `let`'s binder names its definition, so a placed term reading the name
                // reads that definition inside the `let` as outside it, as a term planning builds
                // out of a predicate does ([`crate::ccl::infer::solver::compact::TypeLetNames`]).
                let restricted = self.shadow(&l.name).acting_on_type(&l.body);
                restricted.rewrite_type_go(vars, &mut l.body, memo);
            }

            Type::Refinement(base, refinements) => {
                // The refinement implicitly binds REFINEMENT_BINDER in its bare
                // predicate, so the substitution acts *under* that binder
                // ([`Self::under_element`]).
                let restricted = self.under_element(vars);
                // `restricted` is the memo's context: an entry is reused only for
                // an occurrence under the *same* active substitution, so a rebuild
                // made outside a scope that shadows a substituted binder is never
                // served to an occurrence inside it (and a vacuous decision made
                // inside is never served outside). That is what makes threading one
                // memo across binder crossings correct — see `PredMemo`.
                refinements.rewrite_each(|_, r| {
                    memo.rebuild(r, &restricted, |pred| {
                        if !restricted.acts_on(vars, pred) {
                            // Vacuous: the substitution acts on nothing here, so report
                            // no change and keep the original `Rc` — a predicate this
                            // substitution merely walks past stays shared with its other
                            // occurrences (mirroring `force_refinement`'s transport
                            // path). Memoizing the decision also makes this `is_free`
                            // scan run once per distinct predicate, not per occurrence.
                            return false;
                        }
                        restricted.rewrite_expr_go(vars, pred, memo);
                        // Keep the predicate marker-free: a substituted collection may
                        // carry a term-tree `iterate` marker that must not leak into a
                        // type (see `strip_iterate_markers` and the `force_refinement`
                        // twin). Only the rewritten path needs it — a marker arrives
                        // *through* the substitution, so the vacuous path above, which
                        // rewrites nothing and keeps the original `Rc`, has none to strip.
                        *pred = strip_iterate_markers(pred, restricted.ids);
                        true
                    });
                });
                self.rewrite_type_go(vars, base, memo);
            }

            Type::Tuple(ts) | Type::OpenTuple(ts) => {
                ts.iter_mut().for_each(|t| self.rewrite_type_go(vars, t, memo))
            }
            // A component's name binds the components after it, as a `Fun`'s binds
            // its codomain.
            // Each component under the earlier components' names, restricted as in the
            // structural mode.
            Type::DepTuple(cs) => {
                let mut restricted = self.clone();
                let mut entered: Vec<Name> = Vec::new();
                for (depth, (name, t)) in cs.iter_mut().enumerate() {
                    let acting = restricted.acting_on_type(t);
                    for b in &entered {
                        acting.assert_no_capture(b);
                    }
                    acting
                        .under_pi(vars, depth as u32)
                        .rewrite_type_go(vars, t, memo);
                    if let Some(b) = name {
                        restricted = restricted.shadow(b);
                        entered.push(b.clone());
                    }
                }
            }
            // Family index domains read the earlier names of the telescope. The body's
            // references to all indices are closed, as a `Fun`'s codomain is.
            Type::Family { binders, body } => {
                let mut restricted = self.clone();
                let mut entered = Vec::new();
                for (name, t) in binders.iter_mut() {
                    let acting = restricted.acting_on_type(t);
                    for b in &entered {
                        acting.assert_no_capture(b);
                    }
                    acting.rewrite_type_go(vars, t, memo);
                    if let Some(b) = name {
                        restricted = restricted.shadow(b);
                        entered.push(b.clone());
                    }
                }
                self.under_type_names(binders.iter().filter_map(|(n, _)| n.as_ref()), body)
                    .under_pi(vars, binders.len() as u32)
                    .rewrite_type_go(vars, body, memo);
            }
            Type::Nominal(_, ts) => ts.iter_mut().for_each(|t| self.rewrite_type_go(vars, t, memo)),
            Type::Split { input, output } => {
                self.rewrite_type_go(vars, input, memo);
                self.rewrite_type_go(vars, output, memo);
            }
            Type::Record(fs) => fs
                .iter_mut()
                .for_each(|(_, t)| self.rewrite_type_go(vars, t, memo)),
            Type::Variant(tags, _) => tags
                .iter_mut()
                .for_each(|(_, t)| self.rewrite_type_go(vars, t, memo)),

        }
    }

    /// Restrict this substitution so it does not act on `binder`, returning the
    /// substitution to use inside its scope.
    ///
    /// Capture cannot happen: under the Barendregt convention nothing free in
    /// a substitution's range can collide with a binder bound inside the
    /// target term (binder uids are minted once at lowering; copies preserve
    /// them, so a range name and an inner binder are the same `Name` only if
    /// they are the same binder — and a binder's scope cannot nest inside
    /// itself). Capture is therefore asserted rather than α-renamed, so no
    /// fresh names are minted on any equality-mediated path and the same
    /// discharge applied twice yields the same term.
    ///
    /// A type binder's scope can nest inside a type binding the same name: a chain's type
    /// holds its earlier morphisms, whose types bind the name lambda elimination gave every
    /// morphism it built from one lambda. The assertion is made for the entries that act inside
    /// the binder's scope ([`Self::under_type_names`], and the dependent-tuple arms), where a
    /// collision would capture.
    fn under_binder(&self, binder: &Name, body: &TypedExpr) -> Subst {
        let restricted = self.shadow(binder);
        // If no substituted binder occurs free in the body, the substitution
        // is inert there — return the identity so the body is left untouched.
        if !restricted.binders.keys().any(|k| is_free(k, body)) {
            return Subst::id();
        }
        restricted.assert_no_capture(binder);
        restricted
    }

    /// Rewrite a refinement's predicate by this substitution. A no-op clone
    /// under the identity.
    ///
    /// Refinements compare by *structural predicate equality*, so the same
    /// discharge applied in two places — the solver's coalesce walk and the
    /// post-inference check's reconstruction — rewrites the predicate to the
    /// same term and the resulting refinements compare equal, letting the
    /// check's reconcile pass. Two *different* discharges of one polymorphic
    /// refinement — `g(0)` vs `g(1)` — rewrite to structurally distinct
    /// predicates and stay distinguished for the same reason (O4).
    ///
    /// A `let` exit is never discharged into a predicate: a caller forcing a refinement that
    /// reads one holds it ([`Self::force_refinement_holding`]), and reaching one here panics.
    pub fn force_refinement(
        &self,
        vars: &mut dyn Vars,
        r: &crate::ccl::Refinement,
    ) -> crate::ccl::Refinement {
        if self.has_lets() {
            let (forced, read) = self.force_refinement_holding(vars, r);
            if let Some((name, _)) = read.first() {
                panic!(
                    "a refinement forced through a `let` exit reads its binder `{name}`; the \
                     caller holds the exits it reads (`Subst::force_refinement_holding`)"
                );
            }
            return forced;
        }
        if !self.elims.is_empty() {
            return self.without_elim(vars).force_refinement(vars, r);
        }
        if self.is_id() {
            return r.clone();
        }
        with_transport_memo(vars, |vars| self.force_refinement_scoped(vars, r))
    }

    /// [`Self::force_refinement`] holding the `let` exits: the predicate keeps reading each held
    /// binder by name, and the exits it reads come back with it, outermost first
    /// ([`Self::lets_read_by`]), for the caller to hold around the position the refinement
    /// lands in.
    pub(crate) fn force_refinement_holding(
        &self,
        vars: &mut dyn Vars,
        r: &crate::ccl::Refinement,
    ) -> (crate::ccl::Refinement, Vec<(Name, Rc<HeldTerm>)>) {
        let forced = self.without_lets().force_refinement(vars, r);
        if !self.has_lets() {
            return (forced, Vec::new());
        }
        let lets = self.lets_read_by(crate::ccl::ccl_utils::free_names(&forced.predicate));
        (forced, lets)
    }

    fn force_refinement_scoped(
        &self,
        vars: &mut dyn Vars,
        r: &crate::ccl::Refinement,
    ) -> crate::ccl::Refinement {
        // The refinement binds its element, so the substitution acts under that binder,
        // where each element reference it acts on or puts in place is one refinement
        // further out ([`Self::under_element`]).
        // A joined binder has no term to put in the predicate: a caller that reaches here
        // with a refinement naming one is keeping it ([`Mapping::Join`]).
        let restricted = self.without_joins().under_element(vars);
        // Vacuous (no substituted binder occurs free anywhere in the
        // predicate — value or nested type slots): keep the original
        // refinement, *sharing its predicate `Rc`*. The shared `Rc` is what
        // keeps a vacuously-transported refinement pointer-equal to its
        // source, so the `PartialEq` fast path and any downstream identity
        // dedup still see one predicate.
        //
        // One application shares one answer per predicate, as the in-place mode's `PredMemo`
        // does: every occurrence of a shared predicate reached under the same substitution is
        // the same term once rewritten, and the same one kept where the substitution is
        // vacuous, so neither the rewrite nor the scan deciding vacuity repeats per occurrence
        // ([`with_transport_memo`]).
        if let Some(answer) = transport_memo_get(vars, &r.predicate, &restricted) {
            return answer;
        }
        let answer = if restricted.acts_on(vars, &r.predicate) {
            let rewritten = restricted.force_acting_refinement(vars, r);
            // Check discharged names in the predicate's scope. Its element indices are one
            // deeper, and a replacement may introduce a name from the destination scope.
            #[cfg(debug_assertions)]
            for (b, m) in &restricted.binders {
                if matches!(m, Mapping::Discharge(_) | Mapping::Let(_))
                    && !restricted.range_mentions(b)
                {
                    debug_assert!(
                        !is_free(b, &rewritten.predicate),
                        "discharged binder `{b}` still free after substitution into predicate",
                    );
                }
            }
            rewritten
        } else {
            r.clone()
        };
        transport_memo_put(vars, &r.predicate, restricted, &answer);
        answer
    }

    /// [`Self::force_refinement`]'s rewrite of a refinement this substitution, already under
    /// the element binder, acts on.
    fn force_acting_refinement(
        &self,
        vars: &mut dyn Vars,
        r: &crate::ccl::Refinement,
    ) -> crate::ccl::Refinement {
        // A refinement predicate is a *denotational* term, so a substituted
        // value must not drag a term-tree `iterate` planning marker into it
        // (the §6.2 move-site discharge of a `let`-bound, iterate-marked
        // collection into a refined domain). Strip the neutral marker so the
        // predicate stays marker-free — otherwise it churns under `simplify`
        // and diverges from inference's pre-marker copy.
        // **Recorded, not preserved.** `born` below installs a *new* `Rc` while
        // the source refinement stays alive behind `r`, so the two terms coexist
        // — this is a derivation, not the in-place replacement `PredMemo::rebuild`
        // performs. Preserving here put the same ids on two simultaneously-live
        // predicate terms, which nothing catches because predicate uniqueness is
        // not asserted; measured at 53 such collisions on `inner_join` alone.
        //
        // The recording names the source predicate's own root, so the rewritten term
        // rows as derived from the term it was substituted out of.
        let new_pred = {
            let _g = crate::ccl::provenance::enter(
                r.predicate.node_id(),
                "subst.force_refinement",
                crate::ccl::provenance::Nature::Machinery,
            );
            strip_iterate_markers(&self.apply_expr_in(vars, &r.predicate), self.ids)
        };

        // A substituted predicate is a new allocation (the transport mode builds rather than
        // rewrites), so `born` is the right spelling, of the source's origin. The vacuous case
        // returned above kept the source's `Rc` instead.
        crate::ccl::Refinement::born(HeldTerm::derived(new_pred, &r.predicate))
    }

    /// This substitution with `binder` removed from its source domain (the
    /// binder shadows the outer mapping inside its scope).
    ///
    /// The witness half rides through untouched: a term binder and a witness binder are
    /// different sorts, and a `Name` shadows nothing in the other one.
    pub fn shadow(&self, binder: &Name) -> Subst {
        if !self.binders.contains_key(binder) {
            return self.clone();
        }
        let mut out = self.clone();
        out.binders.remove(binder);
        out
    }

    /// Read a type let's body with its definition held. The local binder shadows any outer entry
    /// for the same name. The other entries still act on the definition.
    pub(crate) fn under_type_let(
        &self,
        vars: &mut dyn Vars,
        type_let: &crate::ccl::ty::TypeLet,
    ) -> Self {
        let exit = Self::let_exit(type_let.name.clone(), Rc::clone(&type_let.definition));
        let scope = self.shadow(&type_let.name);
        Self::then(vars, &exit, &scope)
    }

    /// This substitution with `ids` removed from its source domain — the Σ mirror of
    /// [`Self::shadow`], applied where a function's binders scope over its body.
    ///
    /// An outer entry keyed on one of `ids` states how this binder is spelled *outside*, in
    /// a kind it corresponds to. Below the function that binds it the name denotes the
    /// binder itself, so carrying the entry on renames occurrences of a bound name to a
    /// sibling scope's spelling and the function binds a name its own domain no longer says.
    pub fn shadow_witnesses(&self, ids: &[crate::ccl::ty::WitnessId]) -> Subst {
        if ids.iter().all(|id| !self.maps_witness(id)) {
            return self.clone();
        }
        let mut out = self.clone();
        out.witnesses.retain(|k, _| !ids.contains(k));
        for e in &mut out.elims {
            if let Elim::Map(m) = e {
                *m = Rc::new(
                    m.iter()
                        .filter(|(k, _)| !ids.contains(k))
                        .map(|(k, v)| (*k, v.clone()))
                        .collect(),
                );
            }
        }
        out
    }

    /// This substitution restricted so it acts on **none** of `binders` — the
    /// whole-scope form of [`Self::shadow`], for the nodes whose binders scope
    /// over a child as a group (a `LetRec`'s mutual-recursion group, a `Case`
    /// branch's payload, an empty list for a child in the node's own scope).
    ///
    /// Returns a borrow when the restriction is vacuous, which is the common
    /// case: a substitution's domain is usually a single binder and the scope
    /// being crossed usually does not name it. Folding [`Self::shadow`] over the
    /// group instead would clone the map once per binder even on a miss, since
    /// `shadow` returns an owned `Subst`.
    ///
    /// The `contains_key` guard is what makes that true and is therefore
    /// load-bearing, not a micro-optimization: `to_mut()` on a `Cow::Borrowed`
    /// clones unconditionally, so calling it before knowing there is something to
    /// remove would allocate on every crossing and the `Cow` would buy nothing.
    pub fn shadow_all<'a>(&self, binders: impl IntoIterator<Item = &'a Name>) -> Cow<'_, Subst> {
        let mut out = Cow::Borrowed(self);
        for b in binders {
            if out.binders.contains_key(b) {
                out.to_mut().binders.remove(b);
            }
        }
        out
    }

    /// Apply this substitution to a **type**, rewriting the term binders that
    /// appear inside refinement predicates. Descends into `Fun` codomains
    /// (shadowing the Pi binder) and refinement predicates. A substitution
    /// that acts on an inference variable creates a suspension.
    ///
    /// A `let` exit ([`Mapping::Let`]) is held rather than substituted: the result holds the
    /// definition once, as `let 𝑥 = 𝑒 in 𝑇`, at the innermost position holding the binder's reads
    /// ([`Self::lets_over`]), and a variable carries the exit on its suspension.
    pub fn apply_type_in(&self, vars: &mut dyn Vars, ty: &Type) -> Type {
        if self.is_id() {
            return ty.clone();
        }
        with_transport_memo(vars, |vars| {
            let out = self.apply_type_inner(vars, ty);
            self.lets_over(vars, out)
        })
    }

    /// [`Self::apply_type_in`] for a part of a type the walk is inside: the `let` exits are held
    /// once, around the whole, so no part holds one of its own.
    fn apply_type_go(&self, vars: &mut dyn Vars, ty: &Type) -> Type {
        if self.is_id() {
            return ty.clone();
        }
        self.apply_type_inner(vars, ty)
    }

    /// [`Self::apply_type_in`] outside every typing run, through
    /// [`Closed`](crate::ccl::infer::solver::Closed).
    pub fn apply_type(&self, ty: &Type) -> Type {
        self.apply_type_in(&mut Closed::default(), ty)
    }

    /// [`Elim::Top`] reaching `ty`: the outermost function of `ty` is the sum read through the
    /// term. A settled sum's binders are discharged to the witnesses the value carries, which
    /// opens the slot; a function whose funkind is a variable carries the elimination to its
    /// kind's binders and is plain; a variable suspends. Anything else is not a collection,
    /// and nothing is eliminated.
    fn eliminate_top(
        &self,
        vars: &mut dyn Vars,
        c: &Rc<HeldTerm>,
        rest: &Subst,
        ty: &Type,
    ) -> Type {
        use crate::ccl::ty::FunKind;
        let rest = rest.clone();
        match ty {
            Type::Infer(v) => self.suspended(vars.solver_mut(), v),
            Type::Refinement(base, _) => match rest.apply_type_inner(vars, ty) {
                Type::Refinement(_, refinements) => Type::Refinement(
                    Box::new(self.eliminate_top(vars, c, &rest, base)),
                    refinements,
                ),
                other => other,
            },
            Type::Fun {
                fun_kind: FunKind::Data(Some(ws)),
                ..
            } => rest.discharged_through(ws, c).apply_type_inner(vars, ty),
            Type::Fun {
                fun_kind: FunKind::Var(k),
                ..
            } => {
                let mut into_kind = rest;
                // Resolve the outer function before acting on its parts under the remaining
                // eliminations. A constraint instead projects after aligning the two scopes.
                into_kind
                    .elims
                    .insert(0, Elim::Kind(Rc::clone(k), Rc::clone(c)));
                into_kind.apply_function_type(vars, ty, true)
            }
            _ => rest.apply_type_inner(vars, ty),
        }
    }

    /// Transport the parts of a function. Eliminating an outer witness changes
    /// the key's domain, so its open reads need a new binder in that view.
    fn apply_function_type(&self, vars: &mut dyn Vars, ty: &Type, unboxed: bool) -> Type {
        let Type::Fun {
            binder,
            fun_kind,
            domain,
            codomain,
            capabilities,
        } = ty
        else {
            unreachable!("only a function has a dependent codomain");
        };
        let projected = Box::new(self.apply_domain_go(vars, fun_kind, domain));
        // The clause and codomain cross the same binder. A key can be
        // the only place either of them mentions an outer parameter.
        let inside = self.under_pi(vars, 1);
        let mut under = inside.under_type_names(binder.names(), codomain);
        let binder = if unboxed
            && projected.as_ref() != domain.as_ref()
            && let FunBinder::Whole(source) = binder
        {
            let key = Name::fresh_like(source);
            let domains = &mut vars.solver_mut().binder_domains;
            domains
                .entry(source.clone())
                .or_insert_with(|| (**domain).clone());
            domains.insert(key.clone(), (*projected).clone());
            under
                .to_mut()
                .binders
                .insert(source.clone(), Mapping::Rename(key.clone()));
            FunBinder::Whole(key)
        } else {
            binder.clone()
        };
        let codomain = under.apply_type_go(vars, codomain);
        let fun_kind = if unboxed {
            crate::ccl::ty::FunKind::Data(None)
        } else {
            self.apply_fun_kind(vars, fun_kind)
        };
        Type::Fun {
            binder,
            fun_kind,
            domain: projected,
            codomain: Box::new(codomain),
            capabilities: inside.apply_capabilities(capabilities),
        }
    }

    fn apply_type_inner(&self, vars: &mut dyn Vars, ty: &Type) -> Type {
        if let Some((c, rest)) = self.top_elim() {
            return self.eliminate_top(vars, &c, &rest, ty);
        }
        match ty {
            Type::BoundedHole(t) => Type::BoundedHole(Box::new(self.apply_type_inner(vars, t))),
            Type::Base(_)
            | Type::UIntRange(_)
            | Type::DataSource(_)
            | Type::Undetermined(_)
            | Type::Txn(_)
            | Type::Hole
            | Type::SharedHole(_)
            | Type::Param(_)
            | Type::BarrierHole(_) => ty.clone(),
            Type::Infer(v) => self.suspended(vars.solver_mut(), v),
            Type::Poly(poly) => {
                Type::Poly(Rc::new(poly.map_types(|t| self.apply_type_inner(vars, t))))
            }

            // **A witness reference crosses a scope change here.** The reference names the
            // binder of the sum it was written under; where this substitution records a
            // change of that scope, the reference is respelled in the target's — carrying
            // the target's own handle, so the kind it reports is the target binder's.
            //
            // A binder of a kind being eliminated is the witness the value carries, and the
            // eliminations act on what the witness half leaves: a rename into such a kind's
            // binder arrives at the elimination. Which binders a kind's are is known only once
            // its arity is, so composition cannot fold the two together.
            Type::WitnessRef(w) => match self.witnesses.get(w) {
                Some(WitnessMapping::Rename(to)) => self
                    .eliminated_witness(vars, to)
                    .unwrap_or(Type::WitnessRef(*to)),
                Some(WitnessMapping::Discharge(candidate)) => candidate.clone(),
                None => self
                    .eliminated_witness(vars, w)
                    .unwrap_or_else(|| ty.clone()),
            },

            // The projected sum is a term the type holds: substituted as a term, so a binder
            // the projection leaves projects that binder's definition. A witness projection is
            // a collection's domain wherever it stands, so a binder the substitution joins over
            // is read at the key ([`Self::in_data_domain`]): whether the function around it is
            // a collection may not be known yet. A substitution acting on nothing in it keeps
            // the `Rc`.
            //
            // A family's arguments are substituted as the term a projection holds is. A held
            // `let`'s binder stays in the term, read by name ([`Self::without_lets`]).
            Type::CollectionProjection(_) | Type::FamilyApp(_) => {
                let terms = self.without_lets();
                let s = terms.in_data_domain();
                let mut out = ty.clone();
                if ty.held_terms().any(|t| s.acts_on(vars, t)) {
                    for held in out.held_terms_mut() {
                        let substituted =
                            HeldTerm::derived(s.apply_expr_in(vars, held.held()), held.held());
                        held.replace_held(substituted);
                    }
                }
                // Read back, the projection is a binder of the holder's function, which the
                // substitution's witness half and eliminations act on as on any reference.
                match out {
                    Type::CollectionProjection(p) => match self.read_back(vars, &p) {
                        Some(binder) => self.apply_witnesses(vars, &binder),
                        None => Type::CollectionProjection(p),
                    },
                    other => other,
                }
            }

            // rename the named defer binder, mirroring the
            // in-place mode (`rewrite_type_go`).
            Type::ChanDom(name, lvl) => Type::ChanDom(self.place_target(name), *lvl),

            Type::Fun { .. } => self.apply_function_type(vars, ty, false),

            Type::Refinement(base, refinements) => {
                // The refinement implicitly binds REFINEMENT_BINDER in its bare
                // predicate; `force_refinement` shadows it before rewriting.
                // Substituting the predicate changes its meaning, so it builds a
                // fresh predicate `Rc` rather than sharing the original's. A type `let`'s binder stays
                // in the predicate, read by name ([`Self::without_lets`]).
                let terms = self.without_lets();
                Type::refined(
                    self.apply_type_go(vars, base),
                    refinements
                        .iter()
                        // A refinement naming a joined binder is dropped, which is the join at
                        // positive polarity: a data domain applies `in_data_domain` and a
                        // kind's candidate `without_joins`, and neither reaches this. This walk
                        // has no polarity, so it drops one in a compute function's domain as
                        // well; compaction, the one reader that materializes a joined edge,
                        // reports that one instead (`JoinedPosition::Parameter`).
                        .filter(|r| !self.joins_refinement(r))
                        .map(|r| terms.force_refinement(vars, r))
                        .collect(),
                )
            }

            Type::Tuple(ts) => {
                Type::Tuple(ts.iter().map(|t| self.apply_type_go(vars, t)).collect())
            }
            Type::OpenTuple(ts) => {
                Type::OpenTuple(ts.iter().map(|t| self.apply_type_go(vars, t)).collect())
            }
            // Each component under the names of the components before it, as a codomain is under
            // its function's binder ([`Self::under_type_names`]): restricted to the entries that
            // act on it, so a range naming an earlier component captures only where the
            // substitution reaches inside.
            Type::DepTuple(cs) => {
                let mut restricted = self.clone();
                let mut entered: Vec<&Name> = Vec::new();
                let mut out = Vec::with_capacity(cs.len());
                for (depth, (name, t)) in cs.iter().enumerate() {
                    let acting = restricted.acting_on_type(t);
                    for b in &entered {
                        acting.assert_no_capture(b);
                    }
                    let ty = acting.under_pi(vars, depth as u32).apply_type_go(vars, t);
                    out.push((name.clone(), ty));
                    if let Some(b) = name {
                        restricted = restricted.shadow(b);
                        entered.push(b);
                    }
                }
                Type::DepTuple(out)
            }
            // Family index domains read the earlier names of the telescope.
            Type::Family { binders, body } => {
                let mut restricted = self.clone();
                let mut entered = Vec::new();
                let mut domains = Vec::with_capacity(binders.len());
                for (name, t) in binders {
                    let acting = restricted.acting_on_type(t);
                    for b in &entered {
                        acting.assert_no_capture(b);
                    }
                    domains.push((name.clone(), acting.apply_type_go(vars, t)));
                    if let Some(b) = name {
                        restricted = restricted.shadow(b);
                        entered.push(b.clone());
                    }
                }
                let restricted =
                    self.under_type_names(binders.iter().filter_map(|(n, _)| n.as_ref()), body);
                Type::Family {
                    binders: domains,
                    body: Box::new(
                        restricted
                            .under_pi(vars, binders.len() as u32)
                            .apply_type_go(vars, body),
                    ),
                }
            }
            Type::Nominal(d, ts) => Type::Nominal(
                d.clone(),
                ts.iter().map(|t| self.apply_type_go(vars, t)).collect(),
            ),
            Type::Split { input, output } => Type::Split {
                input: Box::new(self.apply_type_go(vars, input)),
                output: Box::new(self.apply_type_go(vars, output)),
            },
            Type::Record(fs) => Type::Record(
                fs.iter()
                    .map(|(n, t)| (n.clone(), self.apply_type_go(vars, t)))
                    .collect(),
            ),
            Type::Variant(tags, openness) => Type::Variant(
                tags.iter()
                    .map(|(k, t)| (k.clone(), self.apply_type_go(vars, t)))
                    .collect(),
                *openness,
            ),
            Type::History {
                function,
                history_kind,
            } => Type::history_over(self.apply_type_go(vars, function), *history_kind),
            // The definition is substituted once, as a held term, and the body under the binder,
            // which the definition does not read.
            Type::Let(l) => {
                if self.joins_in(&l.definition) {
                    // A join reaches a dependent refinement through a type let's definition
                    // the same way it reaches one through a held substitution entry.
                    return self.under_type_let(vars, l).apply_type_go(vars, &l.body);
                }
                let terms = self.without_lets();
                let definition = if terms.acts_on(vars, &l.definition) {
                    HeldTerm::derived(terms.apply_expr_in(vars, &l.definition), &l.definition)
                } else {
                    Rc::clone(&l.definition)
                };
                // Include the local exit in the same walk. Applying it to the rewritten
                // body would revisit each nested let, even when the exit just holds a name.
                let restricted = self.shadow(&l.name).acting_on_type(&l.body);
                let exit = Self::let_exit(l.name.clone(), definition).copying(self.ids);
                let body = Self::then(vars, &restricted, &exit).apply_type_go(vars, &l.body);
                exit.lets_over(vars, body)
            }
        }
    }

    /// `kind` with this substitution applied to each slot witness: the binder itself where
    /// the substitution renames it, and its kind's children either way — a substitution
    /// rewrites *predicates*, and a candidate domain's refinement carries them.
    /// What this substitution does to a sum's own binder `w`, as it does to `w`'s references:
    /// its witness half, then its respellings and the witness halves among its eliminations, in
    /// order. An elimination proper reads the sum out rather than renaming its binder
    /// ([`Self::eliminate_top`]), so it is not among them.
    fn binder_mapping(
        &self,
        vars: &mut dyn Vars,
        w: &crate::ccl::ty::WitnessId,
    ) -> Option<WitnessMapping> {
        let mut at = match self.witnesses.get(w) {
            Some(WitnessMapping::Discharge(d)) => {
                return Some(WitnessMapping::Discharge(d.clone()));
            }
            Some(WitnessMapping::Rename(to)) => *to,
            None => *w,
        };
        for e in &self.elims {
            match e {
                Elim::Onto(k) => {
                    if let Some(i) = k.binder_position(vars, &at)
                        && k.arity(vars).is_none_or(|n| i < n)
                    {
                        at = k.binder_id_at(vars, i);
                    }
                }
                Elim::Map(m) => match m.get(&at) {
                    Some(WitnessMapping::Discharge(d)) => {
                        return Some(WitnessMapping::Discharge(d.clone()));
                    }
                    Some(WitnessMapping::Rename(to)) => at = *to,
                    None => {}
                },
                Elim::Top(_) | Elim::Kind(..) | Elim::ReadBack(..) => {}
            }
        }
        (at != *w).then_some(WitnessMapping::Rename(at))
    }

    fn apply_fun_kind(
        &self,
        vars: &mut dyn Vars,
        fun_kind: &crate::ccl::ty::FunKind,
    ) -> crate::ccl::ty::FunKind {
        use crate::ccl::ty::FunKind;
        match fun_kind {
            // **A discharged binder leaves the slot.** Its occurrences have been answered,
            // so keeping it would bind nothing the body still mentions — the opening half
            // of [`WitnessMapping::Discharge`]. A slot emptied this way is a plain data
            // function, which is what `Data(None)` spells.
            FunKind::Data(Some(ws)) => {
                let mut kept: Vec<crate::ccl::ty::Witness> = Vec::new();
                for w in ws.iter() {
                    if matches!(
                        self.binder_mapping(vars, w.id()),
                        Some(WitnessMapping::Discharge(_))
                    ) {
                        continue;
                    }
                    // **A rename moves the binder with its references.** It is an
                    // α-conversion, so leaving the slot alone would bind one name over
                    // a body that spells another — a sum whose binder its own domain no
                    // longer says. A *discharge* is the other half and drops the binder
                    // outright, above.
                    let w = match self.binder_mapping(vars, w.id()) {
                        Some(WitnessMapping::Rename(to)) => w.renamed(to),
                        _ => w.clone(),
                    };
                    // A candidate is a domain the sum may take, so a joined binder's
                    // refinement on it is kept naming the binder, for compaction to widen
                    // the candidate.
                    kept.push(w.map_types(|t| self.without_joins().apply_type_go(vars, t)));
                }
                FunKind::Data((!kept.is_empty()).then(|| Rc::new(kept)))
            }
            other => other.clone(),
        }
    }

    /// Apply this substitution to a function's `domain`. A data function's domain is its
    /// data, so a refinement there naming a joined binder has no join: it names the binder's
    /// term at the key where there is one, and is kept naming the binder, for compaction to
    /// report, where there is none ([`Subst::in_data_domain`]).
    pub fn apply_domain(
        &self,
        vars: &mut dyn Vars,
        fun_kind: &crate::ccl::ty::FunKind,
        domain: &Type,
    ) -> Type {
        with_transport_memo(vars, |vars| {
            let out = self.apply_domain_go(vars, fun_kind, domain);
            self.lets_over(vars, out)
        })
    }

    /// [`Self::apply_domain`] for a domain the walk is inside ([`Self::apply_type_go`]).
    fn apply_domain_go(
        &self,
        vars: &mut dyn Vars,
        fun_kind: &crate::ccl::ty::FunKind,
        domain: &Type,
    ) -> Type {
        if fun_kind.has_data_domain(vars) {
            self.in_data_domain().apply_type_go(vars, domain)
        } else {
            self.apply_type_go(vars, domain)
        }
    }

    /// Restrict a substitution to what it can read under the type's named binders.
    fn under_type_names<'n>(
        &self,
        names: impl Iterator<Item = &'n Name> + Clone,
        body: &Type,
    ) -> Cow<'_, Self> {
        if self.is_id() || names.clone().next().is_none() {
            return Cow::Borrowed(self);
        }
        let restricted = names
            .clone()
            .fold(self.clone(), |s, b| s.shadow(b))
            .acting_on_type(body);
        names.for_each(|b| restricted.assert_no_capture(b));
        Cow::Owned(restricted)
    }

    /// Carry the substitution beneath `depth` type binders. Its source names
    /// stay named, and every external index in its replacements crosses the
    /// new binders. An index bound inside a replacement keeps its distance.
    fn under_pi(&self, vars: &mut dyn Vars, depth: u32) -> Cow<'_, Self> {
        let indexed = |t: &TypedExpr| term_references_binder_within(t, u32::MAX);
        if depth == 0
            || !(self.binders.values().any(|mapping| match mapping {
                Mapping::Rename(n) => n.pi_bound_index().is_some(),
                Mapping::Discharge(t) | Mapping::Join(Some(t), _) => indexed(t),
                Mapping::Let(t) => indexed(t),
                Mapping::Join(None, _) => false,
            }) || self.witness_terms().any(indexed)
                || self
                    .witness_types()
                    .any(|ty| references_binder_within(ty, u32::MAX)))
        {
            return Cow::Borrowed(self);
        }
        let mut moved = self.clone();
        for mapping in moved.binders.values_mut() {
            if let Mapping::Rename(Name::PiBound(reference)) = mapping {
                reference.index += depth;
            }
        }
        let shift = depth.try_into().expect("binder depth fits i32");
        let mut walk = PiWalk::new(PiMode::Shift(shift), self.ids);
        moved.visit_discharge_slots(|slot| {
            if indexed(slot.term()) {
                slot.edit(|term| {
                    walk.expr(vars, term, 0);
                    true
                });
            }
        });
        for ty in moved.witness_types_mut() {
            if references_binder_within(ty, u32::MAX) {
                walk.ty(vars, ty, 0);
            }
        }
        Cow::Owned(moved)
    }
}

/// The context of an instance `𝑣[σ]` ([`Subst::instance_context`]): the names and witnesses a
/// fact about the instance may name. `𝑣`'s telescope loses the binders `σ` maps and gains the names
/// `σ`'s images read, as [`Subst::instance_telescope`] builds it. The witnesses follow the same
/// rule: those `𝑣` may name that `σ` leaves alone, and those `σ`'s witness half puts in.
pub(crate) struct InstanceContext<'a> {
    subst: &'a Subst,
    holder: &'a crate::ccl::infer_var::InferVar,
    reads: BTreeSet<Name>,
}

impl InstanceContext<'_> {
    /// Whether the instance may name `name`.
    pub(crate) fn contains(&self, name: &Name) -> bool {
        self.reads.contains(name)
            || (!self.subst.binders.contains_key(name) && self.holder.telescope.contains(name))
    }

    /// Whether the instance may name the witness `w`.
    pub(crate) fn may_name_witness(&self, solver: &Solver, w: &crate::ccl::ty::WitnessId) -> bool {
        (!self.subst.maps_witness(w) && self.holder.may_name_witness(solver, w))
            || self.subst.instance_witness_reads().contains(w)
    }

    /// The context as a telescope, for a message.
    pub(crate) fn telescope(&self) -> crate::ccl::infer_var::Telescope {
        self.subst.instance_telescope(self.holder)
    }
}

/// Whether a binder entry can act on `v`: the binder is in `v`'s telescope
/// ([`Subst::acting_on`]).
fn binder_acts_on(k: &Name, v: &crate::ccl::infer_var::InferVar) -> bool {
    v.telescope.contains(k)
}

/// Whether an elimination can act on `v` when no earlier entry has acted. A kind's binder
/// correspondence can grow as bounds arrive, so a respelling stays on the edge until read.
fn elim_acts_on(solver: &Solver, e: &Elim, v: &crate::ccl::infer_var::InferVar) -> bool {
    match e {
        Elim::Map(m) => {
            v.in_witness_scope(solver, |solver, s| m.keys().any(|w| s.may_bind(solver, w)))
        }
        Elim::Onto(_) | Elim::Top(_) | Elim::Kind(..) | Elim::ReadBack(..) => true,
    }
}

/// The entries [`Subst::acting_on`] dropped during an inference run, for the check when the
/// run's solver drops ([`check_dropped_entries`]).
///
/// `acting_on` reads a variable's telescope (whose opaque set only grows), its witness scopes
/// and the kind components they reach, all of which grow while solving. Dropping is exact only
/// if each dropped entry stays out of the variable's scopes until solving ends; the check
/// asserts that.
#[cfg(debug_assertions)]
mod dropped_entries {
    use super::{Elim, Subst, binder_acts_on, elim_acts_on};
    use crate::ccl::Name;
    use crate::ccl::infer::solver::Solver;
    use crate::ccl::infer_var::{InferVar, InferVarId};
    use crate::ccl::ty::WitnessId;
    use std::collections::{HashMap, HashSet};
    use std::rc::Rc;

    /// The entries [`Subst::acting_on`] dropped during a run, held by the run's solver.
    #[derive(Default)]
    pub(crate) struct Dropped {
        binders: HashSet<(InferVarId, Name)>,
        witnesses: HashSet<(InferVarId, WitnessId)>,
        /// Keyed by the respelling's shared payload, so a respelling reached along many paths
        /// is checked once.
        elims: HashMap<(InferVarId, usize), Elim>,
    }

    fn elim_key(e: &Elim) -> usize {
        match e {
            Elim::Onto(k) => Rc::as_ptr(k) as usize,
            Elim::Map(m) => Rc::as_ptr(m) as *const () as usize,
            Elim::Top(c) | Elim::Kind(_, c) | Elim::ReadBack(_, c) => Rc::as_ptr(c) as usize,
        }
    }

    /// Record what `restricted` dropped from `whole` for `v`.
    pub(super) fn record(solver: &mut Solver, v: &InferVar, whole: &Subst, restricted: &Subst) {
        let d = &mut solver.dropped;
        for k in whole.binders.keys() {
            if !restricted.binders.contains_key(k) {
                d.binders.insert((v.uid, k.clone()));
            }
        }
        for w in whole.witnesses.keys() {
            if !restricted.witnesses.contains_key(w) {
                d.witnesses.insert((v.uid, *w));
            }
        }
        for e in &whole.elims {
            if !restricted.elims.contains(e) {
                d.elims
                    .entry((v.uid, elim_key(e)))
                    .or_insert_with(|| e.clone());
            }
        }
    }

    /// Assert that no entry dropped during this run acts on its variable now that solving has
    /// ended: `solver` is the run's, as it is dropped.
    pub(crate) fn check(solver: &mut Solver) {
        let dropped = std::mem::take(&mut solver.dropped);
        let vars = solver.infer_vars().to_vec();
        let by_uid: HashMap<InferVarId, &InferVar> = vars.iter().map(|v| (v.uid, &**v)).collect();
        for (uid, k) in &dropped.binders {
            if let Some(v) = by_uid.get(uid) {
                assert!(
                    !binder_acts_on(k, v),
                    "acting_on dropped the entry for `{k}` from {uid:?}, whose telescope now \
                     holds it: a binder entered after a substitution naming it reached the \
                     variable"
                );
            }
        }
        for (uid, w) in &dropped.witnesses {
            if let Some(v) = by_uid.get(uid) {
                assert!(
                    !v.may_name_witness(solver, w),
                    "acting_on dropped the entry for witness {w:?} from {uid:?}, whose witness \
                     scopes now may bind it: a witness entry reached the variable before the \
                     kind edge that puts the witness in its scope"
                );
            }
        }
        for ((uid, _), e) in &dropped.elims {
            if let Some(v) = by_uid.get(uid) {
                assert!(
                    !elim_acts_on(solver, e, v),
                    "acting_on dropped {e:?} from {uid:?}, whose witness scopes are now \
                     related to it: a respelling reached the variable before the kind edge \
                     that relates them"
                );
            }
        }
    }
}

#[cfg(debug_assertions)]
pub(crate) use dropped_entries::{Dropped, check as check_dropped_entries};

/// Is `e` exactly the variable `name` (a bare `Var(name)`)?
fn is_var_named(e: &TypedExpr, name: &Name) -> bool {
    matches!(&e.node, TypedExprNode::Var(n) if n == name)
}

// ---- contexts: the *checking* device (free vars ⊆ context) ----

/// The free term-variable names of `ty`: the names the terms it holds read that no binder
/// of `ty` or of those terms binds ([`crate::ccl::free_names`]).
pub fn type_free_vars(ty: &Type) -> BTreeSet<Binder> {
    crate::ccl::free_names::names_in_type(ty)
}

/// The indices of the element references `t` reads free: `0` for the element of the
/// refinement whose predicate holds `t`, one more per refinement further out. An unresolved
/// slot can read the element references in its telescope.
pub fn free_elem_indices(t: &TypedExpr) -> BTreeSet<u32> {
    crate::ccl::free_names::names(t, crate::ccl::free_names::POSSIBLE_READS)
        .iter()
        .filter_map(Name::elem_index)
        .collect()
}

/// `t` placed under `by` more refinements: every element reference it reads free is `by`
/// refinements further out.
pub fn shift_elems(vars: &mut dyn Vars, t: &TypedExpr, by: u32, ids: Ids) -> TypedExpr {
    let free = free_elem_indices(t);
    if by == 0 || free.is_empty() {
        return t.copied(ids);
    }
    Subst::of_binders(
        free.into_iter()
            .map(|up| (Name::elem_at(up), Mapping::Rename(Name::elem_at(up + by))))
            .collect(),
    )
    .copying(ids)
    .apply_expr_in(vars, t)
}

/// The binders the inference variables in `e`'s type slots may resolve to types naming, at
/// any depth, the predicates their refinements carry included: each variable's telescope,
/// lexical entries and opaque binders both (`Subst::suspended`).
pub(crate) fn infer_var_scopes(e: &TypedExpr) -> BTreeSet<Name> {
    let mut scopes = InferVarScopes::default();
    scopes.visit_expr(e);
    scopes.names
}

pub(crate) fn infer_var_scopes_in_type(ty: &Type) -> BTreeSet<Name> {
    let mut scopes = InferVarScopes::default();
    scopes.visit_type(ty);
    scopes.names
}

#[derive(Default)]
struct InferVarScopes {
    visited: HashSet<PredicateId>,
    names: BTreeSet<Name>,
}

impl InferVarScopes {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        expr.walk_type_slots(|ty| self.visit_type(ty));
        expr.walk_children(|child| self.visit_expr(child));
    }

    fn visit_type(&mut self, ty: &Type) {
        if let Type::Infer(v) = ty {
            v.telescope.extend_with_accounted(&mut self.names);
            return;
        }
        for r in ty.own_refinements() {
            self.visit_held(&r.predicate);
        }
        for term in ty.held_terms() {
            self.visit_held(term);
        }
        ty.walk_children(|child| self.visit_type(child));
    }

    fn visit_held(&mut self, term: &Rc<HeldTerm>) {
        if self.visited.insert(Rc::as_ptr(term)) {
            self.visit_expr(term);
        }
    }
}

/// Collect the free term-variable names of one refinement's predicate — the
/// per-refinement counterpart of [`type_free_vars`], for a caller deciding
/// which refinements of a set name a given binder.
///
/// The refinement binds [`Name::elem`] over its base, so `__elem` is bound, not
/// free, inside the predicate.
pub fn refinement_free_vars(r: &crate::ccl::Refinement) -> BTreeSet<Binder> {
    crate::ccl::free_names::names_in_refinement(r)
}

/// Whether `ty`'s structural skeleton contains an unresolved variable
/// ([`Type::is_unresolved_variable`]). This is the per-type dual of `check_fully_typed`'s
/// whole-program scan, for invariant assertions at pass boundaries. It walks the type skeleton only — a `Refinement`'s predicate is
/// a term, not a type, and is not descended into (an `Infer` embedded in a
/// predicate cast is out of scope and would need a term walk).
///
/// A [`Type::BoundedHole`] answers for its bound, which [`Type::walk_children`] visits. The
/// variant occurs in annotation position only and is normalized away before solving; one
/// that reaches a check is reported as
/// [`InferError::UnresolvedBoundedHole`](crate::ccl::infer::InferError::UnresolvedBoundedHole),
/// not by this test.
pub fn type_contains_infer(ty: &Type) -> bool {
    ty.holds_type(&Type::is_unresolved_variable)
}

/// Every stored dependent function in `ty` whose codomain still references its
/// own binder **by name** rather than as an index.
///
/// The construction boundary's invariant, from the outside: a `Fun` built through
/// `Type::pi`/`pi_kinded`/`fun_like` closes, while a field-wise literal does not,
/// and nothing in the type enforces which one a caller reached for. A stored type
/// carrying the name spelling is what the two opening tripwires only notice later,
/// once a reference has already escaped its binder.
///
/// Note this asks about the codomain alone: [`type_free_vars`] on the whole `Fun`
/// binds the Pi name over the codomain, which is the very reference in question.
#[cfg(debug_assertions)]
pub fn name_spelled_stored_binders(ty: &Type) -> Vec<Binder> {
    fn go(ty: &Type, out: &mut Vec<Binder>, visited: &mut BTreeSet<PredicateId>) {
        if let Type::Fun {
            binder: FunBinder::Whole(b),
            codomain,
            ..
        } = ty
            && type_free_vars(codomain).contains(b)
        {
            out.push(b.clone());
        }
        match ty {
            Type::Refinement(base, rs) => {
                go(base, out, visited);
                for r in rs.iter() {
                    if visited.insert(r.predicate_id()) {
                        expr_go(&r.predicate, out, visited);
                    }
                }
            }
            _ => ty.walk_children(|c| go(c, out, visited)),
        }
    }
    fn expr_go(e: &TypedExpr, out: &mut Vec<Binder>, visited: &mut BTreeSet<PredicateId>) {
        go(&e.ty, out, visited);
        e.walk_children(|c| expr_go(c, out, visited));
    }
    let mut out = Vec::new();
    go(ty, &mut out, &mut BTreeSet::new());
    out
}

/// The free term variables of `ty`'s refinement predicates that `in_scope` does
/// not account for. Empty iff `ty` is well-formed there.
///
/// The end-of-inference scope check (`infer::solve`'s `check_scope_valid`) needs the gap
/// set rather than a yes/no, to name the unbound variables in its diagnostic. `in_scope` is
/// a predicate rather than a set so a caller whose scope is not one needs no set built to
/// ask.
pub fn scope_gaps(ty: &Type, in_scope: impl Fn(&Binder) -> bool) -> BTreeSet<Binder> {
    let mut free = type_free_vars(ty);
    free.retain(|n| !in_scope(n));
    free
}

// ---- locally nameless: closing and opening a Pi binder ----

/// Close `binder`'s free references in `ty` into de Bruijn indices
/// ([`Name::PiBound`]) — the abstraction half of the locally-nameless
/// representation (see `src/ccl/design/type-inference.md`, "A binder reference
/// is stored in one of two forms"). An index counts the `Fun` codomains crossed
/// between the reference and the function that binds it, named and unnamed
/// alike (so it survives `Type::without_pi_names`): a reference in the
/// constructed function's immediate codomain closes at `#0`, one per crossed
/// codomain deeper.
///
/// Function construction owns closing: it runs over the codomain a dependent
/// function is built around, so a constructed `Type::Fun` never carries a free
/// name for its own binder. Indices already present are left alone — they
/// are bound by functions *inside* `ty`, strictly closer than the one being
/// created — so closing composes bottom-up across nested constructions and
/// is the identity on an already-closed type.
///
/// Predicate `Rc` sharing is preserved per call: occurrences sharing one
/// predicate term leave sharing one rewritten term, and a predicate the
/// closing does not touch keeps its original `Rc` (pointer-equal), exactly
/// as [`Subst::force_refinement`] transports a vacuous substitution.
pub fn close_pi_binder(vars: &mut dyn Vars, binder: &Name, ty: &Type, ids: Ids) -> Type {
    // A codomain with no free occurrence of the binder has nothing to close,
    // and every construction site runs this — including the rebuild helpers
    // (`Type::fun_like`, `emit_cast`) whose codomains come out of functions that
    // closed already. Answering from a borrowing scan keeps those off the
    // clone-and-walk path. The scan covers what the walk covers: predicates,
    // their interior type slots, and interior term binders' shadowing.
    debug_assert!(
        binder.elem_index().is_none(),
        "a Pi binder is never an element reference: a function made from a predicate binds \
         a fresh parameter (`fn_of_bare_predicate`)",
    );
    debug_assert!(
        binder.pi_bound_index().is_none(),
        "a `PiBound` is a reference, never a binder, so nothing abstracts over \
         one: closing at one would rewrite references to an unrelated function",
    );
    close_at_binder(vars, &FunBinder::Whole(binder.clone()), ty, ids)
}

/// Close `ty`'s references to `binder`, the binder of the function it is the codomain of, into
/// indices ([`close_pi_binder`] for any [`FunBinder`]): the whole input's name and a projection
/// `p.𝑗` of it, and the name of component `𝑗`, become their references.
pub fn close_at_binder(vars: &mut dyn Vars, binder: &FunBinder, ty: &Type, ids: Ids) -> Type {
    close_at_binders(vars, std::slice::from_ref(binder), ty, ids)
}

pub(crate) fn close_at_binders(
    vars: &mut dyn Vars,
    binders: &[FunBinder],
    ty: &Type,
    ids: Ids,
) -> Type {
    if !binders
        .iter()
        .flat_map(FunBinder::names)
        .any(|b| is_free_in_type(b, ty))
    {
        return ty.clone();
    }
    let mut out = ty.clone();
    PiWalk::new(PiMode::Close(binders), ids).ty(vars, &mut out, 0);
    out
}

/// `binder` with a fresh name for each component it leaves unnamed, the names a codomain is
/// opened at.
pub fn named_binder(binder: &FunBinder) -> FunBinder {
    let named = |cs: &[Option<Name>]| -> Vec<Option<Name>> {
        cs.iter()
            .map(|n| Some(n.clone().unwrap_or_else(|| Name::fresh("__component"))))
            .collect()
    };
    match binder {
        FunBinder::Parameters(cs) => FunBinder::Parameters(named(cs)),
        other => other.clone(),
    }
}

/// `codomain`, stored under `binder` over `domain`, opened at the binder's names: a reference to
/// the whole input becomes its name, or the tuple of the components' names, and a reference to
/// a component becomes the component's name, or the projection of the input's name. `binder`
/// names every component ([`named_binder`]).
pub fn open_at_binder_in(
    vars: &mut dyn Vars,
    binder: &FunBinder,
    domain: &Type,
    codomain: &Type,
    ids: Ids,
) -> Type {
    if !references_enclosing_function(codomain) {
        return codomain.clone();
    }
    let mut out = codomain.clone();
    match binder {
        FunBinder::None => panic!(
            "an unnamed function's codomain references it: the index has no binder to open at"
        ),
        FunBinder::Whole(p) => PiWalk::new(PiMode::Open(&Mapping::Rename(p.clone())), ids)
            .over(domain)
            .ty(vars, &mut out, 0),
        FunBinder::Parameters(cs) => {
            let names: Vec<Name> = cs
                .iter()
                .map(|n| {
                    n.clone()
                        .expect("a components binder a codomain is opened at names each one")
                })
                .collect();
            PiWalk::new(PiMode::OpenComponents(&names), ids)
                .over(domain)
                .ty(vars, &mut out, 0);
        }
    }
    out
}

/// [`open_at_binder_in`] outside every typing run, through
/// [`Closed`](crate::ccl::infer::solver::Closed).
pub fn open_at_binder(binder: &FunBinder, domain: &Type, codomain: &Type, ids: Ids) -> Type {
    open_at_binder_in(&mut Closed::default(), binder, domain, codomain, ids)
}

/// The names `binder` puts in scope over a codomain, each with the type it ranges over: the
/// whole input's over `domain`, or each component's over its component of `domain`, a
/// dependent tuple's opened at the names before it. `binder` names every component
/// ([`named_binder`]).
pub fn binder_scope(
    solver: &mut Solver,
    binder: &FunBinder,
    domain: &Type,
    ids: Ids,
) -> Vec<(Name, Type)> {
    match binder {
        FunBinder::None => Vec::new(),
        FunBinder::Whole(p) => vec![(p.clone(), domain.clone())],
        FunBinder::Parameters(cs) => {
            let names: Vec<Name> = cs
                .iter()
                .map(|n| {
                    n.clone()
                        .expect("a components binder in scope names each one")
                })
                .collect();
            let types: Vec<Type> = match domain.lets_distributed().peel_refinements() {
                Type::Tuple(ts) => ts.clone(),
                Type::DepTuple(components) => open_tuple_components(
                    solver,
                    components,
                    |j, _| Mapping::Rename(names[j].clone()),
                    ids,
                ),
                other => vec![other.clone(); names.len()],
            };
            names.into_iter().zip(types).collect()
        }
    }
}

/// Whether `codomain`, read off a function binding `binder`, reads it — closed or
/// name-spelled ([`codomain_depends_on`] for any [`FunBinder`]).
pub fn binder_reads(binder: &FunBinder, codomain: &Type) -> bool {
    references_enclosing_function(codomain) || {
        let free = type_free_vars(codomain);
        binder.names().any(|n| free.contains(n))
    }
}

/// Plug `argument` in for `binder` throughout `codomain` ([`discharge_codomain`] for any
/// [`FunBinder`]): a component reads `argument`'s component, off a tuple former or projected.
pub fn discharge_at_binder_in(
    vars: &mut dyn Vars,
    binder: &FunBinder,
    argument: &TypedExpr,
    codomain: &Type,
) -> Type {
    if codomain.is_closed_atom() {
        return codomain.clone();
    }
    match binder {
        FunBinder::Whole(p) => discharge_codomain_in(vars, p, argument, codomain),
        FunBinder::None => codomain.clone(),
        FunBinder::Parameters(cs) => {
            let _g = crate::ccl::provenance::enter(
                argument.node_id(),
                "subst.discharge_component",
                crate::ccl::provenance::Nature::Machinery,
            );
            let target = Mapping::Discharge(Rc::new(argument.clone_preserving_ids()));
            let opened = if references_enclosing_function(codomain) {
                open_pi_binder_in(vars, &target, &argument.ty, codomain, Ids::Fresh)
            } else {
                codomain.clone()
            };
            let free = crate::ccl::free_names::possible_among_in_type(cs.iter().flatten(), &opened);
            if free.is_empty() {
                return opened;
            }
            let components = cs
                .iter()
                .enumerate()
                .filter_map(|(j, n)| Some((j, n.as_ref()?)))
                .filter(|(_, n)| free.contains(*n))
                .map(|(j, n)| {
                    let ty = argument
                        .ty
                        .component_type_in(vars, j, |k, _| TypedExpr::projection_of(argument, k))
                        .unwrap_or(Type::Hole);
                    let part = component_of(
                        vars,
                        &target,
                        j as u32,
                        NodeId::PLACEHOLDER,
                        &ty,
                        &argument.ty,
                        Ids::Fresh,
                    );
                    (n.clone(), Mapping::Discharge(Rc::new(part)))
                })
                .collect();
            Subst::of_binders(components).apply_type_in(vars, &opened)
        }
    }
}

/// [`discharge_at_binder_in`] outside every typing run, through
/// [`Closed`](crate::ccl::infer::solver::Closed).
pub fn discharge_at_binder(binder: &FunBinder, argument: &TypedExpr, codomain: &Type) -> Type {
    discharge_at_binder_in(&mut Closed::default(), binder, argument, codomain)
}

/// Close `ty`'s references to `binders`, the binders around it outermost first, into indices:
/// a reference to binder `𝑗` of `𝑛` becomes `PiBound(𝑛 − 1 − 𝑗)` plus the crossings walked inside
/// `ty`. [`close_pi_binder`] is the one-binder case, and a [`Type::Family`]'s body is closed
/// over all its binders at once ([`Type::family`]).
pub fn close_pi_binders(
    vars: &mut dyn Vars,
    binders: &[Option<Name>],
    ty: &Type,
    ids: Ids,
) -> Type {
    let binders: Vec<FunBinder> = binders.iter().cloned().map(FunBinder::from).collect();
    close_at_binders(vars, &binders, ty, ids)
}

/// A family's body, stored under `n` binders, with binder `𝑗` opened at what `at(𝑗)` maps it
/// to, outermost first: the body reaches binder `𝑗` at `𝑛 − 1 − 𝑗` ([`Type::Family`]).
pub fn open_family_body(
    vars: &mut dyn Vars,
    binders: &[(Option<Name>, Type)],
    body: &Type,
    mut at: impl FnMut(usize) -> Mapping,
    ids: Ids,
) -> Type {
    let mut out = body.clone();
    let n = binders.len();
    let mut prefix = Subst::id().copying(ids);
    for (j, (name, domain)) in binders.iter().enumerate() {
        let target = at(j);
        let domain = prefix.apply_type_in(vars, domain);
        out = open_pi_binder_at(vars, &target, &domain, &out, (n - 1 - j) as u32, ids);
        if let Some(name) = name
            && !matches!(&target, Mapping::Rename(to) if to == name)
        {
            prefix.binders.insert(name.clone(), target);
        }
    }
    out
}

/// A family's typed telescope at a new set of names, renaming each domain
/// through the preceding names before entering the next binder.
pub(crate) fn family_binders_at_names(
    vars: &mut dyn Vars,
    binders: &[(Option<Name>, Type)],
    names: &[Name],
    ids: Ids,
) -> Vec<(Name, Type)> {
    assert_eq!(binders.len(), names.len());
    let mut prefix = Subst::id().copying(ids);
    binders
        .iter()
        .zip(names)
        .map(|((old, domain), name)| {
            let domain = prefix.apply_type_in(vars, domain);
            if let Some(old) = old
                && old != name
            {
                prefix
                    .binders
                    .insert(old.clone(), Mapping::Rename(name.clone()));
            }
            (name.clone(), domain)
        })
        .collect()
}

/// The closed family `family` ([`Type::Family`]) at the binders `names`, one per binder of it.
///
/// The body is opened at the family's own binder names and then renamed to `names`, not opened
/// at `names` directly: a variable in the body may read the family's binders by name, and only
/// the rename reaches it, suspending on it as an application's does ([`discharge_binders`]).
pub fn family_at_names(vars: &mut dyn Vars, family: &Type, names: &[Name]) -> Type {
    let Type::Family { binders, body } = family else {
        panic!("a family is opened at its binders: {family}")
    };
    debug_assert_eq!(binders.len(), names.len(), "one name per binder");
    let own: Vec<Name> = binders
        .iter()
        .zip(names)
        .map(|((n, _), to)| n.clone().unwrap_or_else(|| to.clone()))
        .collect();
    let opened = open_family_body(
        vars,
        binders,
        body,
        |j| Mapping::Rename(own[j].clone()),
        Ids::Fresh,
    );
    let renames: BTreeMap<Binder, Mapping> = own
        .iter()
        .zip(names)
        .filter(|(o, to)| o != to)
        .map(|(o, to)| (o.clone(), Mapping::Rename(to.clone())))
        .collect();
    if renames.is_empty() {
        return opened;
    }
    Subst::of_binders(renames).apply_type_in(vars, &opened)
}

/// The bound on a family parameter's values at an application of it, `U` at `k` for `V(k)`
/// under `requires forall (k: K) V(k) <: U` (`docs/chl-spec.md`, "Family parameters"); `None`
/// where the parameter
/// states no such bound.
pub fn family_bound_at(solver: &mut Solver, app: &crate::ccl::ty::FamilyApp) -> Option<Type> {
    if let Some(family @ Type::Family { .. }) = app.param.bound.as_ref() {
        return Some(family_at_terms(solver, family, &app.args));
    }
    crate::ccl::infer::solver::constrain::scoped_family_bound_at(solver, app)
}

/// The type of `family` at the terms of one application.
pub(crate) fn family_at_terms(
    vars: &mut dyn Vars,
    family: &Type,
    arguments: &[crate::ccl::ty::FamilyArg],
) -> Type {
    let Type::Family { binders, .. } = family else {
        unreachable!("an applied family binds its indices");
    };
    let names: Vec<Name> = binders
        .iter()
        .map(|(n, _)| n.clone().unwrap_or_else(|| Name::fresh("__family_k")))
        .collect();
    let terms: Vec<_> = arguments.iter().map(|a| Rc::clone(&a.term)).collect();
    let body = family_at_names(vars, family, &names);
    discharge_binders(vars, &names, &body, &terms)
}

/// `ty`, read under the names `binders`, at the terms `args`: a family applied to them
/// ([`Type::FamilyApp`]). A term that is a binder renames the family's binder to it, which is
/// the pattern-fragment case an application of a family parameter always is
/// (`src/ccl/design/nominal-types.md`, "Family parameters"); any other term is discharged. A
/// variable in `ty` suspends on the substitution, which is how an application reads a family
/// whose instance inference has not yet found, and a rename is what lets the bounds that
/// suspension receives reach the family's own variable.
pub fn discharge_binders(
    vars: &mut dyn Vars,
    binders: &[Name],
    ty: &Type,
    args: &[Rc<HeldTerm>],
) -> Type {
    debug_assert_eq!(binders.len(), args.len(), "one term per binder");
    binder_arguments(binders.iter().zip(args))
        .copying(Ids::Kept)
        .apply_type_in(vars, ty)
}

/// Read an inferred family at its arguments. Only a variable ranging over
/// the same domain renames an index. A narrower variable selects an instance,
/// so a bound on that application cannot constrain the whole family.
pub(crate) fn family_instance<'a>(
    solver: &mut Solver,
    indices: impl ExactSizeIterator<Item = (&'a Name, &'a Type)>,
    args: impl ExactSizeIterator<Item = &'a Rc<HeldTerm>>,
) -> Subst {
    assert_eq!(indices.len(), args.len());
    let mut into = Subst::id().copying(Ids::Kept);
    for ((name, domain), arg) in indices.zip(args) {
        let mapping = match &arg.node {
            TypedExprNode::Var(n) if name == n => continue,
            TypedExprNode::Var(n)
                if n.pi_bound_index().is_none()
                    && crate::ccl::ty::cmp_type_for_term(
                        &into.apply_type_in(solver, domain),
                        &arg.ty,
                    )
                    .is_eq() =>
            {
                Mapping::Rename(n.clone())
            }
            _ => Mapping::Discharge(Rc::new(arg.clone_preserving_ids())),
        };
        into.binders.insert(name.clone(), mapping);
    }
    into
}

/// The rename or discharge for each binder that receives an argument.
pub(crate) fn binder_arguments<'a>(
    bindings: impl Iterator<Item = (&'a Name, &'a Rc<HeldTerm>)>,
) -> Subst {
    let mapping: BTreeMap<Binder, Mapping> = bindings
        .filter(|(b, a)| !matches!(&a.node, TypedExprNode::Var(n) if n == *b))
        .map(|(b, a)| {
            let to = match &a.node {
                TypedExprNode::Var(n) if n.pi_bound_index().is_none() => Mapping::Rename(n.clone()),
                _ => Mapping::Discharge(Rc::new(a.clone_preserving_ids())),
            };
            (b.clone(), to)
        })
        .collect();
    Subst::of_binders(mapping)
}

/// Open the function over `domain` whose codomain `ty` was just extracted from
/// it: every [`Name::PiBound`] reference to it — index equal to the
/// codomains crossed to reach the reference — becomes `target`. The two
/// replacement species are the two opening sites (see
/// `src/ccl/design/type-inference.md`, "Where the conversions run"):
/// a [`Mapping::Rename`] opens at a name (descent under the binder — the
/// reference becomes a free `Var` closed against the reader's telescope),
/// a [`Mapping::Discharge`] opens at the argument (application — β). Indices
/// bound by functions inside `ty` are strictly smaller at their references and
/// stay untouched; no index shifts, because opening only ever removes the
/// enclosing function.
pub fn open_pi_binder_in(
    vars: &mut dyn Vars,
    target: &Mapping,
    domain: &Type,
    ty: &Type,
    ids: Ids,
) -> Type {
    let mut out = ty.clone();
    PiWalk::new(PiMode::Open(target), ids)
        .over(domain)
        .ty(vars, &mut out, 0);
    out
}

/// [`open_pi_binder_in`] outside every typing run, through
/// [`Closed`](crate::ccl::infer::solver::Closed).
pub fn open_pi_binder(target: &Mapping, domain: &Type, ty: &Type, ids: Ids) -> Type {
    open_pi_binder_in(&mut Closed::default(), target, domain, ty, ids)
}

/// Visit `ty`'s structural children as a reader under their binders sees them: a named
/// function's codomain opened at its binder, a dependent tuple's component opened at the
/// names of the components before it, and a family's body opened at its binders' names.
/// Every other child is visited as stored. The walk for code that reads the terms a type
/// holds — a predicate typed or compiled must read its binders as names, since its
/// subterms' types are carried into new function types
/// (`src/ccl/design/type-inference.md`, "Where the conversions run").
///
/// Each child comes with the binders it was opened at, outermost first, each paired with
/// the type it ranges over (a component's own type opened as the component is), so a
/// reader can put them in scope as a term's binders are. A child visited as stored is
/// borrowed, and an opened one is a fresh copy, owned.
pub fn walk_children_opened<'t>(
    solver: &mut Solver,
    ty: &'t Type,
    mut visit: impl FnMut(&[(Name, Type)], Cow<'t, Type>),
) {
    match ty {
        Type::Fun {
            binder,
            fun_kind,
            domain,
            codomain,
            // A capability names a variable bound outside the function, never its own binder,
            // so the binder's substitution reaches no capability.
            capabilities: _,
        } if !binder.is_none() => {
            for w in fun_kind.witnesses() {
                for t in w.types() {
                    visit(&[], Cow::Borrowed(t));
                }
            }
            visit(&[], Cow::Borrowed(domain));
            if references_enclosing_function(codomain) {
                let binder = named_binder(binder);
                let opened = open_at_binder_in(solver, &binder, domain, codomain, Ids::Fresh);
                visit(
                    &binder_scope(solver, &binder, domain, Ids::Fresh),
                    Cow::Owned(opened),
                );
            } else {
                visit(&[], Cow::Borrowed(codomain));
            }
        }
        Type::DepTuple(components) => {
            let names = tuple_component_names(components);
            let mut binders: Vec<(Name, Type)> = Vec::new();
            let opened = open_tuple_components(
                solver,
                components,
                |j, _| Mapping::Rename(names[j].clone()),
                Ids::Fresh,
            );
            for (opened, name) in opened.into_iter().zip(names.iter()) {
                visit(&binders, Cow::Owned(opened.clone()));
                binders.push((name.clone(), opened));
            }
        }
        Type::Family { binders, body } => {
            let mut scope = Vec::new();
            for (name, t) in binders {
                visit(&scope, Cow::Borrowed(t));
                if let Some(name) = name {
                    scope.push((name.clone(), t.clone()));
                }
            }
            match opened_family_body(solver, binders, body, Ids::Fresh) {
                Some(opened) => visit(&scope, Cow::Owned(opened)),
                None => visit(&[], Cow::Borrowed(body)),
            }
        }
        // A type `let`'s body reads its binder by name, at the definition's type.
        Type::Let(l) => visit(
            &[(l.name.clone(), l.definition.ty.clone())],
            Cow::Borrowed(&l.body),
        ),
        _ => ty.walk_children(|child| visit(&[], Cow::Borrowed(child))),
    }
}

/// A name for each component of a dependent tuple, to open the components after it at: its
/// own, or a fresh one for a component stored without one.
pub fn tuple_component_names(components: &[(Option<Name>, Type)]) -> Vec<Name> {
    components
        .iter()
        .map(|(n, _)| n.clone().unwrap_or_else(|| Name::fresh("__component")))
        .collect()
}

/// Run `edit` on a stored codomain in its opened form and store the result closed again:
/// the form a rewrite of a function's codomain works in (`src/ccl/design/type-inference.md`,
/// "Where the conversions run"). A rewrite that reads the stored form instead carries the
/// codomain's indices under whatever crossings it adds, where they name another function.
pub fn map_opened_codomain(
    vars: &mut dyn Vars,
    binder: &FunBinder,
    domain: &Type,
    codomain: &mut Type,
    edit: impl FnOnce(&mut Type),
) {
    if !references_enclosing_function(codomain) {
        return edit(codomain);
    }
    let binder = named_binder(binder);
    let mut opened = open_at_binder_in(vars, &binder, domain, codomain, Ids::Fresh);
    edit(&mut opened);
    *codomain = close_at_binder(vars, &binder, &opened, Ids::Fresh);
}

/// A [`Type::Family`]'s stored `body` with each of its `binders` read by name, or `None` when
/// the body reads no binder and so is its own opened form.
///
/// # Panics
///
/// When the body reads a binder and some binder has no name to open it at.
pub fn opened_family_body(
    vars: &mut dyn Vars,
    binders: &[(Option<Name>, Type)],
    body: &Type,
    ids: Ids,
) -> Option<Type> {
    if !references_binder_within(body, binders.len() as u32) {
        return None;
    }
    Some(open_family_body(
        vars,
        binders,
        body,
        |j| {
            Mapping::Rename(
                binders[j]
                    .0
                    .clone()
                    .expect("a family whose body reads its binders names them"),
            )
        },
        ids,
    ))
}

/// Run `edit` on a stored family body in its opened form ([`opened_family_body`]) and store
/// the result closed again: [`map_opened_codomain`] for the binders of a [`Type::Family`].
pub fn map_opened_family_body(
    vars: &mut dyn Vars,
    binders: &[(Option<Name>, Type)],
    body: &mut Type,
    edit: impl FnOnce(&mut Type),
) {
    let Some(mut opened) = opened_family_body(vars, binders, body, Ids::Fresh) else {
        return edit(body);
    };
    edit(&mut opened);
    let names: Vec<Option<Name>> = binders.iter().map(|(n, _)| n.clone()).collect();
    *body = close_pi_binders(vars, &names, &opened, Ids::Fresh);
}

/// Whether a tuple component reads an earlier one, by index, by name or through
/// a solver position in whose scope the earlier value is bound.
pub(crate) fn components_read_earlier(
    cs: &[(Option<Name>, Type)],
    reads: crate::ccl::free_names::Reads,
) -> bool {
    cs.iter().enumerate().skip(1).any(|(k, (_, ty))| {
        references_binder_within(ty, k as u32)
            || !crate::ccl::free_names::among_in_type(
                cs[..k].iter().filter_map(|(n, _)| n.as_ref()),
                ty,
                reads,
            )
            .is_empty()
    })
}

/// Close each dependent-tuple component's references to the names of the
/// components before it into indices: component `𝑘` reaches component `𝑗` at
/// `𝑘 − 1 − 𝑗` (`src/ccl/design/type-inference.md`, "Representation"). Indices
/// already present are left alone, so closing is the identity on components
/// copied from a closed Pi chain.
pub fn close_tuple_components(
    vars: &mut dyn Vars,
    components: &mut [(Option<Name>, Type)],
    ids: Ids,
) {
    for k in 1..components.len() {
        let (earlier, later) = components.split_at_mut(k);
        let enclosing: Vec<FunBinder> = earlier
            .iter()
            .map(|(n, _)| FunBinder::from(n.clone()))
            .collect();
        let ty = &mut later[0].1;
        if !enclosing
            .iter()
            .flat_map(FunBinder::names)
            .any(|n| is_free_in_type(n, ty))
        {
            continue;
        }
        PiWalk::new(PiMode::Close(&enclosing), ids).ty(vars, ty, 0);
    }
}

/// `term`, standing `by` binders shallower than where it was written, none of which it reads:
/// each reference to a binder around it counts `by` binders fewer ([`PiMode::Shift`]).
pub(crate) fn lowered_term(term: &TypedExpr, by: u32) -> TypedExpr {
    let mut out = term.clone_preserving_ids();
    if by > 0 {
        let by: i32 = by.try_into().expect("binder depth fits i32");
        PiWalk::new(PiMode::Shift(-by), Ids::Kept).expr(&mut Closed::default(), &mut out, 0);
    }
    out
}

/// `term`, standing `by` binders deeper than where it was written: each reference to a binder
/// around it counts the `by` binders crossed besides ([`PiMode::Shift`]). The copy keeps its
/// ids: it serves a comparison or a hash reading a type `let`'s definition below its `let`.
pub(crate) fn raised_term(term: &TypedExpr, by: u32) -> TypedExpr {
    raised_term_copying(term, by, Ids::Kept)
}

/// [`raised_term`] whose copy, and each predicate the raise converts, takes `ids`: a raised
/// copy a stored type keeps is a duplicate.
pub(crate) fn raised_term_copying(term: &TypedExpr, by: u32, ids: Ids) -> TypedExpr {
    let mut out = term.copied(ids);
    if by > 0 {
        PiWalk::new(
            PiMode::Shift(by.try_into().expect("binder depth fits i32")),
            ids,
        )
        .expr(&mut Closed::default(), &mut out, 0);
    }
    out
}

/// A dependent tuple's components as a plain tuple's elements, when no component reads an
/// earlier one. A reference in component `𝑘` to a binder around the tuple crosses the `𝑘`
/// components before it, and crosses nothing in the plain tuple, so it comes `𝑘` closer
/// (`src/ccl/design/type-inference.md`, "Representation").
pub fn tuple_of_components(
    vars: &mut dyn Vars,
    components: Vec<(Option<Name>, Type)>,
    ids: Ids,
) -> Vec<Type> {
    components
        .into_iter()
        .enumerate()
        .map(|(k, (_, mut ty))| {
            if k > 0 && references_binder_within(&ty, u32::MAX) {
                PiWalk::new(PiMode::Shift(-(k as i32)), ids).ty(vars, &mut ty, 0);
            }
            ty
        })
        .collect()
}

/// Move references to binders around `ty` past `by` new binders. References to binders
/// introduced inside `ty` keep their distances.
pub fn weaken_pi_binders<'t>(vars: &mut dyn Vars, ty: &'t Type, by: u32) -> Cow<'t, Type> {
    if by == 0 || !references_binder_within(ty, u32::MAX) {
        return Cow::Borrowed(ty);
    }
    let mut out = ty.clone();
    PiWalk::new(
        PiMode::Shift(by.try_into().expect("binder depth fits i32")),
        Ids::Fresh,
    )
    .ty(vars, &mut out, 0);
    Cow::Owned(out)
}

/// Open the binder `depth` crossings out of `ty` at `target`: the
/// [`open_pi_binder`] walk started `depth` crossings deep. A projection out of
/// a dependent tuple opens component `𝑘`'s earlier components outermost first,
/// component `𝑗` at depth `𝑘 − 1 − 𝑗`; opening the outermost remaining binder
/// changes no distance to the ones inside it, so no index shifts.
pub fn open_pi_binder_at(
    vars: &mut dyn Vars,
    target: &Mapping,
    domain: &Type,
    ty: &Type,
    depth: u32,
    ids: Ids,
) -> Type {
    let mut out = ty.clone();
    PiWalk::new(PiMode::Open(target), ids)
        .over(domain)
        .ty(vars, &mut out, depth);
    out
}

/// A dependent tuple's components, each opened at the ones before it: component `𝑘`'s
/// reference to component `𝑗` becomes what `at(𝑗, opened_𝑗)` maps it to, outermost first,
/// where `opened_𝑗` is component `𝑗` already opened (`src/ccl/design/type-inference.md`,
/// "Projection"). `at` is asked only for the components a later one reads.
pub fn open_tuple_components(
    vars: &mut dyn Vars,
    components: &[(Option<Name>, Type)],
    mut at: impl FnMut(usize, &Type) -> Mapping,
    ids: Ids,
) -> Vec<Type> {
    let mut opened: Vec<Type> = Vec::with_capacity(components.len());
    for (k, (_, component)) in components.iter().enumerate() {
        let mut ty = component.clone();
        for (j, earlier) in opened.iter().enumerate() {
            let index = (k - 1 - j) as u32;
            if references_binder(&ty, index) {
                ty = open_pi_binder_at(vars, &at(j, earlier), earlier, &ty, index, ids);
            }
        }
        opened.push(ty);
    }
    opened
}

/// Rewrite each projection `binder.𝑘` in `ty`'s predicates to `components[𝑘]`, where
/// `binder` names the value a pairing `⟨𝑓₀, 𝑓₁, …⟩` built, so `components[𝑘]` is `𝑎 ▷ 𝑓ₖ`
/// for its input `𝑎`. A bare reference to `binder` stays. The rewrite a pass performs where
/// it removes the binder of a pairing's value, so nothing reads that binder after it.
pub fn rewrite_pairing_projections(binder: &Name, components: &[TypedExpr], ty: &mut Type) {
    rewrite_pairing_projections_memo(binder, components, ty, &PredMemo::new());
}

/// [`rewrite_pairing_projections`] through `memo`, so a predicate shared across the types a
/// caller rewrites for one `binder` and `components` is rebuilt once and stays shared. The
/// memo is good for that one rewrite only: its entries are keyed by predicate alone.
pub fn rewrite_pairing_projections_memo(
    binder: &Name,
    components: &[TypedExpr],
    ty: &mut Type,
    memo: &PredMemo<()>,
) {
    fn in_type(
        ty: &mut Type,
        binder: &Name,
        components: &[TypedExpr],
        memo: &PredMemo<()>,
    ) -> bool {
        crate::ccl::ccl_utils::walk_refined_predicates_mut(ty, memo, &(), &mut |pred, memo| {
            in_expr(pred, binder, components, memo)
        })
    }
    // Top-down, so a component standing where `binder.𝑘` stood is not read again as
    // a projection out of the binder. Changes are reported as they are made, not found by
    // comparing a type with its old self: type equality reads predicates in normal form,
    // which does not see a rewrite inside a cast's target.
    fn in_expr(
        e: &mut TypedExpr,
        binder: &Name,
        components: &[TypedExpr],
        memo: &PredMemo<()>,
    ) -> bool {
        if let TypedExprNode::Apply { argument, function } = &e.node
            && is_var_named(argument, binder)
            && let TypedExprNode::Proj(crate::ccl::ProjKey::Index(k)) = function.node
            && let Some(component) = components.get(k)
        {
            *e = component.duplicate();
            return true;
        }
        let mut changed = false;
        e.walk_type_slots_mut(|t| changed |= in_type(t, binder, components, memo));
        e.walk_children_mut(|c| changed |= in_expr(c, binder, components, memo));
        changed
    }
    in_type(ty, binder, components, memo);
}

/// `codomain`, read off a function binding `fun_binder`, spelled at the name `to`: what a
/// binder of that name sees the function return at it.
pub fn codomain_renamed(
    vars: &mut dyn Vars,
    fun_binder: &FunBinder,
    domain: &Type,
    to: &Name,
    codomain: &Type,
) -> Type {
    let target = FunBinder::Whole(to.clone());
    let opened = open_at_binder_in(vars, &target, domain, codomain, Ids::Fresh);
    if fun_binder.names().any(|n| is_free_in_type(n, &opened)) {
        Subst::id()
            .aligned_binders(fun_binder, &target)
            .apply_type_in(vars, &opened)
    } else {
        opened
    }
}

/// `codomain` opened at `binder`, the function it was read off binding that name.
fn open_codomain_at(vars: &mut dyn Vars, binder: &Name, domain: &Type, codomain: &Type) -> Type {
    open_at_binder_in(
        vars,
        &FunBinder::Whole(binder.clone()),
        domain,
        codomain,
        Ids::Fresh,
    )
}

/// A morphism's `codomain` in the form its *consumer* speaks: descent
/// under a dependent morphism's binder, where its own reference to that binder
/// is the free name rather than an index
/// (`src/ccl/design/type-inference.md`, "Where the conversions run").
///
/// The rebuild passes all reach for this at the same shape — a chain adjacency,
/// an application's transformer function, a recognizer matching a family's
/// predicate — each holding the morphism and the codomain it just read off it.
/// A non-dependent morphism and an index-free codomain pass through untouched,
/// so a caller with nothing to open pays a scan.
pub fn open_codomain_in(vars: &mut dyn Vars, morphism: &Type, codomain: &Type) -> Type {
    match morphism.lets_distributed().peel_refinements() {
        Type::Fun { binder, domain, .. }
            if !binder.is_none() && references_enclosing_function(codomain) =>
        {
            open_at_binder_in(vars, &named_binder(binder), domain, codomain, Ids::Fresh)
        }
        _ => {
            debug_assert!(
                !matches!(
                    morphism.peel_refinements(),
                    Type::Fun {
                        binder: FunBinder::None,
                        ..
                    }
                ) || !references_enclosing_function(codomain),
                "an unnamed function's codomain references it: the index has no \
                 binder to open at, so nothing downstream can resolve it",
            );
            codomain.clone()
        }
    }
}

/// [`open_codomain_in`] outside every typing run, through
/// [`Closed`](crate::ccl::infer::solver::Closed).
pub fn open_codomain(morphism: &Type, codomain: &Type) -> Type {
    open_codomain_in(&mut Closed::default(), morphism, codomain)
}

/// A conversion [`PiWalk`] performs, as a pass-scoped memo keys it: the enclosing functions a
/// close converts, or the name an opening renames to. An opening that discharges a term has
/// no key, since its target is a term rather than a name.
#[derive(Clone, PartialEq, Eq, Hash)]
enum ConversionKey {
    Close(Vec<FunBinder>),
    Rename(Name),
    Components(Vec<Name>),
}

/// The conversions of every [`PiWalk`] a pass runs, keyed by the predicate's allocation, the
/// conversion and its input type, binder and element depths, and the relevant shadow
/// ([`PiWalk::shadow_key`]).
/// A conversion is a function of those. Occurrences that shared one predicate leave sharing
/// one conversion however many walks reach them (`src/ccl/design/type-inference.md`, "Sharing is an
/// invariant, not an optimization detail"). Each entry keeps the original alive, so the
/// allocation it is keyed by is not reused while the memo stands.
#[derive(Default)]
struct ConversionMemo {
    entries: HashMap<ConversionEntryKey, Vec<ConvertedPredicate>>,
}

#[derive(Clone)]
struct ConvertedPredicate {
    input: Rc<Type>,
    // Keep the allocation that the key names alive.
    #[allow(dead_code)]
    origin: Rc<HeldTerm>,
    converted: Rc<HeldTerm>,
}

/// A [`ConversionMemo`] bucket's key: the predicate's allocation, conversion, binder and element
/// depths, relevant shadow, and what the conversion's copies do with ids. Entries distinguish
/// input types outside the memo's borrow.
type ConversionEntryKey = (PredicateId, ConversionKey, u32, u32, Vec<Name>, Ids);

thread_local! {
    static CONVERSION_MEMO: std::cell::RefCell<Option<ConversionMemo>> =
        const { std::cell::RefCell::new(None) };
}

/// What the reads in progress have computed under substitutions, by the allocations of each
/// substitution's entries ([`EntriesKey`]) and of what it acted on: terms
/// ([`Subst::apply_expr_shared`]) and projections
/// ([`Subst::apply_projection_shared`]). A type read under one substitution meets the same
/// terms under it at every visit, and computing each once is what keeps a read's cost the
/// size of what it reads.
///
/// Each entry keeps the substitution and what it acted on, so none of the allocations its key
/// names is reused while the reads last. Acting suspends on the variables the terms hold, so
/// the entries are kept and forgotten with the reads' suspensions ([`Solver::read`]).
#[derive(Default)]
pub(crate) struct ReadMemo {
    terms: HashMap<(EntriesKey, *const HeldTerm), Applied<HeldTerm, Rc<HeldTerm>>>,
    projections: HashMap<
        (EntriesKey, *const HeldTerm, crate::ccl::ty::CollectionPart),
        Applied<HeldTerm, Type>,
    >,
    /// Views minted since the last write, whose bounds consist only of their defining edge.
    suspension_sources:
        HashMap<crate::ccl::infer_var::InferVarId, (Rc<crate::ccl::infer_var::InferVar>, Subst)>,
}

/// A [`ReadMemo`] entry: the substitution and the term it acted on, kept so the allocations the
/// entry's key names stay allocated, and what acting produced.
type Applied<E, T> = (Subst, Rc<E>, T);

impl ReadMemo {
    /// Forget every entry: the reads that made them have ended.
    pub(crate) fn clear(&mut self) {
        self.terms.clear();
        self.projections.clear();
        self.forget_suspension_sources();
    }

    pub(crate) fn forget_suspension_sources(&mut self) {
        self.suspension_sources.clear();
    }
}

/// A substitution's term binders and eliminations by the allocations they hold. Two
/// substitutions with one key map the same binders alike to the same terms and eliminate
/// through the same terms. The witness half is not part of the key: a term or projection is
/// memoized only under a substitution without one.
#[derive(PartialEq, Eq, Hash)]
struct EntriesKey {
    binders: Vec<(Binder, EntryKey)>,
    elims: Vec<(u8, *const (), *const ())>,
    ids: Ids,
}

/// One binder's entry in an [`EntriesKey`].
#[derive(PartialEq, Eq, Hash)]
enum EntryKey {
    Rename(Binder),
    Discharge(*const TypedExpr),
    Let(*const HeldTerm),
    Join(Option<*const TypedExpr>, JoinSite),
}

impl EntriesKey {
    fn of(s: &Subst) -> Self {
        let null = std::ptr::null::<()>();
        EntriesKey {
            binders: s
                .binders
                .iter()
                .map(|(k, m)| {
                    let entry = match m {
                        Mapping::Rename(to) => EntryKey::Rename(to.clone()),
                        Mapping::Discharge(t) => EntryKey::Discharge(Rc::as_ptr(t)),
                        Mapping::Let(t) => EntryKey::Let(Rc::as_ptr(t)),
                        Mapping::Join(t, site) => EntryKey::Join(t.as_ref().map(Rc::as_ptr), *site),
                    };
                    (k.clone(), entry)
                })
                .collect(),
            elims: s
                .elims
                .iter()
                .map(|e| match e {
                    Elim::Top(c) => (0, Rc::as_ptr(c).cast(), null),
                    Elim::Kind(k, c) => (1, Rc::as_ptr(k).cast(), Rc::as_ptr(c).cast()),
                    Elim::ReadBack(k, c) => (2, Rc::as_ptr(k).cast(), Rc::as_ptr(c).cast()),
                    Elim::Onto(k) => (3, Rc::as_ptr(k).cast(), null),
                    Elim::Map(m) => (4, Rc::as_ptr(m).cast(), null),
                })
                .collect(),
            ids: s.ids,
        }
    }
}

/// The predicates one transport application has rewritten, so every occurrence of a shared
/// predicate reached under the same substitution takes one rewritten term
/// ([`with_transport_memo`]). Keyed by the predicate's allocation; each entry keeps the original
/// alive, so the allocation is not reused while the memo stands.
#[derive(Default)]
pub struct TransportMemo {
    entries: HashMap<PredicateId, Vec<(Rc<HeldTerm>, Subst, crate::ccl::Refinement)>>,
}

/// Run `f`, a transport application ([`Subst::apply_type`], [`Subst::apply_expr`],
/// [`Subst::force_refinement`]), with one memo for the predicates it rewrites, or under the
/// memo an enclosing application already opened. The in-place mode threads a [`PredMemo`]
/// through its walk for the same reason: a predicate shared across the type slots of the term
/// being substituted stays shared in the result (`src/ccl/design/type-inference.md`, "Sharing
/// is an invariant, not an optimization detail").
///
/// The memo lives in `solver` while the outermost application runs. An entry is the rewrite of
/// its predicate under its substitution wherever it is read, so a memo a panicking application
/// leaves standing stays correct in a solver whose run is ending.
pub(crate) fn with_transport_memo<R>(vars: &mut dyn Vars, f: impl FnOnce(&mut dyn Vars) -> R) -> R {
    if vars.transport_memo().is_some() {
        return f(vars);
    }
    *vars.transport_memo_mut() = Some(TransportMemo::default());
    let out = f(vars);
    *vars.transport_memo_mut() = None;
    out
}

/// The rewrite of `predicate` under `subst` an earlier occurrence in this application made.
fn transport_memo_get(
    vars: &dyn Vars,
    predicate: &Rc<HeldTerm>,
    subst: &Subst,
) -> Option<crate::ccl::Refinement> {
    vars.transport_memo()?
        .entries
        .get(&Rc::as_ptr(predicate))?
        .iter()
        .find(|(_, s, _)| s == subst)
        .map(|(_, _, r)| r.clone())
}

/// Record `rewritten` as `predicate`'s rewrite under `subst` for this application.
fn transport_memo_put(
    vars: &mut dyn Vars,
    predicate: &Rc<HeldTerm>,
    subst: Subst,
    rewritten: &crate::ccl::Refinement,
) {
    if let Some(memo) = vars.transport_memo_mut().as_mut() {
        memo.entries
            .entry(Rc::as_ptr(predicate))
            .or_default()
            .push((Rc::clone(predicate), subst, rewritten.clone()));
    }
}

/// Run `f` with one memo for the binder conversions it performs ([`ConversionMemo`]), or
/// under the memo already standing. A pass that builds many types over the same predicates,
/// lambda elimination say, wraps its run in this.
pub(crate) fn with_conversion_memo<R>(f: impl FnOnce() -> R) -> R {
    if CONVERSION_MEMO.with(|m| m.borrow().is_some()) {
        return f();
    }
    struct Clear;
    impl Drop for Clear {
        fn drop(&mut self) {
            CONVERSION_MEMO.with(|m| m.borrow_mut().take());
        }
    }
    CONVERSION_MEMO.with(|m| *m.borrow_mut() = Some(ConversionMemo::default()));
    let _clear = Clear;
    f()
}

/// Which conversion a [`PiWalk`] performs.
enum PiMode<'a> {
    /// `Var(n)` where `n` names an enclosing function becomes `Var(PiBound(k))`,
    /// `k` the codomain crossings between the reference and it: that function's
    /// distance in the stack (innermost last, unnamed crossings as [`FunBinder::None`])
    /// plus the crossings walked inside the converted structure itself. A name of a
    /// component, and a projection `p.𝑗` of a whole binder `p`, become the reference to
    /// component `𝑗` (`PiRef::component`).
    Close(&'a [FunBinder]),
    /// `Var(PiBound(d))` at depth `d` becomes the target (a `Var` for a
    /// rename, the discharged term for an application); a reference to component `𝑗` becomes
    /// the target's component `𝑗`.
    Open(&'a Mapping),
    /// `Var(PiBound(d))` at depth `d` opened at the names of the input's components: a
    /// reference to component `𝑗` becomes the `𝑗`th name, and a read of the whole input the
    /// tuple of them.
    OpenComponents(&'a [Name]),
    /// Shift references to enclosing binders by this many crossings. A negative shift
    /// removes binders that no reference reaches. Interior binders keep their distances.
    Shift(i32),
}

/// The shared engine under [`close_pi_binder`] and [`open_pi_binder`]: one
/// walk over the mixed type/term structure, threading the crossed-codomain
/// depth. Only a `Fun` codomain crossing deepens; a domain, a refinement
/// predicate, and a predicate's interior type slots stay at their enclosing
/// depth.
struct PiWalk<'a> {
    mode: PiMode<'a>,
    /// What the terms the walk copies to convert do with their ids ([`Ids`]).
    ids: Ids,
    /// Rewrites performed, for change detection (an untouched predicate keeps
    /// its original `Rc`).
    changed: usize,
    /// Predicate terms already rewritten at a given depth, so occurrences
    /// that entered sharing one `Rc` leave sharing one `Rc`. Keyed by depth
    /// too: one term reachable at two depths is two different rewrites. Keyed
    /// by the shadow that can change the result as well ([`Self::shadow_key`]),
    /// so that a predicate shared under many binders converts once.
    memo: HashMap<(PredicateId, u32, u32, Vec<Name>), Rc<HeldTerm>>,
    /// Refinements entered: a term opening puts here reads an enclosing element this many
    /// refinements further out.
    elems: u32,
    /// Term binders a predicate's interior introduces, innermost last. A
    /// reference to one of these is bound by the predicate's own lambda, not
    /// by an enclosing function, so closing leaves it alone
    /// (`src/ccl/design/type-inference.md`, "Interior term binders stay
    /// named, and compare by position").
    shadowed: Vec<Name>,
    /// The input type whose components an opening reads.
    whole_ty: Rc<Type>,
    /// The binder renames for the converted terms this walk copies.
    term_renames: crate::ccl::scope::RenameWork,
}

impl<'a> PiWalk<'a> {
    fn new(mode: PiMode<'a>, ids: Ids) -> Self {
        PiWalk {
            mode,
            ids,
            changed: 0,
            memo: HashMap::new(),
            shadowed: Vec::new(),
            elems: 0,
            whole_ty: Rc::new(Type::Hole),
            term_renames: crate::ccl::scope::RenameWork::new(ids),
        }
    }

    /// This walk opening a projection of the input by rename over `ty`, the input's type.
    fn over(mut self, ty: &Type) -> Self {
        self.whole_ty = Rc::new(ty.clone());
        self
    }

    // A key is an atom, so opening a reference to a computation or an unnameable
    // projection widens it. The reference coordinates are the same as a predicate's.
    fn key(&self, name: &Name, depth: u32) -> Option<crate::ccl::place::EvaluatedKey> {
        use crate::ccl::place::EvaluatedKey;
        match &self.mode {
            PiMode::Close(enclosing) if !self.shadowed.contains(name) => {
                if let Some(reference) = enclosing
                    .iter()
                    .rev()
                    .enumerate()
                    .find_map(|(d, binder)| binder.reference(name, d as u32 + depth))
                {
                    return Some(EvaluatedKey::Value(reference));
                }
            }
            PiMode::Shift(by) => {
                if let Name::PiBound(r) = name
                    && r.index >= depth
                {
                    let index = r
                        .index
                        .checked_add_signed(*by)
                        .filter(|i| *i >= depth)
                        .expect("shifting a key reference neither captures nor removes its binder");
                    return Some(EvaluatedKey::Value(Name::PiBound(
                        crate::ccl::names::PiRef {
                            index,
                            component: r.component,
                            hint: r.hint.clone(),
                        },
                    )));
                }
            }
            PiMode::OpenComponents(names) if name.pi_bound_index() == Some(depth) => {
                return name
                    .pi_bound_component()
                    .and_then(|j| names.get(j as usize))
                    .map(|n| EvaluatedKey::Value(n.clone()));
            }
            PiMode::Open(target) if name.pi_bound_index() == Some(depth) => {
                return match (target, name.pi_bound_component()) {
                    (Mapping::Rename(n), None) => Some(EvaluatedKey::Value(n.clone())),
                    (Mapping::Discharge(term), None) => EvaluatedKey::of(term),
                    (Mapping::Discharge(term), Some(j)) => match &term.node {
                        TypedExprNode::Tuple(parts) => {
                            parts.get(j as usize).and_then(EvaluatedKey::of)
                        }
                        _ => None,
                    },
                    _ => None,
                };
            }
            _ => {}
        }
        Some(EvaluatedKey::Value(name.clone()))
    }

    fn capability_keys(
        &mut self,
        capabilities: &mut crate::ccl::capabilities::Capabilities,
        depth: u32,
    ) {
        use crate::ccl::place::EvaluatedKey;
        let changed = std::cell::Cell::new(false);
        let mapped = capabilities.restate_keys(&|n| {
            let mapped = self.key(n, depth);
            if !matches!(&mapped, Some(EvaluatedKey::Value(name)) if name == n) {
                changed.set(true);
            }
            mapped
        });
        if changed.get() {
            *capabilities = mapped;
            self.changed += 1;
        }
    }

    // `ty` and `expr` recurse into each other through refinement predicates, one frame
    // per nesting level of the type and of every term inside it; grow on demand, as
    // the other pass-level walks do.
    fn ty(&mut self, vars: &mut dyn Vars, ty: &mut Type, depth: u32) {
        crate::util::ensure_sufficient_stack(|| self.ty_inner(vars, ty, depth))
    }

    fn ty_inner(&mut self, vars: &mut dyn Vars, ty: &mut Type, depth: u32) {
        match ty {
            // No structural children. An `Infer`'s bounds are the live
            // graph's, name-spelled — a construction-time
            // conversion must not reach through and rewrite them.
            Type::Base(_)
            | Type::UIntRange(_)
            | Type::DataSource(_)
            | Type::Undetermined(_)
            | Type::ChanDom(..)
            | Type::Txn(_)
            | Type::Hole
            | Type::SharedHole(_)
            | Type::Param(_)
            | Type::BarrierHole(_)
            | Type::Infer(_) => {}
            Type::Poly(poly) => {
                let poly = Rc::make_mut(poly);
                let binder = match poly.body.former() {
                    Type::Fun { binder, .. } => Some(binder.clone()),
                    // A def's annotation carries its parameters and requirements. Its lambda
                    // supplies the signature, so the stored annotation still has a hole body.
                    Type::Hole => Some(FunBinder::None),
                    _ => None,
                };
                for (ty, requires) in poly.types_with_argument_scope_mut() {
                    if let (true, Some(binder)) = (requires, &binder) {
                        let base = self.shadowed.len();
                        self.shadowed.extend(binder.names().cloned());
                        self.ty(vars, ty, depth + 1);
                        self.shadowed.truncate(base);
                    } else {
                        self.ty(vars, ty, depth);
                    }
                }
            }
            Type::BoundedHole(t) => self.ty(vars, t, depth),
            Type::Fun {
                binder,
                fun_kind,
                domain,
                codomain,
                capabilities,
            } => {
                // A binder scopes over its codomain only: the domain stays at
                // the enclosing depth, the codomain is one crossing deeper. A name
                // reference beneath it to its own spelling is its own, so closing
                // leaves it to that binder. A sum's candidates are alternatives for the
                // domain, so they stand where it does.
                for w in fun_kind.witnesses_mut() {
                    for t in w.types_mut() {
                        self.ty(vars, t, depth);
                    }
                }
                self.ty(vars, domain, depth);
                let base = self.shadowed.len();
                self.shadowed.extend(binder.names().cloned());
                self.capability_keys(capabilities, depth + 1);
                self.ty(vars, codomain, depth + 1);
                self.shadowed.truncate(base);
            }
            Type::Refinement(base, refinements) => {
                self.ty(vars, base, depth);
                self.elems += 1;
                refinements.rewrite_each(|_, r| self.held(vars, r, depth));
                self.elems -= 1;
            }
            Type::Tuple(ts) | Type::OpenTuple(ts) => {
                ts.iter_mut().for_each(|t| self.ty(vars, t, depth))
            }
            // Component `𝑘` sits inside the scopes of the `𝑘` components before it.
            Type::DepTuple(cs) => {
                let base = self.shadowed.len();
                for (k, (name, t)) in cs.iter_mut().enumerate() {
                    self.ty(vars, t, depth + k as u32);
                    if let Some(b) = name {
                        self.shadowed.push(b.clone());
                    }
                }
                self.shadowed.truncate(base);
            }
            // An index domain reads preceding binders by name, and the body
            // is closed inside every binder.
            Type::Family { binders, body } => {
                let base = self.shadowed.len();
                for (name, t) in binders.iter_mut() {
                    self.ty(vars, t, depth);
                    if let Some(name) = name {
                        self.shadowed.push(name.clone());
                    }
                }
                self.ty(vars, body, depth + binders.len() as u32);
                self.shadowed.truncate(base);
            }
            Type::Nominal(_, ts) => ts.iter_mut().for_each(|t| self.ty(vars, t, depth)),
            Type::Split { input, output } => {
                self.ty(vars, input, depth);
                self.ty(vars, output, depth);
            }
            Type::Record(fs) => fs.iter_mut().for_each(|(_, t)| self.ty(vars, t, depth)),
            Type::Variant(tags, _) => tags.iter_mut().for_each(|(_, t)| self.ty(vars, t, depth)),
            Type::History { function, .. } => self.ty(vars, function, depth),
            // A witness reference is a leaf in its own namespace: it neither is
            // nor crosses a Pi index.
            Type::WitnessRef(_) => {}
            // A projected sum and a family's arguments are converted as a predicate is; they
            // bind no element.
            Type::CollectionProjection(_) | Type::FamilyApp(_) => {
                for held in ty.held_terms_mut() {
                    self.held(vars, held, depth);
                }
            }
            // The definition stands where the `let` does and is converted as a projected sum
            // is. The body is under the `let`'s binder, a name that crosses no index.
            Type::Let(l) => {
                let l = Rc::make_mut(l);
                self.held(vars, l, depth);
                let base = self.shadowed.len();
                self.shadowed.push(l.name.clone());
                self.ty(vars, &mut l.body, depth);
                self.shadowed.truncate(base);
            }
        }
    }

    /// The part of [`Self::shadowed`] that can change what a term converts to. Opening and
    /// lowering rewrite indices, which no name shadows, so no shadow does. Closing leaves a
    /// reference to a shadowed name alone, which matters only where that name is one of
    /// the enclosing functions being closed.
    fn shadow_key(&self) -> Vec<Name> {
        match &self.mode {
            PiMode::Open(_) | PiMode::OpenComponents(_) | PiMode::Shift(_) => Vec::new(),
            PiMode::Close(enclosing) => self
                .shadowed
                .iter()
                .filter(|n| enclosing.iter().any(|f| f.binds(n)))
                .cloned()
                .collect(),
        }
    }

    /// This walk's conversion as a [`ConversionMemo`] keys it.
    fn conversion_key(&self) -> Option<ConversionKey> {
        match &self.mode {
            PiMode::Close(enclosing) => Some(ConversionKey::Close(enclosing.to_vec())),
            PiMode::OpenComponents(names) => Some(ConversionKey::Components(names.to_vec())),
            PiMode::Open(Mapping::Rename(n)) => Some(ConversionKey::Rename(n.clone())),
            PiMode::Open(_) | PiMode::Shift(_) => None,
        }
    }

    /// Convert a term a type holds — a refinement's predicate or a projection's sum — once
    /// per pass, every occurrence re-pointed at the one conversion.
    fn held(
        &mut self,
        vars: &mut dyn Vars,
        r: &mut (impl crate::ccl::TermHolder + ?Sized),
        depth: u32,
    ) {
        let key = (Rc::as_ptr(r.held()), depth, self.elems, self.shadow_key());
        if let Some(done) = self.memo.get(&key) {
            self.install_converted(r, Rc::clone(done));
            return;
        }
        let pass_key = self
            .conversion_key()
            .map(|c| (key.0, c, depth, self.elems, key.3.clone(), self.ids));
        if let Some(done) = pass_key.as_ref().and_then(|k| {
            // Type equality normalizes quoted terms and can open binders. Compare outside
            // the memo's borrow because normalization can consult and extend this memo.
            let candidates = CONVERSION_MEMO.with(|m| {
                m.borrow()
                    .as_ref()
                    .and_then(|memo| memo.entries.get(k).cloned())
            });
            candidates?
                .into_iter()
                .find_map(|entry| (entry.input == self.whole_ty).then_some(entry.converted))
        }) {
            self.memo.insert(key, Rc::clone(&done));
            self.install_converted(r, done);
            return;
        }
        // A converted predicate is a **derived** term, not a replacement: the
        // stored closed form stays live on the type this view was read off, so
        // the two are two live terms and cannot share an id-set (the
        // `predicate-vs-predicate` half of `predicate_id_collisions`). The clone
        // therefore freshens, which makes this a rewrite like any other and puts
        // it under a recording named by the term it converts — the same shape
        // `PredMemo::rebuild` uses for its deriving branch. Without the guard the
        // fresh ids are minted with nothing recording, and surface as dangling
        // parents once a later recorded rewrite names the converted root.
        let r_origin = Rc::clone(r.held());
        let (mut pred, before) = {
            let _g = crate::ccl::provenance::enter(
                r.held().node_id(),
                "predicate.coordinate",
                crate::ccl::provenance::Nature::Machinery,
            );
            let mut pred = (**r.held()).copied(self.ids);
            let before = self.changed;
            self.expr(vars, &mut pred, depth);
            (pred, before)
        };
        let done = if self.changed > before {
            // Occurrences that shared the original re-share the conversion
            // through the memo.
            crate::ccl::scope::freshen_rewritten_binders(&mut pred, &self.term_renames);
            let done = HeldTerm::derived(pred, &r_origin);
            r.replace_held(Rc::clone(&done));
            done
        } else {
            Rc::clone(r.held())
        };
        if let Some(k) = pass_key {
            let origin = Rc::clone(&r_origin);
            CONVERSION_MEMO.with(|m| {
                if let Some(memo) = m.borrow_mut().as_mut() {
                    memo.entries.entry(k).or_default().push(ConvertedPredicate {
                        input: Rc::clone(&self.whole_ty),
                        origin,
                        converted: Rc::clone(&done),
                    });
                }
            });
        }
        self.memo.insert(key, done);
    }

    fn install_converted(
        &mut self,
        slot: &mut (impl crate::ccl::TermHolder + ?Sized),
        term: Rc<HeldTerm>,
    ) {
        if !Rc::ptr_eq(&term, slot.held()) {
            slot.replace_held(term);
            // An enclosing term must retain its rebuilt allocation when only a nested term changed.
            self.changed += 1;
        }
    }

    fn expr(&mut self, vars: &mut dyn Vars, e: &mut TypedExpr, depth: u32) {
        crate::util::ensure_sufficient_stack(|| self.expr_inner(vars, e, depth))
    }

    fn expr_inner(&mut self, vars: &mut dyn Vars, e: &mut TypedExpr, depth: u32) {
        match &self.mode {
            PiMode::Close(enclosing) => {
                // A projection of the whole input and a component parameter denote the
                // same input position. Store both as a component reference.
                let component = match &e.node {
                    TypedExprNode::Apply { function, argument }
                        if let TypedExprNode::Proj(crate::ccl::ProjKey::Index(j)) =
                            &function.node
                            && let TypedExprNode::Var(n) = &argument.node =>
                    {
                        match n {
                            Name::PiBound(r) if r.component.is_none() => {
                                let mut r = r.clone();
                                r.component = Some(*j as u32);
                                Some(Name::PiBound(r))
                            }
                            _ if !self.shadowed.contains(n) => enclosing
                                .iter()
                                .rev()
                                .position(|b| matches!(b, FunBinder::Whole(p) if p == n))
                                .map(|dist| Name::pi_component(dist as u32 + depth, *j as u32, n)),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                if let Some(component) = component {
                    e.node = TypedExprNode::Var(component);
                    self.changed += 1;
                }
                if let TypedExprNode::Var(n) = &e.node
                    && !self.shadowed.contains(n)
                    && let Some(dist) = enclosing.iter().rev().position(|f| f.binds(n))
                {
                    // The spelling rides along as the reference's display
                    // hint: a diagnostic that blames this refinement detached from
                    // its function has none to read a name off.
                    let index = dist as u32 + depth;
                    e.node = TypedExprNode::Var(
                        enclosing[enclosing.len() - 1 - dist]
                            .reference(n, index)
                            .expect("the enclosing binder names this parameter"),
                    );
                    self.changed += 1;
                    // Fall through: the occurrence's type slot may itself
                    // carry references to convert.
                }
            }
            PiMode::Shift(by) => {
                if let TypedExprNode::Var(Name::PiBound(r)) = &e.node
                    && r.index >= depth
                {
                    let index = r.index.checked_add_signed(*by).filter(|i| *i >= depth)
                        .expect("shifting enclosing references neither captures nor removes their binders");
                    e.node = TypedExprNode::Var(Name::PiBound(crate::ccl::names::PiRef {
                        index,
                        component: r.component,
                        hint: r.hint.clone(),
                    }));
                    self.changed += 1;
                    // Fall through: the occurrence's type slot may carry references too.
                }
            }
            PiMode::OpenComponents(names) => {
                if let TypedExprNode::Var(Name::PiBound(r)) = &e.node
                    && r.index == depth
                {
                    let _g = crate::ccl::provenance::enter(
                        e.node_id(),
                        "subst.open_components",
                        crate::ccl::provenance::Nature::Machinery,
                    );
                    match r.component {
                        Some(j) => e.node = TypedExprNode::Var(names[j as usize].clone()),
                        None => {
                            let parts = names
                                .iter()
                                .enumerate()
                                .map(|(j, n)| {
                                    let component = self
                                        .whole_ty
                                        .component_type_in(vars, j, |k, earlier| {
                                            TypedExpr::var(&names[k]).with_ty(earlier.clone())
                                        })
                                        .unwrap_or(Type::Hole);
                                    TypedExpr::var(n.clone()).with_ty(component)
                                })
                                .collect();
                            e.node = TypedExprNode::Tuple(parts);
                        }
                    }
                    self.changed += 1;
                    self.ty(vars, &mut e.ty, depth);
                    return;
                }
            }
            PiMode::Open(target) => {
                if let TypedExprNode::Var(Name::PiBound(r)) = &e.node
                    && r.index == depth
                    && let Some(j) = r.component
                {
                    let target = *target;
                    let mut occurrence_ty = e.ty.clone();
                    // The projection and its type enter the surrounding refinements
                    // together below. Open the type in that projection's own frame.
                    let surrounding = std::mem::replace(&mut self.elems, 0);
                    self.ty(vars, &mut occurrence_ty, depth);
                    self.elems = surrounding;
                    let _g = crate::ccl::provenance::enter(
                        e.node_id(),
                        "subst.open_component",
                        crate::ccl::provenance::Nature::Machinery,
                    );
                    *e = component_of(
                        vars,
                        target,
                        j,
                        e.node_id,
                        &occurrence_ty,
                        &self.whole_ty,
                        self.ids,
                    );
                    if self.elems > 0 && !free_elem_indices(e).is_empty() {
                        *e = shift_elems(vars, e, self.elems, self.ids);
                    }
                    self.changed += 1;
                    return;
                }
                if let TypedExprNode::Var(n) = &e.node
                    && n.pi_bound_index() == Some(depth)
                {
                    let occurrence_ty = e.ty.clone();
                    *e = target.as_expr_preserving(e.node_id, &occurrence_ty, self.ids);
                    if self.elems > 0 && !free_elem_indices(e).is_empty() {
                        *e = shift_elems(vars, e, self.elems, self.ids);
                    }
                    self.changed += 1;
                    // A `Discharge` replaces the occurrence with a foreign
                    // term, whose own indices are relative to wherever it was
                    // written and must not be read against this depth. A
                    // `Rename` keeps the occurrence's type slot, which is
                    // not yet opened, so that slot is
                    // converted and the term below it is a bare `Var`.
                    if matches!(target, Mapping::Rename(_)) {
                        self.ty(vars, &mut e.ty, depth);
                    }
                    return;
                }
            }
        }
        e.walk_type_slots_mut(|t| self.ty(vars, t, depth));
        // Children under the binders that scope over them: a term binder a
        // predicate introduces shadows an enclosing function that shares its name, and its
        // references are its own.
        let base = self.shadowed.len();
        for_each_scoped_item_mut(e, &mut |item| match item {
            ScopedItemMut::Scope(binders) => {
                self.shadowed.truncate(base);
                self.shadowed.extend(binders.iter().cloned());
            }
            ScopedItemMut::Child(child) => self.expr(vars, child, depth),
            // A `VarRef` here is either this node's own `Var` — already
            // converted above, since `expr` is called on every child — or a
            // place node's write target, which names a mutable variable. A
            // `KeyRef` names a record field. Neither of the latter two is a Pi
            // binder reference.
            ScopedItemMut::VarRef(_) | ScopedItemMut::KeyRef(_) | ScopedItemMut::PlaceRef(_) => {}
        });
        self.shadowed.truncate(base);
    }
}

/// Component `j` of what `target` maps a function's whole input to, at the occurrence
/// `node_id` of type `ty`: a renamed input's projection over `whole_ty`, or a discharged term's
/// component, read off a tuple former and projected out of anything else.
fn component_of(
    vars: &mut dyn Vars,
    target: &Mapping,
    j: u32,
    node_id: NodeId,
    ty: &Type,
    whole_ty: &Type,
    ids: Ids,
) -> TypedExpr {
    let mut project = |tuple: TypedExpr| {
        let mut proj = TypedExpr::proj_index(j as usize);
        proj.ty = tuple
            .ty
            .projection_type(j as usize)
            .unwrap_or_else(|| match &tuple.node {
                TypedExprNode::Var(name) => Type::fun_over_in(
                    vars,
                    name.clone(),
                    tuple.ty.clone(),
                    ty.clone(),
                    crate::ccl::FunKind::Compute,
                ),
                _ => Type::fun(
                    tuple.ty.clone(),
                    weaken_pi_binders(vars, ty, 1).into_owned(),
                ),
            });
        TypedExpr::preserve(
            node_id,
            TypedExprNode::Apply {
                function: Box::new(proj),
                argument: Box::new(tuple),
            },
        )
        .with_ty(ty.clone())
    };
    match target {
        Mapping::Rename(to) => project(TypedExpr::var(to.clone()).with_ty(whole_ty.clone())),
        Mapping::Discharge(t) => match &t.node {
            TypedExprNode::Tuple(parts) if (j as usize) < parts.len() => {
                parts[j as usize].copied_at(node_id, ids)
            }
            _ => project((**t).copied(ids)),
        },
        Mapping::Let(_) => unreachable!("{LET_IN_A_TERM}"),
        Mapping::Join(..) => unreachable!("a joined binder has no term; its occurrence stays"),
    }
}

/// Does `ty` reference the function it was just extracted from — a
/// [`Name::PiBound`] whose index equals the codomain crossings to reach it?
/// This is the dependence test that drives **opening**: descent and
/// application convert exactly the references this finds. A site deciding
/// whether to *keep* a function's binder wants [`codomain_depends_on`], which
/// also admits a name-spelled codomain.
pub fn references_enclosing_function(ty: &Type) -> bool {
    references_binder_within(ty, 1)
}

/// Does `ty` reference any of the `within` binders immediately around it — a
/// [`Name::PiBound`] whose index, less the crossings walked to reach it, is
/// below `within`? `within = 1` is [`references_enclosing_function`]; a
/// dependent tuple's component `𝑘` depends on an earlier component exactly
/// when this holds at `within = 𝑘`.
pub fn references_binder_within(ty: &Type, within: u32) -> bool {
    ty_scan(ty, 0, &(0..within), &mut BTreeSet::new())
}

/// Whether a positional read reaches past the first `within` enclosing binders.
pub(crate) fn references_binder_beyond(ty: &Type, within: u32) -> bool {
    ty_scan(ty, 0, &(within..u32::MAX), &mut BTreeSet::new())
}

/// Whether a clause's keys or held types read past this many enclosing binders.
pub(crate) fn clause_references_binder_beyond(
    capabilities: &crate::ccl::capabilities::Capabilities,
    within: u32,
) -> bool {
    use crate::ccl::infer::solver::held::{Held, HeldVisitor, HoldsSolverState};

    struct Reads(u32, bool);
    impl HeldVisitor for Reads {
        fn held(&mut self, _: Held) {}

        fn type_node(&mut self, ty: &Type) {
            self.1 |= references_binder_beyond(ty, self.0);
        }

        fn enter_term(&mut self, _: &Rc<HeldTerm>) -> bool {
            !self.1
        }
    }

    if capabilities.stated_set().is_none_or(|set| {
        set.any_key(|name| name.pi_bound_index().is_some_and(|index| index >= within))
    }) {
        return true;
    }
    let mut reads = Reads(within, false);
    capabilities.walk_held(&mut reads);
    reads.1
}

/// Does `ty` reference the binder `index` binders around it, by index ([`Name::PiBound`])?
/// A dependent tuple's component `𝑘` reads component `𝑗` exactly when this holds at
/// `index = 𝑘 - 1 - 𝑗`.
pub fn references_binder(ty: &Type, index: u32) -> bool {
    ty_scan(ty, 0, &(index..index + 1), &mut BTreeSet::new())
}

/// [`references_binder_within`] for a term: whether `term` reads one of the `within` binders
/// immediately around it by index, in a node or a type slot.
pub(crate) fn term_references_binder_within(term: &TypedExpr, within: u32) -> bool {
    expr_scan(term, 0, &(0..within), &mut BTreeSet::new())
}

fn ty_scan(
    ty: &Type,
    depth: u32,
    indices: &std::ops::Range<u32>,
    visited: &mut BTreeSet<(PredicateId, u32)>,
) -> bool {
    match ty {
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
        | Type::Infer(_) => false,
        Type::Poly(poly) => {
            let function = matches!(poly.body.former(), Type::Fun { .. } | Type::Hole);
            poly.types_with_argument_scope().any(|(t, requires)| {
                ty_scan(t, depth + u32::from(function && requires), indices, visited)
            })
        }
        Type::BoundedHole(t) => ty_scan(t, depth, indices, visited),
        Type::Fun {
            fun_kind,
            domain,
            codomain,
            capabilities,
            ..
        } => {
            // A sum's candidates stand where its domain does ([`PiWalk`]).
            fun_kind.witnesses().iter().any(|w| {
                w.types()
                    .iter()
                    .any(|t| ty_scan(t, depth, indices, visited))
            }) || ty_scan(domain, depth, indices, visited)
                || capabilities.stated_set().is_some_and(|set| {
                    set.any_key(|n| {
                        n.pi_bound_index()
                            .is_some_and(|i| i > depth && indices.contains(&(i - depth - 1)))
                    })
                })
                || ty_scan(codomain, depth + 1, indices, visited)
        }
        // Keyed by depth as well as by predicate: the answer depends on
        // the crossings walked to reach the refinement, so one shared predicate
        // reached at two depths is two questions. Keying on identity alone
        // answers the second from the first and reports a dependent
        // codomain as independent — the index would then lose its binder.
        Type::Refinement(base, refinements) => {
            refinements.iter().any(|r| {
                visited.insert((r.predicate_id(), depth))
                    && expr_scan(&r.predicate, depth, indices, visited)
            }) || ty_scan(base, depth, indices, visited)
        }
        Type::Tuple(ts) | Type::OpenTuple(ts) => {
            ts.iter().any(|t| ty_scan(t, depth, indices, visited))
        }
        Type::DepTuple(cs) => cs
            .iter()
            .enumerate()
            .any(|(k, (_, t))| ty_scan(t, depth + k as u32, indices, visited)),
        Type::Family { binders, body } => {
            binders
                .iter()
                .any(|(_, t)| ty_scan(t, depth, indices, visited))
                || ty_scan(body, depth + binders.len() as u32, indices, visited)
        }
        Type::Nominal(_, ts) => ts.iter().any(|t| ty_scan(t, depth, indices, visited)),
        Type::Split { input, output } => {
            ty_scan(input, depth, indices, visited) || ty_scan(output, depth, indices, visited)
        }
        Type::Record(fs) => fs.iter().any(|(_, t)| ty_scan(t, depth, indices, visited)),
        Type::Variant(tags, _) => tags
            .iter()
            .any(|(_, t)| ty_scan(t, depth, indices, visited)),
        Type::History { function, .. } => ty_scan(function, depth, indices, visited),
        // A witness reference is a leaf in its own namespace: it neither is
        // nor crosses a Pi index.
        Type::WitnessRef(_) => false,
        // The definition stands where the `let` does, and the body crosses no index.
        Type::CollectionProjection(_) | Type::FamilyApp(_) | Type::Let(_) => {
            ty.held_terms().any(|t| {
                visited.insert((Rc::as_ptr(t), depth)) && expr_scan(t, depth, indices, visited)
            }) || matches!(ty, Type::Let(l) if ty_scan(&l.body, depth, indices, visited))
        }
    }
}
fn expr_scan(
    e: &TypedExpr,
    depth: u32,
    indices: &std::ops::Range<u32>,
    visited: &mut BTreeSet<(PredicateId, u32)>,
) -> bool {
    if matches!(&e.node, TypedExprNode::Var(n)
        if n.pi_bound_index().is_some_and(|i| i >= depth && indices.contains(&(i - depth))))
    {
        return true;
    }
    let mut found = false;
    e.walk_type_slots(|t| found = found || ty_scan(t, depth, indices, visited));
    if found {
        return true;
    }
    e.fold_children(false, |acc, c| acc || expr_scan(c, depth, indices, visited))
}

/// Does `codomain`, just extracted from a function binding `binder`, depend on
/// that function — closed or name-spelled? A closed codomain references it by
/// index ([`references_enclosing_function`]) and a name-spelled one
/// references `binder` by name; a site that keeps or drops the function's binder
/// slot has to admit both, because the slot is what a later descent or
/// application opens the function at and dropping it strands the reference.
///
/// The two callers are the two places a function is rebuilt around a codomain
/// computed elsewhere: `coalesce_compact_go` assembling a `Fun` from a compact
/// view, and `lambda_elim` re-attaching an eliminated lambda's Pi.
pub fn codomain_depends_on(binder: &Name, codomain: &Type) -> bool {
    references_enclosing_function(codomain) || type_free_vars(codomain).contains(binder)
}

/// Whether `ty` is a function whose codomain reads its input, `(𝑘: 𝐾) ⇒ 𝐶[𝑘]`, under any
/// refinements ([`codomain_depends_on`]).
pub fn is_dependent(ty: &Type) -> bool {
    matches!(
        ty.peel_refinements(),
        Type::Fun { binder: FunBinder::Whole(k), codomain, .. } if codomain_depends_on(k, codomain)
    )
}

/// Plug `argument` in for `binder` throughout `codomain`.
///
/// A closed codomain names the binder by index and opens through
/// [`open_pi_binder`]. A name-spelled one substitutes by name, including unresolved slots
/// whose telescopes contain the binder.
pub fn discharge_codomain_in(
    vars: &mut dyn Vars,
    binder: &Name,
    argument: &TypedExpr,
    codomain: &Type,
) -> Type {
    // Applied to its own binder's name, as a projection `𝑝 ▷ .1` typed
    // `(𝑝 : 𝑇) ⇒ 𝐶(𝑝.0)` is: the discharge is the identity, which is the descent
    // under the binder.
    if is_var_named(argument, binder) {
        return open_codomain_at(vars, binder, &argument.ty, codomain);
    }
    let opened = if references_enclosing_function(codomain) {
        open_pi_binder_in(
            vars,
            &Mapping::Discharge(Rc::new(argument.clone_preserving_ids())),
            &argument.ty,
            codomain,
            Ids::Fresh,
        )
    } else {
        codomain.clone()
    };
    if !crate::ccl::free_names::possible_among_in_type([binder], &opened).is_empty() {
        Subst::discharge(binder, argument.clone_preserving_ids()).apply_type_in(vars, &opened)
    } else {
        opened
    }
}

/// [`discharge_codomain_in`] outside every typing run, through
/// [`Closed`](crate::ccl::infer::solver::Closed).
pub fn discharge_codomain(binder: &Name, argument: &TypedExpr, codomain: &Type) -> Type {
    discharge_codomain_in(&mut Closed::default(), binder, argument, codomain)
}

/// The functions a refinement-closing walk is inside of, and the memo that closes
/// refinements against them (see `src/ccl/design/type-inference.md`, "Where the
/// conversions run").
///
/// One type, because two walks have to agree. `compact_go` and `key_go` each close
/// a refinement as it lands, and each must enter and leave the same crossings at the
/// same arms. Two walks that disagreed would spell one refinement two ways, and the
/// `SpecKey` would then split — or share — a specialization the compacted type does
/// not. Holding the stack and the memo in one type leaves them nothing to disagree
/// about.
#[derive(Default)]
pub(crate) struct RefinementScope {
    /// The binders of the `Fun`s the walk is inside of, innermost last (`None`
    /// for an unnamed one — it still counts as a crossing). Pushed entering a
    /// codomain, never a domain: a binder scopes over its codomain only.
    enclosing: Vec<FunBinder>,
    /// Keyed on (predicate identity, enclosing binders) so occurrences that
    /// entered a view sharing one predicate `Rc` leave sharing one `Rc` — the
    /// planning-cost concern of [`crate::ccl::Refinement::predicate`].
    memo: HashMap<(PredicateId, Vec<FunBinder>), ClosedRefinement>,
    /// Each term's reduction using the settled answers of the run this read stands in.
    settled_terms: Option<PredMemo>,
}

/// A refinement [`RefinementScope::close`] closed, and its closing. The refinement is held so
/// the memo key's address stays allocated for the walk: a walk rebuilds predicates as it goes,
/// and a freed one's address taken by another would return the first one's closing for it (the
/// keepalive note on [`crate::ccl::ccl_utils::PredMemo`]).
struct ClosedRefinement {
    /// Never read: holding it is the whole job.
    #[allow(dead_code)]
    origin: crate::ccl::Refinement,
    closed: crate::ccl::Refinement,
}

impl RefinementScope {
    /// Enter the codomain of a `Fun` binding `name` — one crossing deeper.
    pub(crate) fn enter(&mut self, binder: FunBinder) {
        self.enclosing.push(binder);
    }

    /// Leave the codomain [`enter`](Self::enter) entered.
    pub(crate) fn exit(&mut self) {
        self.enclosing.pop();
    }

    /// Visit the direct type children with the binders in scope at each position.
    /// A tuple component binds the following components; a family's indices bind its body.
    pub(crate) fn walk_children_mut(
        &mut self,
        ty: &mut Type,
        mut visit: impl FnMut(&mut Self, &mut Type),
    ) {
        let depth = self.enclosing.len();
        match ty {
            Type::Fun {
                binder,
                fun_kind,
                domain,
                codomain,
                ..
            } => {
                for witness in fun_kind.witnesses_mut() {
                    for t in witness.types_mut() {
                        visit(self, t);
                    }
                }
                visit(self, domain);
                self.enter(binder.clone());
                visit(self, codomain);
            }
            Type::DepTuple(cs) => {
                for (name, t) in cs {
                    visit(self, t);
                    self.enter(name.clone().into());
                }
            }
            Type::Family { binders, body } => {
                for (_, t) in binders.iter_mut() {
                    visit(self, t);
                }
                self.enclosing
                    .extend(binders.iter().map(|(name, _)| name.clone().into()));
                visit(self, body);
            }
            _ => ty.walk_children_mut(|t| visit(self, t)),
        }
        self.enclosing.truncate(depth);
    }

    /// The entered binders, for a walk whose own memo is per-position too.
    pub(crate) fn enclosing(&self) -> &[FunBinder] {
        &self.enclosing
    }

    /// Read a refinement for compaction or specialization keying. A structural
    /// `Iterable::elements` call becomes its argument once the obligation is answered.
    /// Reduce such calls in the read before comparing predicates; the original held
    /// terms retain their detached equality.
    pub(crate) fn read(
        &mut self,
        solver: &mut Solver,
        r: &crate::ccl::Refinement,
    ) -> crate::ccl::Refinement {
        let mut read = r.clone();
        self.read_collection_calls(&mut read);
        self.close(solver, &read)
    }

    /// Read the terms of a witness projection or family application through any lets
    /// it carries. A proved structural elements call denotes its receiver in each.
    pub(crate) fn read_atom(&mut self, mut ty: Type) -> Type {
        let mut body = &mut ty;
        while let Type::Let(binding) = body {
            let binding = Rc::make_mut(binding);
            self.read_collection_calls(binding);
            body = &mut binding.body;
        }
        for held in body.held_terms_mut() {
            self.read_collection_calls(held);
        }
        ty
    }

    /// The built-in collection rule makes an elements call denote the receiver itself.
    /// All other instances keep their function application in the held term.
    pub(crate) fn read_collection_calls(&mut self, q: &mut (impl crate::ccl::TermHolder + ?Sized)) {
        fn has_collection_reads(term: &TypedExpr) -> bool {
            crate::util::ensure_sufficient_stack(|| {
                crate::ccl::infer::solve::collection_elements_argument(term).is_some()
                    || term.any_child(has_collection_reads)
            })
        }

        fn reduce_collection_reads(term: &mut TypedExpr) {
            crate::util::ensure_sufficient_stack(|| {
                while let Some(collection) =
                    crate::ccl::infer::solve::elements_of_a_collection(term)
                {
                    *term = collection;
                }
                term.walk_children_mut(reduce_collection_reads);
            });
        }

        self.settled_terms
            .get_or_insert_with(PredMemo::new)
            .rebuild_if(q, &(), has_collection_reads, |term| {
                reduce_collection_reads(term);
                true
            });
    }

    /// Close `r` against the functions entered so far: its free references to
    /// them become indices. A refinement referencing none of them keeps its predicate
    /// `Rc` and costs no walk.
    pub(crate) fn close(
        &mut self,
        solver: &mut Solver,
        r: &crate::ccl::Refinement,
    ) -> crate::ccl::Refinement {
        if self.enclosing.iter().all(FunBinder::is_none) {
            return r.clone();
        }
        let key = (r.predicate_id(), self.enclosing.clone());
        if let Some(done) = self.memo.get(&key) {
            return done.closed.clone();
        }
        let mut walk = PiWalk::new(PiMode::Close(&self.enclosing), Ids::Fresh);
        let mut out = r.clone();
        walk.held(solver, &mut out, 0);
        self.memo.insert(
            key,
            ClosedRefinement {
                origin: r.clone(),
                closed: out.clone(),
            },
        );
        out
    }

    pub(crate) fn closed_capabilities(
        &self,
        capabilities: &mut crate::ccl::capabilities::Capabilities,
    ) {
        PiWalk::new(PiMode::Close(&self.enclosing), Ids::Fresh).capability_keys(capabilities, 1);
    }

    /// `ty`, a type the walk puts at its position whole, closed against the functions entered so
    /// far.
    pub(crate) fn closed_type(&self, solver: &mut Solver, ty: &Type) -> Type {
        close_at_binders(solver, &self.enclosing, ty, Ids::Fresh)
    }

    /// [`close`](Self::close), in place, for a term a type holds outside a refinement
    /// ([`Type::held_terms`]).
    pub(crate) fn close_held(
        &mut self,
        vars: &mut dyn Vars,
        q: &mut (impl crate::ccl::TermHolder + ?Sized),
    ) {
        if self.enclosing.iter().all(FunBinder::is_none) {
            return;
        }
        PiWalk::new(PiMode::Close(&self.enclosing), Ids::Fresh).held(vars, q, 0);
    }
}

/// Counts [`Subst::assert_no_capture`] calls, so a test can assert *how many
/// times* a descent pays for the Barendregt check rather than only that it
/// passes. The check is release-active and walks every replacement term, so
/// "once per scope crossed" is a cost invariant, not a detail — see
/// `letrec_pays_the_capture_check_once_per_binder_not_once_per_child`.
///
/// Thread-local, because `cargo test` runs tests concurrently in one process.
#[cfg(test)]
mod capture_assert_probe {
    use std::cell::Cell;

    thread_local! {
        static COUNT: Cell<usize> = const { Cell::new(0) };
    }

    pub fn bump() {
        COUNT.with(|c| c.set(c.get() + 1));
    }

    /// Run `body`, returning how many capture assertions it performed.
    pub fn count(body: impl FnOnce()) -> usize {
        COUNT.with(|c| c.set(0));
        body();
        COUNT.with(Cell::get)
    }
}

/// A binder eliminated by the first substitution is absent from the second's frame.
/// A second mapping of it must agree with the composed mapping. Identity mappings and a
/// contribution's unkeyed join are the exceptions: the latter leaves the binder in the frame,
/// where the second substitution's entry acts on what the first's other entries map to it.
/// See `src/ccl/design/type-inference.md`, "A composition maps each binder one way".
#[cfg(debug_assertions)]
fn assert_one_mapping(a: &Subst, b: &Subst, k: &Binder, through: &Mapping) {
    let (Some(ma), Some(direct)) = (a.binders.get(k), b.binders.get(k)) else {
        return;
    };
    if matches!(direct, Mapping::Rename(to) if to == k)
        || matches!(ma, Mapping::Rename(to) if to == k)
    {
        return;
    }
    if matches!(ma, Mapping::Join(None, JoinSite::Contribution)) {
        return;
    }
    let agree = match (through, direct) {
        _ if through.var_target().is_some() || direct.var_target().is_some() => {
            through.var_target() == direct.var_target()
        }
        (Mapping::Discharge(x), Mapping::Discharge(y)) => {
            crate::ccl::ty::eq_term_modulo_ty_slots(x, y)
        }
        (Mapping::Let(x), Mapping::Let(y)) => crate::ccl::ty::eq_term_modulo_ty_slots(x, y),
        _ => through == direct,
    };
    assert!(
        agree,
        "a composition maps {k:?} two ways: through the first half to {through:?}, and by the second half's own entry to {direct:?} (see type-inference.md, \"A composition maps each binder one way\")"
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_substitution_can_act_on_an_unresolved_function_kind_or_clause() {
        use crate::ccl::infer_var::Telescope;
        use crate::ccl::ty::{FunKind, FunKindVar};

        let solver = &mut Solver::new();
        let source = Name::fresh("source");
        let image = Name::fresh("image");
        let int = Type::Base(crate::ccl::BaseType::Int);
        let scope = Telescope::empty().extended(source.clone());
        let kind = FunKind::Var(FunKindVar::fresh(solver, 0, &scope));
        let function = Type::fun_binding(FunBinder::None, int.clone(), int.clone(), kind);

        let clause = crate::ccl::capabilities::CapabilityVar::fresh(solver, 0, &scope);
        let callback = Type::fun(int.clone(), int.clone())
            .with_capabilities(crate::ccl::capabilities::Capabilities::var(clause));
        let rename = Subst::rename(source, image);
        assert!(!rename.acting_on_type(&function).is_id());
        assert!(!rename.acting_on_type(&callback).is_id());
        assert!(rename.acting_on_type(&int).is_id());
    }

    /// `{Int | __elem == 𝑛}`.
    fn singleton_of(n: &Name) -> Type {
        Type::refined_one(
            Type::Base(crate::ccl::BaseType::Int),
            Refinement::born(HeldTerm::new(TypedExpr::binop(
                TypedExpr::var(Name::elem()),
                BinOpKind::Compare(CompareKind::Equals),
                TypedExpr::var(n.clone()),
            ))),
        )
    }

    #[test]
    fn a_type_let_body_reads_its_own_definition() {
        let solver = &mut Solver::new();
        let name = Name::fresh("local");
        let argument = Name::fresh("argument");
        let value = |n: i64| TypedExpr::lit(Lit::int(n));
        let outer = Subst::then(
            solver,
            &Subst::let_exit(name.clone(), HeldTerm::new(value(2))),
            &Subst::discharge(argument.clone(), value(7)),
        );
        let local = crate::ccl::ty::TypeLet::new(
            name.clone(),
            HeldTerm::new(TypedExpr::var(argument)),
            singleton_of(&name),
        );
        let body = outer.under_type_let(solver, &local);
        let expected = Subst::discharge(name, value(7)).apply_type_in(solver, &local.body);
        assert_eq!(body.apply_type_in(solver, &local.body), expected);
        let ty = Type::Let(Rc::new(local));
        for ids in [Ids::Fresh, Ids::Kept] {
            assert_eq!(
                outer.clone().copying(ids).apply_type_in(solver, &ty),
                expected,
            );
        }
    }

    /// A call's discharge of a definition's parameters and a body's discharge of a function
    /// parameter's own parameter to one of them map different binders, and the second's term reads
    /// a binder the first maps: each takes the other's entries, the second with the first applied
    /// to its terms, and the two composites agree.
    #[test]
    fn instances_at_different_binders_meet_where_each_takes_the_other_s_entries() {
        let solver = &mut Solver::new();
        let (lo, y, a) = (Name::raw("lo"), Name::raw("y"), Name::raw("a"));
        let call = Subst::then(
            solver,
            &Subst::discharge(lo.clone(), TypedExpr::lit(Lit::int(0))),
            &Subst::discharge(y.clone(), TypedExpr::lit(Lit::int(1))),
        );
        let body = Subst::discharge(a.clone(), TypedExpr::var(y.clone()));
        let (for_call, for_body) = call
            .common_instance(solver, &body)
            .expect("disjoint binders, one reading the other's");
        let ty = Type::Tuple(vec![singleton_of(&a), singleton_of(&lo), singleton_of(&y)]);
        let through_call = Subst::then(solver, &call, &for_call).apply_type_in(solver, &ty);
        let through_body = Subst::then(solver, &body, &for_body).apply_type_in(solver, &ty);
        assert_eq!(through_call.to_string(), through_body.to_string());
        assert_eq!(through_call.to_string(), "(Int@1, Int@0, Int@1)");
    }

    #[test]
    fn a_discharge_can_meet_its_composition_with_another_discharge() {
        let solver = &mut Solver::new();
        let (record, value, argument) = (
            Name::raw("record"),
            Name::raw("value"),
            Name::raw("argument"),
        );
        let binding = Subst::discharge(record.clone(), TypedExpr::var(argument));
        let read = Subst::discharge(value.clone(), TypedExpr::var(record.clone()));
        let target = Subst::then(solver, &read, &binding);

        let (into, unchanged) = read.common_instance(solver, &target).unwrap();

        assert_eq!(into, binding);
        assert!(unchanged.is_id());
    }

    #[test]
    fn a_discharge_can_meet_a_view_that_gives_both_names_to_one_argument() {
        let solver = &mut Solver::new();
        let (alias, source, sibling, argument, other) = (
            Name::raw("alias"),
            Name::raw("source"),
            Name::raw("sibling"),
            Name::raw("argument"),
            Name::raw("other"),
        );
        let binding = Subst::discharge(alias.clone(), TypedExpr::var(source.clone()));
        let arguments = Subst::rename(source.clone(), &argument).extended_rename(&sibling, &other);
        let target = arguments.extended_rename(&alias, &argument);

        let (into, unchanged) = binding.common_instance(solver, &target).unwrap();

        assert_eq!(into, arguments);
        assert!(unchanged.is_id());
        assert!(
            binding
                .common_instance(solver, &arguments.extended_rename(alias, other))
                .is_none(),
            "the two views give the alias different arguments",
        );
    }

    /// Crossed bindings and incompatible images supply no common instance.
    #[test]
    fn no_common_instance_is_read_off_crossed_or_shared_binders() {
        let solver = &mut Solver::new();
        let (x, z) = (Name::raw("x"), Name::raw("z"));
        let one = Subst::discharge(x.clone(), TypedExpr::var(z.clone()));
        let other = Subst::discharge(z, TypedExpr::var(x.clone()));
        assert!(one.common_instance(solver, &other).is_none());
        let at_zero = Subst::discharge(x.clone(), TypedExpr::lit(Lit::int(0)));
        let at_one = Subst::discharge(x, TypedExpr::lit(Lit::int(1)));
        assert!(at_zero.common_instance(solver, &at_one).is_none());
    }

    /// A copy's view renames a definition's binders to its own beside a discharge of the
    /// function's parameter, and a call's view discharges the definition's parameters directly:
    /// the copy's discharge, read back through its renames, meets the call's, and the two
    /// composites agree.
    #[test]
    fn instances_through_renames_meet_where_their_discharges_do() {
        let solver = &mut Solver::new();
        let (lo, y, a) = (Name::raw("lo"), Name::raw("y"), Name::raw("a"));
        let (lo_copy, y_copy) = (Name::raw("lo_copy"), Name::raw("y_copy"));
        let call = Subst::then(
            solver,
            &Subst::discharge(lo.clone(), TypedExpr::lit(Lit::int(0))),
            &Subst::discharge(y.clone(), TypedExpr::lit(Lit::int(1))),
        );
        // `[a ↦ y_copy, lo ↦ lo_copy, y ↦ y_copy]`.
        let copy = Subst::then(
            solver,
            &Subst::discharge(a.clone(), TypedExpr::var(y.clone())),
            &Subst::rename(lo.clone(), lo_copy).extended_rename(y.clone(), y_copy),
        );
        let (for_call, for_copy) = call
            .common_instance(solver, &copy)
            .expect("the copy's discharge reads back to one at a binder the call leaves");
        let ty = Type::Tuple(vec![singleton_of(&a), singleton_of(&lo), singleton_of(&y)]);
        let through_call = Subst::then(solver, &call, &for_call).apply_type_in(solver, &ty);
        let through_copy = Subst::then(solver, &copy, &for_copy).apply_type_in(solver, &ty);
        assert_eq!(through_call.to_string(), through_copy.to_string());
        assert_eq!(through_call.to_string(), "(Int@1, Int@0, Int@1)");
    }

    #[test]
    fn a_round_trip_to_a_held_binder_keeps_its_definition() {
        let solver = &mut Solver::new();
        let local = Name::fresh("local");
        let intermediate = Name::fresh("intermediate");
        let definition = HeldTerm::new(TypedExpr::lit(Lit::int(7)));
        let forward = Subst::rename(&local, &intermediate);
        for read in [
            Mapping::Rename(local.clone()),
            Mapping::Discharge(Rc::new(TypedExpr::var(local.clone()))),
        ] {
            let back = Subst::of_binders(BTreeMap::from([
                (intermediate.clone(), read),
                (local.clone(), Mapping::Let(Rc::clone(&definition))),
            ]));
            let composed = Subst::then(solver, &forward, &back);
            let [(name, held)] = &composed.lets_read_by([local.clone()])[..] else {
                panic!("the composed substitution holds one definition");
            };
            assert_eq!(name, &local);
            assert!(Rc::ptr_eq(held, &definition));
        }
    }

    #[test]
    fn renaming_a_discharge_reuses_only_its_owned_template() {
        let binder = Name::fresh("binder");
        let from = Name::fresh("from");
        let to = Name::fresh("to");
        let original = Subst::discharge(binder.clone(), TypedExpr::var(from.clone()));
        let Mapping::Discharge(template) = &original.binders[&binder] else {
            panic!("a discharge holds a template");
        };
        let address = Rc::as_ptr(template);
        let node_id = template.node_id;
        let renames = [(from.clone(), to.clone())].into_iter().collect();

        let shared = original.rename_names(&renames, Ids::Fresh);
        let Mapping::Discharge(template) = &shared.binders[&binder] else {
            panic!("the renamed substitution still discharges the binder");
        };
        assert_ne!(Rc::as_ptr(template), address);
        assert_eq!(template.node_id, node_id);
        assert!(matches!(&template.node, TypedExprNode::Var(name) if name == &to));
        let Mapping::Discharge(template) = &original.binders[&binder] else {
            panic!("the original substitution retains its template");
        };
        assert!(matches!(&template.node, TypedExprNode::Var(name) if name == &from));

        let owned = original.renaming_names(&renames, Ids::Fresh);
        let Mapping::Discharge(template) = &owned.binders[&binder] else {
            panic!("the renamed substitution still discharges the binder");
        };
        assert_eq!(Rc::as_ptr(template), address);
        assert_eq!(template.node_id, node_id);
        assert!(matches!(&template.node, TypedExprNode::Var(name) if name == &to));
    }

    #[test]
    fn only_an_injective_witness_rename_can_change_a_variables_scope() {
        use crate::ccl::infer_var::{InferVar, WitnessScope, fresh_witness_binder_id};
        use crate::ccl::ty::WitnessId;

        let solver = &mut Solver::new();
        let variable = InferVar::fresh(solver, 0);
        let a = WitnessId(fresh_witness_binder_id());
        let b = WitnessId(fresh_witness_binder_id());
        variable.place_under(solver, WitnessScope::Binders(vec![a]));
        let rename = Subst::id().extended_witness_rename(&a, &b);
        assert!(rename.is_witness_relabeling(solver, &variable));

        variable.place_under(solver, WitnessScope::Binders(vec![b]));
        assert!(!rename.is_witness_relabeling(solver, &variable));
        let swap = rename.extended_witness_rename(&b, &a);
        assert!(swap.is_witness_relabeling(solver, &variable));
        let discharge = Subst::id().extended_witness_discharge(&a, &Type::UIntRange(3));
        assert!(!discharge.is_witness_relabeling(solver, &variable));
    }

    #[test]
    fn an_instance_includes_the_possible_reads_of_its_argument_type() {
        use crate::ccl::infer_var::{InferVar, Telescope};

        let solver = &mut Solver::new();
        let (x, y, z) = (Name::raw("x"), Name::raw("y"), Name::raw("z"));
        let family = InferVar::fresh_in(solver, 0, &Telescope::empty().extended(x.clone()));
        let index = InferVar::fresh_in(solver, 0, &Telescope::empty().extended(z.clone()));
        let argument = TypedExpr::var(y.clone()).with_ty(Type::Infer(index));
        let at = Subst::discharge(x.clone(), argument);
        let context = at.instance_context(&family);
        assert!(context.contains(&y));
        assert!(context.contains(&z));
        assert!(at.instance_telescope(&family).contains(&z));
        assert!(!at.names_after([x]).contains(&z));
    }

    #[test]
    fn an_instance_context_includes_witness_discharge_reads() {
        let solver = &mut Solver::new();
        let x = Name::raw("x");
        let y = Name::raw("y");
        let w = crate::ccl::ty::WitnessId(crate::ccl::infer_var::fresh_witness_binder_id());
        let telescope = crate::ccl::infer_var::Telescope::empty().extended(x.clone());
        let v = crate::ccl::infer_var::InferVar::fresh_in(solver, 0, &telescope);
        let projection =
            Type::CollectionProjection(crate::ccl::ty::CollectionProjection::witness_at(
                HeldTerm::new(TypedExpr::var(y.clone())),
                0,
            ));
        let subst = Subst::discharge(x.clone(), TypedExpr::lit(Lit::int(1)))
            .extended_witness_discharge(&w, &projection);
        let telescope = subst.instance_telescope(&v);
        assert!(telescope.contains(&y));
        assert!(!telescope.contains(&x));
        let context = subst.instance_context(&v);
        assert!(context.contains(&y));
        assert!(!context.contains(&x));
        let membership = subst.instance_context(&v);
        assert!(membership.contains(&y));
        assert!(!membership.contains(&x));
    }

    #[test]
    fn a_repeated_projection_keeps_only_the_definition_it_reads() {
        let solver = &mut Solver::new();
        let local = Name::fresh("elements");
        let first = Name::fresh("g");
        let second = Name::fresh("g");
        let project = |name: &Name| {
            let elements =
                TypedExpr::apply(TypedExpr::var(name.clone()), TypedExpr::var("elements"));
            let mut frame = Subst::let_exit(local.clone(), HeldTerm::new(elements));
            frame
                .elims
                .push(Elim::Top(HeldTerm::new(TypedExpr::var(local.clone()))));
            frame
        };
        let a = project(&first);
        let b = project(&second);
        let scope = crate::ccl::infer_var::Telescope::empty();
        let variable = crate::ccl::infer_var::InferVar::fresh_in(solver, 0, &scope);
        let context = a.instance_context(&variable);
        assert!(context.contains(&first));
        assert!(!context.contains(&local));
        assert_eq!(Subst::then_in(solver, &a, &b, &scope), a);
        assert_eq!(Subst::then_in(solver, &b, &a, &scope), b);
    }

    #[test]
    fn instance_membership_reads_through_let_definitions() {
        let solver = &mut Solver::new();
        let x = Name::raw("x");
        let y = Name::raw("y");
        let z = Name::raw("z");
        let keep = Name::raw("keep");
        let other = Name::raw("other");
        let telescope = crate::ccl::infer_var::Telescope::empty()
            .extended(x.clone())
            .extended(keep.clone());
        let v = crate::ccl::infer_var::InferVar::fresh_in(solver, 0, &telescope);
        let subst = Subst::of_binders(BTreeMap::from([
            (
                x.clone(),
                Mapping::Let(HeldTerm::new(TypedExpr::var(y.clone()))),
            ),
            (
                y.clone(),
                Mapping::Let(HeldTerm::new(TypedExpr::var(z.clone()))),
            ),
        ]));
        let membership = subst.instance_context(&v);
        let materialized = subst.instance_telescope(&v);
        for (name, expected) in [
            (&keep, true),
            (&x, false),
            (&y, false),
            (&z, true),
            (&other, false),
        ] {
            assert_eq!(membership.contains(name), expected);
            assert_eq!(materialized.contains(name), expected);
        }
    }

    #[test]
    fn a_composition_checks_the_discharged_term_after_both_halves() {
        let solver = &mut Solver::new();
        let (x, y, z) = (Name::raw("x"), Name::raw("y"), Name::raw("z"));
        let a = Subst::discharge(x.clone(), TypedExpr::var(y.clone()));
        let b = Subst::rename(y, z.clone()).extended_rename(x.clone(), z.clone());
        let combined = Subst::then(solver, &a, &b);
        assert_eq!(
            combined.binders.get(&x).and_then(Mapping::var_target),
            Some(z)
        );
    }

    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "a composition maps")]
    fn a_composition_rejects_two_different_images() {
        let solver = &mut Solver::new();
        let (x, y, z) = (Name::raw("x"), Name::raw("y"), Name::raw("z"));
        let a = Subst::discharge(x.clone(), TypedExpr::var(y));
        let b = Subst::rename(x, z);
        Subst::then(solver, &a, &b);
    }

    #[test]
    fn identity_and_a_contribution_join_leave_a_binder_available() {
        let solver = &mut Solver::new();
        let (x, y) = (Name::raw("x"), Name::raw("y"));
        let identity = Subst::rename(x.clone(), x.clone());
        let rename = Subst::rename(x.clone(), y.clone());
        assert_eq!(Subst::then(solver, &identity, &rename), rename);
        assert_eq!(Subst::then(solver, &rename, &identity), rename);
        let join = Subst::join_from(x.clone(), JoinSite::Contribution);
        let composed = Subst::then(solver, &join, &rename);
        assert!(matches!(
            composed.binders.get(&x),
            Some(Mapping::Join(None, JoinSite::Contribution))
        ));
    }

    /// A contribution's join leaves its binder in the frame, so the second half's entry for it
    /// acts on what the first half's other entries map to it: a term discharge's term and a
    /// witness discharge's type alike.
    #[test]
    fn a_contribution_join_leaves_its_binder_to_the_second_half_s_entry() {
        let solver = &mut Solver::new();
        let (x, y, z) = (Name::raw("x"), Name::raw("y"), Name::raw("z"));
        let w = crate::ccl::ty::WitnessId(crate::ccl::infer_var::fresh_witness_binder_id());
        let projection =
            Type::CollectionProjection(crate::ccl::ty::CollectionProjection::witness_at(
                HeldTerm::new(TypedExpr::var(x.clone())),
                0,
            ));
        let join = Subst::then(
            solver,
            &Subst::join_from(x.clone(), JoinSite::Contribution),
            &Subst::discharge(z.clone(), TypedExpr::var(x.clone())),
        )
        .extended_witness_discharge(&w, &projection);
        let composed = Subst::then(solver, &join, &Subst::rename(x.clone(), y.clone()));
        assert!(matches!(
            composed.binders.get(&x),
            Some(Mapping::Join(None, JoinSite::Contribution))
        ));
        assert_eq!(
            composed.binders.get(&z).and_then(Mapping::var_target),
            Some(y.clone())
        );
        assert!(matches!(
            composed.witnesses.get(&w),
            Some(WitnessMapping::Discharge(t)) if type_free_vars(t) == BTreeSet::from([y])
        ));
    }

    #[test]
    fn aligning_the_same_binder_does_not_suspend_its_type() {
        let solver = &mut Solver::new();
        let x = Name::fresh("x");
        let other = Name::fresh("other");
        let binder = FunBinder::Whole(x.clone());
        let telescope = crate::ccl::infer_var::Telescope::empty().extended(x.clone());
        let var = crate::ccl::infer_var::InferVar::fresh_in(solver, 0, &telescope);
        let ty = Type::Infer(Rc::clone(&var));

        assert!(Subst::rename(&x, &x).is_id());
        let under = Subst::rename(&x, &other).aligned_binders(&binder, &binder);
        assert!(under.is_id());
        assert_eq!(under.apply_type_in(solver, &ty), ty);
        assert!(var.suspensions(solver).is_empty());
    }

    /// A read keeps the suspensions it mints to itself: applying a substitution to a variable
    /// inside a read suspends on it for the rest of the read, and leaves nothing on the
    /// variable after it; a write records the suspension on the variable.
    #[test]
    fn a_read_leaves_no_suspension_on_its_variable() {
        let solver = &mut Solver::new();
        let x = Name::raw("x");
        let telescope = crate::ccl::infer_var::Telescope::empty().extended(x.clone());
        let kind = crate::ccl::ty::FunKindVar::fresh(
            solver,
            0,
            &crate::ccl::infer_var::Telescope::empty(),
        );
        let v = crate::ccl::infer_var::InferVar::fresh_over(solver, 0, &telescope, kind);
        let sigma = Subst::rename(x, Name::raw("y"));
        let ty = Type::Infer(Rc::clone(&v));

        let before = solver.capability_revision();
        let (first, again) = solver.read(|solver| {
            (
                sigma.apply_type_in(solver, &ty),
                sigma.apply_type_in(solver, &ty),
            )
        });
        assert!(matches!(&first, Type::Infer(held) if !Rc::ptr_eq(held, &v)));
        assert_eq!(first, again, "the read reuses the suspension it minted");
        assert_eq!(solver.capability_revision(), before, "a view adds no facts");
        assert!(v.suspensions(solver).is_empty());

        sigma.apply_type_in(solver, &ty);
        assert_eq!(v.suspensions(solver).len(), 1);
    }

    #[test]
    fn a_read_of_a_suspension_composes_onto_its_source() {
        let solver = &mut Solver::new();
        let (x, y, z) = (Name::raw("x"), Name::raw("y"), Name::raw("z"));
        let telescope = crate::ccl::infer_var::Telescope::empty().extended(x.clone());
        let ty = Type::Infer(crate::ccl::infer_var::InferVar::fresh_in(
            solver, 0, &telescope,
        ));
        solver.read(|solver| {
            let under_y = Subst::rename(x.clone(), y.clone()).apply_type_in(solver, &ty);
            let via_y = Subst::rename(y.clone(), z.clone()).apply_type_in(solver, &under_y);
            let direct = Subst::rename(x.clone(), z).apply_type_in(solver, &ty);
            assert_eq!(via_y, direct);
            assert_eq!(Subst::rename(y, x).apply_type_in(solver, &under_y), ty);
        });
    }
    #[test]
    fn a_write_nested_in_a_read_records_its_own_suspension() {
        let solver = &mut Solver::new();
        let x = Name::raw("x");
        let telescope = crate::ccl::infer_var::Telescope::empty().extended(x.clone());
        let kind = crate::ccl::ty::FunKindVar::fresh(solver, 0, &telescope);
        let v = crate::ccl::infer_var::InferVar::fresh_over(solver, 0, &telescope, kind);
        let sigma = Subst::rename(x, Name::raw("y"));
        let ty = Type::Infer(Rc::clone(&v));
        let written = solver.read(|solver| {
            let read = sigma.apply_type_in(solver, &ty);
            let written = solver.write(|solver| sigma.apply_type_in(solver, &ty));
            assert_ne!(read, written);
            assert_eq!(v.suspensions(solver).len(), 1);
            assert_eq!(sigma.apply_type_in(solver, &ty), written);
            written
        });
        assert_eq!(sigma.apply_type_in(solver, &ty), written);
    }

    use crate::ccl::Occurrence;
    use crate::ccl::{BinOpKind, CompareKind, Lit, Refinement, TypedBinding};

    fn var(s: &str) -> TypedExpr {
        TypedExpr::var(s)
    }
    fn int(n: i64) -> TypedExpr {
        TypedExpr::lit(Lit::int(n))
    }
    /// `l > r`
    fn gt(l: TypedExpr, r: TypedExpr) -> TypedExpr {
        TypedExpr::binop(l, BinOpKind::Compare(CompareKind::Greater), r)
    }

    // A — identity laws + associativity + action on the source context.
    #[test]
    fn scenario_a_laws() {
        let solver = &mut Solver::new();
        let sigma = Subst::rename("k", "x");
        assert_eq!(Subst::then(solver, &Subst::id(), &sigma), sigma);
        assert_eq!(Subst::then(solver, &sigma, &Subst::id()), sigma);

        let a = Subst::rename("k", "x");
        let b = Subst::rename("x", "z");
        let c = Subst::discharge("z", int(5));
        let abc = {
            let composed = Subst::then(solver, &a, &b);
            Subst::then(solver, &composed, &c)
        };
        let abc2 = {
            let composed = Subst::then(solver, &b, &c);
            Subst::then(solver, &a, &composed)
        };
        assert_eq!(abc, abc2); // associative
        // [k↦x];[x↦z];[z↦5] sends k ↦ 5
        assert_eq!(abc.apply_expr_in(solver, &var("k")), int(5));
    }

    #[test]
    fn a_discharge_captures_the_value_of_typed_identity_applications() {
        let value = TypedExpr::var("x").with_ty(Type::UIntRange(3));
        let identity = |value: TypedExpr, result: Type| {
            let function = TypedExpr::builtin(crate::ccl::Builtin::Id)
                .with_ty(Type::fun(result.clone(), result.clone()));
            TypedExpr::apply(value, function).with_ty(result)
        };
        let at = |value: TypedExpr| Subst::discharge("key", value);
        let wrapped = identity(
            identity(value.clone_preserving_ids(), value.ty.clone()),
            value.ty.clone(),
        );
        assert_eq!(at(wrapped), at(value.clone_preserving_ids()));

        let wider = identity(value, Type::Base(crate::ccl::BaseType::UInt));
        let solver = &mut Solver::new();
        let read = at(wider.clone_preserving_ids())
            .apply_expr_in(solver, &TypedExpr::var("key").with_ty(wider.ty.clone()));
        assert_eq!(read, wider);
    }

    #[test]
    fn a_copied_substitution_shares_its_payloads() {
        let sigma = Subst::discharge("x", TypedExpr::tuple(vec![int(1), int(2)]));
        let copy = sigma.clone();
        let (Some(Mapping::Discharge(a)), Some(Mapping::Discharge(b))) = (
            sigma.binders.get(&Name::from("x")),
            copy.binders.get(&Name::from("x")),
        ) else {
            panic!("a discharge stays a discharge when copied");
        };
        assert!(Rc::ptr_eq(a, b));
    }

    /// Composition is associative across the mappings a contribution's exits mix: a `let`
    /// discharged, a loop joined at the key, a `let` whose definition reads the loop, and a
    /// binder joined with no term. Inference composes the exits outermost first
    /// (`InferCtx::exits`) and relies on this to mean the same substitution as innermost
    /// first.
    #[test]
    fn exits_compose_the_same_from_either_end() {
        let solver = &mut Solver::new();
        let plus = |l, r| {
            TypedExpr::binop(
                l,
                BinOpKind::Arithmetic(crate::ccl::ops::ArithmeticKind::Add),
                r,
            )
        };
        // Innermost first, as a contribution crosses them.
        let exits = [
            Subst::discharge("a", plus(var("b"), int(1))),
            Subst::join_at_key("x", TypedExpr::apply(var("key"), var("src"))),
            Subst::discharge("b", plus(var("x"), int(2))),
            Subst::join("y"),
        ];
        let inner_first = exits
            .iter()
            .fold(Subst::id(), |acc, e| Subst::then(solver, &acc, e));
        let outer_first = exits
            .iter()
            .rev()
            .fold(Subst::id(), |acc, e| Subst::then(solver, e, &acc));
        assert_eq!(inner_first, outer_first);
        let pred = gt(var("a"), plus(var("x"), var("y")));
        assert_eq!(
            inner_first.apply_expr_in(solver, &pred),
            outer_first.apply_expr_in(solver, &pred)
        );
    }

    /// A substitution whose range names a binder passes under that binder where it acts on
    /// nothing inside, in both modes: a type holding a term whose type binds a name the
    /// substitution renames to, as a chain's type holds its earlier morphisms.
    #[test]
    fn a_rename_passes_under_a_same_named_binder_it_does_not_reach() {
        let solver = &mut Solver::new();
        let int_ty = Type::Base(crate::ccl::BaseType::Int);
        let rename = Subst::rename("r", "g");
        let pair = Type::DepTuple(vec![
            (Some(Name::from("g")), int_ty.clone()),
            (None, int_ty.clone()),
        ]);
        let function = Type::pi_in(solver, Name::from("g"), int_ty.clone(), int_ty.clone());
        let ty = Type::Tuple(vec![pair, function]);
        assert_eq!(rename.apply_type_in(solver, &ty), ty);
        let mut rewritten = var("e").with_ty(ty.clone());
        rename.rewrite_expr_in(solver, &mut rewritten);
        assert_eq!(rewritten.ty, ty);
    }

    /// A reference the substitution renames stands where the occurrence stood, so it takes the
    /// occurrence's type under the whole substitution, in both modes: a rename beside a
    /// discharge of a binder that type reads leaves no reference to the discharged binder, as
    /// a level of a flattened nest renamed onto `uncurry`'s keys reads an outer element.
    #[test]
    fn a_renamed_reference_takes_its_type_under_the_whole_substitution() {
        let solver = &mut Solver::new();
        let projected = |term: TypedExpr| {
            Type::CollectionProjection(crate::ccl::ty::CollectionProjection::witness_at(
                HeldTerm::new(term),
                0,
            ))
        };
        let subst = Subst::of_binders(BTreeMap::from([
            (Name::from("r"), Mapping::Rename(Name::from("k"))),
            (Name::from("xs"), Mapping::Discharge(Rc::new(var("row")))),
        ]));
        let occurrence = var("r").with_ty(projected(var("xs")));
        let expected = projected(var("row"));
        assert_eq!(subst.apply_expr_in(solver, &occurrence).ty, expected);
        let mut rewritten = occurrence.duplicate();
        subst.rewrite_expr_in(solver, &mut rewritten);
        assert_eq!(rewritten.ty, expected);
        assert!(matches!(&rewritten.node, TypedExprNode::Var(n) if *n == Name::from("k")));
    }

    /// A witness projection is a collection's domain wherever it stands, so a binder it projects
    /// through, joined at a key, is read there, in both modes, even where the function around it
    /// is not stated to be a collection: a row's funkind can still be undetermined when a loop's
    /// exit reaches it.
    #[test]
    fn a_witness_projection_reads_a_joined_binder_at_the_key() {
        let solver = &mut Solver::new();
        let read = TypedExpr::apply(var("key"), var("src"));
        let exit = Subst::join_at_key("g", read.duplicate());
        let projected = |term: TypedExpr| {
            Type::CollectionProjection(crate::ccl::ty::CollectionProjection::witness_at(
                HeldTerm::new(term),
                0,
            ))
        };
        let int_ty = Type::Base(crate::ccl::BaseType::Int);
        let row = Type::fun(projected(var("g")), int_ty.clone());
        let expected = Type::fun(projected(read), int_ty);
        assert_eq!(exit.apply_type_in(solver, &row), expected);
        let mut rewritten = var("r").with_ty(row);
        exit.rewrite_expr_in(solver, &mut rewritten);
        assert_eq!(rewritten.ty, expected);
    }

    /// A projection out of a pairing's binder read only in a cast nested inside another cast's
    /// type is rewritten too. Type equality reads a predicate in normal form, which reads
    /// through a cast, so a rewrite judged by comparing the outer cast's type with its old self
    /// finds it unchanged and keeps the read of the binder.
    #[test]
    fn a_pairing_projection_in_a_nested_cast_type_is_rewritten() {
        let key = Name::from("key");
        let int_ty = || Type::Base(crate::ccl::BaseType::Int);
        let elem_is = |rhs: TypedExpr| {
            Refinement::born(HeldTerm::new(TypedExpr::binop(
                TypedExpr::var(Name::elem()),
                BinOpKind::Compare(CompareKind::Equals),
                rhs,
            )))
        };
        // `cast(xs)` over a domain refined by `refinement`, typed as inference leaves a cast:
        // its own type is the target.
        let cast_over = |refinement: Refinement| {
            let target =
                Type::data_fun(Type::refined_one(Type::UIntRange(3), refinement), int_ty());
            crate::ccl::ccl_utils::make_cast(var("xs"), target.clone()).with_ty(target)
        };
        let inner = cast_over(elem_is(TypedExpr::apply(
            var("key"),
            TypedExpr::proj_index(1),
        )));
        let outer = cast_over(elem_is(TypedExpr::apply(int(0), inner)));
        let mut ty = Type::refined_one(int_ty(), elem_is(TypedExpr::apply(int(0), outer)));
        assert!(type_free_vars(&ty).contains(&key));
        rewrite_pairing_projections(&key, &[var("a"), var("b")], &mut ty);
        let free = type_free_vars(&ty);
        assert!(!free.contains(&key), "{ty}");
        assert!(free.contains(&Name::from("b")), "{ty}");
    }

    // The identity substitution is a perfect structural no-op.
    #[test]
    fn identity_is_noop() {
        let solver = &mut Solver::new();
        let id = Subst::id();
        let exprs = [var("k"), int(3), gt(var("y"), var("k"))];
        for e in &exprs {
            assert_eq!(&id.apply_expr_in(solver, e), e);
        }
        let tys = [Type::fun(Type::infer(solver), Type::infer(solver)), {
            let domain = Type::infer(solver);
            let codomain = Type::infer(solver);
            Type::pi_in(solver, "k", domain, codomain)
        }];
        for t in &tys {
            assert_eq!(&id.apply_type_in(solver, t), t);
        }
    }

    // B — invert a rename and round-trip on a source-context term.
    #[test]
    fn scenario_b_invert() {
        let solver = &mut Solver::new();
        let sigma = Subst::rename("k", "x");
        let sinv = sigma.invert().expect("rename invertible");
        assert_eq!(sinv, Subst::rename("x", "k"));
        let pred = gt(var("y"), var("k"));
        let there = sigma.apply_expr_in(solver, &pred);
        assert_eq!(sinv.apply_expr_in(solver, &there), pred); // round-trip
    }

    // E — discharges (and composites containing one) are not invertible.
    #[test]
    fn scenario_e_discharge_not_invertible() {
        let solver = &mut Solver::new();
        let dis = Subst::discharge("x", int(5));
        assert!(dis.invert().is_none());
        let sigma = Subst::rename("k", "x");
        assert!(Subst::then(solver, &sigma, &dis).invert().is_none());
    }

    // The value-only contract is retired: a binder occurring only in a *type
    // slot's* refinement predicate is in contract — transport discharges it
    // and rebuilds the changed predicate as a fresh `Rc`, leaving no dangling
    // reference for the §6.2 walk to catch. A genuinely vacuous discharge still
    // shares the predicate term (same `Rc`).
    #[test]
    fn type_slot_occurrence_is_discharged() {
        let solver = &mut Solver::new();
        use std::rc::Rc;
        // y : {_ | k > 0} — `k` appears only in the type slot's predicate.
        let slot_ref = Refinement::born(HeldTerm::new(gt(var("k"), int(0))));
        let e = var("y").with_ty(Type::refined_one(Type::Hole, slot_ref.clone()));
        let dis = Subst::discharge("k", int(5));

        let out = dis.apply_expr_in(solver, &e);
        let [out_ref] = out.ty.refinements() else {
            panic!("type slot preserved");
        };
        assert_eq!(
            *out_ref.predicate.term(),
            gt(int(5), int(0)),
            "the type-slot occurrence is discharged"
        );
        assert!(
            !Rc::ptr_eq(&out_ref.predicate, &slot_ref.predicate),
            "a changed predicate is rebuilt as a fresh `Rc`; the source context's original stays intact"
        );
        assert_eq!(*slot_ref.predicate.term(), gt(var("k"), int(0)));

        // force_refinement on a predicate whose *sub-expression type*
        // mentions `k` is no longer vacuous: the nested slot is rewritten.
        let outer = Refinement::born(HeldTerm::new(e));
        let forced = dis.force_refinement(solver, &outer);
        assert!(!Rc::ptr_eq(&forced.predicate, &outer.predicate));
        let forced_pred = &*forced.predicate;
        let [nested] = forced_pred.ty.refinements() else {
            panic!("nested refinement preserved");
        };
        assert_eq!(*nested.predicate.term(), gt(int(5), int(0)));

        // A vacuous discharge still shares the predicate term (same `Rc`).
        let vac = Subst::discharge("unrelated", int(7));
        let kept = vac.force_refinement(solver, &outer);
        assert!(
            Rc::ptr_eq(&kept.predicate, &outer.predicate),
            "vacuous force_refinement must share the predicate term"
        );
    }

    // D — compose-into-then-apply equals apply-then-discharge.
    #[test]
    fn scenario_d_compose_equals_apply() {
        let solver = &mut Solver::new();
        // predicate {y | y > k}, here just the bare body `y > k`.
        let pred = gt(var("y"), var("k"));
        let rename = Subst::rename("k", "x"); // [k↦x]: y>k ⇒ y>x
        let renamed = rename.apply_expr_in(solver, &pred);
        assert_eq!(renamed, gt(var("y"), var("x")));
        let dis = Subst::discharge("x", int(5)); // [x↦5]: y>x ⇒ y>5
        let eager = dis.apply_expr_in(solver, &renamed);
        let composed = Subst::then(solver, &rename, &dis).apply_expr_in(solver, &pred);
        assert_eq!(eager, gt(var("y"), int(5)));
        assert_eq!(eager, composed);
    }

    // F — the context check rejects a free `k` in [x], accepts it in [k].
    // The refinement's element binder `y` is bound by the predicate lambda
    // (as real refinement predicates are shaped), so only the outer `k` is
    // free.
    #[test]
    fn scenario_f_context_check() {
        let solver = &mut Solver::new();
        let pred = TypedExpr::lambda("y", Occurrence::mint(), Type::Hole, gt(var("y"), var("k")));
        let bad = Type::refined_one(Type::infer(solver), Refinement::born(HeldTerm::new(pred)));
        let only_x: BTreeSet<Binder> = [Name::raw("x")].into_iter().collect();
        let only_k: BTreeSet<Binder> = [Name::raw("k")].into_iter().collect();
        assert!(!scope_gaps(&bad, |n| only_x.contains(n)).is_empty());
        assert!(scope_gaps(&bad, |n| only_k.contains(n)).is_empty());
    }

    // G — capture is a Barendregt violation, not something to α-rename
    // around: [k↦x] passing under a binder `x` means a range name collides
    // with an inner binder, which the convention rules out (binder uids are
    // minted once at lowering; copies preserve them). The engine asserts
    // rather than minting a fresh name — minting on this path is the
    // same-discharge-twice determinism hazard.
    #[test]
    #[should_panic(expected = "Barendregt violation")]
    fn scenario_g_capture_panics() {
        let solver = &mut Solver::new();
        // body: λ x → (x > k); apply [k ↦ x] — the raw names collide.
        let lam = TypedExpr::lambda("x", Occurrence::mint(), Type::Hole, gt(var("x"), var("k")));
        let _ = Subst::rename("k", "x").apply_expr_in(solver, &lam);
    }

    // apply_type descends into a refinement predicate and discharges a free
    // outer binder — the dependent-application shape `g(5)`.
    #[test]
    fn rename_preserves_the_occurrence_type() {
        let solver = &mut Solver::new();
        // α-renaming cannot change a term's type. A rename materializes as a *fresh*
        // `Var` node, so the replacement has to take the type from the occurrence it
        // replaces — otherwise the node lands at `Type::Hole`. That matters most
        // inside a refinement predicate: nothing types a predicate's interior after
        // inference, so a hole introduced here survives to the post-inference check.
        let mut occurrence = var("k");
        occurrence.ty = Type::Base(crate::ccl::BaseType::Int);
        let out = Subst::rename("k", "j").apply_expr_in(solver, &occurrence);
        assert_eq!(out.node, TypedExprNode::Var(Name::raw("j")));
        assert_eq!(
            out.ty,
            Type::Base(crate::ccl::BaseType::Int),
            "a renamed occurrence keeps its type"
        );
    }

    // A `Feed`'s row is a type slot `map_children` cannot reach, so the transport
    // path rewrites it alongside the place.
    #[test]
    fn apply_expr_renames_in_the_feed_row() {
        let solver = &mut Solver::new();
        let row = Type::refined_one(
            Type::Base(crate::ccl::BaseType::Int),
            Refinement::born(HeldTerm::new(gt(var("i"), var("k")))),
        );
        let e = TypedExpr::new(TypedExprNode::Feed {
            name_occurrence: Occurrence::mint(),
            name: Name::raw("d"),
            value: Box::new(int(1)),
            row,
            site: None,
        });
        let out = Subst::rename("k", "j").apply_expr_in(solver, &e);
        let TypedExprNode::Feed { row, .. } = &out.node else {
            panic!("feed preserved");
        };
        let [r] = row.refinements() else {
            panic!("expected a refined row");
        };
        assert_eq!(*r.predicate.term(), gt(var("i"), var("j")));
    }

    #[test]
    fn transport_respects_the_position_scope_of_a_for_target_type() {
        let row = Type::refined_one(
            Type::Base(crate::ccl::BaseType::Int),
            Refinement::born(HeldTerm::new(gt(var("position"), var("outer")))),
        );
        let mut target = TypedBinding::new_unannotated("item", Occurrence::mint());
        target.ty = row.clone();
        let expr = TypedExpr::new(TypedExprNode::For {
            position: Box::new(Name::from("position")),
            target,
            iter: Box::new(var("position").with_ty(row.clone())),
            body: Box::new(var("item")),
        });
        let subst = Subst::of_binders(BTreeMap::from([
            (
                Name::from("position"),
                Mapping::Rename(Name::from("elsewhere")),
            ),
            (Name::from("outer"), Mapping::Rename(Name::from("renamed"))),
        ]));
        let transported = subst.apply_expr(&expr);
        let mut rewritten = expr;
        subst.rewrite_expr(&mut rewritten);
        let expected = Subst::rename("outer", "renamed").apply_type(&row);
        for result in [&transported, &rewritten] {
            let TypedExprNode::For { target, iter, .. } = &result.node else {
                unreachable!()
            };
            assert_eq!(target.ty, expected);
            assert_eq!(iter.ty, subst.apply_type(&row));
        }
    }

    #[test]
    fn transport_and_rewrite_visit_the_same_type_slots_once() {
        use crate::ccl::infer::solver::traits::{Assoc, StdTrait};

        let row = Type::refined_one(
            Type::Base(crate::ccl::BaseType::Int),
            Refinement::born(HeldTerm::new(gt(var("i"), var("k")))),
        );
        let nodes = [
            TypedExpr::cast(int(1), row.clone()),
            TypedExpr::new(TypedExprNode::Feed {
                name_occurrence: Occurrence::mint(),
                name: Name::raw("d"),
                value: Box::new(int(1)),
                row: row.clone(),
                site: None,
            }),
            TypedExpr::lambda("p", Occurrence::mint(), row.clone(), var("p")),
            TypedExpr::new(TypedExprNode::Transact {
                keys: Vec::new(),
                writers: Vec::new(),
                domain: row.clone(),
                parameter: Some(row.clone()),
            }),
            TypedExpr::new(TypedExprNode::TraitFn {
                trait_: Rc::new(crate::ccl::lower::std_instances()).std_trait(StdTrait::Addable),
                function: "add".into(),
                operands: vec![row.clone()],
                assoc: vec![(Assoc::output(), row.clone())],
                obligation: crate::ccl::expr::CallObligation::default(),
            }),
        ];
        // Simultaneous renames expose a slot visited twice: k must become j, not m.
        let subst = Subst::of_binders(BTreeMap::from([
            (Name::raw("k"), Mapping::Rename(Name::raw("j"))),
            (Name::raw("j"), Mapping::Rename(Name::raw("m"))),
        ]));
        let expected = subst.apply_type(&row);
        for mut node in nodes {
            node.ty = row.clone();
            node.user_annotation = Some(row.clone());
            let transported = subst.apply_expr(&node);
            subst.rewrite_expr(&mut node);
            for result in [&transported, &node] {
                result.walk_type_slots(|ty| assert_eq!(ty, &expected));
            }
        }
    }

    #[test]
    fn apply_type_discharges_refinement_predicate() {
        let solver = &mut Solver::new();
        let r = Refinement::born(HeldTerm::new(gt(var("i"), var("k"))));
        let ty = Type::fun(
            Type::refined_one(Type::infer(solver), r),
            Type::infer(solver),
        );
        let out = Subst::discharge("k", int(5)).apply_type_in(solver, &ty);
        let Type::Fun { domain, .. } = &out else {
            panic!("expected fun");
        };
        let [r2] = domain.refinements() else {
            panic!("expected refinement domain");
        };
        assert_eq!(*r2.predicate.term(), gt(var("i"), int(5)));
    }

    // A binder's own references are out of a discharge's reach, by one of
    // two mechanisms, depending on how the function was built: a *constructed* one
    // (`Type::pi`) closed them into indices, which no name-keyed
    // substitution maps; a name-based one (the mid-solve form, built
    // field-wise) shadows the discharge under the binder instead.
    #[test]
    fn apply_type_shadows_pi_binder() {
        let solver = &mut Solver::new();
        let refined = |solver: &mut Solver, pred: TypedExpr| {
            Type::fun(
                Type::refined_one(Type::infer(solver), Refinement::born(HeldTerm::new(pred))),
                Type::infer(solver),
            )
        };
        // Constructed: (k: _) ⇒ ({i | i > k} ⇒ _) closes k to #0 at
        // construction, and [k↦5] has nothing to touch.
        let domain = Type::infer(solver);
        let codomain = refined(solver, gt(var("i"), var("k")));
        let ty = Type::pi_in(solver, "k", domain, codomain);
        let out = Subst::discharge("k", int(5)).apply_type_in(solver, &ty);
        let Type::Fun { codomain, .. } = &out else {
            panic!()
        };
        let Type::Fun { domain, .. } = codomain.as_ref() else {
            panic!()
        };
        let Type::Refinement(_, r2) = domain.as_ref() else {
            panic!()
        };
        assert_eq!(
            *r2.sole().expect("one refinement").predicate.term(),
            gt(var("i"), TypedExpr::var(Name::pi_bound_bare(0)))
        );

        // Name-based: the same shape built field-wise keeps `k` a name, and
        // the shadow is what protects it.
        let ty = Type::Fun {
            binder: FunBinder::Whole(Name::raw("k")),
            fun_kind: crate::ccl::ty::FunKind::Compute,
            domain: Box::new(Type::infer(solver)),
            codomain: Box::new(refined(solver, gt(var("i"), var("k")))),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        let out = Subst::discharge("k", int(5)).apply_type_in(solver, &ty);
        let Type::Fun { codomain, .. } = &out else {
            panic!()
        };
        let Type::Fun { domain, .. } = codomain.as_ref() else {
            panic!()
        };
        let [r2] = domain.refinements() else { panic!() };
        assert_eq!(*r2.predicate.term(), gt(var("i"), var("k")));
    }

    /// The identity property the mutability phases' read-your-writes environments
    /// depend on: a replaced occurrence keeps its own `NodeId`, and the value's
    /// interior arrives under fresh ids. N reads of one environment value therefore
    /// become N subtrees with disjoint ids — what lets a phase assemble them into a
    /// tree the pipeline's uniqueness invariant accepts — each inheriting its read
    /// site's span and attribution.
    ///
    /// This lives here rather than in `mut_elim` and `transact_phase` because it is
    /// a property of the *engine*: those phases each carried a copy of this test,
    /// which called the discharge directly and exercised no phase code, so one
    /// engine gets one test.
    #[test]
    fn discharge_env_root_carries_and_freshens_interiors() {
        let solver = &mut Solver::new();
        let int_ty = Type::Base(crate::ccl::BaseType::Int);
        let acc = Name::fresh("acc");

        // A *compound* environment value, so there is an interior to freshen.
        let mut value = TypedExpr::tuple(vec![
            var("x").with_ty(int_ty.clone()),
            var("y").with_ty(int_ty.clone()),
        ]);
        value.ty = Type::Tuple(vec![int_ty.clone(), int_ty.clone()]);
        let TypedExprNode::Tuple(elts) = &value.node else {
            unreachable!("built as a tuple")
        };
        let value_interior: Vec<NodeId> = elts.iter().map(|e| e.node_id).collect();
        let env: HashMap<Name, TypedExpr> = HashMap::from([(acc.clone(), value)]);

        // Two reads of the accumulator, wrapped in the scaffolding a phase uses
        // to carry them into one decision record.
        let read0 = TypedExpr::var(acc.clone()).with_ty(int_ty.clone());
        let read1 = TypedExpr::var(acc.clone()).with_ty(int_ty.clone());
        let (id0, id1) = (read0.node_id, read1.node_id);
        let mut scaffold = TypedExpr::tuple(vec![read0, read1]);
        scaffold.ty = Type::Tuple(vec![int_ty.clone(), int_ty]);

        let out = Subst::discharge_env_in_place_in(solver, scaffold, &env, Ids::Fresh);

        let TypedExprNode::Tuple(replaced) = &out.node else {
            unreachable!("the scaffolding tuple survives")
        };
        assert_eq!(
            (replaced[0].node_id, replaced[1].node_id),
            (id0, id1),
            "a replaced read keeps its own id, so the inlined value \
             inherits the read site's span"
        );
        for copy in replaced {
            let TypedExprNode::Tuple(elts) = &copy.node else {
                unreachable!("the environment value is a tuple")
            };
            for e in elts {
                assert!(
                    !value_interior.contains(&e.node_id),
                    "the replacement's interior is freshened, not shared with the \
                     environment value"
                );
            }
        }
        // Assert through the real checker rather than a local copy of its walk:
        // uniqueness within a tree is one invariant with one implementation.
        crate::ccl::context::check_unique_node_ids(&out, "discharge_env_in_place");
    }

    /// A `Compose`'s *ends* are derived from its elements, so a
    /// substitution recomputes them — but its `FunKind` and Pi binder are not,
    /// and rebuilding with `Type::fun` would answer `Compute`/`None` for both.
    /// A data collection `⤇` must survive a discharge that reaches it, or
    /// op-conversion dispatches on a downgraded domain. The binder here is the one the
    /// composition's codomain reads its input by
    /// (`src/ccl/design/type-inference.md`, "A chain names each position").
    #[test]
    fn a_compose_keeps_its_fun_kind_and_binder_across_a_discharge() {
        let solver = &mut Solver::new();
        let int_ty = Type::Base(crate::ccl::BaseType::Int);
        let fun_ty = Type::data_fun(int_ty.clone(), int_ty.clone());
        let n = Name::raw("n");
        let at_n = Type::refined_one(
            int_ty.clone(),
            Refinement::born(HeldTerm::new(TypedExpr::binop(
                TypedExpr::var(Name::elem()).with_ty(int_ty.clone()),
                BinOpKind::Compare(CompareKind::Equals),
                TypedExpr::var(n.clone()).with_ty(int_ty.clone()),
            ))),
        );

        // (f ≫ g) : (n: Int) ⇒ {Int | __elem == n}, with `f` the substituted occurrence and
        // `g`'s type reading the composition's input `n`.
        let mut compose = TypedExpr::compose(vec![
            var("f").with_ty(fun_ty.clone()),
            var("g").with_ty(Type::data_fun(int_ty.clone(), at_n.clone())),
        ]);
        compose.ty = Type::pi_in(solver, n, int_ty.clone(), at_n);
        let replacement = var("h").with_ty(fun_ty);
        let env: HashMap<Name, TypedExpr> = HashMap::from([(Name::raw("f"), replacement)]);

        let out = Subst::discharge_env_in_place_in(solver, compose, &env, Ids::Fresh);

        let Type::Fun {
            binder, fun_kind, ..
        } = &out.ty
        else {
            panic!("a `Compose` over function elements types as a function")
        };
        assert_eq!(
            (binder.whole().map(Name::base), fun_kind),
            (Some("n"), &crate::ccl::FunKind::Compute),
            "the function type's species and binder are the composition's, not its \
             elements' — `Type::fun` would have flattened both"
        );
    }

    /// The dual of the above on the data side: a `Compose` *typed* as a data
    /// collection stays one. This is the shape `mut_elim` discharges over when a
    /// mutating block binds a comprehension.
    #[test]
    fn a_data_compose_is_not_downgraded_to_a_compute_function() {
        let solver = &mut Solver::new();
        let int_ty = Type::Base(crate::ccl::BaseType::Int);
        let fun_ty = Type::data_fun(int_ty.clone(), int_ty.clone());

        let mut compose = TypedExpr::compose(vec![
            var("f").with_ty(fun_ty.clone()),
            var("g").with_ty(fun_ty.clone()),
        ]);
        compose.ty = fun_ty.clone();
        let env: HashMap<Name, TypedExpr> =
            HashMap::from([(Name::raw("f"), var("h").with_ty(fun_ty))]);

        let out = Subst::discharge_env_in_place_in(solver, compose, &env, Ids::Fresh);

        assert!(
            matches!(
                &out.ty,
                Type::Fun {
                    fun_kind: crate::ccl::FunKind::Data(..),
                    ..
                }
            ),
            "a discharge must not downgrade `⤇` to `⇒`; got `{}`",
            out.ty
        );
    }

    /// A `Compose` recomputes its domain from its head, so a discharge that replaces the
    /// head with a term bound under a different witness must bring that domain into the
    /// composition's own binder. Left alone, the node carries a binder from its own type
    /// and a domain from the replacement's, and the reference is free.
    #[test]
    fn a_compose_spells_a_discharged_head_s_domain_in_its_own_witness() {
        let solver = &mut Solver::new();
        use crate::ccl::infer_var::fresh_witness_binder_id;
        use crate::ccl::ty::{TypeKind, Witness};

        let int_ty = Type::Base(crate::ccl::BaseType::Int);
        let kind = TypeKind::Enumerated(vec![Type::UIntRange(2), Type::UIntRange(3)]);
        // A `Σ (σ : [0..2, 0..3]). (σ ⤇ Int)` and the reference its binder introduces.
        let sum = || {
            let w = Witness::bound_to(fresh_witness_binder_id(), kind.clone());
            let occurrence = Type::WitnessRef(*w.id());
            (
                Type::sum_binding(w, Type::data_fun(occurrence.clone(), int_ty.clone())),
                occurrence,
            )
        };
        // The composition's binder, and the one the replacement was written under.
        let (own_ty, own) = sum();
        let (replacement_ty, _) = sum();

        let mut compose = TypedExpr::compose(vec![
            var("f").with_ty(own_ty.clone()),
            var("g").with_ty(Type::data_fun(int_ty.clone(), int_ty.clone())),
        ]);
        compose.ty = own_ty.clone();
        let env: HashMap<Name, TypedExpr> =
            HashMap::from([(Name::raw("f"), var("h").with_ty(replacement_ty))]);

        let out = Subst::discharge_env_in_place_in(solver, compose, &env, Ids::Fresh);

        assert_eq!(
            out.ty.domain().as_ref(),
            Some(&own),
            "the recomputed domain is spelled in the composition's own binder; got `{}`",
            out.ty
        );
        assert_eq!(
            out.ty.sum().map(|ws| ws.len()),
            Some(1),
            "the binder slot stays the composition's own; got `{}`",
            out.ty
        );
    }

    /// Two kinds related by a kind edge, a kind unrelated to both, and the binder each states at
    /// position 0: `κ`'s, the related kind's, and the unrelated one's.
    fn respelling_kinds(
        solver: &mut Solver,
    ) -> (
        Rc<crate::ccl::ty::FunKindVar>,
        crate::ccl::ty::WitnessId,
        crate::ccl::ty::WitnessId,
        crate::ccl::ty::WitnessId,
    ) {
        use crate::ccl::ty::{FunKind, FunKindVar};
        let k = FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty());
        let related = FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty());
        k.record(solver, FunKind::Var(Rc::clone(&related)), true);
        let unrelated = FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty());
        let (own, theirs, outside) = (
            k.binder_id_at(solver, 0),
            related.binder_id_at(solver, 0),
            unrelated.binder_id_at(solver, 0),
        );
        (k, own, theirs, outside)
    }

    /// A witness half composed after a respelling acts on what the respelling wrote: after
    /// `onto κ`, `[κ₀ ↦ t]` sends a binder related to `κ` at position 0 to `t`, by way of `κ₀`.
    /// Merged in front of the respelling, it would leave the related binder at `κ₀`.
    #[test]
    fn a_witness_half_composed_after_a_respelling_acts_after_it() {
        let solver = &mut Solver::new();
        let (k, own, theirs, outside) = respelling_kinds(solver);
        let composed = Subst::then(
            solver,
            &Subst::onto(&k),
            &Subst::rename_witness(&own, &outside),
        );
        for from in [theirs, own] {
            assert_eq!(
                composed.apply_type_in(solver, &Type::WitnessRef(from)),
                Type::WitnessRef(outside),
                "`{from:?}` is respelled to `κ`'s binder, which the later witness half maps",
            );
        }
    }

    #[test]
    fn related_proxies_respell_to_their_shared_binder_owner() {
        use crate::ccl::ty::{FunKind, FunKindVar};
        let solver = &mut Solver::new();
        let (owner, own, theirs, outside) = respelling_kinds(solver);
        let proxy = FunKindVar::proxy(solver, 0, &owner);
        let mut through_proxy = Subst::onto(&proxy);
        through_proxy.normalize_witness_operations(solver);
        assert_eq!(through_proxy, Subst::onto(&proxy));

        owner.record(solver, FunKind::Var(proxy), true);
        let mut normalized = through_proxy.clone();
        normalized.normalize_witness_operations(solver);
        assert_eq!(normalized, Subst::onto(&owner));
        for (from, to) in [(own, own), (theirs, own), (outside, outside)] {
            let input = Type::WitnessRef(from);
            assert_eq!(
                through_proxy.apply_type_in(solver, &input),
                Type::WitnessRef(to)
            );
            assert_eq!(
                normalized.apply_type_in(solver, &input),
                Type::WitnessRef(to)
            );
        }
    }

    #[test]
    fn a_plain_kind_has_no_witness_to_project_or_respell() {
        use crate::ccl::ty::{FunKind, FunKindVar};
        let solver = &mut Solver::new();
        let (unresolved, _, _, _) = respelling_kinds(solver);
        let plain = FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty());
        let provisional = plain.binder_id_at(solver, 0);
        plain.record(solver, FunKind::Data(None), true);
        let term = HeldTerm::new(var("collection"));
        let mut frame = Subst::rename(Name::fresh("from"), Name::fresh("to"));
        frame.elims.push(Elim::Top(Rc::clone(&term)));
        frame.elims.push(Elim::Onto(unresolved));
        let expected = frame.clone();
        frame.elims.extend([
            Elim::Kind(Rc::clone(&plain), Rc::clone(&term)),
            Elim::ReadBack(Rc::clone(&plain), term),
            Elim::Onto(plain),
        ]);
        let reference = Type::WitnessRef(provisional);
        assert_eq!(frame.apply_type_in(solver, &reference), reference);
        frame.normalize_witness_operations(solver);
        assert_eq!(frame, expected);
    }

    #[test]
    fn a_witness_half_composed_after_an_elimination_acts_after_it() {
        let solver = &mut Solver::new();
        let (kind, own, _, outside) = respelling_kinds(solver);
        let sum = HeldTerm::new(var("collection"));
        let eliminate = Subst::kind_elim(&kind, &sum);

        let from_kind = Subst::rename_witness(&own, &outside);
        let to_kind = Subst::rename_witness(&outside, &own);
        for (from, rename) in [(own, from_kind), (outside, to_kind)] {
            let reference = Type::WitnessRef(from);
            let eliminated = eliminate.apply_type_in(solver, &reference);
            let expected = rename.apply_type_in(solver, &eliminated);
            let composed = Subst::then(solver, &eliminate, &rename);
            assert_eq!(composed.apply_type_in(solver, &reference), expected);
        }
    }

    /// A respelling after a witness half that read an earlier one's output does not replace the
    /// earlier one: `onto κ`, `[κ₀ ↦ t]`, `onto κ` sends the related binder to `t`, which the
    /// second respelling leaves where it is, being outside `κ`'s component.
    #[test]
    fn two_respellings_with_a_witness_half_between_stay_two() {
        let solver = &mut Solver::new();
        let (k, own, theirs, outside) = respelling_kinds(solver);
        let composed = {
            let composed = Subst::then(
                solver,
                &Subst::onto(&k),
                &Subst::rename_witness(&own, &outside),
            );
            Subst::then(solver, &composed, &Subst::onto(&k))
        };
        assert_eq!(
            composed.apply_type_in(solver, &Type::WitnessRef(theirs)),
            Type::WitnessRef(outside)
        );
    }

    #[test]
    fn composing_a_simultaneous_witness_map_applies_each_entry_once() {
        let solver = &mut Solver::new();
        let (_, first, second, third) = respelling_kinds(solver);
        let rename = Subst::rename("p", "q");
        let witnesses =
            Subst::rename_witness(&first, &second).extended_witness_rename(&second, &third);

        let composed = Subst::then(solver, &rename, &witnesses);
        assert_eq!(
            composed.apply_witnesses(solver, &Type::WitnessRef(first)),
            Type::WitnessRef(second)
        );
        assert_eq!(
            composed.apply_witnesses(solver, &Type::WitnessRef(second)),
            Type::WitnessRef(third)
        );
    }

    #[test]
    fn a_positional_witness_map_preserves_held_types_when_respellings_compose() {
        let solver = &mut Solver::new();
        let (kind, own, related, outside) = respelling_kinds(solver);
        let onto = Subst::onto(&kind);
        let map = Subst::rename_witness(&own, &related);
        let once = Subst::then(solver, &onto, &map);
        let twice = Subst::then(solver, &once, &once);
        let three_times = Subst::then(solver, &twice, &once);

        assert_eq!(twice, three_times);
        for name in [own, related, outside] {
            let ty = Type::WitnessRef(name);
            let applied = once.apply_witnesses(solver, &ty);
            assert_eq!(twice.apply_witnesses(solver, &ty), applied);
        }
        let term = var("x").with_ty(Type::WitnessRef(own));
        assert_eq!(
            twice.apply_expr_in(solver, &term).ty,
            Type::WitnessRef(related)
        );
    }

    #[test]
    fn a_respelling_can_read_a_witness_related_after_the_edge_was_recorded() {
        use crate::ccl::infer_var::{InferVar, Telescope, WitnessScope};
        use crate::ccl::ty::{FunKind, FunKindVar};
        let solver = &mut Solver::new();
        let telescope = Telescope::empty();
        let first = FunKindVar::fresh(solver, 0, &telescope);
        let other = FunKindVar::fresh(solver, 0, &telescope);
        let part = InferVar::fresh_in(solver, 0, &telescope);
        part.place_under(solver, WitnessScope::Kind(Rc::clone(&other)));
        let respelling = Subst::onto(&first);
        let held = respelling.acting_on(solver, &part).into_owned();

        let ours = first.binder_id_at(solver, 0);
        let theirs = other.binder_id_at(solver, 0);
        first.record(solver, FunKind::Var(other), true);
        assert_eq!(
            held.apply_type_in(solver, &Type::WitnessRef(theirs)),
            Type::WitnessRef(ours)
        );
    }

    // A substitution crossing a binder leaves the binder's name as it is: under the Barendregt
    // convention `Subst` never α-renames (`src/ccl/design/ir.md`, "Structured names and
    // α-uniquification (Barendregt convention)").

    /// `[k ↦ j]`, live in each expression body below, so each term crossing takes the
    /// restricted path rather than the inert one; a `Fun` crossing has no inert path.
    fn live_rename() -> Subst {
        Subst::rename("k", "j")
    }

    /// What `live_rename` makes of each body: the occurrence `k` retargeted to `j`.
    fn renamed() -> TypedExprNode {
        TypedExprNode::Var(Name::raw("j"))
    }

    #[test]
    fn a_lambda_keeps_its_param_name() {
        let solver = &mut Solver::new();
        let e = TypedExpr::lambda("x", Occurrence::mint(), Type::Hole, TypedExpr::var("k"));
        let TypedExprNode::Lambda { params, body } = live_rename().apply_expr_in(solver, &e).node
        else {
            panic!("expected a lambda");
        };
        assert_eq!(params[0].name, Name::raw("x"));
        assert_eq!(body.node, renamed());
    }

    #[test]
    fn a_for_keeps_its_position_and_target_names() {
        let solver = &mut Solver::new();
        let e = TypedExpr::new(TypedExprNode::For {
            position: Box::new(Name::raw("p")),
            target: TypedBinding::new_unannotated("y", Occurrence::mint()),
            iter: Box::new(TypedExpr::var("xs")),
            body: Box::new(TypedExpr::var("k")),
        });
        let TypedExprNode::For {
            position,
            target,
            body,
            ..
        } = live_rename().apply_expr_in(solver, &e).node
        else {
            panic!("expected a for");
        };
        assert_eq!(*position, Name::raw("p"));
        assert_eq!(target.name, Name::raw("y"));
        assert_eq!(body.node, renamed());
    }

    #[test]
    fn a_let_keeps_its_binding_name() {
        let solver = &mut Solver::new();
        let e = TypedExpr::let_in(
            TypedBinding::new_unannotated("z", Occurrence::mint()),
            TypedExpr::var("k"),
            TypedExpr::var("k"),
        );
        let TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } = live_rename().apply_expr_in(solver, &e).node
        else {
            panic!("expected a let");
        };
        assert_eq!(binding.name, Name::raw("z"));
        assert_eq!(bound_expr.node, renamed());
        assert_eq!(body.node, renamed());
    }

    #[test]
    fn a_pi_keeps_its_binder_name() {
        let solver = &mut Solver::new();
        let t = Type::pi_in(solver, "b", Type::Hole, Type::Hole);
        let Type::Fun { binder, .. } = live_rename().apply_type_in(solver, &t) else {
            panic!("expected a function type");
        };
        assert_eq!(binder, FunBinder::Whole(Name::raw("b")));
    }

    /// `unbox(𝑐)`'s elimination on a settled sum over two binders,
    /// `Σ (σ₀ : [0..2]) (σ₁ : [0..3]). (σ₀, σ₁) ⤇ Int`, discharges binder `i` to `σᵢ(𝑐)` and
    /// leaves the function plain: see
    /// `src/ccl/design/type-inference.md`, "An elimination reads a sum through a term".
    #[test]
    fn an_elimination_discharges_each_binder_of_a_settled_sum_to_its_projection() {
        let solver = &mut Solver::new();
        use crate::ccl::ty::{CollectionProjection, FunKind, TypeKind, Witness};
        let w0 = Witness::mint(TypeKind::Enumerated(vec![Type::UIntRange(2)]));
        let w1 = Witness::mint(TypeKind::Enumerated(vec![Type::UIntRange(3)]));
        let int = Type::Base(crate::interpreter::BaseType::Int);
        let sum = Type::Fun {
            binder: FunBinder::None,
            domain: Box::new(Type::Tuple(vec![
                Type::WitnessRef(*w0.id()),
                Type::WitnessRef(*w1.id()),
            ])),
            fun_kind: FunKind::Data(Some(Rc::new(vec![w0, w1]))),
            codomain: Box::new(int.clone()),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        let c = HeldTerm::new(var("c"));
        let projection =
            |i| Type::CollectionProjection(CollectionProjection::witness_at(Rc::clone(&c), i));
        let eliminate = Subst::eliminating(Rc::clone(&c));
        let twice = Subst::then(
            solver,
            &eliminate,
            &Subst::eliminating(HeldTerm::new(var("d"))),
        );
        assert_eq!(twice, eliminate);
        assert_eq!(
            eliminate.apply_type_in(solver, &sum),
            Type::Fun {
                binder: FunBinder::None,
                fun_kind: FunKind::Data(None),
                domain: Box::new(Type::Tuple(vec![projection(0), projection(1)])),
                codomain: Box::new(int),
                capabilities: crate::ccl::capabilities::Capabilities::none(),
            }
        );
    }

    #[test]
    fn a_kind_elimination_consumes_its_witness_references_once() {
        let solver = &mut Solver::new();
        let kind = crate::ccl::ty::FunKindVar::fresh(
            solver,
            0,
            &crate::ccl::infer_var::Telescope::empty(),
        );
        let witness = Type::WitnessRef(kind.binder_id_at(solver, 0));
        let first_term = HeldTerm::new(var("first"));
        let first = Subst::kind_elim(&kind, &first_term);
        let second = Subst::kind_elim(&kind, &HeldTerm::new(var("second")));

        let combined = Subst::then(solver, &first, &second);
        assert!(combined.eq_modulo_ty_slots(&first));
        assert_eq!(
            combined.apply_type_in(solver, &witness),
            first.apply_type_in(solver, &witness)
        );

        let mapped = combined.apply_type_in(solver, &witness);
        let Type::CollectionProjection(projection) = mapped else {
            panic!("expected a projected witness");
        };
        assert!(Rc::ptr_eq(&projection.term, &first_term));
    }

    #[test]
    fn a_projection_reads_back_through_one_entry_per_kind_and_term() {
        let solver = &mut Solver::new();
        let kind = crate::ccl::ty::FunKindVar::fresh(
            solver,
            0,
            &crate::ccl::infer_var::Telescope::empty(),
        );
        let readback = |term| Subst {
            elims: vec![Elim::ReadBack(Rc::clone(&kind), HeldTerm::new(var(term)))],
            ..Subst::id()
        };
        let first = readback("first");
        let both = Subst::then(solver, &first, &readback("second"));
        assert_eq!(both.elims.len(), 2);
        assert_eq!(Subst::then(solver, &both, &readback("first")), both);
    }
}

#[cfg(test)]
mod rewrite_tests {
    use super::*;
    use crate::ccl::Occurrence;
    use crate::ccl::ccl_utils::is_free;
    use crate::ccl::{BinOpKind, CompareKind, Lit, Refinement, TypedBinding};
    use std::rc::Rc;

    fn var(s: &str) -> TypedExpr {
        TypedExpr::var(s)
    }
    fn int(n: i64) -> TypedExpr {
        TypedExpr::lit(Lit::int(n))
    }
    fn gt(l: TypedExpr, r: TypedExpr) -> TypedExpr {
        TypedExpr::binop(l, BinOpKind::Compare(CompareKind::Greater), r)
    }

    // In-place mode *rebuilds* each predicate as a fresh `Rc` (predicates are
    // immutable). A predicate term shared across two occurrences within the
    // rewritten tree is rebuilt once and both occurrences are re-pointed at the
    // same new term (the `memo`).
    #[test]
    fn rewrite_rebuilds_and_repoints_shared_predicates() {
        let solver = &mut Solver::new();
        let shared = HeldTerm::new(gt(var("k"), int(0)));
        // Two refinement occurrences sharing one predicate term, both inside a
        // single type (a function's domain and codomain).
        let dom = Type::refined_one(Type::Hole, Refinement::sharing(&shared));
        let cod = Type::refined_one(Type::Hole, Refinement::sharing(&shared));
        let mut e = var("y").with_ty(Type::fun(dom, cod));

        Subst::discharge("k", int(5)).rewrite_expr_in(solver, &mut e);

        let Type::Fun {
            domain, codomain, ..
        } = &e.ty
        else {
            panic!("function type preserved");
        };
        let [rd] = domain.refinements() else {
            panic!("domain refinement preserved");
        };
        let [rc] = codomain.refinements() else {
            panic!("codomain refinement preserved");
        };
        assert_eq!(
            *rd.predicate.term(),
            gt(int(5), int(0)),
            "the predicate is rebuilt with the discharge applied"
        );
        assert!(
            !Rc::ptr_eq(&rd.predicate, &shared),
            "a rewritten predicate is a fresh Rc, not the original"
        );
        assert!(
            Rc::ptr_eq(&rd.predicate, &rc.predicate),
            "both occurrences that shared one term are re-pointed at one rebuild"
        );
    }

    // Transport mode reaches a binder's *declared* type, not only the matching
    // position of the node's own type. The two slots hold separate predicate
    // `Rc`s, so rewriting one leaves the other naming a binder the discharge has
    // removed from scope — which `force_refinement`'s scope-validity assertion
    // catches at the next substitution that reads it.
    #[test]
    fn transport_discharges_a_binder_s_declared_type() {
        let solver = &mut Solver::new();
        let refined = Type::refined_one(
            Type::Hole,
            Refinement::born(HeldTerm::new(gt(var("k"), int(0)))),
        );
        let e = TypedExpr::lambda("p", Occurrence::mint(), refined, var("p"));

        let out = Subst::discharge("k", int(5)).apply_expr_in(solver, &e);

        let TypedExprNode::Lambda { params, .. } = &out.node else {
            panic!("lambda preserved");
        };
        let [r] = params[0].ty.refinements() else {
            panic!("param refinement preserved");
        };
        assert_eq!(
            *r.predicate.term(),
            gt(int(5), int(0)),
            "the param's declared type carries the discharge"
        );
        assert!(
            !is_free(&Name::from("k"), &out),
            "no discharged binder survives anywhere in the rebuilt node"
        );
    }

    // The same binder bound again inside the tree (a copy — inlining
    // duplicates lambdas with their uids) shadows the substitution.
    #[test]
    fn rewrite_respects_shadowing_copies() {
        let solver = &mut Solver::new();
        let a = Name::fresh("a");
        let inner = TypedExpr::lambda(
            a.clone(),
            Occurrence::mint(),
            Type::Hole,
            gt(var("x"), int(0)),
        );
        let mut e = TypedExpr::apply(
            TypedExpr::var(a.clone()),
            TypedExpr::lambda("w", Occurrence::mint(), Type::Hole, inner),
        );
        Subst::discharge(a.clone(), int(3)).rewrite_expr_in(solver, &mut e);
        let TypedExprNode::Apply { function, argument } = &e.node else {
            panic!("apply preserved");
        };
        assert_eq!(argument.node, TypedExprNode::Lit(Lit::int(3)));
        let TypedExprNode::Lambda { body, .. } = &function.node else {
            panic!("outer lambda preserved");
        };
        let TypedExprNode::Lambda { params, .. } = &body.node else {
            panic!("inner lambda preserved");
        };
        assert_eq!(params[0].name, a, "the copied binding site is untouched");
        assert!(!is_free(&a, &e), "no free occurrence survives");
    }

    // A LetRec group binder shadows the substitution across *every* binding
    // body and the letrec body — a copied group re-binding the discharged
    // name (inlining duplicates subtrees with their uids) must keep all of
    // its internal references pointing at the group binder.
    #[test]
    fn rewrite_respects_letrec_group_shadowing() {
        let solver = &mut Solver::new();
        use crate::ccl::TypedBinding;
        let x = Name::fresh("x");
        // letrec x = x + 1; y = x in x   (all references are the group's x)
        let letrec = TypedExpr::letrec(
            vec![
                (
                    TypedBinding::new_unannotated(x.clone(), Occurrence::mint()),
                    gt(TypedExpr::var(x.clone()), int(1)),
                ),
                (
                    TypedBinding::new_unannotated(Name::fresh("y"), Occurrence::mint()),
                    TypedExpr::var(x.clone()),
                ),
            ],
            TypedExpr::var(x.clone()),
        );
        let mut shadowed = letrec.duplicate();
        Subst::discharge(x.clone(), int(3)).rewrite_expr_in(solver, &mut shadowed);
        assert_eq!(
            shadowed, letrec,
            "a group binder matching the discharged name blocks the \
             substitution throughout the group"
        );

        // Control: with no matching group binder, free occurrences in every
        // binding body and the letrec body are substituted.
        let z = Name::fresh("z");
        let mut open = TypedExpr::letrec(
            vec![(
                TypedBinding::new_unannotated(z.clone(), Occurrence::mint()),
                gt(TypedExpr::var(x.clone()), int(0)),
            )],
            TypedExpr::var(x.clone()),
        );
        Subst::discharge(x.clone(), int(3)).rewrite_expr_in(solver, &mut open);
        assert!(!is_free(&x, &open), "free occurrences are discharged");
    }

    // Feed/Define places rename through var-shaped mappings and survive a
    // non-variable discharge for channelize's own boundary to diagnose.
    #[test]
    fn rewrite_renames_feed_places() {
        let solver = &mut Solver::new();
        let mut e = TypedExpr::feed("d", Occurrence::mint(), var("d"));
        Subst::rename("d", "q").rewrite_expr_in(solver, &mut e);
        let TypedExprNode::Feed { name, value, .. } = &e.node else {
            panic!("feed preserved");
        };
        assert_eq!(name, &Name::raw("q"));
        assert_eq!(value.node, TypedExprNode::Var(Name::raw("q")));

        let mut stale = TypedExpr::feed("d", Occurrence::mint(), int(1));
        Subst::discharge("d", int(2)).rewrite_expr_in(solver, &mut stale);
        let TypedExprNode::Feed { name, .. } = &stale.node else {
            panic!("feed preserved");
        };
        assert_eq!(
            name,
            &Name::raw("d"),
            "a non-variable discharge keeps the place for UnboundDeferPlace to report"
        );
    }

    // ---- Barendregt-check cost at a binder crossing -------------------------
    //
    // `assert_no_capture` is a *release-active* `assert!` whose `range_mentions`
    // does a full `is_free` walk of every `Discharge` replacement term, so what
    // it is paid *per* is a cost invariant. The scoped walk opens a scope once
    // for the whole run of children it covers, and the descent restricts and
    // checks there; asserting inside a per-child callback instead is quadratic
    // in a scope's width, which is what these pin.

    /// A `LetRec` group of *n* binders opens **one** scope covering *n*+1
    /// children (each definition, plus the body), so the no-capture check is
    /// owed *n* times — once per binder of the one scope crossed.
    #[test]
    fn letrec_pays_the_capture_check_once_per_binder_not_once_per_child() {
        let solver = &mut Solver::new();
        for n in [1usize, 4, 8] {
            let bindings: Vec<_> = (0..n)
                .map(|i| {
                    (
                        TypedBinding::new_unannotated(format!("f{i}"), Occurrence::mint()),
                        int(i as i64),
                    )
                })
                .collect();
            let mut e = TypedExpr::letrec(bindings, var("x"));
            let subst = Subst::discharge("x", int(0));

            let asserts = capture_assert_probe::count(|| subst.rewrite_expr_in(solver, &mut e));

            assert_eq!(
                asserts,
                n,
                "a {n}-binder letrec crosses one scope, so it owes {n} capture checks; \
                 checking per child instead costs n*(n+1) = {}",
                n * (n + 1)
            );
        }
    }

    /// A `Case` branch's payload binder opens one scope covering the branch's
    /// guard *and* body — one scope, so one check, not one per child.
    #[test]
    fn case_pays_the_capture_check_once_per_branch_not_once_per_child() {
        let solver = &mut Solver::new();
        let branch = |tag: &str, payload: &str| Branch {
            pattern: Some(crate::ccl::Pattern {
                head_occurrence: Occurrence::mint(),
                head: crate::ccl::PatternHead::Tag(tag.into()),
                binding: TypedBinding::new_unannotated(payload, Occurrence::mint()),
                empty_payload: false,
            }),
            guard: int(1),
            body: int(2),
        };
        let mut e = TypedExpr::new(TypedExprNode::Case {
            scrutinee: Some(Box::new(var("x"))),
            branches: vec![branch("A", "pa"), branch("B", "pb")],
            refuted: Vec::new(),
        });
        let subst = Subst::discharge("x", int(0));

        let asserts = capture_assert_probe::count(|| subst.rewrite_expr_in(solver, &mut e));

        assert_eq!(
            asserts, 2,
            "two payload-binding branches cross two scopes, so two capture checks; \
             checking per child costs four (guard + body each)"
        );
    }

    /// The descent does not pre-test inertness before crossing a binder, so the
    /// crossing is checked wherever the binder is crossed and not only where the
    /// substitution is still live in the body. `for y in x do 1` is live at the
    /// node (`x` is in `iter`) and inert in the body, and the range mentions
    /// `y`, so the tripwire must fire.
    #[test]
    #[should_panic(expected = "Barendregt violation")]
    fn a_binder_crossing_is_checked_even_when_the_body_is_inert() {
        let solver = &mut Solver::new();
        let mut e = TypedExpr::new(TypedExprNode::For {
            position: Box::new(Name::raw("q")),
            target: TypedBinding::new_unannotated("y", Occurrence::mint()),
            iter: Box::new(var("x")),
            body: Box::new(int(1)),
        });
        Subst::discharge("x", var("y")).rewrite_expr_in(solver, &mut e);
    }

    /// Substitution retargets every variable occurrence the scoped walk
    /// surfaces. `crate::ccl::scope`'s corpus test checks the two walks agree on
    /// what those occurrences *are*; this checks the descent acts on all of
    /// them — the end-to-end half, across `Var` and the three place nodes.
    #[test]
    fn a_rename_retargets_every_varref_the_scoped_walk_surfaces() {
        let solver = &mut Solver::new();
        use crate::ccl::scope::{ScopedItem, for_each_scoped_item};

        let place_nodes = [
            TypedExpr::new(TypedExprNode::Feed {
                name_occurrence: Occurrence::mint(),
                name: Name::raw("h"),
                value: Box::new(int(1)),
                row: Type::Hole,
                site: None,
            }),
            TypedExpr::new(TypedExprNode::Define {
                name_occurrence: Occurrence::mint(),
                name: Name::raw("h"),
                value: Box::new(int(1)),
            }),
            TypedExpr::new(TypedExprNode::MutWrite {
                place: crate::ccl::place::Place::whole(Name::raw("h"), Occurrence::mint()),
                value: Box::new(int(1)),
            }),
            var("h"),
        ];

        for original in place_nodes {
            let before: Vec<Name> = varrefs(&original);
            assert!(
                before.contains(&Name::raw("h")),
                "corpus node must surface `h` as a VarRef"
            );

            let mut renamed = original.duplicate();
            Subst::rename("h", "h2").rewrite_expr_in(solver, &mut renamed);

            assert!(
                !varrefs(&renamed).contains(&Name::raw("h")),
                "a rename left an occurrence of `h` behind in `{:?}` — the scoped walk \
                 declares it a variable use, so substitution must retarget it",
                original.node
            );
        }

        fn varrefs(e: &TypedExpr) -> Vec<Name> {
            let mut out = Vec::new();
            for_each_scoped_item(e, &mut |item| {
                if let ScopedItem::VarRef(n) = item {
                    out.push(n.clone());
                }
            });
            out
        }
    }
}

#[cfg(test)]
mod locally_nameless_tests {
    use super::*;
    use crate::ccl::Occurrence;
    use crate::ccl::{BaseType, Lit, Refinement, RefinementSet};

    fn int() -> Type {
        Type::Base(BaseType::Int)
    }
    /// `{Int | <pred>}` — the predicate need not be `Bool`-typed for these
    /// structural tests.
    fn refined(pred: TypedExpr) -> Type {
        Type::refined_one(int(), Refinement::born(HeldTerm::new(pred)))
    }
    fn predicate_of(ty: &Type) -> &TypedExpr {
        let Type::Refinement(_, refinements) = ty else {
            panic!("expected a refinement, got {ty}");
        };
        &refinements.sole().expect("one refinement").predicate
    }
    fn is_pi_bound(e: &TypedExpr, k: u32) -> bool {
        matches!(&e.node, TypedExprNode::Var(n) if n.pi_bound_index() == Some(k))
    }

    /// Uncurrying `(x : Int) ⇒ ((i : Int) ⇒ {Int | x})` copies the closed chain's
    /// types into the components `(i : Int) × {Int | #1}`. No component reads an
    /// earlier one, so `dep_tuple` returns the plain tuple, where component 1 crosses
    /// no binder and reaches `x` at `#0`. Opening `x` must reach the predicate.
    #[test]
    fn collapsing_to_a_tuple_keeps_a_reference_out_of_it() {
        let solver = &mut Solver::new();
        let (x, i, y) = (Name::fresh("x"), Name::fresh("i"), Name::fresh("y"));
        let chain = close_pi_binder(
            solver,
            &x,
            &Type::Fun {
                binder: FunBinder::Whole(i.clone()),
                fun_kind: crate::ccl::FunKind::Compute,
                domain: Box::new(int()),
                codomain: Box::new(refined(TypedExpr::var(x.clone()))),
                capabilities: crate::ccl::capabilities::Capabilities::none(),
            },
            Ids::Fresh,
        );
        let Type::Fun {
            domain, codomain, ..
        } = &chain
        else {
            panic!("closing preserves the function");
        };
        assert!(
            is_pi_bound(predicate_of(codomain), 1),
            "the chain reaches `x` across `i`"
        );

        let uncurried = Type::dep_tuple_in(
            solver,
            vec![
                (Some(i.clone()), (**domain).clone()),
                (None, (**codomain).clone()),
            ],
        );
        let Type::Tuple(components) = &uncurried else {
            panic!("no component reads an earlier one, so this is the plain tuple: {uncurried}");
        };
        assert!(
            is_pi_bound(predicate_of(&components[1]), 0),
            "the plain tuple's component 1 reaches `x` at #0, got {uncurried:?}"
        );

        let opened = open_pi_binder_in(
            solver,
            &Mapping::Rename(y.clone()),
            &int(),
            &uncurried,
            Ids::Fresh,
        );
        let Type::Tuple(components) = &opened else {
            panic!("opening preserves the tuple");
        };
        assert!(
            matches!(&predicate_of(&components[1]).node, TypedExprNode::Var(n) if n == &y),
            "opening `x` at `y` reaches the predicate, got {opened:?}"
        );
    }

    /// The worked example from `type-inference.md`, "Freshening and
    /// `SpecKey`": closing the outer binder of
    /// `(i: {Int | k}) ⇒ {Int | k}` assigns `#0` in the inner function's domain
    /// (only the outer binder is in scope there) and `#1` in its codomain
    /// (the inner function is crossed).
    #[test]
    fn closing_counts_codomain_crossings_only() {
        let solver = &mut Solver::new();
        let k = Name::fresh("k");
        let inner = Type::pi_in(
            solver,
            Name::fresh("i"),
            refined(TypedExpr::var(k.clone())),
            refined(TypedExpr::var(k.clone())),
        );
        let closed = close_pi_binder(solver, &k, &inner, Ids::Fresh);
        let Type::Fun {
            domain, codomain, ..
        } = &closed
        else {
            panic!("closing preserves the function");
        };
        assert!(is_pi_bound(predicate_of(domain), 0));
        assert!(is_pi_bound(predicate_of(codomain), 1));
    }

    /// The components of a dependent tuple, for the tests below: `(i : Int) × (j : {Int |
    /// i}) × {Int | (i, j)}`, each predicate a bare reference so the index it closes to is
    /// what the test reads.
    fn telescope() -> (Name, Name, Vec<(Option<Name>, Type)>) {
        let (i, j) = (Name::fresh("i"), Name::fresh("j"));
        let both = TypedExpr::tuple(vec![TypedExpr::var(i.clone()), TypedExpr::var(j.clone())]);
        let components = vec![
            (Some(i.clone()), int()),
            (Some(j.clone()), refined(TypedExpr::var(i.clone()))),
            (None, refined(both)),
        ];
        (i, j, components)
    }

    /// Component `𝑘` reaches component `𝑗` at `𝑘 − 1 − 𝑗`: `j`'s reference to `i` is `#0`,
    /// and the last component reaches `i` at `#1` and `j` at `#0`
    /// (`src/ccl/design/type-inference.md`, "Representation").
    #[test]
    fn a_component_reaches_an_earlier_one_by_the_components_between() {
        let solver = &mut Solver::new();
        let (_, _, components) = telescope();
        let Type::DepTuple(closed) = Type::dep_tuple_in(solver, components) else {
            panic!("a component reading an earlier one makes a dependent tuple");
        };
        assert!(is_pi_bound(predicate_of(&closed[1].1), 0));
        let TypedExprNode::Tuple(both) = &predicate_of(&closed[2].1).node else {
            panic!("the last component's predicate is the pair it was built with");
        };
        assert!(is_pi_bound(&both[0], 1));
        assert!(is_pi_bound(&both[1], 0));
    }

    /// A tuple whose components read no earlier one is the plain `Tuple`: one spelling per
    /// tuple.
    #[test]
    fn a_tuple_of_independent_components_is_the_plain_tuple() {
        let solver = &mut Solver::new();
        let components = vec![
            (Some(Name::fresh("i")), int()),
            (Some(Name::fresh("j")), int()),
        ];
        assert_eq!(
            Type::dep_tuple_in(solver, components),
            Type::Tuple(vec![int(), int()])
        );
    }

    /// A reference to a function around the tuple from component `𝑘` adds `𝑘`: the
    /// components before it are crossings too.
    #[test]
    fn a_reference_out_of_the_tuple_crosses_the_components_before_it() {
        let solver = &mut Solver::new();
        let x = Name::fresh("x");
        let tuple = Type::DepTuple(vec![
            (Some(Name::fresh("i")), int()),
            (None, refined(TypedExpr::var(x.clone()))),
        ]);
        let Type::DepTuple(closed) = close_pi_binder(solver, &x, &tuple, Ids::Fresh) else {
            panic!("closing preserves the tuple");
        };
        assert!(is_pi_bound(predicate_of(&closed[1].1), 1));
    }

    /// A projection's type is the component opened at the earlier components' projections,
    /// outermost first: `p.2` reads `(p.0, p.1)`.
    #[test]
    fn a_projection_opens_the_earlier_components_at_the_tuple() {
        let solver = &mut Solver::new();
        let (_, _, components) = telescope();
        let tuple = Type::dep_tuple_in(solver, components);
        let p = Name::fresh("p");
        let project = |j: usize, ty: &Type| {
            TypedExpr::apply(
                TypedExpr::var(p.clone()).with_ty(tuple.clone()),
                TypedExpr::proj_index(j).with_ty(Type::fun(tuple.clone(), ty.clone())),
            )
            .with_ty(ty.clone())
        };
        let last = tuple
            .component_type_in(solver, 2, project)
            .expect("three components");
        let TypedExprNode::Tuple(both) = &predicate_of(&last).node else {
            panic!("the last component's predicate is the pair it was built with");
        };
        for (k, read) in both.iter().enumerate() {
            let TypedExprNode::Apply { argument, function } = &read.node else {
                panic!("component {k} reads a projection, got {read:?}");
            };
            assert!(matches!(&argument.node, TypedExprNode::Var(n) if n == &p));
            assert!(
                matches!(function.node, TypedExprNode::Proj(crate::ccl::ProjKey::Index(j)) if j == k)
            );
        }
    }

    /// Each component renders inside the binders of the components before it, so a
    /// reference prints as the binder's name.
    #[test]
    fn a_dependent_tuple_renders_its_binders() {
        let solver = &mut Solver::new();
        let (_, _, components) = telescope();
        assert_eq!(
            Type::dep_tuple_in(solver, components).to_string(),
            "(i : Int) × (j : {Int | i}) × {Int | (i, j)}",
        );
    }

    /// A substitution whose terms read `__elem`, reaching an occurrence of its binder inside
    /// a nested refinement, reads the enclosing element there one refinement out rather than
    /// capture the nested one.
    #[test]
    fn a_substitution_reading_the_element_does_not_capture() {
        let solver = &mut Solver::new();
        let x = Name::fresh("x");
        let lifted = TypedExpr::apply(TypedExpr::var(Name::elem()), TypedExpr::proj_index(0));
        let ty =
            Subst::discharge(x.clone(), lifted).apply_type_in(solver, &refined(TypedExpr::var(x)));
        assert_eq!(
            crate::ccl::symbolic::symbolic(predicate_of(&ty)),
            "__elem^1.0"
        );
    }

    #[test]
    fn discharging_an_enclosing_element_preserves_a_refinements_own_element() {
        let ty = refined(equals(
            TypedExpr::var(Name::elem()),
            TypedExpr::var(Name::elem_at(1)),
        ));
        let out = Subst::discharge(Name::elem(), TypedExpr::lit(Lit::int(7))).apply_type(&ty);
        assert_eq!(
            crate::ccl::symbolic::symbolic(predicate_of(&out)),
            "__elem == 7"
        );
    }

    #[test]
    fn a_discharge_can_introduce_the_destination_element() {
        let ty = refined(equals(
            TypedExpr::var(Name::elem()),
            TypedExpr::var(Name::elem_at(1)),
        ));
        let at = TypedExpr::apply(TypedExpr::var(Name::elem()), TypedExpr::proj_index(1));
        let out = Subst::discharge(Name::elem(), at).apply_type(&ty);
        assert_eq!(
            crate::ccl::symbolic::symbolic(predicate_of(&out)),
            "__elem == __elem^1.1"
        );
    }

    #[test]
    fn simultaneous_discharges_can_introduce_another_source_name() {
        let x = Name::fresh("x");
        let y = Name::fresh("y");
        let ty = refined(TypedExpr::tuple(vec![
            TypedExpr::var(&x),
            TypedExpr::var(&y),
        ]));
        let subst = Subst::discharging(
            &HashMap::from([
                (x, TypedExpr::var(&y)),
                (y.clone(), TypedExpr::lit(Lit::int(7))),
            ]),
            Ids::Fresh,
        );
        let out = subst.apply_type(&ty);
        assert_eq!(
            *predicate_of(&out),
            TypedExpr::tuple(vec![TypedExpr::var(y), TypedExpr::lit(Lit::int(7))]),
        );
    }

    fn equals(l: TypedExpr, r: TypedExpr) -> TypedExpr {
        TypedExpr::binop(
            l,
            crate::ccl::BinOpKind::Compare(crate::ccl::CompareKind::Equals),
            r,
        )
    }

    /// Opening `(k : Int) ⇒ {Int | __elem ▷ f == #0}` at `__elem.0` places the argument inside
    /// the codomain's refinement, where it reads the enclosing element one refinement out.
    #[test]
    fn opening_a_function_shifts_an_argument_placed_under_a_refinement() {
        let solver = &mut Solver::new();
        let k = Name::fresh("k");
        let f = Name::fresh("f");
        let cod = refined(equals(
            TypedExpr::apply(TypedExpr::var(Name::elem()), TypedExpr::var(f)),
            TypedExpr::var(k.clone()),
        ));
        let closed = close_pi_binder(solver, &k, &cod, Ids::Fresh);
        assert!(
            matches!(&predicate_of(&closed).node, TypedExprNode::BinOp { right, .. }
                if is_pi_bound(right, 0)),
            "closing reads `k` by index: {closed}"
        );
        let at = TypedExpr::apply(TypedExpr::var(Name::elem()), TypedExpr::proj_index(0));
        let opened = open_pi_binder(
            &Mapping::Discharge(Rc::new(at)),
            &int(),
            &closed,
            Ids::Fresh,
        );
        assert_eq!(
            crate::ccl::symbolic::symbolic(predicate_of(&opened)),
            "__elem ▷ f == __elem^1.0"
        );
    }

    #[test]
    fn opening_a_component_shifts_its_term_and_type_once() {
        let a = Name::fresh("a");
        let b = Name::fresh("b");
        let component = refined(equals(
            TypedExpr::var(Name::elem()),
            TypedExpr::var(a.clone()).with_ty(int()),
        ));
        let domain = Type::dep_tuple(vec![
            (Some(a.clone()), int()),
            (Some(b.clone()), component.clone()),
        ]);
        let function = Type::fun_binding(
            FunBinder::Parameters(vec![Some(a), Some(b.clone())]),
            domain.clone(),
            refined(equals(
                TypedExpr::var(Name::elem()),
                TypedExpr::var(b).with_ty(component),
            )),
            crate::ccl::FunKind::Compute,
        );
        let argument = TypedExpr::var(Name::elem()).with_ty(domain);
        let result = crate::ccl::ccl_utils::applied_type(&function, &argument);
        let TypedExprNode::BinOp { right: read, .. } = &predicate_of(&result).node else {
            panic!("the result equates its element to the second component");
        };
        let TypedExprNode::Apply { argument, .. } = &read.node else {
            panic!("the second component is projected from the argument");
        };
        assert!(matches!(&argument.node, TypedExprNode::Var(n) if *n == Name::elem_at(1)));
        let TypedExprNode::BinOp { right: earlier, .. } = &predicate_of(&read.ty).node else {
            panic!("the second component's type equates its element to the first");
        };
        let TypedExprNode::Apply { argument, .. } = &earlier.node else {
            panic!("the first component is projected from the argument");
        };
        assert!(matches!(&argument.node, TypedExprNode::Var(n) if *n == Name::elem_at(2)));
    }

    #[test]
    fn opening_a_component_keys_its_memo_by_the_input_type() {
        let solver = &mut Solver::new();
        let a = Name::fresh("a");
        let b = Name::fresh("b");
        let at = Name::fresh("input");
        let codomain = close_at_binder(
            solver,
            &FunBinder::Parameters(vec![Some(a.clone()), Some(b)]),
            &refined(equals(
                TypedExpr::var(Name::elem()).with_ty(int()),
                TypedExpr::var(a).with_ty(int()),
            )),
            Ids::Fresh,
        );
        let first = Type::tuple(vec![int(), Type::Base(BaseType::Bool)]);
        let second = Type::tuple(vec![int(), Type::Base(BaseType::String)]);
        let (one, two) = with_conversion_memo(|| {
            (
                open_at_binder(&FunBinder::Whole(at.clone()), &first, &codomain, Ids::Fresh),
                open_at_binder(&FunBinder::Whole(at), &second, &codomain, Ids::Fresh),
            )
        });
        let projection_domain = |ty: &Type| {
            let TypedExprNode::BinOp { right, .. } = &predicate_of(ty).node else {
                panic!("the predicate compares the element with the first component");
            };
            let TypedExprNode::Apply { function, .. } = &right.node else {
                panic!("the component is projected from the input");
            };
            function.ty.domain().expect("a projection is a function")
        };
        assert_eq!(projection_domain(&one), first);
        assert_eq!(projection_domain(&two), second);
    }

    /// A free-variable walk leaving a refinement binds its element and lowers each other
    /// element index by one.
    #[test]
    fn leaving_a_refinement_lowers_an_element_index() {
        let ty = refined(equals(
            TypedExpr::var(Name::elem()),
            TypedExpr::var(Name::elem_at(2)),
        ));
        assert_eq!(type_free_vars(&ty), BTreeSet::from([Name::elem_at(1)]));
    }

    /// Counting an element reference in a type counts it one index further out inside each
    /// refinement: a predicate's own `__elem` is not the type's, and its `__elem^1` is.
    #[test]
    fn counting_an_element_in_a_type_enters_its_refinements() {
        let reads_enclosing = refined(equals(
            TypedExpr::var(Name::elem()),
            TypedExpr::var(Name::elem_at(1)),
        ));
        let reads_own = refined(equals(
            TypedExpr::var(Name::elem()),
            TypedExpr::lit(Lit::int(0)),
        ));
        assert!(is_free_in_type(&Name::elem(), &reads_enclosing));
        assert!(!is_free_in_type(&Name::elem(), &reads_own));
    }

    /// Shifting a term moves the element references it reads free, its types' included, and
    /// leaves a refinement's own element alone.
    #[test]
    fn shifting_moves_free_element_references_alone() {
        let solver = &mut Solver::new();
        let read = shift_elems(
            solver,
            &TypedExpr::var(Name::elem_at(1)).with_ty(int()),
            2,
            Ids::Fresh,
        );
        assert!(matches!(&read.node, TypedExprNode::Var(n) if *n == Name::elem_at(3)));
        let ty = refined(equals(
            TypedExpr::var(Name::elem()),
            TypedExpr::var(Name::elem_at(1)),
        ));
        let typed = shift_elems(
            solver,
            &TypedExpr::var(Name::fresh("x")).with_ty(ty),
            2,
            Ids::Fresh,
        );
        assert_eq!(
            crate::ccl::symbolic::symbolic(predicate_of(&typed.ty)),
            "__elem == __elem^3"
        );
    }

    #[rstest::rstest]
    #[case::rename(true)]
    #[case::discharge(false)]
    fn substitution_carries_an_external_index_past_a_type_binder(#[case] rename: bool) {
        use crate::ccl::capabilities::{Capabilities, CapabilitySet, Effect};
        use crate::ccl::place::{EvaluatedKey, Footprint, FootprintStep};
        let solver = &mut Solver::new();
        let free = Name::fresh("free");
        let outer = Name::fresh("outer");
        let external = Name::pi_bound(0, &outer);
        let mut set = CapabilitySet::default();
        set.causes.insert(Effect::WriteCell(Footprint {
            root: Name::fresh("cell"),
            path: vec![FootprintStep::Index(Some(EvaluatedKey::Value(
                free.clone(),
            )))],
        }));
        let original = Type::fun(int(), refined(TypedExpr::var(free.clone()).with_ty(int())))
            .with_capabilities(Capabilities::known(set));
        let substitution = if rename {
            Subst::rename(free, external)
        } else {
            Subst::discharge(free, TypedExpr::var(external).with_ty(int()))
        };

        let assert_reaches_outer = |ty: &Type| {
            let Type::Fun {
                codomain,
                capabilities,
                ..
            } = ty
            else {
                panic!("expected a function type, got {ty}")
            };
            assert!(is_pi_bound(predicate_of(codomain), 1));
            assert!(capabilities.names(&Name::pi_bound(1, &outer)));
        };
        let moved = substitution.apply_type_in(solver, &original);
        assert_reaches_outer(&moved);
        let mut rewritten = TypedExpr::var(Name::fresh("value")).with_ty(original);
        substitution.rewrite_expr_in(solver, &mut rewritten);
        assert_reaches_outer(&rewritten.ty);
    }

    #[test]
    fn weakening_moves_enclosing_binders_and_preserves_interior_binders() {
        let solver = &mut Solver::new();
        let outer = Name::fresh("outer");
        let inner = Name::fresh("inner");
        let body = refined(equals(
            TypedExpr::var(outer.clone()),
            TypedExpr::var(inner.clone()),
        ));
        let nested = Type::pi(inner, int(), body);
        let closed = close_pi_binder(solver, &outer, &nested, Ids::Fresh);
        let weakened = weaken_pi_binders(solver, &closed, 2);
        let opened = open_pi_binder_at(
            solver,
            &Mapping::Rename(outer),
            &int(),
            &weakened,
            2,
            Ids::Fresh,
        );
        assert_eq!(opened, nested);
        let lowered = tuple_of_components(
            solver,
            vec![(None, int()), (None, int()), (None, weakened.into_owned())],
            Ids::Fresh,
        );
        assert_eq!(lowered[2], closed);
    }

    /// The same substitution passes a nested refinement that does not read its binder: an
    /// entry with no spelling there acts on nothing there.
    #[test]
    fn a_substitution_reading_the_element_passes_a_refinement_it_does_not_act_on() {
        let solver = &mut Solver::new();
        let x = Name::fresh("x");
        let y = Name::fresh("y");
        let lifted = TypedExpr::apply(TypedExpr::var(Name::elem()), TypedExpr::proj_index(0));
        let ty = refined(TypedExpr::var(y));
        assert_eq!(Subst::discharge(x, lifted).apply_type_in(solver, &ty), ty);
    }

    /// Two α-variant codomains close to structurally identical types — the
    /// property the solver's identity sites key on.
    #[test]
    fn closing_is_alpha_canonical() {
        let solver = &mut Solver::new();
        let shape = |solver: &mut Solver, binder: &Name| {
            Type::pi_in(
                solver,
                Name::fresh("i"),
                refined(TypedExpr::var(binder.clone())),
                int(),
            )
        };
        let k = Name::fresh("k");
        let y = Name::fresh("y");
        // The `Fun` name slots (the closed binder is gone, but each shape's
        // *inner* binder is its own fresh mint) are display metadata the
        // identity sites strip; the refinements themselves are index-canonical.
        assert_eq!(
            {
                let found_shape = shape(solver, &k);
                close_pi_binder(solver, &k, &found_shape, Ids::Fresh)
            }
            .without_pi_names(),
            {
                let found_shape = shape(solver, &y);
                close_pi_binder(solver, &y, &found_shape, Ids::Fresh)
            }
            .without_pi_names()
        );
    }

    /// Distinct enclosing binders stay distinct: closing one binder leaves
    /// the other's references as free names.
    #[test]
    fn closing_leaves_other_free_names_alone() {
        let solver = &mut Solver::new();
        let k = Name::fresh("k");
        let other = Name::fresh("outer");
        let ty = refined(TypedExpr::var(other.clone()));
        assert_eq!(close_pi_binder(solver, &k, &ty, Ids::Fresh), ty);
        assert!(type_free_vars(&close_pi_binder(solver, &k, &ty, Ids::Fresh)).contains(&other));
    }

    /// Opening at a name inverts closing (descent under the binder), and
    /// opening at a term is the application reading (β).
    #[test]
    fn opening_inverts_closing() {
        let solver = &mut Solver::new();
        let k = Name::fresh("k");
        let inner = Type::pi_in(
            solver,
            Name::fresh("i"),
            refined(TypedExpr::var(k.clone())),
            refined(TypedExpr::var(k.clone())),
        );
        let closed = close_pi_binder(solver, &k, &inner, Ids::Fresh);
        assert_eq!(
            open_pi_binder_in(
                solver,
                &Mapping::Rename(k.clone()),
                &int(),
                &closed,
                Ids::Fresh
            ),
            inner
        );

        let applied = open_pi_binder_in(
            solver,
            &Mapping::Discharge(Rc::new(TypedExpr::lit(Lit::int(5)))),
            &int(),
            &closed,
            Ids::Fresh,
        );
        let Type::Fun { domain, .. } = &applied else {
            panic!("opening preserves the function");
        };
        assert_eq!(
            predicate_of(domain).node,
            TypedExprNode::Lit(Lit::int(5)),
            "β replaces the reference with the argument term",
        );
    }

    /// Closing composes bottom-up: the inner construction's indices are
    /// strictly closer than the function the outer construction creates, so the
    /// outer close leaves them alone.
    #[test]
    fn nested_constructions_compose() {
        let solver = &mut Solver::new();
        let k = Name::fresh("k");
        let i = Name::fresh("i");
        // Construction closes the codomain being wrapped: close `i`'s
        // references, then build the function around the result…
        let inner_closed = {
            let inner =
                close_pi_binder(solver, &i, &refined(TypedExpr::var(i.clone())), Ids::Fresh);
            Type::pi_in(solver, i.clone(), int(), inner)
        };
        // …then put a `k` reference beside the finished inner function and run
        // the outer construction's close over that codomain.
        let cod = Type::Tuple(vec![inner_closed, refined(TypedExpr::var(k.clone()))]);
        let closed = close_pi_binder(solver, &k, &cod, Ids::Fresh);
        let Type::Tuple(ts) = &closed else {
            panic!("closing preserves the tuple");
        };
        let Type::Fun { codomain, .. } = &ts[0] else {
            panic!("closing preserves the function");
        };
        assert!(
            is_pi_bound(predicate_of(codomain), 0),
            "the inner function's own index is untouched by the outer close",
        );
        assert!(is_pi_bound(predicate_of(&ts[1]), 0));
    }

    /// A conversion a **memo hit** applies counts as a rewrite, so an enclosing
    /// predicate whose only converted reference sits in a nested refinement keeps the
    /// converted clone rather than its original term.
    ///
    /// Both physical orders are built: which of walking and hitting a sibling's memo
    /// entry converts the nested occurrence depends on which member the set holds
    /// first, and the converted type must not.
    #[test]
    fn a_nested_conversion_applied_from_the_memo_is_kept() {
        let solver = &mut Solver::new();
        for reversed in [false, true] {
            let k = Name::fresh("k");
            let shared = HeldTerm::new(TypedExpr::var(k.clone()));
            // A predicate that reaches the binder only through a nested refinement in
            // one of its type slots, sharing the sibling's predicate term.
            let nested = TypedExpr::lit(Lit::int(1))
                .with_ty(Type::refined_one(int(), Refinement::sharing(&shared)));
            let members = [
                Refinement::sharing(&shared),
                Refinement::born(HeldTerm::new(nested)),
            ];
            let mut ordered = members;
            if reversed {
                ordered.reverse();
            }
            let mut set = RefinementSet::new();
            for r in ordered {
                set.insert(r);
            }

            let closed = close_pi_binder(solver, &k, &Type::refined(int(), set), Ids::Fresh);
            let enclosing = closed
                .refinements()
                .iter()
                .find(|r| matches!(r.predicate.node, TypedExprNode::Lit(_)))
                .expect("the enclosing predicate survives the close");
            assert!(
                is_pi_bound(predicate_of(&enclosing.predicate.ty), 0),
                "reversed={reversed}: the nested reference is closed",
            );
        }
    }

    /// Occurrences sharing one predicate `Rc` leave sharing one `Rc`, and a
    /// predicate the conversion does not touch keeps its original `Rc`.
    #[test]
    fn closing_preserves_predicate_sharing() {
        let solver = &mut Solver::new();
        let k = Name::fresh("k");
        let shared = HeldTerm::new(TypedExpr::var(k.clone()));
        let untouched = HeldTerm::new(TypedExpr::lit(Lit::int(1)));
        let slot = |r: &Rc<HeldTerm>| Type::refined_one(int(), Refinement::sharing(r));
        let ty = Type::Tuple(vec![slot(&shared), slot(&shared), slot(&untouched)]);
        let closed = close_pi_binder(solver, &k, &ty, Ids::Fresh);
        let Type::Tuple(ts) = &closed else {
            panic!("closing preserves the tuple");
        };
        let pred_rc = |t: &Type| {
            let Type::Refinement(_, refinements) = t else {
                panic!("expected refinement");
            };
            Rc::clone(&refinements.sole().expect("one refinement").predicate)
        };
        assert!(
            Rc::ptr_eq(&pred_rc(&ts[0]), &pred_rc(&ts[1])),
            "rewritten occurrences re-share one term",
        );
        assert!(!Rc::ptr_eq(&pred_rc(&ts[0]), &shared));
        assert!(
            Rc::ptr_eq(&pred_rc(&ts[2]), &untouched),
            "an untouched predicate keeps its original Rc",
        );
    }

    /// A term binder inside a predicate shadows the function being closed: the
    /// references it binds stay names, because they are its and not the
    /// function's. Uniquification keeps the two spellings apart in a compiled
    /// program, so this is what makes closing correct without depending on
    /// that convention (`src/ccl/design/type-inference.md`, "Interior term
    /// binders stay named, and compare by position").
    #[test]
    fn closing_stops_at_a_shadowing_term_binder() {
        let solver = &mut Solver::new();
        let k = Name::fresh("k");
        // {Int | (λ k → k) …} — the body's `k` is the lambda's parameter.
        let shadowing = refined(TypedExpr::lambda(
            k.clone(),
            Occurrence::mint(),
            int(),
            TypedExpr::var(k.clone()),
        ));
        assert_eq!(
            close_pi_binder(solver, &k, &shadowing, Ids::Fresh),
            shadowing
        );
        // The function's own reference beside it still closes, so the shadow is
        // scoped to the lambda rather than disabling the walk.
        let both = Type::Tuple(vec![shadowing, refined(TypedExpr::var(k.clone()))]);
        let Type::Tuple(ts) = close_pi_binder(solver, &k, &both, Ids::Fresh) else {
            panic!("closing preserves the tuple");
        };
        assert!(is_pi_bound(predicate_of(&ts[1]), 0));
    }

    /// The dependence test answers per position, not per predicate: one shared
    /// predicate reached at two depths is two questions, and the deeper
    /// position's answer must not settle the shallower one's. Reaching the
    /// non-referencing position first is what exposes a predicate-keyed guard.
    #[test]
    fn the_dependence_test_is_per_position_not_per_predicate() {
        let shared = HeldTerm::new(TypedExpr::var(Name::pi_bound_bare(0)));
        let slot = || Type::Refinement(Box::new(int()), Refinement::sharing(&shared).into());
        // Under a function the index is one crossing short of the enclosing
        // one, so that position does not reference it; beside the function it
        // does.
        let under = Type::fun(int(), slot());
        assert!(!references_enclosing_function(&under));
        assert!(references_enclosing_function(&Type::Tuple(vec![
            under,
            slot()
        ])));
    }

    #[test]
    fn ordering_keys_can_read_the_enclosing_function() {
        use crate::ccl::capabilities::{Capabilities, CapabilitySet, ClauseParam, Requirement};
        use crate::ccl::place::EvaluatedKey;
        use crate::ccl::ty::TypeParam;

        let inner = |index| {
            let mut effect = ClauseParam::whole(TypeParam::declared("E"), true);
            effect.arguments = vec![Some(EvaluatedKey::Value(Name::pi_bound_bare(index)))];
            let effects = Capabilities::known(CapabilitySet {
                params: [effect].into_iter().collect(),
                ..CapabilitySet::default()
            });
            let positions = Type::Family {
                binders: vec![(Some(Name::fresh("key")), int())],
                body: Box::new(int()),
            };
            let order = Requirement::written_orderable_if_required_by(positions, effects);
            Type::Fun {
                binder: FunBinder::Whole(Name::fresh("inner")),
                fun_kind: crate::ccl::FunKind::Compute,
                domain: Box::new(int()),
                codomain: Box::new(int()),
                capabilities: Capabilities::known(CapabilitySet {
                    requires: [order].into_iter().collect(),
                    ..CapabilitySet::default()
                }),
            }
        };
        assert!(!references_enclosing_function(&inner(0)));
        assert!(!references_enclosing_function(&inner(1)));
        assert!(references_enclosing_function(&inner(2)));

        let argument = TypedExpr::lit(Lit::int(3));
        for (index, expected) in [
            (0, EvaluatedKey::Value(Name::pi_bound_bare(0))),
            (1, EvaluatedKey::Literal(Lit::int(3))),
        ] {
            let Type::Fun { capabilities, .. } = inner(index) else {
                unreachable!();
            };
            let at_call = capabilities.at_argument(&argument);
            let set = at_call.known_set().unwrap();
            let effect = set
                .requires
                .first()
                .unwrap()
                .ordering()
                .unwrap()
                .capabilities
                .known_set()
                .unwrap()
                .params
                .first()
                .unwrap();
            assert_eq!(effect.arguments, [Some(expected)]);
        }
    }

    /// A substitution that keeps ids keeps them for a tuple component it discharges, as for a
    /// binder read whole.
    #[test]
    fn a_kept_substitution_keeps_a_discharged_component_s_id() {
        let k = Name::fresh("k");
        let seven = TypedExpr::lit(Lit::int(7));
        let seven_id = seven.node_id();
        let pair = TypedExpr::tuple(vec![seven, TypedExpr::lit(Lit::int(8))]);
        let pair_id = pair.node_id();
        let subst = Subst::discharge(k.clone(), pair).copying(Ids::Kept);

        // `k` reads the pair, and `k.0` its first component.
        let whole = TypedExpr::var(k.clone());
        let first = TypedExpr::apply(TypedExpr::var(k), TypedExpr::proj_index(0));
        assert_eq!(subst.apply_expr(&whole).node_id(), pair_id);
        assert_eq!(subst.apply_expr(&first).node_id(), seven_id);
    }

    /// A substitution that keeps ids keeps a binder-introducing node's id, as it keeps every
    /// other node's, and a fresh one gives it a new id.
    #[test]
    fn a_kept_substitution_keeps_a_binder_node_s_id() {
        let k = Name::fresh("k");
        let lambda = TypedExpr::lambda(
            Name::fresh("x"),
            Occurrence::mint(),
            int(),
            TypedExpr::var(k.clone()),
        );
        let lambda_id = lambda.node_id();
        let seven = Rc::new(TypedExpr::lit(Lit::int(7)));
        let kept = Subst::discharge(k.clone(), Rc::clone(&seven)).copying(Ids::Kept);
        let fresh = Subst::discharge(k, seven).copying(Ids::Fresh);
        assert_eq!(kept.apply_expr(&lambda).node_id(), lambda_id);
        assert_ne!(fresh.apply_expr(&lambda).node_id(), lambda_id);
    }

    /// Two substitutions compose only when they copy terms alike: the composite carries one
    /// `Ids`.
    #[test]
    #[should_panic(expected = "a composition of substitutions that copy terms differently")]
    fn substitutions_that_copy_differently_do_not_compose() {
        let (x, y, z) = (Name::fresh("x"), Name::fresh("y"), Name::fresh("z"));
        let kept = Subst::rename(x, y.clone()).copying(Ids::Kept);
        let fresh = Subst::rename(y, z).copying(Ids::Fresh);
        Subst::then(&mut Solver::new(), &kept, &fresh);
    }

    /// The conversion memo keys on what a conversion does with ids: opening one codomain at one
    /// binder with `Ids::Kept` and then with `Ids::Fresh` copies the predicate at fresh ids the
    /// second time.
    #[test]
    fn the_conversion_memo_keeps_kept_and_fresh_openings_apart() {
        let k = Name::fresh("k");
        let cod = refined(equals(
            TypedExpr::var(Name::elem()),
            TypedExpr::var(k.clone()),
        ));
        let closed = close_pi_binder(&mut Solver::new(), &k, &cod, Ids::Fresh);
        let root = predicate_of(&closed).node_id();
        let target = Mapping::Rename(Name::fresh("y"));
        let (kept, fresh) = with_conversion_memo(|| {
            (
                open_pi_binder(&target, &int(), &closed, Ids::Kept),
                open_pi_binder(&target, &int(), &closed, Ids::Fresh),
            )
        });
        assert_eq!(predicate_of(&kept).node_id(), root);
        assert_ne!(predicate_of(&fresh).node_id(), root);
    }
}
