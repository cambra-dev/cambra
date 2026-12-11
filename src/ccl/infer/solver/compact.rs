//! Bound-graph flattening: `compact_type` walks a [`Type`] and produces a
//! [`CompactGraph`] — a per-position bag of contributions (variables, atoms,
//! a record/variant shape, a function shape, and a refinement set)
//! ready for simplification and coalescing.
//!
//! [`CompactType`] / [`CompactGraph`] are the shared currency consumed by the
//! sibling [`mod@super::simplify_type`] and [`super::coalesce`] modules.

use crate::ccl::infer::solver::Solver;
use crate::ccl::infer::solver::component_walk::{ComponentWalk, Exit};
use crate::ccl::nominal::{DeclMap, NominalDecl, Variance};
use crate::ccl::ty::HeldTerm;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt;
use std::rc::Rc;

use crate::ccl::subst::{JoinSite, RefinementScope, Subst};

use crate::ccl::{
    BaseType, HistoryKind, InferVarId, Name, Openness, RefinementSet, Type, fresh_infer_var_id,
};

use crate::ccl::FunBinder;
pub use crate::ccl::ty::KindPin;
use crate::ccl::{Duplicate, FieldKey};

// ---------------------------------------------------------------------------
// CompactType + compact_type: bound-graph flattening
// ---------------------------------------------------------------------------
//
// `compact_type` walks a `Type` and produces a `CompactType` per
// position, transitively expanding variable bounds at the appropriate
// polarity and merging structurally (records by union/intersection of
// fields, functions by polar recursion).
//
// `simplify_type` — the polar co-occurrence analyzer that merges
// redundant variables — is implemented and wired between `compact_type`
// and `coalesce_compact`. The one stubbed path is recursive-variable
// merging (guarded by `rec_vars.contains_key`), which only fires when
// recursive types are present; it is deferred until those are supported.

/// "Atomic" leaf-shaped types other than functions and records.
///
/// CompactType bundles all of these into a single set per position;
/// merging two CompactTypes unions their atom sets, which is the
/// correct behavior at both polarities (atomic types are nominal —
/// `Int` and `String` either match or don't, no field-level subtyping).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AtomKey {
    /// Primitive (Int, UInt, String, Bool, Unit).
    Prim(BaseType),
    /// Finite index range `0..n`.
    UIntRange(u64),
    /// Externally-registered data source.
    Source(crate::ccl::SourceName),
    /// A realm's commit domain, `Txn(R)`: one atom per realm, matching only itself.
    Txn(ClosedAtom),
    /// A reference to the nearest enclosing sum's witness — [`Type::WitnessRef`],
    /// which is nullary and anonymous.
    ///
    /// It is an atom because it is a *bound* nullary type: it stands for one candidate
    /// without saying which, so it matches only itself, and the union-merge atoms get is
    /// the right law (a witness meeting a concrete type is two atoms at one position —
    /// the same collision `Int` meeting `String` is). Putting it in the body rather than
    /// factoring it out is what makes a sum's body an ordinary [`CompactType`], and
    /// hence what makes `𝐵 ⊓ 𝑇` an ordinary merge.
    ///
    /// Carries the **binder**, whose kind can reach a `RefCell` — an undecided candidate is
    /// an ordinary inference variable, whose bounds are a cell — hence
    /// the `mutable_key_type` allows on the sets these atoms key. Ordering and equality
    /// read the binder id alone (`impl Ord for Witness`), which no write touches, so a
    /// key's position in a set is fixed at insertion.
    Witness(crate::ccl::ty::WitnessId),
    /// a nominal feed-channel domain (rigid until
    /// channelize substitutes it).
    ChanDom(Name, crate::ccl::ChanLevel),
    /// A type parameter, opaque in the definition that declares it, so it matches
    /// only itself: two distinct parameters at one position collide as `Int` and
    /// `String` do (`src/ccl/design/type-parameters.md`, "Subtyping with a type
    /// parameter").
    Param(Rc<crate::ccl::ty::TypeParam>),
    /// A witness projected through a sum's value ([`Type::CollectionProjection`]), which
    /// matches only a projection equal to it: one witness, named the same way.
    Projection(ClosedAtom),
    /// A family applied to terms ([`Type::FamilyApp`]): a generalized one, or an opened family
    /// parameter inside the definition it is opened for. It matches only an application equal
    /// to it: one family, at the same values.
    Family(ClosedAtom),
}

/// A type held whole as an [`AtomKey`]. It holds no inference variable, so the solver has nothing
/// to relate inside it. It matches only a type equal to it up to binder names, which
/// [`Type::without_pi_names`] strips (references are indices, so nothing else names a binder).
///
/// A held term reading a definition a compaction holds ([`CompactLets`]) is the term with the
/// definition discharged: the atom hashes and compares it through the definitions it reads
/// ([`crate::ccl::ty::TermHasher`], [`crate::ccl::ty::type_eq_reading`]), so a projection
/// reaching a position with a definition discharged is the same atom. The hash is the
/// held terms' own, with type slots skipped. Two unequal atoms sharing a hash are told apart by
/// `rank`, the order in which the run's solver first met each ([`rank_among_equal_hashes`]).
/// Ranks are the solver's, so only atoms one solver made are compared.
#[derive(Debug, Clone)]
pub struct ClosedAtom {
    hash: u64,
    rank: usize,
    ty: Rc<Type>,
    solver: crate::ccl::infer::solver::state::SolverId,
}

/// The definitions an atom's held terms read ([`LetRead`]).
pub(crate) type AtomReads = Rc<[crate::ccl::ty::LetReadDefinition]>;

impl ClosedAtom {
    /// The type the atom holds.
    pub fn ty(&self) -> &Type {
        &self.ty
    }

    fn new(solver: &mut Solver, ty: &Type) -> Self {
        Self::held(solver, ty, &[])
    }

    /// The atom holding `ty`, whose held terms read the definitions `reads`.
    fn held(solver: &mut Solver, ty: &Type, reads: &[LetRead]) -> Self {
        debug_assert!(
            !crate::ccl::subst::type_contains_infer(ty),
            "a closed atom holds no inference variable, so the solver holds it whole: {ty}"
        );
        let mut definitions: Vec<_> = reads
            .iter()
            .map(|r| (r.name.clone(), Rc::clone(&r.definition), r.past))
            .collect();
        // Read the same value inside a transparent let as on a bound
        // that crossed its scope. Explicit type lets take precedence.
        if let Type::CollectionProjection(p) = ty
            && !solver.lexical_definitions.is_empty()
        {
            use crate::ccl::free_names::{VALUE_READS, names};
            let lexical = super::held::read_definitions(
                names(&p.term, VALUE_READS),
                VALUE_READS,
                |name| {
                    reads
                        .iter()
                        .find(|r| r.name == *name)
                        .map(|r| Rc::clone(&r.definition))
                },
                |name| solver.source_definition(name).cloned(),
            );
            definitions.extend(lexical.into_iter().map(|(name, term)| (name, term, 0)));
        }
        let unnamed = ty.without_pi_names();
        let hash = {
            use std::hash::{Hash, Hasher};
            let mut terms = crate::ccl::ty::TermHasher::reading(definitions.iter().cloned());
            let mut state = std::collections::hash_map::DefaultHasher::new();
            match &unnamed {
                Type::CollectionProjection(p) => {
                    0u8.hash(&mut state);
                    p.part.hash(&mut state);
                    state.write_u64(terms.held_term(&p.term));
                }
                Type::FamilyApp(f) => {
                    1u8.hash(&mut state);
                    f.param.hash(&mut state);
                    for a in &f.args {
                        state.write_u64(terms.term(&a.term));
                    }
                }
                Type::Txn(realm) => {
                    2u8.hash(&mut state);
                    realm.hash(&mut state);
                }
                other => unreachable!("unexpected closed atom: {other}"),
            }
            state.finish()
        };
        ClosedAtom {
            hash,
            rank: rank_among_equal_hashes(solver, hash, unnamed, definitions.into()),
            ty: Rc::new(ty.clone()),
            solver: solver.id(),
        }
    }

    /// The pair the atom compares by. Ranks from two solvers do not compare.
    fn identity(&self, other: &Self) -> ((u64, usize), (u64, usize)) {
        debug_assert_eq!(
            self.solver, other.solver,
            "closed atoms ranked by two solvers compared: {} and {}",
            self.ty, other.ty
        );
        ((self.hash, self.rank), (other.hash, other.rank))
    }
}

/// Where `unnamed`, reading `reads`, stands among the distinct atoms `solver` has met with
/// `hash`: the same for every atom equal to it, and different for every other. A hash almost
/// always has one, so this decides only between two unequal atoms whose hashes collide.
fn rank_among_equal_hashes(
    solver: &mut Solver,
    hash: u64,
    unnamed: Type,
    reads: AtomReads,
) -> usize {
    // Two atoms reading one run's type `let` definitions under the same names read them alike
    // ([`TypeLetNames`]), so equal spellings are equal atoms.
    let same_reads = |r: &AtomReads| {
        r.len() == reads.len()
            && r.iter()
                .zip(reads.iter())
                .all(|(x, y)| x.0 == y.0 && Rc::ptr_eq(&x.1, &y.1) && x.2 == y.2)
    };
    let equal = |(t, r): &(Type, AtomReads)| {
        (same_reads(r) && *t == unnamed) || crate::ccl::ty::type_eq_reading(t, r, &unnamed, &reads)
    };
    let bucket = solver.closed_atoms.entry(hash).or_default();
    match bucket.iter().position(equal) {
        Some(rank) => rank,
        None => {
            bucket.push((unnamed, reads));
            bucket.len() - 1
        }
    }
}

impl PartialEq for ClosedAtom {
    fn eq(&self, other: &Self) -> bool {
        let (a, b) = self.identity(other);
        a == b
    }
}
impl Eq for ClosedAtom {}
impl PartialOrd for ClosedAtom {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for ClosedAtom {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        let (a, b) = self.identity(other);
        a.cmp(&b)
    }
}
impl std::hash::Hash for ClosedAtom {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.hash.hash(state)
    }
}

impl AtomKey {
    /// The atom `ty` contributes, or `None` for a non-atomic type. Shared with
    /// the sibling specialization-key walk, which classifies leaves the same way
    /// (see `src/ccl/infer/solver/spec_key.rs`).
    pub(super) fn from_type(solver: &mut Solver, ty: &Type) -> Option<AtomKey> {
        match ty {
            Type::Base(b) => Some(AtomKey::Prim(b.clone())),
            Type::UIntRange(n) => Some(AtomKey::UIntRange(*n)),
            Type::DataSource(n) => Some(AtomKey::Source(n.clone())),
            Type::Txn(_) => Some(AtomKey::Txn(ClosedAtom::new(solver, ty))),
            Type::WitnessRef(b) => Some(AtomKey::Witness(*b)),
            Type::ChanDom(n, l) => Some(AtomKey::ChanDom(n.clone(), *l)),
            Type::Param(p) => Some(AtomKey::Param(Rc::clone(p))),
            Type::CollectionProjection(_) => Some(AtomKey::Projection(ClosedAtom::new(solver, ty))),
            Type::FamilyApp(_) => Some(AtomKey::Family(ClosedAtom::new(solver, ty))),
            // Applying the specialization's substitution can leave definitions
            // around a family application. They stand at the atom's own depth,
            // just like the local definitions compaction holds beside the atom.
            Type::Let(_) => {
                let (bindings, body) = crate::ccl::ty::TypeLet::peel(ty);
                let reads = bindings
                    .into_iter()
                    .map(|l| LetRead {
                        name: l.name.clone(),
                        definition: Rc::clone(&l.definition),
                        past: 0,
                    })
                    .collect::<Vec<_>>();
                Self::held(solver, body, &reads)
            }
            _ => None,
        }
    }

    /// [`Self::from_type`] for a holding type `ty` whose held terms read the definitions
    /// `reads` ([`ClosedAtom::held`]).
    fn held(solver: &mut Solver, ty: &Type, reads: &[LetRead]) -> Option<AtomKey> {
        match ty {
            Type::CollectionProjection(_) => {
                Some(AtomKey::Projection(ClosedAtom::held(solver, ty, reads)))
            }
            Type::FamilyApp(_) => Some(AtomKey::Family(ClosedAtom::held(solver, ty, reads))),
            _ => None,
        }
    }

    pub(super) fn to_type(&self) -> Type {
        match self {
            AtomKey::Prim(b) => Type::Base(b.clone()),
            AtomKey::UIntRange(n) => Type::UIntRange(*n),
            AtomKey::Source(n) => Type::DataSource(n.clone()),
            AtomKey::Witness(b) => Type::WitnessRef(*b),
            AtomKey::ChanDom(n, l) => Type::ChanDom(n.clone(), *l),
            AtomKey::Param(p) => Type::Param(Rc::clone(p)),
            AtomKey::Projection(a) | AtomKey::Family(a) | AtomKey::Txn(a) => (*a.ty).clone(),
        }
    }
}

/// [`TypeKind`](crate::ccl::ty::TypeKind) with its types compacted — the same classifier,
/// carried through the lattice.
///
/// Variant for variant with `TypeKind`, `CompactType` standing where `Type` does. The one
/// thing that differs is what the types inside are: a kind's parameters and candidates are
/// positions like any other, so they compact and merge like any other, rather than riding
/// through as written.
///
/// Not an identity between domains and kinds: a domain is a *type*, and a kind *classifies*
/// types.
#[derive(Debug, Clone, PartialEq)]
pub enum CompactTypeKind {
    /// Finitely many candidate types, named, compacted and deduplicated by structural
    /// [`CompactType`] equality. At a Σ's witness one candidate is an ordinary collection
    /// and two or more is a conditional collection.
    Enumerated(Vec<CompactType>),
    /// Every type below a given one — a `Map`'s key bound. The parameter compacts, which is
    /// what lets an unannotated key be determined by the types that reach it.
    SubtypesOf(Box<CompactType>),
    /// Every `UIntRange`, the kind a `List`'s domain has. It names no candidates and takes
    /// no parameter, so there is nothing under it to compact.
    UIntRanges,
    /// Every type — the top of the kind order, what a `Collection`'s witness is summed
    /// over.
    Type,
}

/// The reading a compact-position comparison applies recursively.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Comparison {
    /// Represented shape, excluding variable provenance.
    Shape,
    /// Materialized candidates: a shapeless position names its variables.
    Candidate,
    /// Invariant data domains: unresolved positions do not establish disagreement.
    DataDomain,
}

impl CompactTypeKind {
    /// Do these two kinds denote the same set? The [`CompactType::equiv`] of a kind: the same
    /// comparison, reaching the positions a kind carries.
    fn equiv_in(&self, other: &CompactTypeKind, comparison: Comparison) -> bool {
        use CompactTypeKind::{Enumerated, SubtypesOf, Type as Universe, UIntRanges};
        match (self, other) {
            (Enumerated(a), Enumerated(b)) => {
                if comparison == Comparison::DataDomain {
                    a.iter()
                        .all(|x| b.iter().any(|y| x.equiv_in(y, comparison)))
                        && b.iter()
                            .all(|y| a.iter().any(|x| x.equiv_in(y, comparison)))
                } else {
                    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.equiv_in(y, comparison))
                }
            }
            (SubtypesOf(a), SubtypesOf(b)) => a.equiv_in(b, comparison),
            (UIntRanges, UIntRanges) | (Universe, Universe) => true,
            _ => false,
        }
    }

    /// Replace a bound whose parameter names no shape with the empty candidate kind.
    /// Membership below that unresolved parameter is unknown, so a meet admits no candidates.
    /// Treating the bound as the universe would admit every range in a meet with `UIntRanges`,
    /// even if the parameter later resolves to `Int`.
    ///
    /// An unresolved key type is an ordinary mid-inference state, not an error. A parameter
    /// naming multiple shapes remains unchanged so materialization can report
    /// `IncompatibleBounds`; the membership rows separately reject such a parameter.
    /// Only meets apply this normalization. Join rows accumulate contributions without
    /// deciding candidate membership.
    fn resolve_bound_naming_no_shape(self) -> CompactTypeKind {
        match self {
            CompactTypeKind::SubtypesOf(k) if k.shapes() == 0 => {
                CompactTypeKind::Enumerated(Vec::new())
            }
            names_a_shape => names_a_shape,
        }
    }

    /// The kind merge, for the differential oracle (`tests/differential_oracle.rs`).
    ///
    /// Same gate as [`CompactType::merge_bounds`] and for the same reason: the feature adds
    /// this door rather than widening [`merge`](Self::merge)'s own visibility, so the
    /// production configuration is the ungated one. The oracle is the only thing that compares
    /// this operation against the model — the polar merge's oracle cannot, since the model's
    /// compact form has no Σ binder slot to carry a kind.
    #[cfg(any(test, feature = "test-helpers"))]
    pub fn merge_kinds(
        solver: &mut Solver,
        pol: bool,
        a: CompactTypeKind,
        b: CompactTypeKind,
    ) -> CompactTypeKind {
        Self::merge(solver, pol, a, b)
    }

    /// Merge binder kinds at the enclosing function's polarity. A sum binder constrains the
    /// function, so its kind is covariant even though the function's domain is contravariant.
    /// `Enumerated` names members, `SubtypesOf` gives a type bound, `UIntRanges` admits dense
    /// prefix ranges, and `Type` is the universe. The semantic order and its least bounds are
    /// defined in `formal/CclFormal/TypeKindIsALattice.lean`.
    ///
    /// The membership rows require the bound to satisfy `denotes_a_type`. Otherwise an empty
    /// position absorbs into every target, and a multi-atom target absorbs each constituent
    /// without denoting a type. A meet normalizes an empty bound before dispatch and rejects
    /// a conflicting bound when testing membership.
    ///
    /// Membership uses positive-merge absorption; its relationship to semantic subtyping has
    /// additional conditions specified in `formal/design.md`, "Rust absorption checks".
    /// `TypeKindMerge.lean` checks associativity over its finite `checkKinds` sample at both
    /// polarities. That sample contains no nested record or function domains. The semantic
    /// theorem `kind_glb_assoc` follows from leastness; it does not establish that this
    /// implementation computes the semantic meet for every Rust compact position.
    fn merge(
        solver: &mut Solver,
        pol: bool,
        a: CompactTypeKind,
        b: CompactTypeKind,
    ) -> CompactTypeKind {
        use CompactTypeKind::{Enumerated, SubtypesOf, Type as Universe, UIntRanges};
        let (a, b) = if pol {
            (a, b)
        } else {
            (
                a.resolve_bound_naming_no_shape(),
                b.resolve_bound_naming_no_shape(),
            )
        };
        match (a, b) {
            // The order's top: it absorbs a join and imposes nothing on a meet.
            (Universe, other) | (other, Universe) => {
                if pol {
                    Universe
                } else {
                    other
                }
            }
            // Candidates are members, so the two directions are set union and set
            // intersection. An empty intersection is two collections with no domain in
            // common — a kind admitting nothing, which is what it is.
            (Enumerated(xs), Enumerated(ys)) => Enumerated(if pol {
                let mut out = xs;
                for y in ys {
                    if !out.iter().any(|x| x.same_candidate(&y)) {
                        out.push(y);
                    }
                }
                out
            } else {
                xs.into_iter()
                    .filter(|x| ys.iter().any(|y| x.same_candidate(y)))
                    .collect()
            }),
            // `UIntRanges` names no members, so a join rises to it only when it admits every
            // candidate — and to the universe when it does not, since nothing between them
            // holds both. A meet keeps the candidates it admits.
            (Enumerated(xs), UIntRanges) | (UIntRanges, Enumerated(xs)) => {
                if pol {
                    if xs.iter().all(|x| denotes_a_uint_range(solver, x)) {
                        UIntRanges
                    } else {
                        Universe
                    }
                } else {
                    Enumerated(
                        xs.into_iter()
                            .filter(|x| denotes_a_uint_range(solver, x))
                            .collect(),
                    )
                }
            }
            (UIntRanges, UIntRanges) => UIntRanges,
            // Two bounds are ordered by their parameters, so this is the parameter's own
            // merge at this polarity — the reason the parameter is a [`CompactType`].
            (SubtypesOf(x), SubtypesOf(y)) => {
                SubtypesOf(Box::new(CompactType::merge(solver, pol, *x, *y)))
            }
            // **A join with a bound is a bound, not the universe.** Every type below the
            // parameter is below the parameter joined with the candidates, and so is every
            // candidate; and nothing smaller is above both, since the only kinds above a
            // bound are the universe and wider bounds
            // (`formal/CclFormal/TypeKindIsALattice.lean`, `lub_candidates_subtypesOf`).
            //
            // Computable because it needs **joins only**. Nothing here decides whether a
            // candidate lies below the parameter; the join dominates them however they relate
            // to it, which is what separates this row from its meet
            // (`glb_candidates_subtypesOf`, and the arm below).
            //
            // **The fold is the compact join; the leastness is about subtyping.** Those are
            // different orders — the compact one is strictly finer ([`CompactType::merge`]'s
            // order is on representations, not on types) — so what holds here is what already
            // holds for the `SubtypesOf`/`SubtypesOf` row above: the fold materializes to the
            // subtyping join where the operands have one, and coalesce reports it where they
            // do not (`MaterializedMergeIsABound.lean`).
            //
            // **Leastness is the whole reason, and it is not that the universe fails to
            // compile.** Neither answer realizes today: realization splits a conditional on
            // `Enumerated` candidates and neither a bound nor the universe has any, so the sum
            // survives either way and op-conversion rejects it by name. What the least answer
            // buys is the *type* — `Map(𝐾′, 𝑉)` where the universe gives `Collection(𝑉)` — and
            // since a kind is covariant with the function it kinds, the second is the
            // supertype. A consumer demanding a `Map` accepts the first and rejects the second.
            (Enumerated(xs), SubtypesOf(k)) | (SubtypesOf(k), Enumerated(xs)) if pol => {
                SubtypesOf(Box::new(
                    xs.into_iter()
                        .fold(*k, |acc, x| CompactType::merge(solver, true, acc, x)),
                ))
            }
            // **A bound and `UIntRanges` have only the universe above them.** Anything above
            // `UIntRanges` is `UIntRanges` or the universe, so the question is whether a bound
            // is ever below `UIntRanges` — and it is not, for a reason that holds of every
            // parameter rather than only of an unrelated one: the types below a parameter
            // include its *refinements*, and a refined range is not a range. That is the
            // distinction `UIntRanges` exists to draw, since a filtered range has holes and
            // admitting it would hand a length witness to a domain that lacks one. So the
            // universe is the only upper bound there is, and hence the least
            // (`lub_subtypesOf_uintRanges`).
            //
            // Not "no kind spells every range below a type": where the parameter is itself a
            // range, `UIntRange` subtyping is equality and the ranges below it look
            // spellable. The refinements are what rule it out.
            (SubtypesOf(_), UIntRanges) | (UIntRanges, SubtypesOf(_)) if pol => Universe,
            // A meet with a bound filters candidates using `CompactType::is_below`.
            // `denotes_a_type` checks shape compatibility, not resolved kinds or recursive
            // data-domain agreement. The limits of this membership test are specified in
            // `formal/design.md`, "Rust absorption checks".
            (Enumerated(xs), SubtypesOf(k)) | (SubtypesOf(k), Enumerated(xs)) => {
                debug_assert!(
                    k.shapes() > 0,
                    "resolve_bound_naming_no_shape left a bound whose parameter names no shape"
                );
                // **Nothing certain is nothing named**, whether the uncertainty is the
                // parameter's or a candidate's. A parameter naming two shapes names no type, so
                // its down-set is empty; a candidate naming none has unknown membership, and a
                // lower bound answers "no" where it cannot say. An unresolved candidate is
                // legitimate and the join keeps it — `coalesce_type_kind` deduplicates
                // candidates *after* materializing, so two spelled as distinct variables become
                // one once the variables answer.
                Enumerated(if k.denotes_a_type() {
                    xs.into_iter()
                        .filter(|x| x.denotes_a_type() && x.is_below(solver, &k))
                        .collect()
                } else {
                    Vec::new()
                })
            }
            // **A bound meets `UIntRanges` at the ranges below the parameter, and there is at
            // most one** (`glb_subtypesOf_uintRanges`): `UIntRange` subtyping is equality, so
            // the only range below the parameter is the parameter. That is a question about
            // its shape rather than a subtyping search, which is why this row needs nothing
            // the join did not already have.
            (SubtypesOf(k), UIntRanges) | (UIntRanges, SubtypesOf(k)) => {
                Enumerated(if denotes_a_uint_range(solver, &k) {
                    vec![*k]
                } else {
                    Vec::new()
                })
            }
        }
    }
}

/// A binder as compaction carries it: **which** binder, and what it ranges over with the
/// kind's children in the lattice.
///
/// The children are the reason this is not a [`Witness`](crate::ccl::ty::Witness). Candidates
/// and a key bound's parameter are alike ordinary types the solver resolves, so they compact
/// at the position that reached them and materialize with everything else; a `Witness` would
/// carry them as raw `Type`s straight through to the output.
#[derive(Debug, Clone, PartialEq)]
pub struct CompactWitness {
    /// Which binder this is — the whole of its identity.
    pub id: crate::ccl::ty::WitnessId,
    /// Other names of this position from function slots merged with this one.
    pub aliases: Option<Rc<BTreeSet<crate::ccl::ty::WitnessId>>>,
    /// What it ranges over.
    pub type_kind: CompactTypeKind,
}

/// Whether `b`, a bound recorded on `v`, is a fact about `v` itself.
///
/// **A bound on an instance states a fact about the instance.** `𝐿 <: 𝑉‹[𝑘 ↦ 𝑎]›` is a fact
/// about `𝑉[𝑘 ↦ 𝑎]`, already checked at the edge that recorded it. It is a fact about `𝑉`
/// exactly where the instance is `𝑉` on this bound: where its content names nothing outside
/// `𝑉`'s telescope, and where `𝑉`'s own content does not name what the instance replaces
/// ([`content_mentions`]). Elsewhere it stays out of `𝑉`'s answer, and the variable that stands
/// for the instance reads it. Every reader of `𝑉`'s bounds asks this, so a compaction and a
/// specialization key read the same bounds.
pub(crate) fn bound_is_own(
    solver: &mut Solver,
    v: &Rc<crate::ccl::infer_var::InferVar>,
    b: &crate::ccl::Bound,
    own_content: &mut ContentWalk,
) -> bool {
    if !b.self_subst.states_an_instance_of(solver, v) {
        return true;
    }
    let acting = b
        .self_subst
        .split_renames()
        .1
        .acting_on(solver, v)
        .into_owned();
    // An elimination acts on `𝑉` exactly where `𝑉` is a sum, which its kind says once
    // the graph is closed: on a plain collection it eliminates nothing.
    if acting.eliminates_top() && !matches!(v.fun_kind().resolved_in(solver), KindPin::Plain) {
        return false;
    }
    if !acting.maps_a_binder_or_witness() {
        return !content_mentions(solver, v, &acting, own_content);
    }
    // The content's names in `𝑉`'s frame ([`crate::ccl::Bound::rendered_names`]): its own,
    // and what each variable it holds reads, less the names a function type around that
    // variable inside the content binds.
    let mut names = b.rendered_names(solver);
    let mut held = Vec::new();
    b.ty.walk_infer_vars_under_binders(&mut |u, bound| held.push((Rc::clone(u), bound.to_vec())));
    if !held.is_empty() {
        let render = b.render_subst(solver);
        for (u, bound) in &held {
            let reads = own_content.reads_of(solver, u);
            names.extend(
                render.names_after(reads.names.iter().filter(|n| !bound.contains(n)).cloned()),
            );
        }
    }
    if !names.iter().all(|n| v.telescope.contains(n))
        || acting.value_argument_reads().any(|n| names.contains(&n))
        || content_mentions(solver, v, &acting, own_content)
    {
        return false;
    }
    // A read can reach a definition through a rename. A frame that also supplies a value
    // argument can hold that definition specialized at the argument.
    let reads_specialized_definition = acting.discharges_a_value()
        && own_content
            .reads_of(solver, v)
            .names
            .iter()
            .any(|name| b.self_subst.renames_to_let(name));
    !reads_specialized_definition
}

/// Whether `acting` maps a name or witness `v`'s own content reads ([`ContentWalk::reads_of`]).
fn content_mentions(
    solver: &mut Solver,
    v: &Rc<crate::ccl::infer_var::InferVar>,
    acting: &Subst,
    walk: &mut ContentWalk,
) -> bool {
    let reads = walk.reads_of(solver, v);
    if acting.maps_any(&reads.names) {
        return true;
    }
    // Most positions read no witnesses. Enumerating every binder in each elimination's
    // kind component cannot change their answer, and can dwarf the content being checked.
    if reads.witnesses.is_empty() {
        return false;
    }
    let witnesses = acting.mapped_witnesses(solver);
    reads.witnesses.iter().any(|w| witnesses.contains(w))
}

/// The names and witnesses a variable's own content reads, spelled in the variable's frame.
#[derive(Default, PartialEq)]
struct OwnReads {
    names: BTreeSet<Name>,
    witnesses: BTreeSet<crate::ccl::ty::WitnessId>,
}

/// What [`content_mentions`] has computed in one compaction, whose graph does not change while
/// it runs.
#[derive(Default)]
pub(crate) struct ContentWalk {
    /// Each variable's own reads.
    reads: HashMap<InferVarId, Rc<OwnReads>>,
}

/// A bound under no acting discharge, as [`ContentWalk::reads_of`] reads it: its rendering
/// substitution's entries by what their images read, what its type reads, and the variables
/// its type holds.
struct OwnBound {
    render: crate::ccl::subst::ImageTable,
    reads: OwnReads,
    reached: Vec<Rc<crate::ccl::infer_var::InferVar>>,
}

impl ContentWalk {
    /// `v`'s own reads. `v`'s own content is what its bounds under no acting discharge say, so
    /// those are the bounds read: each bound's type reads what it names and what the variables
    /// it holds read, and the bound's rendering substitution carries those into `v`'s frame.
    /// Nothing is applied, so nothing is minted: compaction reads the graph and must not grow
    /// it.
    ///
    /// Variables whose bounds reach one another in a cycle read what any of them reads, so the
    /// reads of every variable `v` reaches are computed together, from nothing until no
    /// variable's reads grow.
    fn reads_of(
        &mut self,
        solver: &mut Solver,
        v: &Rc<crate::ccl::infer_var::InferVar>,
    ) -> Rc<OwnReads> {
        if let Some(done) = self.reads.get(&v.uid) {
            return Rc::clone(done);
        }
        let mut order: Vec<(InferVarId, Vec<OwnBound>)> = Vec::new();
        let mut entered: HashSet<InferVarId> = HashSet::new();
        let mut stack = vec![Rc::clone(v)];
        while let Some(u) = stack.pop() {
            if self.reads.contains_key(&u.uid) || !entered.insert(u.uid) {
                continue;
            }
            let bounds = own_bounds(solver, &u);
            for b in &bounds {
                stack.extend(b.reached.iter().cloned());
            }
            order.push((u.uid, bounds));
        }
        let mut pending: HashMap<InferVarId, OwnReads> = order
            .iter()
            .map(|(uid, _)| (*uid, OwnReads::default()))
            .collect();
        loop {
            let mut grew = false;
            for (uid, bounds) in order.iter().rev() {
                let mut reads = OwnReads::default();
                for b in bounds {
                    let mut names = b.reads.names.clone();
                    let mut witnesses = b.reads.witnesses.clone();
                    for w in &b.reached {
                        let inner = match self.reads.get(&w.uid) {
                            Some(done) => &**done,
                            None => &pending[&w.uid],
                        };
                        names.extend(inner.names.iter().cloned());
                        witnesses.extend(inner.witnesses.iter().copied());
                    }
                    let (n, w) = b.render.image(&names, &witnesses);
                    reads.names.extend(n);
                    reads.witnesses.extend(w);
                }
                let slot = pending
                    .get_mut(uid)
                    .expect("every variable reached is pending");
                if reads != *slot {
                    *slot = reads;
                    grew = true;
                }
            }
            if !grew {
                break;
            }
        }
        for (uid, reads) in pending {
            self.reads.insert(uid, Rc::new(reads));
        }
        Rc::clone(&self.reads[&v.uid])
    }
}

/// `v`'s bounds under no acting discharge, as [`ContentWalk::reads_of`] reads them.
fn own_bounds(solver: &mut Solver, v: &crate::ccl::infer_var::InferVar) -> Vec<OwnBound> {
    let (lower, upper) = {
        let b = v.bounds(solver);
        (Rc::clone(b.lower()), Rc::clone(b.upper()))
    };
    let mut out = Vec::new();
    // A mirror carries no content ([`expand_variable`]).
    for b in lower.iter().chain(upper.iter()) {
        if b.self_subst.states_an_instance_of(solver, v) {
            continue;
        }
        let mut reached = Vec::new();
        b.ty.walk_infer_vars(&mut |v| reached.push(Rc::clone(v)));
        out.push(OwnBound {
            render: b.render_subst(solver).image_table(),
            reads: OwnReads {
                names: crate::ccl::subst::type_free_vars(&b.ty),
                witnesses: crate::ccl::ty::witness_references(&b.ty)
                    .into_iter()
                    .collect(),
            },
            reached,
        });
    }
    out
}

/// A history in a compacted position: its function's binder, domain and value, the two
/// children compacted at the history's own polarity (`CompactType::history_slot`).
#[derive(Debug, Clone, PartialEq)]
pub struct CompactHistory {
    /// The function's binder, `na.or(nb)` on merge, as [`CompactFun::binder`].
    pub name: Option<Name>,
    pub value: Box<CompactType>,
    pub domain: Box<CompactType>,
    pub kind: HistoryKind,
}

/// A dependent tuple in a compacted position: each component's binder and the component,
/// compacted under the binders before it (`CompactType::dep_tuple`). The names are opening
/// addresses and spellings, as [`CompactFun::binder`]'s are; references between components are
/// indices by the time they land.
#[derive(Debug, Clone, PartialEq)]
pub struct CompactDepTuple {
    pub names: Vec<Option<Name>>,
    pub components: Vec<CompactType>,
}

/// A family in a compacted position ([`Type::Family`]): each binder's name and domain, and
/// the body compacted under every binder. The names are opening addresses and spellings, as
/// [`CompactFun::binder`]'s are; the body's references to the binders are indices by the time they
/// land.
#[derive(Debug, Clone, PartialEq)]
pub struct CompactFamily {
    pub names: Vec<Option<Name>>,
    pub domains: Vec<CompactType>,
    pub body: Box<CompactType>,
}

/// A merged function shape — the **single** carrier for every function-shaped type,
/// plain function and dependent sum alike. What distinguishes them is the
/// [`CompactTypeKind`], so both reach one position through one slot and
/// [`CompactFun::merge`] reconciles them; there is no second route for a sum.
#[derive(Debug, Clone, PartialEq)]
pub struct CompactFun {
    /// The Pi (element) binder, the first side's that names one on merge.
    pub binder: FunBinder,
    /// The merged kind — **compute or data, and nothing else**. What a data function is
    /// indexed by lives in [`binders`](Self::binders), where it is merged rather than
    /// snapshotted.
    pub kind: KindPin,
    /// The binders this function is over, outermost first — what its kind states, carried so
    /// materialization can close the sum without asking the kind graph again.
    ///
    /// The *identity* at a position is settled before a merge sees it — the kind edge that
    /// related two sides put their binders in correspondence — so a merge reconciles only
    /// what each side says the position ranges over.
    pub binders: Vec<CompactWitness>,
    /// What a call requires and causes, resolved from the function type's capabilities
    /// (`src/ccl/design/type-inference.md`, "Polymorphism and materialization"). Compaction
    /// runs after emission, so a variable's resolution is final here.
    pub capabilities: Rc<crate::ccl::capabilities::CapabilitySet>,
    /// The two **domains** had no common answer.
    ///
    /// Not a kind, which is why it is not in the kind: a domain disagreement says the arms
    /// are over different data and wants "box these arms", where a kind collision says
    /// "this is a function, not a collection". Carried beside the kind so neither
    /// diagnostic has to be recovered from the shape of the other.
    pub domains_disagree: bool,
    /// The domain — **one** domain, compacted like any other position.
    ///
    /// Exactly one, and coalesce asserts it. Nothing puts a candidate *set* here:
    /// entering a sum is a term, so a join never forms a conditional collection out of
    /// two ordinary collections, and a consumed sum *names* its witness rather than
    /// putting a sum where a domain belongs. A candidate set lives one level up, on the
    /// witness a Σ binds ([`CompactWitness::type_kind`]).
    pub domain: Box<CompactType>,
    /// The two domains a merge had to **combine** into this one, where it had to.
    ///
    /// The single domain position cannot say afterwards that it was assembled from two:
    /// the contravariant meet unions a record's fields and a position's refinements, so
    /// `{a}` and `{b}` leave as `{a, b}` and look exactly like one domain reached twice.
    /// Whether that combination is legal depends on the slot's kind, which a merge may not
    /// know yet — an unpinned kind can still become either — so the pair is recorded here
    /// and the rule applied once, where the kind is resolved
    /// (`design/type-inference.md`, "Data domains are invariant").
    ///
    /// The operands rather than a flag, because the diagnostic names them: the merged
    /// position is neither of the domains the program wrote, so reporting it says a
    /// collection conflicts over a domain that appears nowhere in the source. Boxed —
    /// every function slot carries this and almost none of them fill it.
    pub combined: Option<CombinedDomains>,
    /// The codomain (covariant).
    pub codomain: Box<CompactType>,
}

/// The two different refinement sets a negative merge unioned at one position
/// ([`CompactType::met_refinements`]) — an **unordered** pair, for the reason
/// [`CombinedDomains`] is one.
#[derive(Debug, Clone)]
pub struct MetRefinements(Box<(RefinementSet, RefinementSet)>);

impl MetRefinements {
    /// The two sets, in the order they were met — a rendering order, never an identity.
    pub(super) fn pair(&self) -> (&RefinementSet, &RefinementSet) {
        (&self.0.0, &self.0.1)
    }
}

impl PartialEq for MetRefinements {
    fn eq(&self, other: &Self) -> bool {
        let ((a, b), (c, d)) = (self.pair(), other.pair());
        (a == c && b == d) || (a == d && b == c)
    }
}

/// The two domains a merge had to combine — an **unordered** pair.
///
/// Unordered because `CompactFun` derives `PartialEq` and a merged slot's identity must not
/// depend on which bound arrived first: the same two domains met in either order are one
/// merge. That is the argument `RefinementSet`'s equality rests on, and the reason a bare
/// tuple will not do here. Boxed: every function slot carries the `Option` and almost none
/// of them fill it.
#[derive(Debug, Clone)]
pub struct CombinedDomains(Box<(CompactType, CompactType)>);

impl CombinedDomains {
    fn new(a: CompactType, b: CompactType) -> Self {
        CombinedDomains(Box::new((a, b)))
    }

    /// The two domains, in the order they were met — a rendering order, never an identity.
    pub(super) fn pair(&self) -> (&CompactType, &CompactType) {
        (&self.0.0, &self.0.1)
    }

    /// Both domains rewritten by `f` — for a pass that rebuilds the slot and must carry
    /// them across. Dropping them there is silent: the merged position survives and reads
    /// as one domain, so the diagnostic loses a side rather than failing.
    pub(super) fn map(self, mut f: impl FnMut(CompactType) -> CompactType) -> Self {
        let (a, b) = *self.0;
        CombinedDomains::new(f(a), f(b))
    }
}

impl PartialEq for CombinedDomains {
    fn eq(&self, other: &Self) -> bool {
        let (a, b) = self.pair();
        let (c, d) = other.pair();
        (a == c && b == d) || (a == d && b == c)
    }
}

/// Which of a position's **concrete** slots are occupied.
///
/// `vars` is deliberately not among them. By the time the domain lattice reads a
/// position, compaction has folded every variable's bounds into these slots, and
/// coalesce likewise materializes a position from them alone — so a leftover variable
/// alongside resolved content says nothing about what the position denotes.
///
/// Built by destructuring, so a new [`CompactType`] slot is a compile error here
/// rather than a silently-ignored contribution.
struct Occupied<'a> {
    atoms: usize,
    fun: Option<&'a CompactFun>,
    others: bool,
}

impl CompactType {
    fn occupied(&self) -> Occupied<'_> {
        let CompactType {
            vars: _,
            // A kinding constraint says what a position must *be*, never that it is
            // occupied — it is a condition on the answer, like `vars`, not a
            // contribution to it.
            kinds: _,
            atoms,
            rec,
            width: _,
            var,
            fun,
            refinements,
            history_slot,
            dep_tuple,
            family,
            nominal,
            nominal_conflict: _,
            met_refinements: _,
            origins: _,
            // The type `let`s around a position wrap it; they are not content.
            lets: _,
        } = self;
        Occupied {
            atoms: atoms.len(),
            fun: fun.as_ref(),
            others: rec.is_some()
                || var.is_some()
                || refinements.as_ref().is_some_and(|r| !r.is_empty())
                || history_slot.is_some()
                || dep_tuple.is_some()
                || family.is_some()
                || !nominal.is_empty(),
        }
    }
}

/// Whether this position denotes a **dense prefix range** and nothing else — the property
/// `UIntRanges` states of its members (`constrain::admits`, the membership judgment).
///
/// A refinement disqualifies it, as it does at the type level: a filtered range has holes,
/// and admitting it would hand a length witness to a domain that lacks one.
///
/// **A variable beside the atom does not.** Naming a position is not filling it, and the atom
/// count is what tells the two apart: a position holding no atom is the one that has said
/// nothing, and compaction has already folded a variable's bounds into the atoms beside it.
/// [`denoted_domains`] reads the same position and takes that reading, so both agree on which
/// positions denote a domain at all.
///
/// **A witness projected through a sum is a dense range where its whole range is**, as
/// `admits` judges it: `σ₁(𝑐)` is whichever candidate `𝑐` holds, so a sum ranging over dense
/// ranges alone projects one.
fn denotes_a_uint_range(solver: &mut Solver, ct: &CompactType) -> bool {
    let o = ct.occupied();
    o.atoms == 1
        && o.fun.is_none()
        && !o.others
        && ct.atoms.iter().all(|a| match a {
            AtomKey::UIntRange(_) => true,
            AtomKey::Projection(p) => match &*p.ty {
                Type::CollectionProjection(p) => projects_a_uint_range(solver, p),
                _ => false,
            },
            _ => false,
        })
}

/// Whether `p` projects a dense range: its sum ranges over dense ranges alone. A term typed by
/// a variable is read through the variable's compaction, at the binder `p` projects.
fn projects_a_uint_range(solver: &mut Solver, p: &crate::ccl::ty::CollectionProjection) -> bool {
    let Some(position) = p.witness_position() else {
        return false;
    };
    if let Some(w) = p.witness() {
        return ranges_over_uint_ranges(solver, &w.type_kind());
    }
    let Type::Infer(v) = p.term.ty.peel_refinements() else {
        return false;
    };
    reading_range(solver, v.uid, |solver| {
        let term = compact_type_with(solver, &p.term.ty, true, false, false).term;
        term.fun
            .and_then(|f| f.binders.get(position).map(|w| w.type_kind.clone()))
            .is_some_and(|k| match k {
                CompactTypeKind::UIntRanges => true,
                CompactTypeKind::Enumerated(ds) => {
                    ds.iter().all(|x| denotes_a_uint_range(solver, x))
                }
                CompactTypeKind::SubtypesOf(_) | CompactTypeKind::Type => false,
            })
    })
}

/// Whether every member of `k` is a dense prefix range: `UIntRanges` itself, or candidates
/// that each are one.
fn ranges_over_uint_ranges(solver: &mut Solver, k: &crate::ccl::ty::TypeKind) -> bool {
    use crate::ccl::ty::TypeKind;
    match k {
        TypeKind::UIntRanges => true,
        TypeKind::Enumerated(ds) => ds.iter().all(|d| match d {
            Type::UIntRange(_) => true,
            Type::CollectionProjection(p) => projects_a_uint_range(solver, p),
            // A sum can already have its binder while its candidate is still
            // a variable. Read what reaches the candidate. Its own demands
            // cannot establish that it denotes a dense range.
            Type::Infer(v) => reading_range(solver, v.uid, |solver| {
                let graph = compact_type_polarity_only(solver, d);
                graph.rec_vars.is_empty()
                    && graph.join_violations.is_empty()
                    && denotes_a_uint_range(solver, &graph.term)
            }),
            _ => false,
        }),
        TypeKind::SubtypesOf(_) | TypeKind::Type => false,
        TypeKind::Family { .. } => {
            unreachable!("a family's kind is a family parameter's, and no witness ranges over it")
        }
    }
}

/// A variable reached twice along a range check cannot establish a range.
fn reading_range(
    solver: &mut Solver,
    variable: InferVarId,
    check: impl FnOnce(&mut Solver) -> bool,
) -> bool {
    if !solver.reading_ranges.insert(variable) {
        return false;
    }
    solver.with_cleanup(
        |solver| {
            solver.reading_ranges.remove(&variable);
        },
        check,
    )
}

/// The domains a compacted **data**-function domain position denotes, as types.
///
/// [`CompactType::merge`] unions atom sets. At a scalar position that is the only
/// sound reading — `Int` and `String` cannot both hold, so two atoms are a collision
/// — but a data function's domain *is* the data, and the join law for data is
/// lossless, so atoms meeting there are *alternatives*: one domain each. Both facts
/// live in the same atom set, so which reading applies is decided by the enclosing
/// function's kind, which only the caller knows.
///
/// `None` when the position denotes no domain set at all: its concrete content must
/// be nothing but atoms, since anything alongside them (a record, a nested function, a
/// refinement) means this is an ordinary domain that merely accumulated bounds — and
/// then the atoms really are a collision. Variables do not disqualify it; compaction
/// has already folded their bounds in.
///
/// This is the single reading of a domain position, and both consumers take it from here:
/// coalesce materializes the alternatives as a sum's candidates, and [`CompactFun::merge`]
/// reads them to decide whether two domains had to be combined. Two readings would let one
/// accept several atoms where the other saw one, and a position is either several domains or
/// one at both.
///
/// The returned types are distinct: the atoms are a set, and [`AtomKey::to_type`] is injective.
pub(super) fn denoted_domains(ct: &CompactType) -> Option<Vec<Type>> {
    let o = ct.occupied();
    // A witness atom denotes no domain *set*: it is one domain, the one the witness
    // picked, and which one is not settled here. Same reading as a bare variable —
    // naming a position is not filling it.
    let bare_atoms = o.atoms >= 1
        && o.fun.is_none()
        && !o.others
        && !ct.atoms.iter().any(|a| matches!(a, AtomKey::Witness(_)));
    let ds: Vec<Type> = bare_atoms.then(|| ct.atoms.iter().map(|a| a.to_type()).collect())?;
    debug_assert!(
        ds.iter().enumerate().all(|(i, d)| !ds[..i].contains(d)),
        "denoted domains are distinct because AtomKey::to_type is injective: {ds:?}"
    );
    Some(ds)
}

/// Whether a contravariant meet of two **data** domains had to combine anything — which is
/// two domains meeting, not one domain reached twice.
///
/// Read on the inputs, because the meet erases the evidence: it unions a record's fields and
/// a position's refinements, so `{a}` and `{b}` leave as the single domain `{a, b}` and the
/// merged position no longer says they disagreed. A domain is the data and data domains are
/// invariant, so combining is exactly the narrowing the representation exists to refuse.
///
/// A position that **names** rather than fills — a bare variable, a witness reference — is
/// not a domain to disagree with: consuming a sum is what resolves it, and
/// [`denoted_domains`] excludes witness atoms for the same reason.
///
/// **This is the one rule for whether two data domains are one.** The solver asks it of two
/// collections' lower bounds before relating either to a consumer
/// (`constrain::distinct_data_domains`), and the merge asks it of two function slots and of
/// two invariant nominal arguments. The domain is the data at every position, so a record
/// field or tuple component that differs makes the domains differ: `(0..1, 0..1)` and
/// `(0..1, 0..2)` are two domains, not one to meet.
pub(super) fn data_domains_disagree(a: &CompactType, b: &CompactType) -> bool {
    !a.equiv_in(b, Comparison::DataDomain)
}

/// Merge binder kinds positionally. Materialization uses the least existing name at each
/// position and recognizes both operands' names there.
///
/// Unmatched positions pass through. Unequal sum arities conflict in the adjacent kind
/// merge and remain reportable at materialization.
/// See `src/ccl/design/type-inference.md`, "How a sum flows through the solver".
fn merge_binders(
    solver: &mut Solver,
    pol: bool,
    a: &[CompactWitness],
    b: &[CompactWitness],
) -> Vec<CompactWitness> {
    let (longer, shorter) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    longer
        .iter()
        .enumerate()
        .map(|(i, w)| match shorter.get(i) {
            Some(other) => {
                let id = w.id.min(other.id);
                let aliases = if w.id == other.id && w.aliases == other.aliases {
                    w.aliases.clone()
                } else {
                    Some(Rc::new(
                        w.aliases
                            .iter()
                            .chain(&other.aliases)
                            .flat_map(|aliases| aliases.iter().copied())
                            .chain([w.id, other.id])
                            .filter(|name| *name != id)
                            .collect(),
                    ))
                };
                CompactWitness {
                    id,
                    aliases,
                    type_kind: CompactTypeKind::merge(
                        solver,
                        pol,
                        w.type_kind.clone(),
                        other.type_kind.clone(),
                    ),
                }
            }
            None => w.clone(),
        })
        .collect()
}

impl CompactFun {
    /// Merge two function slots. `pol` is the *outer* polarity; the domain merges
    /// contravariantly (at `!pol`), the codomain covariantly (at `pol`).
    fn merge(solver: &mut Solver, pol: bool, a: CompactFun, b: CompactFun) -> CompactFun {
        let binder = if a.binder.is_none() {
            b.binder.clone()
        } else {
            a.binder.clone()
        };
        // Capabilities are covariant: a positive position holds either function, so it may do
        // what either does, and a negative one accepts only what both accept. The variables
        // at a negative one are each a call's expectation of the one function value there,
        // so every one stays: they stand for what that value does.
        let capabilities = Rc::new(if pol {
            a.capabilities.union(solver, &b.capabilities)
        } else {
            let mut meet = a.capabilities.intersection(solver, &b.capabilities);
            meet.vars = a.capabilities.combined_sources(&b.capabilities);
            meet
        });
        let codomain = Box::new(CompactType::merge(solver, pol, *a.codomain, *b.codomain));
        // The domain merges **contravariantly** and as one ordinary position — there is no
        // domain lattice left to consult, because a `fun` slot holds one domain. What was a
        // join or meet of candidate *sets* is now the same `CompactType::merge` every other
        // position gets.
        let domain = Box::new(CompactType::merge(
            solver,
            !pol,
            (*a.domain).clone(),
            (*b.domain).clone(),
        ));
        // **Distinct domains have no common data-function type.** A domain is the data, so
        // two collections over different domains share no type at all, and there is no sum
        // above them either — entering one is a term. The merge above has put both domains
        // in one position; several *denoted* domains there is exactly that conflict, and it
        // is what `[1] if c else [2, 3]` must report instead of quietly acquiring a sum.
        // **A data domain's refinements are part of it**, and the guard below cannot see
        // them, because it reads the position *after* the merge: a contravariant meet unions
        // refinements, so `{𝑑 | 𝑝}` and `𝑑` arrive as two domains and leave as one. Distinct
        // *shapes* survive the meet and are counted; a distinct refinement is resolved by it,
        // and the join then denotes a collection filtered by a predicate only one side owed.
        //
        // Compared on the inputs for that reason. Their refinement lists are compared rather
        // than the whole positions, which would demand representational identity the meet
        // exists to smooth over — variable ids and slot order among them.
        // Recorded whatever the kind is, because an unpinned one can still become `Data`
        // and the meet has already erased the evidence by the time it does. An earlier
        // combination outranks this one: it is the pair that first had no common answer.
        let combined = a
            .combined
            .clone()
            .or_else(|| b.combined.clone())
            .or_else(|| {
                data_domains_disagree(&a.domain, &b.domain)
                    .then(|| CombinedDomains::new((*a.domain).clone(), (*b.domain).clone()))
            });
        let kind = a.kind.clone().join(b.kind.clone());
        let binders = merge_binders(solver, pol, &a.binders, &b.binders);

        // A domain disagreement is a fact about the **domains**, so it is recorded beside
        // the kind rather than inside it: the kind still says what the function is, and the
        // flag says the arms are over data that has no common answer.
        let domains_disagree = a.domains_disagree
            || b.domains_disagree
            || (kind.is_data()
                && (combined.is_some() || denoted_domains(&domain).is_some_and(|ds| ds.len() > 1)));
        CompactFun {
            binder,
            kind,

            binders,
            capabilities,
            domains_disagree,
            domain,
            combined,
            codomain,
        }
    }
}

/// Where the concrete contributions at a position were born: the origin of each bound whose
/// bounding side is a type rather than a variable ([`crate::ccl::infer_var::Bound::origin`]),
/// unioned as positions merge.
///
/// Closing an edge over a stored bound keeps the bound's origin, so a contribution copied to
/// another variable names where it was born. Two positions failing at one set of births meet
/// one conflict, though no variable links them. A contribution compacted from a type no bound
/// holds, or from a bound with no origin, leaves the births unknown.
///
/// Every two values are equal: positions holding the same types are one position whatever
/// their contributions' births, so the field changes no comparison compaction makes.
///
/// Only a failure reported at a position reads them, so only a compaction that asks collects
/// them ([`compact_type_with_origins`]); every other position's are empty. A position holds as
/// many births as contributions reach it, and a chain of conditionals reaches each with all of
/// the chain's, so collecting them on every compaction costs a copy of the chain per position.
#[derive(Debug, Clone, Default)]
pub struct ContributionOrigins {
    born: BTreeMap<BornAt, Vec<Type>>,
    unknown: bool,
}

/// One birth [`ContributionOrigins`] records: an expression, or a bound or requirement written
/// in a polymorphic type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum BornAt {
    Node(crate::ccl::provenance::NodeId),
    Written(chl_parser::source_map::FileId, usize, usize),
}

impl PartialEq for ContributionOrigins {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl ContributionOrigins {
    /// A contribution compacted from a type no bound holds.
    fn unknown() -> Self {
        ContributionOrigins {
            born: BTreeMap::new(),
            unknown: true,
        }
    }

    /// A contribution a bound recorded at `origin`.
    fn born_at(origin: Option<crate::ccl::infer_var::Origin>, ty: &Type) -> Self {
        match origin {
            Some(crate::ccl::infer_var::Origin::Node(node)) => ContributionOrigins {
                born: BTreeMap::from([(BornAt::Node(node), vec![ty.clone()])]),
                unknown: false,
            },
            Some(crate::ccl::infer_var::Origin::Written(at)) => ContributionOrigins {
                born: BTreeMap::from([(
                    BornAt::Written(at.file, at.start, at.end),
                    vec![ty.clone()],
                )]),
                unknown: false,
            },
            None => Self::unknown(),
        }
    }

    fn union(mut self, other: Self) -> Self {
        for (at, types) in other.born {
            let held = self.born.entry(at).or_default();
            for ty in types {
                if !held.contains(&ty) {
                    held.push(ty);
                }
            }
        }
        self.unknown |= other.unknown;
        self
    }

    /// The births, or `None` where some contribution's is unknown or there is none.
    pub fn known(&self) -> Option<BTreeSet<BornAt>> {
        (!self.unknown && !self.born.is_empty()).then(|| self.born.keys().copied().collect())
    }

    /// Each known birth and the bound recorded there, including known births of a
    /// position whose other contributions have no origin.
    pub fn contributions(&self) -> impl Iterator<Item = (crate::ccl::infer_var::Origin, &Type)> {
        self.born.iter().flat_map(|(at, types)| {
            let origin = match *at {
                BornAt::Node(node) => crate::ccl::infer_var::Origin::Node(node),
                BornAt::Written(file, start, end) => crate::ccl::infer_var::Origin::Written(
                    chl_parser::ast::Span::new(file, start, end),
                ),
            };
            types.iter().map(move |ty| (origin, ty))
        })
    }
}

/// Flat per-position representation of a type.
///
/// At positive position, this conceptually represents a *union* of the
/// listed components (`vars ⊔ atoms ⊔ rec ⊔ fun`). At negative
/// position, an *intersection*. Cambra's output type system supports
/// neither directly, so [`coalesce_compact`](super::coalesce::coalesce_compact)
/// picks a single concrete type from these bag-of-types contributions and
/// errors on conflict.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct CompactType {
    /// Variable contributions from this position. Multiple variables
    /// can co-occur (e.g. when two projection morphisms both flow into
    /// the same parameter, both record-vars accumulate here).
    pub vars: BTreeSet<InferVarId>,
    /// Atomic-type contributions.
    pub atoms: BTreeSet<AtomKey>,
    /// Record fields, if any. At positive polarity these are
    /// intersected (kept only when both sides have the field); at
    /// negative, unioned (kept when either side has the field).
    ///
    /// `None` and `Some(empty)` are **distinct** and both load-bearing in
    /// [`merge`](Self::merge): `None` means "no record component here" and
    /// acts as the merge *identity* (the other side passes through
    /// untouched — it imposes nothing, i.e. ⊤). `Some(map)` means a record
    /// shape is present; `Some(empty)` specifically arises from
    /// *intersecting* two disjoint field sets at positive polarity and is
    /// the *absorbing* element, not the identity. Collapsing to a bare
    /// `BTreeMap` would conflate the two, and the intersect identity (⊤)
    /// has no finite-map representation anyway.
    pub rec: Option<BTreeMap<FieldKey, CompactType>>,
    /// The width of the tuple whose positions `rec` holds, present exactly when `rec` is
    /// index-keyed. The key sets already merge as the positions do (a negative merge's union
    /// of two prefixes is the longer prefix, a positive merge's intersection the shorter), so
    /// the width is what `rec` cannot say: whether those positions are all of the tuple's.
    pub width: Option<TupleWidth>,
    /// Variant tags, if any. The polarities are the **dual** of `rec`:
    /// at positive polarity tags are *unioned* (a producer of `[A]` or
    /// `[B]` could emit `[A, B]`); at negative polarity tags are
    /// *intersected* (a consumer accepting `[A, B]` AND `[B, C]` only
    /// reliably handles `[B]`). Payload merge for matching tags uses
    /// the same polarity as the outer merge (covariant depth).
    ///
    /// `None` vs `Some(empty)` carry the same distinct meanings as for
    /// [`rec`](Self::rec) — `None` is the merge identity, `Some(empty)`
    /// the absorbing element (here from intersecting disjoint tag sets at
    /// negative polarity).
    pub var: Option<CompactVariant>,
    /// Function shape, if any: see [`CompactFun`]. Carries the Pi binder, the merged
    /// [`KindPin`], the [`CompactTypeKind`], and the codomain. Recursively merged
    /// with polarity flip on the domain. Plain functions *and* dependent sums both
    /// live here — one slot, so the two ways a sum reaches a position (directly, and
    /// as the domain a consumed sum named) merge instead of colliding.
    pub fun: Option<CompactFun>,
    /// Refinement contributions at this position — the same
    /// [`RefinementSet`](crate::ccl::RefinementSet) the materialized `Type`
    /// carries, so flattening and coalescing agree on what a refinement set *is*
    /// rather than each keeping its own bag. A refinement set is width-subtyped
    /// exactly like `rec`: more refinements ⇒ subtype (`{T | p, q} <: {T | p}`), so
    /// at positive polarity the sets are *intersected* and at negative
    /// *unioned* (see [`CompactType::merge`]).
    ///
    /// `None` and `Some(empty)` are **distinct**, the same distinction
    /// [`rec`](Self::rec) draws and for the same reason. `None` is "no refinement
    /// contribution here" and is the merge identity: a hole imposes nothing, and
    /// a bare variable's content is its identity alone
    /// ([`CompactType::from_var`]). `Some(empty)` is a *value* that guarantees
    /// nothing, which is absorbing under the positive intersect — `Int` joined
    /// with `{Int | p}` really is `Int`. Collapsing the two makes a bare
    /// variable erase the refinements a sibling bound established, so every
    /// value-shaped contribution is built from [`CompactType::value`] and only
    /// the two non-values keep the `None`.
    pub refinements: Option<RefinementSet>,
    /// The first two different refinement sets a negative merge unioned here, as their
    /// contributions wrote them. The union is neither set, so a domain conflict reported at
    /// this position names these rather than the union
    /// ([`super::coalesce::CoalesceError::DomainJoinConflict`]).
    pub met_refinements: Option<MetRefinements>,
    /// Place type `(value, domain, kind)`, if a [`Type::History`]
    /// contributed here — a mutable variable (`kind: Overwrite`) or a feed channel
    /// (`kind: Feed`).
    ///
    /// Both children recurse at the **same polarity** as the place type itself: a
    /// history is invariant in both at the constraint level (`constrain_go`
    /// checks both directions when two same-kind place types meet), so by the time
    /// compaction runs both directions' information has already been propagated
    /// onto each child's variables, and compaction only needs a deterministic
    /// materialization, not a second polarity analysis.
    pub history_slot: Option<CompactHistory>,
    /// A dependent tuple, compacted under its earlier components. Plain tuple positions
    /// in `rec` use the same binder coordinates. Equal closed widths merge here, as does
    /// an open prefix meeting a dependent tuple. Materialization removes the earlier
    /// components' binder crossings when no component reads them (`Type::dep_tuple`).
    pub dep_tuple: Option<CompactDepTuple>,
    /// A family, if one contributed here ([`CompactFamily`]): the body compacted under every
    /// binder, as a dependent tuple's later components are under the earlier ones. It stands
    /// only as a nominal type's argument.
    pub family: Option<CompactFamily>,
    /// Nominal contributions, keyed by declaration: each declaration with its arguments,
    /// one position per argument. Two declarations at one position are two shapes, which
    /// [`shapes`](Self::shapes) counts and coalesce reports: a join of two nominal types is
    /// an error (`docs/chl-spec.md`, "A nominal type is opaque"). Each argument compacts
    /// at the polarity [`Variance::polarity`](Variance::polarity)
    /// gives it.
    pub nominal: DeclMap<Vec<CompactType>>,
    /// Two applications of one declaration met here whose arguments at an
    /// [`Invariant`](Variance::Invariant) parameter differ: the
    /// declaration and the two arguments. Both sides of an equality position are one type,
    /// so the join has none, as two collections over different domains have none. Not a
    /// shape: it is the fact the merge found, carried for coalescing to report.
    pub nominal_conflict: Option<(Rc<NominalDecl>, Box<CompactType>, Box<CompactType>)>,
    /// **Kinding** constraints gathered from the variables contributing here —
    /// `α :: 𝐾` for each, conjunctively. Folded in by the variable walk exactly as
    /// its bounds are, and discharged by
    /// [`coalesce_compact`](super::coalesce::coalesce_compact) against the type this
    /// position materializes to. Not polar: a kinding constraint is an assertion about
    /// a resolution, so both merge directions union.
    ///
    /// This slot is why the check needs no side channel. A variable's kinding
    /// constraint reaches the position it determines by the same route its bounds do,
    /// so "check it where the variable resolves" is a local question at coalesce
    /// rather than a list to be drained afterwards.
    pub kinds: Vec<crate::ccl::ty::TypeKind>,
    /// Where the concrete contributions at this position were born. Identity only: it
    /// changes no answer compaction gives.
    pub origins: ContributionOrigins,
    /// The type `let`s that stand around this position ([`TypeLets`]): a codomain's, a
    /// dependent tuple's later component's, a family body's or a history value's, holding the
    /// definitions the walk held there, which read the binder over the position. Not polar:
    /// both merge directions union them.
    pub lets: TypeLets,
}

/// Call `f` on every position directly under `ct`, with its polarity: fields and
/// payloads as `ct`, a function's domain and its binders' kinds opposite, its codomain
/// as `ct`, a history's parts as `ct` (the polarities [`super::simplify_type`] reads).
/// Stops at the first `None`.
pub(super) fn for_each_child(
    ct: &mut CompactType,
    pol: bool,
    f: &mut impl FnMut(&mut CompactType, bool) -> Option<()>,
) -> Option<()> {
    for child in ct.rec.iter_mut().flat_map(|r| r.values_mut()) {
        f(child, pol)?;
    }
    for child in ct.var.iter_mut().flat_map(|v| v.tags.values_mut()) {
        f(child, pol)?;
    }
    for child in ct
        .dep_tuple
        .iter_mut()
        .flat_map(|d| d.components.iter_mut())
    {
        f(child, pol)?;
    }
    if let Some(family) = &mut ct.family {
        for child in family.domains.iter_mut() {
            f(child, pol)?;
        }
        f(&mut family.body, pol)?;
    }
    if let Some(cf) = &mut ct.fun {
        for w in &mut cf.binders {
            match &mut w.type_kind {
                CompactTypeKind::Enumerated(candidates) => {
                    for c in candidates {
                        f(c, !pol)?;
                    }
                }
                CompactTypeKind::SubtypesOf(bound) => f(bound, !pol)?,
                CompactTypeKind::UIntRanges | CompactTypeKind::Type => {}
            }
        }
        f(&mut cf.domain, !pol)?;
        f(&mut cf.codomain, pol)?;
    }
    if let Some(history) = &mut ct.history_slot {
        f(&mut history.value, pol)?;
        f(&mut history.domain, pol)?;
    }
    for (decl, args) in ct.nominal.iter_mut() {
        for (arg, v) in args.iter_mut().zip(decl.sided_variances()) {
            let pol = v.polarity(pol);
            f(arg, pol)?;
        }
    }
    Some(())
}

/// How many positions a tuple contribution has: exactly its listed ones (a [`Type::Tuple`]),
/// or at least them (a [`Type::OpenTuple`]). See `docs/chl-spec.md`, "Tuple width".
///
/// A negative merge is the meet of the types the widths come from. An open tuple is above
/// every closed tuple at least as wide, so the meet of an open width with a closed one is the
/// closed one, and two open widths meet at the longer.
///
/// A positive merge joins, except that two closed tuples of different widths have no join
/// (`docs/chl-spec.md`, "Tuple width"). An open width therefore records the closed width
/// joined under it, so that a second, different closed width conflicts whatever order the
/// three arrive in. A positive merge is the componentwise combination of the shortest width
/// listed, whether any width is open, and the closed widths seen, which is associative and
/// commutative; it is [`Conflict`](Self::Conflict) exactly when two closed widths differ.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TupleWidth {
    /// A closed tuple of this many positions.
    Exactly(usize),
    /// An open tuple listing `listed` positions. `closed` is the closed width a positive
    /// merge joined under it, if one did; a negative merge keeps it only where both sides
    /// agree on it.
    AtLeast {
        listed: usize,
        closed: Option<usize>,
    },
    /// The first two widths found to have no merge. Absorbing.
    Conflict(Box<[TupleWidth; 2]>),
}

impl TupleWidth {
    /// The width of `ty`, a [`Type::Tuple`] or [`Type::OpenTuple`] of `len` positions.
    fn of(open: bool, len: usize) -> Self {
        if open {
            TupleWidth::AtLeast {
                listed: len,
                closed: None,
            }
        } else {
            TupleWidth::Exactly(len)
        }
    }

    /// Merge two widths at polarity `pol`.
    pub(super) fn merge(pol: bool, a: TupleWidth, b: TupleWidth) -> TupleWidth {
        use TupleWidth::{AtLeast, Conflict, Exactly};
        let conflict = |a, b| Conflict(Box::new([a, b]));
        match (a, b) {
            (c @ Conflict(_), _) | (_, c @ Conflict(_)) => c,
            (Exactly(m), Exactly(n)) if m == n => Exactly(m),
            (a @ Exactly(_), b @ Exactly(_)) => conflict(a, b),
            (
                AtLeast {
                    listed: p,
                    closed: c,
                },
                AtLeast {
                    listed: q,
                    closed: d,
                },
            ) if pol => match (c, d) {
                (Some(m), Some(n)) if m != n => conflict(Exactly(m), Exactly(n)),
                _ => AtLeast {
                    listed: p.min(q),
                    closed: c.or(d),
                },
            },
            // `closed` meets flat, so the merge stays idempotent on a width a positive merge
            // built.
            (
                AtLeast {
                    listed: p,
                    closed: c,
                },
                AtLeast {
                    listed: q,
                    closed: d,
                },
            ) => AtLeast {
                listed: p.max(q),
                closed: if c == d { c } else { None },
            },
            (Exactly(n), AtLeast { listed: p, closed })
            | (AtLeast { listed: p, closed }, Exactly(n))
                if pol =>
            {
                match closed {
                    Some(m) if m != n => conflict(Exactly(m), Exactly(n)),
                    _ => AtLeast {
                        listed: n.min(p),
                        closed: Some(n),
                    },
                }
            }
            (Exactly(n), AtLeast { listed: p, .. }) | (AtLeast { listed: p, .. }, Exactly(n))
                if n >= p =>
            {
                Exactly(n)
            }
            (a, b) => conflict(a, b),
        }
    }
}

impl fmt::Display for TupleWidth {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TupleWidth::Exactly(n) => write!(f, "a {n}-tuple"),
            TupleWidth::AtLeast { listed, .. } => {
                write!(f, "a tuple of at least {listed} positions")
            }
            TupleWidth::Conflict(pair) => write!(f, "{} and {}", pair[0], pair[1]),
        }
    }
}

/// A variant contribution: the tag map, and whether the arm set is the whole one.
///
/// The two travel together because they are one fact — "which tags, and is that
/// all of them" — and every operation that reshapes the map has to say what
/// becomes of the [`Openness`]. Compaction is the only place an `Open` demand can
/// be dropped silently (a lost marker turns a `case _:`'s scrutinee demand back
/// into an exact sum), so the coupling is structural rather than by convention.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct CompactVariant {
    pub tags: BTreeMap<FieldKey, CompactType>,
    pub openness: Openness,
}

impl CompactVariant {
    /// A **closed** arm set — every producer of a sum, and every variant
    /// contribution that did not come from an open demand.
    pub fn closed(tags: BTreeMap<FieldKey, CompactType>) -> Self {
        Self {
            tags,
            openness: Openness::Closed,
        }
    }

    /// The openness of two arm sets meeting at one position.
    ///
    /// `Open` survives only when *both* sides are open: an open arm set imposes
    /// no requirement on the tag set, so a closed side meeting it contributes the
    /// requirement and the result is closed. Nothing else could be right at either
    /// polarity — a *producer* is always closed, so a positive merge is closed by
    /// construction. When exactly one side is open, the negative merge keeps the
    /// closed side's tags whole ([`CompactType::merge_variants`]).
    fn meet_openness(a: Openness, b: Openness) -> Openness {
        match (a, b) {
            (Openness::Open, Openness::Open) => Openness::Open,
            _ => Openness::Closed,
        }
    }
}

impl CompactType {
    /// No contribution at all — ⊤. Every slot is the merge identity, including
    /// the refinement slot, so merging this into a position leaves it unchanged. The
    /// two callers are a `Hole` and a dropped spurious-cycle bound; a value with
    /// no refinements is [`Self::value`], not this.
    fn empty() -> Self {
        Self::default()
    }

    /// A contribution that **is** a value, as opposed to the two that are not: a
    /// hole (⊤, no information) and a bare variable ([`Self::from_var`], whose
    /// content is its identity alone). Both of those keep
    /// [`refinements`](Self::refinements) at `None`, the merge identity, which is
    /// what [`Self::default`] gives; a value carries a refinement set even when it is
    /// empty, because "guarantees nothing" is itself information and is absorbing
    /// under the positive intersect.
    ///
    /// Every value-shaped arm of [`compact_go`] builds from this, so the reading
    /// a contribution gets is decided where the contribution is made rather than
    /// re-derived by inspecting it later.
    pub(super) fn value() -> Self {
        Self {
            refinements: Some(RefinementSet::default()),
            ..Self::default()
        }
    }

    /// A covariant refinement that reads a body-local opaque value cannot be promised to
    /// the caller. At a contravariant or invariant position, dropping the refinement would
    /// change what a returned value accepts or where it can be used. Record its escaping
    /// names for the barrier check. Each child's variance composes with `position`.
    fn resolve_barrier_refinements(
        &mut self,
        position: Variance,
        opaque_reads: &impl Fn(&HeldTerm) -> BTreeSet<Name>,
        escaped: &mut Vec<Name>,
    ) {
        debug_assert!(
            position != Variance::Bipolar,
            "a barrier resolution reads each side of a bipolar argument at its own variance"
        );
        match &mut self.refinements {
            Some(r) if position == Variance::Covariant => {
                r.retain(|r| opaque_reads(&r.predicate).is_empty())
            }
            Some(r) => {
                for refinement in r.iter() {
                    for name in opaque_reads(&refinement.predicate) {
                        if !escaped.contains(&name) {
                            escaped.push(name);
                        }
                    }
                }
            }
            None => {}
        }
        let mut visit = |t: &mut CompactType, inner: Variance| {
            t.resolve_barrier_refinements(position.compose(inner), opaque_reads, escaped)
        };
        for t in self.rec.iter_mut().flat_map(|rec| rec.values_mut()) {
            visit(t, Variance::Covariant);
        }
        for t in self.var.iter_mut().flat_map(|v| v.tags.values_mut()) {
            visit(t, Variance::Covariant);
        }
        if let Some(tuple) = &mut self.dep_tuple {
            for component in &mut tuple.components {
                visit(component, Variance::Covariant);
            }
        }
        if let Some(f) = &mut self.fun {
            visit(&mut f.domain, Variance::Contravariant);
            visit(&mut f.codomain, Variance::Covariant);
            if let Some(CombinedDomains(pair)) = &mut f.combined {
                visit(&mut pair.0, Variance::Contravariant);
                visit(&mut pair.1, Variance::Contravariant);
            }
        }
        if let Some(history) = &mut self.history_slot {
            visit(&mut history.value, Variance::Invariant);
            visit(&mut history.domain, Variance::Invariant);
        }
        if let Some(family) = &mut self.family {
            for d in family.domains.iter_mut() {
                visit(d, Variance::Invariant);
            }
            visit(&mut family.body, Variance::Covariant);
        }
        for (decl, args) in self.nominal.iter_mut() {
            let mut args = args.iter_mut();
            for v in &decl.body().variances {
                match v {
                    Variance::Bipolar => {
                        args.next()
                            .into_iter()
                            .for_each(|t| visit(t, Variance::Contravariant));
                        args.next()
                            .into_iter()
                            .for_each(|t| visit(t, Variance::Covariant));
                    }
                    other => args.next().into_iter().for_each(|t| visit(t, *other)),
                }
            }
            debug_assert!(
                args.next().is_none(),
                "a nominal contribution carries one position per variance, two per bipolar one"
            );
        }
        if let Some((_, a, b)) = &mut self.nominal_conflict {
            visit(a, Variance::Invariant);
            visit(b, Variance::Invariant);
        }
    }

    /// [`CompactType::merge`], reachable from the integration tests.
    ///
    /// The merge is `pub(super)` because it is the bound fold's step and nothing
    /// outside the solver has a bound list to fold; `tests/differential_oracle.rs`
    /// folds one anyway, to diff each step against the model's `merge`. The
    /// feature gate adds this door rather than widening the merge's own
    /// visibility, so the production configuration is the ungated one.
    #[cfg(any(test, feature = "test-helpers"))]
    pub fn merge_bounds(
        solver: &mut Solver,
        pol: bool,
        lhs: CompactType,
        rhs: CompactType,
    ) -> CompactType {
        Self::merge(solver, pol, lhs, rhs)
    }

    /// How many **shapes** this position names: an atom, a record, a variant, a function, a
    /// history.
    ///
    /// [`coalesce_compact_go`](super::coalesce) materializes a position from exactly one of
    /// them and reports two as `CoalesceError::IncompatibleBounds` at either polarity, because
    /// the merge unions contributions rather than reconciling them.
    ///
    /// **Every witness atom is one shape between them**, not one each. A reference resolves
    /// against the enclosing scope rather than against its neighbours, so several names at one
    /// position are one index and the rest are spellings from the routes it arrived by — the
    /// position materializes as a single `Type::WitnessRef`. Two names *both* in scope is a
    /// real conflict, and `CoalesceError::WitnessScope` reports it there, where the scope is
    /// known; counting them here instead would read a re-spelled domain as a conflict.
    ///
    /// Two more things that look like a second shape are not. Refinements ride the one shape
    /// there is, so `{Int | p}` names one; and a disagreeing pair of data domains sits inside
    /// the function, which materializes as a Σ over the operands rather than as an error.
    pub(super) fn shapes(&self) -> usize {
        let CompactType {
            vars: _,
            kinds: _,
            atoms,
            rec,
            width: _,
            var,
            fun,
            refinements: _,
            history_slot,
            dep_tuple,
            family,
            nominal,
            nominal_conflict: _,
            met_refinements: _,
            origins: _,
            // The type `let`s around a position wrap it; they are not content.
            lets: _,
        } = self;
        let is_witness = |a: &&AtomKey| matches!(a, AtomKey::Witness(_));
        atoms.iter().filter(|a| !is_witness(a)).count()
            + usize::from(atoms.iter().any(|a| is_witness(&a)))
            + usize::from(rec.is_some())
            + usize::from(var.is_some())
            + usize::from(fun.is_some())
            + usize::from(history_slot.is_some())
            + usize::from(dep_tuple.is_some())
            + usize::from(family.is_some())
            + nominal.len()
    }

    /// Does this position, or any below it, name two shapes where coalesce admits one?
    fn conflicted(&self) -> bool {
        self.shapes() > 1
            || matches!(self.width, Some(TupleWidth::Conflict(_)))
            || self.rec.iter().flatten().any(|(_, t)| t.conflicted())
            || self
                .dep_tuple
                .iter()
                .flat_map(|d| &d.components)
                .any(Self::conflicted)
            || self
                .family
                .iter()
                .any(|f| f.domains.iter().any(Self::conflicted) || f.body.conflicted())
            || self
                .var
                .iter()
                .flat_map(|v| v.tags.values())
                .any(Self::conflicted)
            || self
                .fun
                .as_ref()
                .is_some_and(|f| f.domain.conflicted() || f.codomain.conflicted())
            || self
                .history_slot
                .as_ref()
                .is_some_and(|h| h.value.conflicted() || h.domain.conflicted())
            || self
                .nominal
                .values()
                .any(|args| args.iter().any(Self::conflicted))
    }

    /// Does this position name a type? Exactly one shape here, and no conflict below.
    ///
    /// **Zero shapes is not a type either.** An unconstrained position imposes nothing, which
    /// is the merge's identity rather than a type — `merge` leaves it untouched at either
    /// polarity — and coalesce materializes it as an unresolved [`Type::Infer`], or reports
    /// `UnresolvedInfer` where not even a variable remains.
    ///
    /// A *child* may name zero: a record field nothing has constrained materializes as that
    /// `Infer` and the record is a type all the same. Only a conflict below disqualifies one,
    /// which is why the recursion asks [`conflicted`](Self::conflicted) and not this.
    pub(super) fn denotes_a_type(&self) -> bool {
        self.shapes() == 1 && !self.conflicted()
    }

    /// Test positive-merge absorption using `equiv`, not full structural equality.
    /// Both operands must satisfy `denotes_a_type`; callers establish that precondition,
    /// and the assertion checks it only in debug builds. An empty position is the merge
    /// identity and would otherwise absorb into every target without denoting a type.
    ///
    /// The result describes the compact representation. Interpreting it as materialized
    /// subtyping requires further hypotheses beyond `denotes_a_type`; see
    /// `formal/design.md`, "Rust absorption checks". `equiv` excludes variable provenance,
    /// so merging variable sets does not by itself prevent absorption.
    pub(super) fn is_below(&self, solver: &mut Solver, other: &CompactType) -> bool {
        debug_assert!(
            self.denotes_a_type() && other.denotes_a_type(),
            "is_below reads both operands as types at a fixed polarity: a position naming two \
             shapes absorbs every candidate, and one naming none absorbs into every parameter"
        );
        CompactType::merge(solver, true, self.clone(), other.clone()).equiv(other)
    }

    /// Are these two `Enumerated` candidates one domain? They are where they materialize as
    /// one type: [`equiv`](Self::equiv), except that a position naming no shape materializes
    /// as one of its variables, so there the variables compare too. Structural equality
    /// would tell apart two spellings of one domain whose positions merely gathered different
    /// variables, and a meet of two kinds would then drop the domain both name.
    fn same_candidate(&self, other: &CompactType) -> bool {
        self.equiv_in(other, Comparison::Candidate)
    }

    /// Components of one closed tuple. Plain and dependent contributions that agree
    /// componentwise denote that tuple, including when both occupy this position.
    fn closed_tuple(&self, comparison: Comparison) -> Option<Vec<&CompactType>> {
        let plain = self.rec.as_ref().filter(|rec| {
            self.width == Some(TupleWidth::Exactly(rec.len()))
                && rec
                    .keys()
                    .enumerate()
                    .all(|(i, k)| *k == FieldKey::Index(i))
        });
        match (plain, &self.dep_tuple) {
            (Some(rec), None) => Some(rec.values().collect()),
            (None, Some(dep)) if self.rec.is_none() && self.width.is_none() => {
                Some(dep.components.iter().collect())
            }
            (Some(rec), Some(dep))
                if rec.len() == dep.components.len()
                    && rec
                        .values()
                        .zip(&dep.components)
                        .all(|(x, y)| x.equiv_in(y, comparison)) =>
            {
                Some(dep.components.iter().collect())
            }
            _ => None,
        }
    }

    /// Compare represented shape while ignoring `vars`, kinding constraints, `nominal_conflict`
    /// and the function's `combined` diagnostic snapshot. Child compact positions recurse
    /// through this relation, so ignored variable provenance does not reappear below a slot.
    ///
    /// Function names, kinds, binder identities/kinds and `domains_disagree` still compare.
    /// Variant openness and history kind also remain significant. This is neither a general
    /// semantic-equivalence test nor the smaller Lean model's `equiv` relation; see
    /// `formal/design.md`, "Why the model carries `CompactTy` at all".
    pub(super) fn equiv(&self, other: &CompactType) -> bool {
        self.equiv_in(other, Comparison::Shape)
    }

    fn equiv_in(&self, other: &CompactType, comparison: Comparison) -> bool {
        if comparison == Comparison::DataDomain {
            let names_only = |ct: &CompactType| {
                let o = ct.occupied();
                (o.atoms == 0 && o.fun.is_none() && !o.others)
                    || ct.atoms.iter().any(|x| matches!(x, AtomKey::Witness(_)))
            };
            if names_only(self) || names_only(other) {
                return true;
            }
        }

        if comparison == Comparison::Candidate
            && self.shapes() == 0
            && other.shapes() == 0
            && self.vars != other.vars
        {
            return false;
        }
        let CompactType {
            vars: _,
            kinds: _,
            atoms,
            rec,
            width,
            var,
            fun,
            refinements,
            history_slot,
            dep_tuple,
            family,
            nominal,
            nominal_conflict: _,
            met_refinements: _,
            origins: _,
            lets,
        } = self;
        // `atoms` and `refinements` hold no position, so structural equality on those is
        // already denotational — the first is a `BTreeSet` and the second a set of terms.
        // Every slot that *does* hold one recurses, or the excluded `vars` would come back
        // one level down.
        let keyed = |x: &BTreeMap<FieldKey, CompactType>, y: &BTreeMap<FieldKey, CompactType>| {
            x.len() == y.len()
                && x.iter()
                    .all(|(k, v)| y.get(k).is_some_and(|w| v.equiv_in(w, comparison)))
        };
        // **A plain tuple and a dependent tuple of one arity are one tuple** where their
        // components are: a dependent tuple whose components read no earlier one is the plain
        // tuple (`Type::dep_tuple`). A component that does read one is closed deeper than the
        // plain tuple's, so it compares unequal and the two stay two.
        let tuples = match (
            self.closed_tuple(comparison),
            other.closed_tuple(comparison),
        ) {
            (Some(a), Some(b)) => {
                Some(a.len() == b.len() && a.iter().zip(&b).all(|(x, y)| x.equiv_in(y, comparison)))
            }
            _ => None,
        };
        atoms == &other.atoms
            && refinements == &other.refinements
            && lets == &other.lets
            && tuples.unwrap_or_else(|| {
                width == &other.width
                    && match (dep_tuple, &other.dep_tuple) {
                        (None, None) => true,
                        (Some(a), Some(b)) => {
                            a.components.len() == b.components.len()
                                && a.components
                                    .iter()
                                    .zip(&b.components)
                                    .all(|(x, y)| x.equiv_in(y, comparison))
                        }
                        _ => false,
                    }
                    && match (rec, &other.rec) {
                        (None, None) => true,
                        (Some(x), Some(y)) => keyed(x, y),
                        _ => false,
                    }
            })
            && match (family, &other.family) {
                (None, None) => true,
                (Some(a), Some(b)) => {
                    a.domains.len() == b.domains.len()
                        && a.domains
                            .iter()
                            .zip(&b.domains)
                            .all(|(x, y)| x.equiv_in(y, comparison))
                        && a.body.equiv_in(&b.body, comparison)
                }
                _ => false,
            }
            && match (var, &other.var) {
                (None, None) => true,
                (Some(a), Some(b)) => a.openness == b.openness && keyed(&a.tags, &b.tags),
                _ => false,
            }
            && match (history_slot, &other.history_slot) {
                (None, None) => true,
                (Some(a), Some(b)) => {
                    (comparison == Comparison::DataDomain || a.name == b.name)
                        && a.kind == b.kind
                        && a.value.equiv_in(&b.value, comparison)
                        && a.domain.equiv_in(&b.domain, comparison)
                }
                _ => false,
            }
            && nominal.len() == other.nominal.len()
            && nominal.iter().all(|(decl, args)| {
                other.nominal.get(decl).is_some_and(|args2| {
                    args.len() == args2.len()
                        && args
                            .iter()
                            .zip(args2)
                            .all(|(a, b)| a.equiv_in(b, comparison))
                })
            })
            && match (fun, &other.fun) {
                (None, None) => true,
                (Some(a), Some(b)) => {
                    // In a data domain, two kinds that still admit a common kind are pending: one
                    // unpinned, or `Data` beside `Plain` or a sum (`KindPin::join`).
                    let kind_pending = comparison == Comparison::DataDomain
                        && (a.kind != b.kind || a.kind == KindPin::Unpinned)
                        && a.kind.clone().join(b.kind.clone()) != KindPin::Conflict;
                    (comparison == Comparison::DataDomain || a.binder == b.binder)
                        && (kind_pending || a.kind == b.kind)
                        && (kind_pending
                            || (a.domains_disagree == b.domains_disagree
                                && a.binders.len() == b.binders.len()
                                && a.binders.iter().zip(&b.binders).all(|(x, y)| {
                                    (comparison == Comparison::DataDomain || x.id == y.id)
                                        && x.type_kind.equiv_in(&y.type_kind, comparison)
                                })))
                        && a.domain.equiv_in(&b.domain, comparison)
                        && a.codomain.equiv_in(&b.codomain, comparison)
                }
                _ => false,
            }
    }

    /// Merge two CompactTypes at the given polarity.
    ///
    /// - `vars`, `atoms`: union (always).
    /// - `rec`: at positive polarity, *intersect* keys (a value of both
    ///   `{a, b}` and `{a, c}` is reliably only `{a}`); at negative,
    ///   *union* keys.
    /// - `fun`: recursively merge each side, flipping polarity on the
    ///   domain.
    ///
    /// - `refinements`: `None` is the identity; two present sets intersect at
    ///   positive polarity and union at negative
    ///   ([`merge_refinements`](Self::merge_refinements)).
    pub(super) fn merge(
        solver: &mut Solver,
        pol: bool,
        lhs: CompactType,
        rhs: CompactType,
    ) -> CompactType {
        if lhs.imposes_nothing() {
            return rhs.absorbing_vars_of(lhs);
        }
        if rhs.imposes_nothing() {
            return lhs.absorbing_vars_of(rhs);
        }
        // Sums share the function slot with plain functions. Its kind merge retains
        // boxed/plain conflicts; this merge neither introduces nor dissolves a sum.
        // See `src/ccl/design/type-inference.md`, "How a sum flows through the solver".
        let vars = union_into_larger(lhs.vars, rhs.vars);
        let (lhs_origins, rhs_origins) = (lhs.origins, rhs.origins);
        let (lhs_lets, rhs_lets) = (lhs.lets, rhs.lets);
        #[allow(clippy::mutable_key_type)]
        // `AtomKey::Witness` holds a `RefCell` kind; ordering reads its `uid` alone.
        let mut atoms = lhs.atoms;
        atoms.extend(rhs.atoms);
        let rec = match (lhs.rec, rhs.rec) {
            // `None` is the identity: a position with no record component
            // imposes nothing, so the other side passes through. A present
            // `Some(empty)` is *not* identity — see the `rec` field docs.
            (None, r) | (r, None) => r,
            (Some(a), Some(b)) => Some(Self::merge_records(solver, pol, a, b)),
        };
        let width = match (lhs.width, rhs.width) {
            (None, w) | (w, None) => w,
            (Some(a), Some(b)) => Some(TupleWidth::merge(pol, a, b)),
        };
        let var = match (lhs.var, rhs.var) {
            (None, v) | (v, None) => v,
            (Some(a), Some(b)) => Some(Self::merge_variants(solver, pol, a, b)),
        };
        let fun = match (lhs.fun, rhs.fun) {
            (None, f) | (f, None) => f,
            (Some(a), Some(b)) => Some(CompactFun::merge(solver, pol, a, b)),
        };
        // Component by component, as `constrain_go` relates two dependent tuples: the
        // components are keyed by position, and a name is either side's spelling.
        let dep_tuple = match (lhs.dep_tuple, rhs.dep_tuple) {
            (None, d) | (d, None) => d,
            (Some(a), Some(b)) => {
                assert_eq!(
                    a.components.len(),
                    b.components.len(),
                    "two dependent tuples of different lengths met at one position: a key of \
                     one arity flowing into a collection of another"
                );
                Some(CompactDepTuple {
                    names: a
                        .names
                        .into_iter()
                        .zip(b.names)
                        .map(|(x, y)| x.or(y))
                        .collect(),
                    components: a
                        .components
                        .into_iter()
                        .zip(b.components)
                        .map(|(x, y)| Self::merge(solver, pol, x, y))
                        .collect(),
                })
            }
        };
        // Binder by binder and then the body, as `constrain_go` relates two families: the
        // binders are keyed by position, and a name is either side's spelling.
        let family = match (lhs.family, rhs.family) {
            (None, f) | (f, None) => f,
            (Some(a), Some(b)) => {
                assert_eq!(
                    a.domains.len(),
                    b.domains.len(),
                    "two families of different arities met at one position: an argument of one \
                     family parameter flowing into another's"
                );
                Some(CompactFamily {
                    names: a
                        .names
                        .into_iter()
                        .zip(b.names)
                        .map(|(x, y)| x.or(y))
                        .collect(),
                    domains: a
                        .domains
                        .into_iter()
                        .zip(b.domains)
                        .map(|(x, y)| Self::merge(solver, pol, x, y))
                        .collect(),
                    body: Box::new(Self::merge(solver, pol, *a.body, *b.body)),
                })
            }
        };
        // The union a negative merge forms is neither set it unions, so the first two
        // different sets are kept beside it for a conflict to name.
        let met_refinements = lhs.met_refinements.or(rhs.met_refinements).or_else(|| {
            match (&lhs.refinements, &rhs.refinements) {
                (Some(a), Some(b)) if !pol && a != b => {
                    Some(MetRefinements(Box::new((a.clone(), b.clone()))))
                }
                _ => None,
            }
        });
        let refinements = match (lhs.refinements, rhs.refinements) {
            // `None` is the identity, exactly as for the shape slots above.
            (None, r) | (r, None) => r,
            (Some(a), Some(b)) => Some(Self::merge_refinements(pol, a, b)),
        };
        // Conjunction at both polarities: the position must satisfy every kinding
        // constraint of every variable that determines it. Deduplicated so a variable
        // reached twice through the bound graph does not grow the list.
        let mut kinds = lhs.kinds;
        for k in rhs.kinds {
            if !kinds.contains(&k) {
                kinds.push(k);
            }
        }
        // History children merge componentwise at the outer polarity
        // (invariance was already enforced when the constraint edges were
        // recorded). Two histories at one position share a kind — a mutable variable and a
        // feed never meet here (the constraint solver's kind-guarded
        // history/history rule rejects that), so keep either side's kind.
        let history_slot = match (lhs.history_slot, rhs.history_slot) {
            (None, m) | (m, None) => m,
            (Some(a), Some(b)) => {
                debug_assert_eq!(
                    a.kind, b.kind,
                    "compaction merged histories of different kinds"
                );
                Some(CompactHistory {
                    // Either side's binder, as a function's merge takes `na.or(nb)`.
                    name: a.name.or(b.name),
                    value: Box::new(Self::merge(solver, pol, *a.value, *b.value)),
                    domain: Box::new(Self::merge(solver, pol, *a.domain, *b.domain)),
                    kind: a.kind,
                })
            }
        };
        // Arguments of one declaration merge side by side, each at the polarity its
        // variance gives it (`NominalDecl::sided_variances`), so a bipolar argument's input
        // sides meet where its output sides join. Two declarations stay apart, as two
        // shapes. Arguments at an invariant parameter that differ have no common answer,
        // which the merge erases, so it is recorded from the inputs, as a data domain's is.
        let mut nominal_conflict = lhs.nominal_conflict.or(rhs.nominal_conflict);
        let mut nominal = lhs.nominal;
        for (decl, args) in rhs.nominal {
            let merged = match nominal.remove(&decl) {
                None => args,
                Some(mine) => mine
                    .into_iter()
                    .zip(args)
                    .zip(decl.sided_variances())
                    .map(|((a, b), v)| {
                        if v == Variance::Invariant
                            && nominal_conflict.is_none()
                            && data_domains_disagree(&a, &b)
                        {
                            nominal_conflict =
                                Some((decl.clone(), Box::new(a.clone()), Box::new(b.clone())));
                        }
                        Self::merge(solver, v.polarity(pol), a, b)
                    })
                    .collect(),
            };
            nominal.insert(decl, merged);
        }
        // Positional components compact under the positions before them in both tuple
        // presentations. Equal closed widths merge component by component; an open prefix
        // meets a dependent tuple at the latter's closed width.
        let (rec, width, dep_tuple) = match (rec, width, dep_tuple) {
            (Some(positions), Some(width), Some(mut dep))
                if match width {
                    TupleWidth::Exactly(n) => n == dep.components.len(),
                    TupleWidth::AtLeast { listed, .. } => !pol && listed <= dep.components.len(),
                    TupleWidth::Conflict(_) => false,
                } && positions.keys().all(|key| match key {
                    FieldKey::Index(i) => *i < dep.components.len(),
                    _ => false,
                }) =>
            {
                for (key, ct) in positions {
                    let FieldKey::Index(i) = key else {
                        unreachable!("an open tuple's positions are indices")
                    };
                    let component = std::mem::replace(&mut dep.components[i], CompactType::value());
                    dep.components[i] = Self::merge(solver, pol, component, ct);
                }
                (None, None, Some(dep))
            }
            other => other,
        };
        CompactType {
            vars,
            atoms,
            kinds,
            rec,
            width,
            var,
            fun,
            refinements,
            history_slot,
            dep_tuple,
            family,
            nominal,
            nominal_conflict,
            met_refinements,
            origins: lhs_origins.union(rhs_origins),
            lets: lhs_lets.union(rhs_lets),
        }
    }

    /// Whether this contribution says nothing about the position at all — an
    /// unresolved variable and nothing else.
    ///
    /// Every component's `None` already acts as its own merge identity, so the
    /// per-slot merges pass an empty contribution through unchanged; this
    /// whole-contribution test exists for the cross-slot Σ laws, which must not
    /// fire against a side that says nothing.
    ///
    /// The variables themselves are still carried across by
    /// [`absorbing_vars_of`](Self::absorbing_vars_of); they are this
    /// contribution's only content, and they join at every polarity.
    pub(super) fn imposes_nothing(&self) -> bool {
        let CompactType {
            vars: _,
            atoms,
            rec,
            width: _,
            var,
            fun,
            refinements,
            history_slot,
            dep_tuple,
            family,
            kinds,
            nominal,
            nominal_conflict: _,
            met_refinements: _,
            origins: _,
            lets: _,
        } = self;
        atoms.is_empty()
            && rec.is_none()
            && var.is_none()
            && fun.is_none()
            && refinements.is_none()
            && history_slot.is_none()
            && dep_tuple.is_none()
            && family.is_none()
            && nominal.is_empty()
            && kinds.is_empty()
    }

    /// Take the variable identities of a contribution that
    /// [`imposes_nothing`](Self::imposes_nothing), leaving everything else as-is.
    fn absorbing_vars_of(mut self, identity: CompactType) -> CompactType {
        self.vars = union_into_larger(std::mem::take(&mut self.vars), identity.vars);
        self.origins = self.origins.union(identity.origins);
        self.lets = std::mem::take(&mut self.lets).union(identity.lets);
        self
    }
    fn merge_refinements(pol: bool, lhs: RefinementSet, rhs: RefinementSet) -> RefinementSet {
        if pol {
            // The types are being unioned, so the refinements should be intersected.
            lhs.intersect(&rhs)
        } else {
            // The types are being intersected, so the refinements should be unioned.
            lhs.union(&rhs)
        }
    }

    /// Merge two variant-tag maps. Variant width-sub is the **dual** of
    /// records: at positive polarity tags are *unioned* (a producer of
    /// `[A]` OR `[B]` could emit either), at negative polarity they are
    /// *intersected* (a consumer accepting `[A,B]` AND `[B,C]` only
    /// reliably handles `[B]`). Payload depth at matching tags is
    /// covariant — payloads recurse at the outer polarity `pol`, not
    /// flipped.
    ///
    /// At negative polarity an open side names no requirement on the tag set, so
    /// where exactly one side is open the meet is the closed side's tags, each
    /// payload met with the open side's payload where it names the tag too. An open
    /// `case _:` demand meeting a closed value keeps every tag the value carries.
    fn merge_variants(
        solver: &mut Solver,
        pol: bool,
        lhs: CompactVariant,
        rhs: CompactVariant,
    ) -> CompactVariant {
        let openness = CompactVariant::meet_openness(lhs.openness, rhs.openness);
        let tags = match (pol, lhs.openness, rhs.openness) {
            (false, Openness::Closed, Openness::Open) => {
                Self::meet_into_closed(solver, lhs.tags, &rhs.tags, false)
            }
            (false, Openness::Open, Openness::Closed) => {
                Self::meet_into_closed(solver, rhs.tags, &lhs.tags, true)
            }
            // Two open demands each require nothing of the tags the other names, so their meet
            // keeps every tag either names, with each payload met where both name it.
            (false, Openness::Open, Openness::Open) => {
                Self::merge_keyed(solver, false, pol, lhs.tags, rhs.tags)
            }
            // Variants invert the set-op vs records (so `!pol` selects
            // intersect-vs-union) but keep payload polarity at the outer
            // `pol` (covariant depth, same as records).
            _ => Self::merge_keyed(solver, !pol, pol, lhs.tags, rhs.tags),
        };
        CompactVariant { openness, tags }
    }

    /// The closed side's tags of a negative variant meet, each payload met with the
    /// open side's where `open` names the tag too. `open_first` keeps the operands of
    /// each payload merge in the order the variants were given.
    fn meet_into_closed(
        solver: &mut Solver,
        closed: BTreeMap<FieldKey, CompactType>,
        open: &BTreeMap<FieldKey, CompactType>,
        open_first: bool,
    ) -> BTreeMap<FieldKey, CompactType> {
        closed
            .into_iter()
            .map(|(k, v)| {
                let merged = match open.get(&k) {
                    Some(o) if open_first => Self::merge(solver, false, o.clone(), v),
                    Some(o) => Self::merge(solver, false, v, o.clone()),
                    None => v,
                };
                (k, merged)
            })
            .collect()
    }

    /// Merge two record-field maps. At positive polarity fields are
    /// *intersected* (the union of two record values has at least the
    /// fields common to both), at negative polarity they are *unioned*
    /// (a function accepting both `{a,b}` and `{a,c}` accepts `{a,b,c}`).
    /// Payload depth at matching fields is covariant — payloads recurse
    /// at the outer polarity `pol`.
    fn merge_records(
        solver: &mut Solver,
        pol: bool,
        lhs: BTreeMap<FieldKey, CompactType>,
        rhs: BTreeMap<FieldKey, CompactType>,
    ) -> BTreeMap<FieldKey, CompactType> {
        // For records the set-op aligns with polarity (pos = intersect)
        // and payload polarity also tracks `pol` (covariant depth).
        Self::merge_keyed(solver, pol, pol, lhs, rhs)
    }

    /// Shared keyed-merge skeleton used by both records and variants.
    ///
    /// The two flags are independent because the relationship between
    /// the outer polarity and the *set operation on keys* differs
    /// between records (pos = intersect) and variants (pos = union),
    /// while the relationship between the outer polarity and *payload
    /// recursion* is the same in both (covariant depth, recurse at
    /// outer polarity).
    ///
    /// - `intersect_keys = true`: keep only keys present on both sides.
    /// - `intersect_keys = false`: keep keys present on either side.
    /// - `payload_pol`: polarity passed to the recursive
    ///   [`CompactType::merge`] for matching payloads.
    ///
    /// See [`Self::merge_records`] and [`Self::merge_variants`] for how
    /// outer polarity maps onto these two flags at each call site.
    fn merge_keyed<K: Ord + Clone>(
        solver: &mut Solver,
        intersect_keys: bool,
        payload_pol: bool,
        lhs: BTreeMap<K, CompactType>,
        rhs: BTreeMap<K, CompactType>,
    ) -> BTreeMap<K, CompactType> {
        let mut out = BTreeMap::new();
        if intersect_keys {
            for (k, v_lhs) in &lhs {
                if let Some(v_rhs) = rhs.get(k) {
                    out.insert(
                        k.clone(),
                        Self::merge(solver, payload_pol, v_lhs.clone(), v_rhs.clone()),
                    );
                }
            }
        } else {
            for (k, v_lhs) in lhs {
                let merged = match rhs.get(&k) {
                    Some(v_rhs) => Self::merge(solver, payload_pol, v_lhs, v_rhs.clone()),
                    None => v_lhs,
                };
                out.insert(k, merged);
            }
            for (k, v_rhs) in rhs {
                out.entry(k).or_insert(v_rhs);
            }
        }
        out
    }

    pub(super) fn from_atom(a: AtomKey) -> Self {
        #[allow(clippy::mutable_key_type)]
        // `AtomKey::Witness` holds a `RefCell` kind; ordering reads its `uid` alone.
        let mut atoms = BTreeSet::new();
        atoms.insert(a);
        Self {
            atoms,
            ..Self::value()
        }
    }

    fn from_var(uid: InferVarId) -> Self {
        let mut vars = BTreeSet::new();
        vars.insert(uid);
        Self {
            vars,
            ..Self::default()
        }
    }
}

/// Compact type with side-table of recursive variable definitions.
///
/// `rec_vars[uid]` holds the bound for a recursive variable; its
/// occurrences in `term` and elsewhere are represented by
/// `CompactType { vars: {uid}, .. }`. The solver rejects residual
/// recursive types at coalesce time (per plan R2), so non-empty
/// `rec_vars` is itself an error condition unless we're handling a
/// user-annotated recursive type — which we don't yet.
#[derive(Debug, Clone)]
pub struct CompactGraph {
    pub term: CompactType,
    pub rec_vars: BTreeMap<InferVarId, CompactType>,
    /// Refinements naming a binder the walk joins over in a position with no join: a
    /// data domain ([`crate::ccl::subst::Mapping::Join`]). Non-empty is an error at
    /// coalesce time, as `rec_vars` is.
    pub join_violations: Vec<JoinViolation>,
    /// The definitions the walk held rather than substituted, which the compacted predicates
    /// read by name ([`CompactLets`]).
    pub lets: Rc<CompactLets>,
}

/// The definitions of the `let` exits a compaction holds rather than substitutes
/// ([`crate::ccl::subst::Mapping::Let`]): one per binder name, in the order held, so a
/// definition reading another type `let`'s binder comes after it. A compacted predicate reads each by
/// name, and coalescing writes each as a `let` around the type ([`CompactLets::over`]).
///
/// Compactions sharing one walk state share these ([`FixedGraph`]), since a memoized value
/// read by a later compaction reads the names an earlier one held.
#[derive(Clone, Debug, Default)]
pub struct CompactLets {
    order: Vec<CompactLet>,
    index: HashMap<Name, usize>,
}

/// One definition a walk holds ([`CompactLets`]).
#[derive(Clone, Debug)]
struct CompactLet {
    /// The name the definition is held under. A definition reading a function's binder is
    /// closed to indices against the functions down to that one, as a refinement landing in
    /// its codomain is ([`crate::ccl::subst::RefinementScope::close`]), so two copies of the
    /// function, binding different names, hold it under one name.
    name: Name,
    /// The scopes the definition is placed in, each the binders the walk entered up to the end
    /// of the [`Frame`] of the innermost binder the definition reads, directly or through
    /// another type `let`'s definition, at a place the walk held it: a function's codomain, a dependent
    /// tuple's later component, a family's body, a history's value. Coalescing places it in
    /// each ([`TypeLets`]). A scope is named by its binders, as a value the walk memoizes
    /// is keyed by them, so a value reused in another scope over the same binders finds its
    /// definitions there.
    ///
    /// Each scope keeps the copy held there. Copies closed alike can differ in their type
    /// slots, whose variables resolve to the binders of the scope that copy was held in
    /// ([`TypeLetNames`]).
    anchors: Vec<(Vec<FunBinder>, Rc<HeldTerm>)>,
    /// The copy held somewhere it reads no binder the walk is inside of: where a function's
    /// binder is a binder in scope rather than one the type binds, as in the type of a node in
    /// the function's body. Such a definition is in names, so it is placed around the whole
    /// type wherever the type reads it ([`CompactLets::over`]).
    free: Option<Rc<HeldTerm>>,
}

/// A definition a held term reads where it lands ([`CompactLets::hold`]): the name it is held
/// under, the copy held, and the binders between the scope it is held in and the position
/// reading it, which its indices are raised by there.
#[derive(Clone, Debug)]
pub(crate) struct LetRead {
    name: Name,
    definition: Rc<HeldTerm>,
    past: u32,
}

/// A type `let`'s definition where a type holds it: its binder and the copy held there.
#[derive(Clone, Debug)]
struct TypeLetDefinition {
    name: Name,
    definition: Rc<HeldTerm>,
}

impl CompactLets {
    /// Hold `lets`, outermost first, as a forced term reads them
    /// ([`Subst::force_refinement_holding`]), each under the name the run holds its definition
    /// under ([`TypeLetNames`]), where the walk is inside the binders `enclosing` names and the
    /// scopes `frames` opens over them. The returned substitution acts on the reading term.
    fn hold(
        &mut self,
        solver: &mut Solver,
        lets: Vec<(Name, Rc<HeldTerm>)>,
        enclosing: &[FunBinder],
        frames: &[Frame],
    ) -> (Subst, Vec<LetRead>) {
        let mut subst = Subst::id();
        let mut reads = Vec::with_capacity(lets.len());
        for (name, definition) in lets {
            // Through a substitution rather than a rename of the term: a type slot still a
            // variable suspends on the rename, so what it resolves to reads the new name too.
            let definition = if subst
                .binders()
                .any(|n| crate::ccl::ccl_utils::is_free(n, &definition))
            {
                subst.apply_expr_shared(solver, &definition)
            } else {
                definition
            };
            // An application held while its trait was unresolved can become a transparent
            // identity in this instance. Read the settled definition, just as an identity
            // known at emission exits its scope through its argument.
            let mut reduced = definition.term();
            while let Some(argument) =
                crate::ccl::infer::solve::collection_elements_argument(reduced)
            {
                reduced = argument;
            }
            let definition = if std::ptr::eq(reduced, definition.term()) {
                definition
            } else {
                let _f = crate::ccl::provenance::copy_frame("infer.settled_let_definition");
                let reduced = HeldTerm::derived(reduced.duplicate(), &definition);
                let exit = Subst::let_exit(name.clone(), Rc::clone(&reduced));
                if !exit.has_lets() {
                    subst = Subst::then(solver, &subst, &exit);
                    continue;
                }
                reduced
            };
            // The innermost binder the definition reads, as a count of the binders up to it:
            // one it reads by name, or the end of the scope a type `let`'s definition it reads stands in.
            let depth = crate::ccl::ccl_utils::free_names(&definition)
                .iter()
                .map(|n| match self.index.get(n) {
                    Some(&i) => self.order[i]
                        .anchors
                        .iter()
                        .map(|(a, _)| a)
                        .filter(|a| enclosing.starts_with(a))
                        .map(Vec::len)
                        .max()
                        .unwrap_or(0),
                    None => enclosing
                        .iter()
                        .rposition(|b| b.names().any(|m| m == n))
                        .map_or(0, |i| i + 1),
                })
                .max()
                .unwrap_or(0);
            // Or one it reads by index, already closed against the binders around this position,
            // where the innermost binder is index 0.
            let by_index = (0..enclosing.len())
                .find(|&i| {
                    crate::ccl::subst::term_references_binder_within(&definition, i as u32 + 1)
                })
                .map_or(0, |i| enclosing.len() - i);
            let depth = depth.max(by_index);
            // The scope that binder opens is where the definition stands: closed against every
            // binder up to the scope's end, as a refinement landing there is. An index it reads
            // counts from this position, so it counts the binders past the scope's end fewer
            // there.
            let frame = (depth > 0).then(|| {
                *frames
                    .iter()
                    .find(|f| f.start < depth && depth <= f.end)
                    .expect("every binder the walk enters opens a scope")
            });
            let definition = match frame {
                None => definition,
                Some(frame) => {
                    let mut scope = RefinementScope::default();
                    for b in &enclosing[..frame.end] {
                        scope.enter(b.clone());
                    }
                    let past = (enclosing.len() - frame.end) as u32;
                    let definition = if past > 0 && by_index > 0 {
                        HeldTerm::derived(
                            crate::ccl::subst::lowered_term(&definition, past),
                            &definition,
                        )
                    } else {
                        definition
                    };
                    let mut quoted =
                        crate::ccl::ty::TypeLet::new(name.clone(), definition, Type::Hole);
                    scope.close_held(solver, &mut quoted);
                    quoted.definition
                }
            };
            let (held, definition) = solver.type_let_names.held(&name, &definition);
            if held != name {
                subst = subst.extended_rename(name, held.clone());
            }
            reads.push(LetRead {
                name: held.clone(),
                definition: Rc::clone(&definition),
                past: frame.map_or(0, |f| (enclosing.len() - f.end) as u32),
            });
            let anchor = frame.map(|f| enclosing[..f.end].to_vec());
            match self.index.get(&held) {
                Some(&i) => {
                    let entry = &mut self.order[i];
                    match anchor {
                        Some(anchor) if !entry.anchors.iter().any(|(a, _)| *a == anchor) => {
                            entry.anchors.push((anchor, definition));
                        }
                        Some(_) => {}
                        None => {
                            entry.free.get_or_insert(definition);
                        }
                    }
                }
                None => {
                    self.index.insert(held.clone(), self.order.len());
                    self.order.push(CompactLet {
                        name: held,
                        free: anchor.is_none().then(|| Rc::clone(&definition)),
                        anchors: anchor.map(|a| (a, definition)).into_iter().collect(),
                    });
                }
            }
        }
        (subst, reads)
    }

    /// The original opaque names a predicate reads, including through shared definitions.
    fn opaque_reads(&self, term: &HeldTerm, opaque: &[Name]) -> BTreeSet<Name> {
        use crate::ccl::ccl_utils::{free_among, free_names};
        if self.index.is_empty() {
            return free_among(opaque, term);
        }
        let mut pending: Vec<_> = free_names(term).into_iter().collect();
        let mut visited = BTreeSet::new();
        let mut hidden = BTreeSet::new();
        while let Some(name) = pending.pop() {
            if opaque.contains(&name) {
                hidden.insert(name);
            } else if let Some(&i) = self.index.get(&name)
                && visited.insert(i)
            {
                let entry = &self.order[i];
                for def in entry
                    .free
                    .iter()
                    .chain(entry.anchors.iter().map(|(_, def)| def))
                {
                    pending.extend(free_names(def));
                }
            }
        }
        hidden
    }

    /// The definitions held in a scope over the binders `scope` names.
    fn lets_at(&self, scope: &[FunBinder]) -> TypeLets {
        TypeLets(
            self.order
                .iter()
                .filter_map(|l| {
                    let (_, definition) = l.anchors.iter().find(|(a, _)| a == scope)?;
                    Some(TypeLetDefinition {
                        name: l.name.clone(),
                        definition: Rc::clone(definition),
                    })
                })
                .collect(),
        )
    }
}

/// A scope the walk is inside of: the binders a function, a dependent tuple, a family or a
/// history entered over the part the walk is in, as positions in the walk's enclosing binders
/// ([`RefinementScope::enclosing`]), from `start` up to `end`. A type `let`'s definition reading one
/// stands in that part ([`CompactLet::anchors`]).
#[derive(Clone, Copy, Debug)]
struct Frame {
    start: usize,
    end: usize,
}

impl CompactLets {
    /// `ty`, a type materialized from the walk, holding each definition it reads that the walk
    /// held where it reads no enclosing function's binder ([`CompactLet::free`]), each at the
    /// innermost position holding its reads ([`crate::ccl::ty::TypeLet::innermost`]). One read
    /// under a function whose binder it reads was placed in that function's codomain
    /// ([`TypeLets::wrap`]).
    pub fn over(&self, ty: Type) -> Type {
        self.free().wrap(ty)
    }

    /// The definitions whose terms read no enclosing function binder, in scope at
    /// the root of every part materialized from this graph.
    pub(super) fn free(&self) -> TypeLets {
        TypeLets(
            self.order
                .iter()
                .filter_map(|l| {
                    Some(TypeLetDefinition {
                        name: l.name.clone(),
                        definition: Rc::clone(l.free.as_ref()?),
                    })
                })
                .collect(),
        )
    }
}

/// `ty` holding each of `lets`, in the order held, that it reads, directly or through another's
/// definition.
fn wrap_lets<'a>(lets: impl Iterator<Item = &'a TypeLetDefinition>, ty: Type) -> Type {
    let lets: Vec<&TypeLetDefinition> = lets.collect();
    if lets.is_empty() {
        return ty;
    }
    let position: HashMap<&Name, usize> =
        lets.iter().enumerate().map(|(i, l)| (&l.name, i)).collect();
    let mut needed = vec![false; lets.len()];
    let mut reads: Vec<Name> = crate::ccl::subst::type_free_vars(&ty).into_iter().collect();
    while let Some(n) = reads.pop() {
        if let Some(&i) = position.get(&n)
            && !needed[i]
        {
            needed[i] = true;
            reads.extend(crate::ccl::ccl_utils::free_names(&lets[i].definition));
        }
    }
    lets.iter()
        .zip(needed)
        .rev()
        .filter(|(_, needed)| *needed)
        .fold(ty, |ty, (l, _)| {
            crate::ccl::ty::TypeLet::innermost(l.name.clone(), Rc::clone(&l.definition), ty)
        })
}

/// The type `let`s that stand around a compacted position ([`CompactType::lets`]): the
/// definitions a walk held in the scope a binder opens over the position, which read that binder
/// ([`CompactLet::anchors`]). Coalescing wraps them around the type the position materializes to.
///
/// They are part of the position, so two positions are equal only where they bind the same
/// names to equal definitions. A name stands for one definition in a run ([`TypeLetNames`]), and
/// the copies under one name can differ only in their type slots, whose variables resolve to the
/// binders of the scope each copy was held in; so definitions compare modulo type slots, as
/// `Type`'s `==` compares a held term.
#[derive(Clone, Debug, Default)]
pub struct TypeLets(Vec<TypeLetDefinition>);

impl PartialEq for TypeLets {
    fn eq(&self, other: &Self) -> bool {
        self.0.len() == other.0.len()
            && self.0.iter().all(|l| {
                other.0.iter().any(|m| {
                    m.name == l.name
                        && (Rc::ptr_eq(&l.definition, &m.definition)
                            || crate::ccl::ty::eq_term_modulo_ty_slots(
                                &l.definition,
                                &m.definition,
                            ))
                })
            })
    }
}

impl TypeLets {
    /// Both sides' definitions, each once.
    fn union(mut self, other: TypeLets) -> TypeLets {
        for l in other.0 {
            if !self.0.iter().any(|m| m.name == l.name) {
                self.0.push(l);
            }
        }
        self
    }

    /// `part`, the materialized part of the scope these were held in, holding each of them it
    /// reads.
    pub(super) fn wrap(&self, part: Type) -> Type {
        wrap_lets(self.0.iter(), part)
    }
}

/// The name each definition a run's compactions hold is held under, and the copy a type holds.
///
/// One name per definition, equal definitions taking one, and no name for two definitions. Two
/// types holding equal definitions under different binders, as two instances of one definition
/// do, then compact alike, and so do two filters written alike in two places, which then join. A
/// type `let` binds its name in its type alone, so the name it takes changes nothing the type means
/// ([`crate::ccl::ty::TypeLet`]'s equality is up to renaming the binder).
///
/// The copy is shared by equal definition terms of one origin ([`crate::ccl::ty::HeldOrigin`])
/// that read the same names and witnesses ([`Self::shared`]). Equal definitions written in two
/// places keep a copy each, so each copy descends from its own source. Definitions equal only with
/// their type slots skipped keep copies of their own: they can differ in those slots, whose
/// variables are one instance's and resolve to that instance's binders.
#[derive(Default)]
pub struct TypeLetNames {
    by_definition: HashMap<u64, Vec<(Rc<HeldTerm>, Name)>>,
    definitions: HashMap<Name, Rc<HeldTerm>>,
    /// Each definition term's copy, by the term's address, which the entry keeps allocated.
    copies: HashMap<*const HeldTerm, (Rc<HeldTerm>, Rc<HeldTerm>)>,
    /// Each definition term copied so far, by its origin ([`Self::shared`]).
    copied: HashMap<crate::ccl::ty::HeldOrigin, crate::ccl::ccl_utils::SharedTerms>,
}

impl TypeLetNames {
    /// The name `definition`, reached as the definition of the binder `name`, is held under,
    /// and the copy a type holding it holds ([`Self::shared`]).
    pub(crate) fn held(&mut self, name: &Name, definition: &Rc<HeldTerm>) -> (Name, Rc<HeldTerm>) {
        let copy = self.shared(definition);
        let hash = crate::ccl::ty::term_hash_modulo_ty_slots(definition);
        if let Some((_, held)) = self
            .by_definition
            .get(&hash)
            .and_then(|held| held.iter().find(|(d, _)| same_definition(d, definition)))
        {
            return (held.clone(), copy);
        }
        let held = if self.definitions.contains_key(name) {
            Name::fresh_like(name)
        } else {
            name.clone()
        };
        self.definitions.insert(held.clone(), Rc::clone(&copy));
        self.by_definition
            .entry(hash)
            .or_default()
            .push((Rc::clone(&copy), held.clone()));
        (held, copy)
    }

    /// The copy of `definition` a type holding it holds: a term of its own rather than the
    /// tree's, each node descending from the one it copies, made once per definition term.
    pub(crate) fn shared(&mut self, definition: &Rc<HeldTerm>) -> Rc<HeldTerm> {
        if let Some((_, copy)) = self.copies.get(&Rc::as_ptr(definition)) {
            return Rc::clone(copy);
        }
        // A definition equal to one of its origin copied already shares its copy: copies of one
        // definition made apart by the substitutions that carried them are equal terms.
        let copy = match self
            .copied
            .entry(definition.origin())
            .or_default()
            .share(definition, || crate::ccl::ccl_utils::term_reads(definition))
        {
            Some(equal) => Rc::clone(&self.copies[&Rc::as_ptr(&equal)].1),
            None => {
                let _f = crate::ccl::provenance::copy_frame("infer.type_let_definition");
                HeldTerm::derived(definition.term().duplicate(), definition)
            }
        };
        self.copies.insert(
            Rc::as_ptr(definition),
            (Rc::clone(definition), Rc::clone(&copy)),
        );
        copy
    }
}

/// Whether two definitions held under one name are one: the same term, or equal as held terms
/// are, with type slots skipped ([`crate::ccl::ty::TypeLet`]'s equality).
fn same_definition(a: &Rc<HeldTerm>, b: &Rc<HeldTerm>) -> bool {
    Rc::ptr_eq(a, b) || crate::ccl::eq_term_modulo_ty_slots(a, b)
}

/// A refinement naming joined binders where the join does not exist: a data function's
/// domain, whose keys differ per value of the binders, or a position the join narrows.
#[derive(Debug, Clone)]
pub struct JoinViolation {
    /// The joined binders the refinement names.
    pub binders: Vec<Name>,
    /// The refinement, as written.
    pub refinement: crate::ccl::Refinement,
    /// Where the refinement stands.
    pub position: JoinedPosition,
    /// The construct whose values the join is of ([`Subst::join_site`]).
    pub site: JoinSite,
}

/// Where a [`JoinViolation`]'s refinement stands.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum JoinedPosition {
    /// A data function's domain: the refinement states the collection's keys.
    Keys,
    /// A compute function's domain, or a position under an odd number of them. Dropping the
    /// refinement there narrows the function, so the result would sit below each value
    /// rather than above them.
    Parameter,
}

/// `a ∪ b`, inserting the smaller set's elements into the larger. A variable's value carries every
/// variable its bounds reach, so along a chain one side of a merge holds the chain so far and the
/// other a few new arrivals; inserting the chain into the arrivals instead costs the chain's
/// length at every link.
fn union_into_larger<T: Ord>(a: BTreeSet<T>, b: BTreeSet<T>) -> BTreeSet<T> {
    let (mut larger, smaller) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    larger.extend(smaller);
    larger
}

/// Walk a `Type`, transitively expanding variable bounds at the
/// appropriate polarity, and produce a CompactType.
///
/// The walk's [`Position`] tracks the variables whose bounds it is currently
/// following, so that spurious cycles (`?a <: ?b` and `?b <: ?a`) — which
/// don't represent real recursive types — get pruned.
pub fn compact_type(solver: &mut Solver, ty: &Type) -> CompactGraph {
    compact_type_with(solver, ty, true, false, false)
}

/// [`compact_type`], with each position's [`ContributionOrigins`] collected: what a failure
/// reported at a position reads.
pub fn compact_type_with_origins(solver: &mut Solver, ty: &Type) -> CompactGraph {
    compact_type_with(solver, ty, true, false, true)
}

/// [`compact_type`] with the opposite-polarity collapse suppressed **entirely**,
/// including at the position the walk enters — the polarity-correct walk alone.
///
/// The collapse answers "what type must this position have"; without it the walk
/// answers the strictly narrower "what reached this position *from the side it is
/// read from*". Those differ exactly where the collapse is doing its job, and a
/// caller that must not mistake a demand for a value needs the second question:
/// an upper bound deposited on an otherwise value-free position makes
/// [`compact_type`] report a type while nothing has actually flowed there.
///
/// Suppressing it walk-wide rather than at the entry is the same thing:
/// [`fallback_allowed`] already confines the collapse to the entered position, so
/// disabling it there disables it everywhere.
pub fn compact_type_polarity_only(solver: &mut Solver, ty: &Type) -> CompactGraph {
    compact_type_with(solver, ty, false, false, false)
}

/// The same positive merge as a variable with these lower bounds. Once
/// every alternative is closed the scheme needs no variable to hold them.
pub(super) fn compact_closed_join(solver: &mut Solver, alternatives: &[Type]) -> CompactGraph {
    solver.read(|solver| {
        let mut state = CompactState::new(false);
        let mut result = CompactType::empty();
        for ty in alternatives {
            let next = compact_walk(solver, ty, &mut state);
            result = CompactType::merge(solver, true, result, next);
        }
        state.into_graph(result)
    })
}

/// [`compact_type_polarity_only`], retaining where each value contribution was born.
pub(crate) fn compact_positive_with_origins(solver: &mut Solver, ty: &Type) -> CompactGraph {
    compact_type_with(solver, ty, false, false, true)
}

/// [`compact_type_polarity_only`], with each function position's capabilities also holding the
/// capability variables standing at it, which a rendering of a polymorphic type names
/// (`src/ccl/design/type-inference.md`, "Polymorphism and materialization").
pub fn compact_type_for_display(solver: &mut Solver, ty: &Type) -> CompactGraph {
    solver.read(|solver| {
        let mut state = CompactState::new(false);
        state.capability_vars = true;
        compact_graph(solver, ty, state)
    })
}

pub(super) struct UnboxedElements {
    pub position_variables: BTreeSet<InferVarId>,
    pub elements: CompactType,
}

/// The element demand imposed by a consumer of the unboxed collection at `ty`.
///
/// The consumer's domain may read a particular witness. The element demand can be stated
/// on the collection when it covers the whole domain and its type is independent of the
/// selected witness and the consumer's term scope.
pub(super) fn unboxed_element_bound(
    solver: &mut Solver,
    ty: &Type,
    cutoff: crate::ccl::Level,
) -> Option<UnboxedElements> {
    solver.read(|solver| {
        let Type::Infer(root) = ty else { return None };
        let mut pending = vec![Rc::clone(root)];
        let mut seen = HashSet::new();
        let mut own_content = ContentWalk::default();
        let mut position_variables = BTreeSet::new();
        let mut elements = CompactType::default();
        while let Some(v) = pending.pop() {
            if !seen.insert(v.uid) || v.fun_kind().resolved_in(solver) != KindPin::Data {
                continue;
            }
            let upper = Rc::clone(v.bounds(solver).upper());
            for b in upper.iter() {
                let Some((_, rest)) = b.self_subst.top_elim() else {
                    // Application may discharge its parameter before the collection is opened.
                    if let Type::Infer(other) = &b.ty
                        && b.ty_subst.is_id()
                        && bound_is_own(solver, &v, b, &mut own_content)
                    {
                        pending.push(Rc::clone(other));
                    }
                    continue;
                };
                let acting = rest.acting_on(solver, &v);
                if acting.invert().is_none()
                    && (acting.eliminates_top()
                        || content_mentions(solver, &v, &acting, &mut own_content))
                {
                    continue;
                }
                let mut st = CompactState::new(false);
                let rendered = b.render_subst(solver);
                let demand = compact_bound(
                    solver,
                    &b.ty,
                    false,
                    &rendered,
                    Position::default(),
                    &mut st,
                );
                let Some(fun) = demand.fun else { continue };
                if !st.rec_vars.is_empty()
                    || !st.join_violations.is_empty()
                    || fun.kind != KindPin::Plain
                    || fun.domain.shapes() != 0
                    || fun
                        .domain
                        .refinements
                        .as_ref()
                        .is_some_and(|r| !r.is_empty())
                    || !fun.domain.kinds.is_empty()
                    || fun.domains_disagree
                {
                    continue;
                }
                let mut element = *fun.codomain;
                if element.imposes_nothing() {
                    // A parameter can be shared with an operator elsewhere in the contract
                    // when the value it stands for reads no selector or local binder.
                    if !element.vars.iter().all(|id| {
                        solver.lookup(id).is_some_and(|var| {
                            var.level(solver) > cutoff && {
                                let reads = own_content.reads_of(solver, &var);
                                reads.names.is_empty() && reads.witnesses.is_empty()
                            }
                        })
                    }) {
                        continue;
                    }
                    element = CompactType {
                        vars: element.vars,
                        ..Default::default()
                    };
                } else {
                    let Ok(closed) = super::coalesce::coalesce_position(solver, &element, false)
                    else {
                        continue;
                    };
                    if !closed.names_no_variable()
                        || !crate::ccl::free_names::names_in_type(&closed).is_empty()
                        || crate::ccl::ty::has_free_witness_ref(&closed, &[])
                        || crate::ccl::subst::references_enclosing_function(&closed)
                    {
                        continue;
                    }
                    // Export the closed type the consumer demands. Local variables in the
                    // graph that established it do not become parameters of the contract.
                    element = compact_go(
                        solver,
                        &closed,
                        false,
                        &Subst::id(),
                        Position::default(),
                        &mut st,
                    );
                }
                position_variables.extend(fun.domain.vars);
                elements = CompactType::merge(solver, false, elements, element);
            }
        }
        (elements != CompactType::default()).then_some(UnboxedElements {
            position_variables,
            elements,
        })
    })
}

fn compact_type_with(
    solver: &mut Solver,
    ty: &Type,
    collapse: bool,
    capability_vars: bool,
    origins: bool,
) -> CompactGraph {
    solver.read(|solver| compact_type_reading(solver, ty, collapse, capability_vars, origins))
}

/// The walk state every [`compact_type`] in a [`reading_fixed_graph`] shares.
///
/// The graph is fixed while that read lasts: no variable it holds is recorded on, and a
/// substitution reaching one suspends on it once for the whole read ([`Solver::read`]). So a
/// variable's memoized value is a function of its key, and one compaction serves every later
/// one that reaches the variable, as it serves the rest of its own walk. A value is shared only
/// where it is all the walk below produced. A walk that met a recursive type, reported a join
/// violation, widened a candidate or read a refinement naming a joined binder produced more, or
/// read where it stands; such a value serves only its own compaction
/// ([`CompactState::impure`]).
pub(crate) struct FixedGraph(CompactState);

/// Run `f` as one read of a graph it does not change, every [`compact_type`] in it sharing one
/// walk state ([`FixedGraph`]): the stamp pass (`src/ccl/design/type-inference.md`,
/// "Coalescing in two passes"). Debug builds check writes to inference variables minted before
/// the pass began.
pub(crate) fn reading_fixed_graph<R>(solver: &mut Solver, f: impl FnOnce(&mut Solver) -> R) -> R {
    solver.read(|solver| {
        assert!(
            solver.fixed_graph.is_none(),
            "a fixed graph is read by one pass at a time"
        );
        solver.fix_graph();
        solver.fixed_graph = Some(Box::new(FixedGraph(CompactState::new(true))));
        solver.with_cleanup(
            |solver| {
                solver.fixed_graph = None;
                solver.unfix_graph();
            },
            f,
        )
    })
}

/// [`compact_type_with`] inside its read ([`Solver::read`]).
fn compact_type_reading(
    solver: &mut Solver,
    ty: &Type,
    collapse: bool,
    capability_vars: bool,
    origins: bool,
) -> CompactGraph {
    // A compaction that collects nothing beyond the type reads through the shared state. One
    // run while another holds it walks on its own.
    if collapse
        && !capability_vars
        && !origins
        // A range check cuts cycles at the variables on its current path.
        && solver.reading_ranges.is_empty()
        && let Some(mut fixed) = solver.fixed_graph.take()
    {
        let term = compact_walk(solver, ty, &mut fixed.0);
        let (rec_vars, join_violations) = fixed.0.finish_walk();
        let lets = fixed.0.take_type_lets();
        solver.fixed_graph = Some(fixed);
        return CompactGraph {
            term,
            rec_vars,
            join_violations,
            lets,
        };
    }
    let mut st = CompactState::new(collapse);
    st.capability_vars = capability_vars;
    st.origins = origins;
    compact_graph(solver, ty, st)
}

fn compact_graph(solver: &mut Solver, ty: &Type, mut st: CompactState) -> CompactGraph {
    let term = compact_walk(solver, ty, &mut st);
    st.into_graph(term)
}

/// One compaction's walk of `ty` from its root.
fn compact_walk(solver: &mut Solver, ty: &Type, st: &mut CompactState) -> CompactType {
    // One walk forces a shared predicate under one substitution once, however many bounds
    // carry it (`Subst::force_refinement`).
    let term = crate::ccl::subst::with_transport_memo(solver, |solver| {
        compact_go(
            solver.solver_mut(),
            ty,
            true,
            &Subst::id(),
            Position::default(),
            st,
        )
    });
    debug_assert!(
        refinement_slot_present(&term) && st.rec_vars.values().all(refinement_slot_present),
        "a position carrying content must carry a refinement slot: only a hole and a \
         bare variable leave it absent"
    );
    term
}

/// Whether every position in `ct` that carries content also carries a refinement
/// slot — the post-condition of the walk above.
///
/// The slot's `None` belongs to exactly the two contributions that are not
/// values, a hole ([`CompactType::empty`]) and a bare variable
/// ([`CompactType::from_var`]), and neither carries content. Nothing in the type
/// system says so: every value-shaped arm has to be built from
/// [`CompactType::value`], across a dozen construction sites. A position that
/// carried content with the slot absent would read as the merge identity and so
/// *absorb* a sibling bound's refinements instead of intersecting with none of its
/// own, which is the collapse [`CompactType::refinements`] documents — `Int`
/// joined with `{Int | p}` would keep `p`.
///
/// Variable contributions are not content: a bare variable's whole content is
/// its identity, so `vars` is the one populated field the slot may accompany as
/// `None`.
fn refinement_slot_present(ct: &CompactType) -> bool {
    let carries_content = !ct.atoms.is_empty()
        || ct.rec.is_some()
        || ct.var.is_some()
        || ct.fun.is_some()
        || ct.history_slot.is_some()
        || ct.dep_tuple.is_some()
        || ct.family.is_some()
        || !ct.nominal.is_empty();
    if carries_content && ct.refinements.is_none() {
        return false;
    }
    ct.rec
        .iter()
        .flat_map(|m| m.values())
        .all(refinement_slot_present)
        && ct
            .dep_tuple
            .iter()
            .flat_map(|d| &d.components)
            .all(refinement_slot_present)
        && ct.family.iter().all(|f| {
            f.domains.iter().all(refinement_slot_present) && refinement_slot_present(&f.body)
        })
        && ct
            .var
            .iter()
            .flat_map(|v| v.tags.values())
            .all(refinement_slot_present)
        && ct
            .fun
            .iter()
            .all(|f| refinement_slot_present(&f.domain) && refinement_slot_present(&f.codomain))
        && ct
            .history_slot
            .iter()
            .all(|h| refinement_slot_present(&h.value) && refinement_slot_present(&h.domain))
        && ct
            .nominal
            .values()
            .all(|args| args.iter().all(refinement_slot_present))
}

/// The variables whose bounds the current path is walking, as a chain of stack
/// frames rather than a set on the heap.
///
/// It is a **path**, not a set: one entry per variable on the current bound chain,
/// reset at every structural boundary, and only ever asked whether a uid is on it.
/// A `BTreeSet` answers the same question and allocates a copy of itself at every
/// variable visit to do so — which on a bound-graph walk is millions of copies, for
/// a path that is a handful of entries deep. Borrowing the caller's frame costs
/// nothing and says what the thing is.
struct ParentPath<'a> {
    uid: InferVarId,
    prev: Option<&'a ParentPath<'a>>,
}

impl ParentPath<'_> {
    /// Whether `uid` is on the path. Linear in the path's depth, which is the
    /// length of one variable's bound chain.
    fn contains(&self, uid: InferVarId) -> bool {
        let mut frame = Some(self);
        while let Some(f) = frame {
            if f.uid == uid {
                return true;
            }
            frame = f.prev;
        }
        false
    }
}

/// Where the walk stands relative to the position it entered.
///
/// The two fields say which position the walk is reading and how, and every step moves
/// them together. Bundling them makes that hold by construction: a structural child takes
/// `Position::default()`, a step along a variable's bound chain takes
/// [`Position::under`], a function's domain takes [`Position::domain_of`], and a sum's
/// candidate takes [`Position::candidate`]. Nothing
/// else constructs one, so no call site can reset half of a position.
#[derive(Clone, Copy, Default)]
struct Position<'a> {
    /// The variables whose bounds the walk is currently following, deepest first.
    /// `None` is the position itself; `Some` is one reached along a chain.
    parents: Option<&'a ParentPath<'a>>,
    /// Whether this position is a **data function's domain**, where variance does not
    /// distinguish the two sides ([`crate::ccl::ty::FunKind::Data`]).
    invariant: bool,
}

impl<'a> Position<'a> {
    /// A function's domain, invariant when the function is a data function. A kind
    /// variable that compaction has not narrowed resolves to `Unpinned`, which is not
    /// data, so an undecided kind's domain is read like a compute one — the same
    /// reading `Display` gives it (`⇒`).
    fn domain_of(solver: &mut Solver, fun_kind: &crate::ccl::ty::FunKind) -> Self {
        Position {
            parents: None,
            invariant: fun_kind.resolved_in(solver).is_data(),
        }
    }

    /// An invariant argument of a nominal type: read as a data function's domain is, both
    /// sides merged however the walk reaches it.
    fn invariant() -> Self {
        Position {
            parents: None,
            invariant: true,
        }
    }

    /// A sum's candidate: a domain its witness ranges over, so a data domain like any other,
    /// and invariant (`src/ccl/design/type-inference.md`, "Only a term builds a sum"). `box`
    /// shares one variable between its argument's domain and its candidate, and the two
    /// readings must agree.
    fn candidate() -> Self {
        Position {
            parents: None,
            invariant: true,
        }
    }

    /// One step along a variable's bound chain: the same position, reached through
    /// `path`. Whether it is a data domain rides along, because the chain has not left
    /// the position.
    fn under<'b>(self, path: &'b ParentPath<'b>) -> Position<'b> {
        Position {
            parents: Some(path),
            invariant: self.invariant,
        }
    }
}

/// Whether any refinement in this position's own set references `binder` by *name*.
///
/// The negation is the compaction boundary's form of **landing closes**: a refinement
/// referencing its function's binder has that reference converted to an index
/// (`Name::PiBound`) when it lands, so the function's spelling carries no refinement
/// identity afterwards. Two consequences rest on it — `CompactFun::merge` may keep
/// either side's binder name (`a.name.or(b.name)`) without changing what the merged
/// refinements mean, and `coalesce_compact_go` can decide whether to keep the binder from
/// the codomain alone. A refinement referencing some *other* free name is unaffected and
/// stays free; only the function's own binder is at stake.
///
/// Not recursive: a nested function rebinding the same spelling is a different
/// binder, and its refinements land against it instead.
fn refinements_name_binder(ct: &CompactType, binder: &Name) -> bool {
    // `count_free` is the shared free-occurrence walk: it covers every node kind,
    // and it respects shadowing. Both matter. A reference reached through an
    // `Apply`, a `Proj`, or a `Cast` is the common shape (`__elem.a == x` is a
    // `BinOp` over an `Apply` of a `Proj`), so a walk naming the kinds it
    // descends under-approximates and this assertion passes vacuously wherever
    // it is wrong. And a predicate that binds the same spelling itself — a
    // filter's `λ x → …` under a function whose Pi binder is also `x` — holds no
    // *free* reference to the binder, which is what the invariant is about.
    ct.refinements.as_ref().is_some_and(|set| {
        set.iter()
            .any(|r| crate::ccl::ccl_utils::count_free(binder, &r.predicate) > 0)
    })
}

/// Whether the opposite-polarity fallback may fire at the variable currently
/// being walked, given the chain that reached it.
///
/// **Only at a position** — the variable the walk entered structurally, never one
/// reached by following another variable's bounds.
///
/// Walking `𝑎 <: 𝑏 <: 𝑐` computes `𝑎`'s transitive upper bound, and finding none
/// is a *correct* conclusion: `𝑎`'s upper bound is ⊤. What the fallback does next
/// — take the lower bound instead — is not a subtyping inference but a **choice**,
/// the collapse of the `∀α ⊒ 𝐿` this system cannot represent (see the rationale in
/// [`compact_go`]). Choices do not propagate along subtyping edges: `𝐿 <: 𝑐` and
/// `𝑎 <: 𝑐` together say nothing whatever about `𝐿` versus `𝑎`. So the collapse is
/// only ever applied to the variable whose quantifier is being eliminated.
///
/// Letting it fire further along makes a function's domain the join of everything
/// the program does with any use's result: an arm binder's upper-bound chain runs
/// out through the `match` result and the codomain into the call site's operands,
/// and the join sitting there comes back as the domain's demand. See
/// `design/type-inference.md`, "The collapse happens at the position".
///
/// A structural boundary starts a new position, which is why [`compact_go`] passes
/// `Position::default()` at every structural child.
fn fallback_allowed(pos: Position<'_>, st: &CompactState) -> bool {
    st.collapse && pos.parents.is_none()
}

/// The term names the walk may read, and whether witness operations can change its result.
#[derive(Clone, Default, PartialEq)]
pub(super) struct ConsultedReads {
    pub(super) names: BTreeSet<Name>,
    pub(super) witnesses: bool,
}

impl ConsultedReads {
    fn extend(&mut self, other: Self) {
        self.names.extend(other.names);
        self.witnesses |= other.witnesses;
    }
}

/// The reads contributed by a type itself and by the inference variables it holds.
#[derive(Default)]
struct ConsultedInputs {
    reads: ConsultedReads,
    edges: Vec<ConsultedEdge>,
}

struct ConsultedEdge {
    var: Rc<crate::ccl::InferVar>,
    pol: bool,
    at: (bool, bool),
    frame: ConsultedFrame,
}

impl ConsultedEdge {
    fn key(&self) -> MemoKeyAt {
        (self.var.uid, self.pol, self.at.0, self.at.1)
    }
}

impl ConsultedInputs {
    fn extend(&mut self, other: Self) {
        self.reads.extend(other.reads);
        self.edges.extend(other.edges);
    }

    /// A bound's reads, spelled in its holder's frame.
    fn under(mut self, subst: &Subst) -> Self {
        let frame = ConsultedFrame::of(subst);
        if frame.is_id() {
            return self;
        }
        let mut reads = ConsultedReads::default();
        frame.extend_reads(&self.reads, &mut reads);
        self.reads = reads;
        for edge in &mut self.edges {
            edge.frame = frame.after(&edge.frame);
        }
        self
    }
}

/// The reads in `ty` at polarity `pol` and position `at`, leaving inference-variable
/// reads as edges. Each bound's substitution transports the reads back to its holder.
/// `None` conservatively disables reuse where a kind binds witnesses or a barrier recurs.
fn consulted_in(
    solver: &mut Solver,
    ty: &Type,
    pol: bool,
    at: (bool, bool),
    barriers: &mut HashSet<InferVarId>,
    out: &mut ConsultedInputs,
) -> Option<()> {
    let fresh = (true, false);
    match ty {
        Type::Refinement(inner, refinements) => {
            consulted_in(solver, inner, pol, at, barriers, out)?;
            out.reads.witnesses = true;
            for r in refinements {
                out.reads
                    .names
                    .extend(crate::ccl::subst::infer_var_scopes(&r.predicate));
                out.reads
                    .names
                    .extend(crate::ccl::subst::refinement_free_vars(r));
            }
        }
        Type::Let(l) => {
            let mut body = ConsultedInputs::default();
            consulted_in(solver, &l.body, pol, at, barriers, &mut body)?;
            let discharge = Subst::let_exit(l.name.clone(), Rc::clone(&l.definition));
            out.extend(body.under(&discharge));
            out.reads
                .names
                .extend(crate::ccl::subst::infer_var_scopes(&l.definition));
        }
        Type::Family { binders, body } => {
            for (_, domain) in binders {
                consulted_in(solver, domain, pol, (true, true), barriers, out)?;
            }
            consulted_in(solver, body, pol, fresh, barriers, out)?;
        }
        Type::Fun {
            fun_kind,
            domain,
            codomain,
            capabilities,
            ..
        } => {
            if !fun_kind.binder_ids(solver).is_empty() {
                return None;
            }
            consulted_in(
                solver,
                domain,
                !pol,
                (true, fun_kind.resolved_in(solver).is_data()),
                barriers,
                out,
            )?;
            consulted_in(solver, codomain, pol, fresh, barriers, out)?;
            // The capability graph is fixed for this compaction. Its captured key names
            // consult the same substitution as the type's refinement predicates.
            capabilities.set_in(solver).for_each_key_name(|name| {
                if name.pi_bound_index().is_none() {
                    out.reads.names.insert(name.clone());
                }
            });
            out.reads.witnesses = true;
        }
        Type::Nominal(decl, args) => {
            for (t, v) in args.iter().zip(&decl.body().variances) {
                match v {
                    Variance::Bipolar => {
                        let (input, output) = crate::ccl::nominal::sides(t);
                        consulted_in(solver, input, !pol, fresh, barriers, out)?;
                        consulted_in(solver, output, pol, fresh, barriers, out)?;
                    }
                    Variance::Invariant => {
                        consulted_in(solver, t, pol, (true, true), barriers, out)?;
                    }
                    other => consulted_in(solver, t, other.polarity(pol), fresh, barriers, out)?,
                }
            }
        }
        Type::Infer(barrier) if barrier.is_barrier() => {
            if !barriers.insert(barrier.uid) {
                return None;
            }
            let lowers = barrier.bounds(solver).lower().to_vec();
            let read = lowers.iter().try_for_each(|b| {
                let mut below = ConsultedInputs::default();
                consulted_in(solver, &b.ty, true, fresh, barriers, &mut below)?;
                out.extend(below.under(&b.render_subst(solver)));
                Some(())
            });
            barriers.remove(&barrier.uid);
            read?;
        }
        Type::Infer(state) => out.edges.push(ConsultedEdge {
            var: Rc::clone(state),
            pol,
            at,
            frame: ConsultedFrame::default(),
        }),
        Type::WitnessRef(_) => out.reads.witnesses = true,
        Type::CollectionProjection(p) => {
            out.reads
                .names
                .extend(crate::ccl::subst::type_free_vars(ty));
            out.reads
                .names
                .extend(crate::ccl::subst::infer_var_scopes(&p.term));
            out.reads.witnesses = true;
        }
        Type::FamilyApp(app) => {
            out.reads
                .names
                .extend(crate::ccl::subst::type_free_vars(ty));
            for a in &app.args {
                out.reads
                    .names
                    .extend(crate::ccl::subst::infer_var_scopes(&a.term));
            }
            out.reads.witnesses = true;
        }
        other => {
            let mut read = Some(());
            other.walk_children(|child| {
                if read.is_some() {
                    read = consulted_in(solver, child, pol, fresh, barriers, out);
                }
            });
            read?;
        }
    }
    Some(())
}

/// The reads below a variable, including the images brought back by cycles. Completed
/// summaries belong to the graph, so every later query can reuse them, regardless of its
/// path. Like `ContentWalk::reads_of`, collect the reached graph once and propagate reads
/// until no summary grows. Unknown reads propagate too, disabling reuse conservatively.
fn consulted_below(
    solver: &mut Solver,
    state: &Rc<crate::ccl::InferVar>,
    pol: bool,
    at: (bool, bool),
    st: &mut CompactState,
) -> Option<Rc<ConsultedReads>> {
    let root = (state.uid, pol, at.0, at.1);
    if let Some(done) = st.consulted.get(&root) {
        return done.clone();
    }
    let mut pending = vec![(Rc::clone(state), pol, at)];
    let mut indices = HashMap::new();
    let mut nodes = Vec::new();
    while let Some((var, pol, at)) = pending.pop() {
        let key = (var.uid, pol, at.0, at.1);
        if st.consulted.contains_key(&key) || indices.contains_key(&key) {
            continue;
        }
        indices.insert(key, nodes.len());
        #[cfg(test)]
        {
            st.consulted_expanded += 1;
        }
        let inputs = if !crate::ccl::ty::FunKind::Var(Rc::clone(var.fun_kind()))
            .binder_ids(solver)
            .is_empty()
        {
            None
        } else {
            let bounds = var.bounds(solver);
            let (lowers, uppers) = (Rc::clone(bounds.lower()), Rc::clone(bounds.upper()));
            let (primary, opposite) = if pol {
                (lowers, uppers)
            } else {
                (uppers, lowers)
            };
            let read_opposite = st.collapse && (at.0 || (!pol && at.1));
            let invariant_partners = at.1 && st.capability_vars;
            let incoming = if pol || read_opposite || invariant_partners {
                bounds.incoming_variables().to_vec()
            } else {
                Vec::new()
            };
            let inputs = primary
                .iter()
                .map(|b| (b, pol))
                .chain(opposite.iter().filter(|_| read_opposite).map(|b| (b, !pol)))
                .try_fold(ConsultedInputs::default(), |mut out, (b, side)| {
                    let mut below = ConsultedInputs::default();
                    consulted_in(
                        solver,
                        &b.ty,
                        side,
                        (false, at.1),
                        &mut HashSet::new(),
                        &mut below,
                    )?;
                    let rendered = b.render_subst(solver);
                    out.extend(below.under(&rendered));
                    Some(out)
                });
            inputs.and_then(|mut out| {
                if invariant_partners {
                    out.edges.extend(
                        opposite
                            .iter()
                            .filter_map(crate::ccl::Bound::same_scope_variable)
                            .chain(incoming.iter().filter(|_| !pol))
                            .map(|v| ConsultedEdge {
                                var: Rc::clone(v),
                                pol,
                                at: (false, true),
                                frame: ConsultedFrame::default(),
                            }),
                    );
                }
                for v in incoming.into_iter().filter(|_| pol || read_opposite) {
                    consulted_in(
                        solver,
                        &Type::Infer(v),
                        true,
                        (false, at.1),
                        &mut HashSet::new(),
                        &mut out,
                    )?;
                }
                Some(out)
            })
        };
        if let Some(inputs) = &inputs {
            pending.extend(
                inputs
                    .edges
                    .iter()
                    .map(|e| (Rc::clone(&e.var), e.pol, e.at)),
            );
        }
        nodes.push((key, inputs));
    }
    let mut reads: Vec<_> = nodes
        .iter()
        .map(|(_, inputs)| inputs.as_ref().map(|i| i.reads.clone()))
        .collect();
    let mut settled = false;
    for _ in 0..CYCLE_CLOSURE_ROUNDS {
        let mut grew = false;
        for (index, (_, inputs)) in nodes.iter().enumerate().rev() {
            let next = inputs.as_ref().and_then(|inputs| {
                let mut out = inputs.reads.clone();
                for edge in &inputs.edges {
                    let key = edge.key();
                    let below = match st.consulted.get(&key) {
                        Some(done) => done.as_deref(),
                        None => reads[indices[&key]].as_ref(),
                    }?;
                    edge.frame.extend_reads(below, &mut out);
                }
                Some(out)
            });
            if next != reads[index] {
                reads[index] = next;
                grew = true;
            }
        }
        if !grew {
            settled = true;
            break;
        }
    }
    // A bounded analysis is sufficient: failing to settle only loses the optimization.
    for ((key, _), reads) in nodes.into_iter().zip(reads) {
        st.consulted
            .insert(key, if settled { reads.map(Rc::new) } else { None });
    }
    st.consulted[&root].clone()
}

/// How one or more substitutions change which names a bound reads. A witness operation may
/// add reads by introducing a projection or a candidate type.
#[derive(Clone, Default, PartialEq)]
struct ConsultedFrame {
    names: BTreeMap<Name, BTreeSet<Name>>,
    witness_reads: BTreeSet<Name>,
}

impl ConsultedFrame {
    fn of(subst: &Subst) -> Self {
        use crate::ccl::subst::{infer_var_scopes, infer_var_scopes_in_type, type_free_vars};

        let mut witness_reads = BTreeSet::new();
        for term in subst.witness_terms() {
            witness_reads.extend(crate::ccl::ccl_utils::free_names(term));
            witness_reads.extend(infer_var_scopes(term));
        }
        for ty in subst.witness_types() {
            witness_reads.extend(type_free_vars(ty));
            witness_reads.extend(infer_var_scopes_in_type(ty));
        }
        Self {
            names: subst
                .binder_images()
                .filter(|(n, image)| !(image.len() == 1 && image.contains(*n)))
                .map(|(n, image)| (n.clone(), image))
                .collect(),
            witness_reads,
        }
    }

    fn is_id(&self) -> bool {
        self.names.is_empty() && self.witness_reads.is_empty()
    }

    fn extend_reads(&self, below: &ConsultedReads, out: &mut ConsultedReads) {
        self.extend_image(&below.names, &mut out.names);
        if below.witnesses {
            out.names.extend(self.witness_reads.iter().cloned());
            out.witnesses = true;
        }
    }

    fn image_of(&self, names: &BTreeSet<Name>) -> BTreeSet<Name> {
        let mut out = BTreeSet::new();
        self.extend_image(names, &mut out);
        out
    }

    fn extend_image(&self, names: &BTreeSet<Name>, out: &mut BTreeSet<Name>) {
        if self.names.is_empty() && out.is_empty() {
            *out = names.clone();
            return;
        }
        for n in names {
            match self.names.get(n) {
                Some(image) => out.extend(image.iter().cloned()),
                None => {
                    out.insert(n.clone());
                }
            }
        }
    }

    /// `below`'s reads under this substitution.
    fn after(&self, below: &Self) -> Self {
        if below.is_id() {
            return self.clone();
        }
        let mut names: BTreeMap<Name, BTreeSet<Name>> = below
            .names
            .iter()
            .map(|(n, image)| (n.clone(), self.image_of(image)))
            .collect();
        for (n, image) in &self.names {
            names.entry(n.clone()).or_insert_with(|| image.clone());
        }
        names.retain(|n, image| !(image.len() == 1 && image.contains(n)));
        let mut witness_reads = self.image_of(&below.witness_reads);
        witness_reads.extend(self.witness_reads.iter().cloned());
        Self {
            names,
            witness_reads,
        }
    }
}

/// The names a substitution could act on below a variable, for a walk that reads each
/// variable's bounds of its own polarity only: [`consulted_below`] with nothing collapsed.
/// `spec_key`'s walk reads the bound graph so, and keys its memo on the part of its
/// substitution these names select.
pub(super) struct ConsultedNames(CompactState);

impl ConsultedNames {
    pub(super) fn new() -> Self {
        ConsultedNames(CompactState::new(false))
    }

    /// The names below `state` at polarity `pol`; `None` where they are not known.
    pub(super) fn below(
        &mut self,
        solver: &mut Solver,
        state: &Rc<crate::ccl::InferVar>,
        pol: bool,
    ) -> Option<Rc<ConsultedReads>> {
        consulted_below(solver, state, pol, (false, false), &mut self.0)
    }
}

/// Maximum propagation rounds before dependency summaries become unknown.
const CYCLE_CLOSURE_ROUNDS: usize = 64;

/// [`CompactState::memo`]'s key retains the enclosing crossing depths and the binder names
/// the walk may read, together with the variable, polarity and position flags.
type MemoKey = (InferVarId, bool, Vec<FunBinder>, bool, bool);

/// A [`CompactState::components`] key: the variable, the polarity, and whether the walk is at
/// the position ([`fallback_allowed`]).
type ComponentKey = (InferVarId, bool, bool);

/// How many additional rounds a cyclic component may take after allowing one round per member.
/// A contribution may need to cross one back edge per round.
pub(super) const COMPONENT_ROUNDS: usize = 64;

/// A memoized [`compact_go`] result, with the index its key was entered at, which says whether
/// the result is final or pending in an open component ([`ComponentWalk::reuse`]).
#[derive(Clone)]
struct Memoized {
    ty: CompactType,
    index: usize,
    /// Whether the value is all the walk below produced ([`CompactState::impure`]).
    pure: bool,
}

type KindRenames = (Vec<crate::ccl::ty::WitnessId>, Subst);

/// [`CompactState::consulted`]'s key: the variable, the polarity, whether the walk is at the
/// position, and whether the position is invariant.
type MemoKeyAt = (InferVarId, bool, bool, bool);

/// Walk-wide state threaded through [`compact_go`]: the cycle-tracking tables.
/// ([`Position`] stays a per-path argument — it is scoped to one variable's bound
/// chain and reset across structural boundaries — and the substitution
/// accumulator composes per edge.)
struct CompactState {
    #[cfg(test)]
    expanded: usize,
    #[cfg(test)]
    consulted_expanded: usize,
    /// The variables being expanded and the cyclic components of the bound graph not yet
    /// finished ([`ComponentWalk`]). A back edge along a bound chain reads the variable's value
    /// in its component's last round.
    components: ComponentWalk<ComponentKey, CompactType, (Vec<FunBinder>, bool, Subst)>,
    /// What each variable compacted to, for one reached again under a substitution that acts
    /// on none of the names below it ([`consulted_below`]). Without it a variable is walked
    /// once per path that reaches it, and a bound graph shares variables freely: constraining
    /// `?a <: ?b` copies `?a`'s lower bounds onto `?b`, so `?b` reaches `?a`'s bounds twice,
    /// and each level of a nested type doubles the walk.
    ///
    /// The key retains the names that closing can read. Each other enclosing binder is an
    /// unnamed crossing. Unknown reads retain all names. The two position flags record
    /// whether the walk is at the position
    /// ([`fallback_allowed`]) and whether it is invariant. Round a cycle it depends on the
    /// values of the cycle's other variables, which a back edge reads from the component's
    /// last round, so it does not depend on the path either.
    memo: HashMap<MemoKey, Memoized>,
    /// [`CompactState::memo`] for a walk under a substitution that acts below the variable:
    /// each result with the substitution it was computed under, restricted to the names the
    /// walk below reads ([`consulted_below`]). The walk below reads no other entry, so the
    /// result is a function of that restriction. Where the reads below are unknown, the
    /// substitution is whole.
    memo_under: HashMap<MemoKey, Vec<(Subst, Memoized)>>,
    /// Complete dependency summaries for each variable and position in this walk.
    consulted: HashMap<MemoKeyAt, Option<Rc<ConsultedReads>>>,
    /// The witness correspondences depend only on the fixed kind graph.
    kind_renames: HashMap<crate::ccl::ty::FunKindVarId, Option<KindRenames>>,
    /// An equality with a closed type holds independently of the read's frame and polarity.
    exact_bounds: HashMap<InferVarId, Option<ExactBound<Type>>>,
    /// Placeholder ids minted for genuinely recursive revisits.
    recursive: HashMap<(InferVarId, bool), InferVarId>,
    /// Barrier variables whose lower bounds are currently being joined. Keyed on the
    /// barrier alone: its lowers are read at positive polarity whatever the reference's.
    barriers_in_process: HashSet<InferVarId>,
    /// Placeholder ids minted for a barrier variable revisited while its lowers are being
    /// joined, which the walk records in `rec_vars` as `recursive`'s are.
    barrier_recursive: HashMap<InferVarId, InferVarId>,
    /// Bounds of recursive variables (surfaced as `RecursiveType` errors by
    /// `coalesce_compact`).
    rec_vars: BTreeMap<InferVarId, CompactType>,
    /// The definitions the walk holds ([`CompactLets`]).
    scope_lets: Rc<CompactLets>,
    /// The scopes the walk is inside of, innermost last ([`Frame`]).
    frames: Vec<Frame>,
    /// Whether the opposite-polarity collapse may fire at all on this walk.
    /// False for [`compact_type_polarity_only`]; see [`fallback_allowed`].
    collapse: bool,
    /// Whether each position collects its [`ContributionOrigins`]: only a failure reported at a
    /// position reads them ([`compact_type_with_origins`]).
    origins: bool,
    /// Whether each function position records the capability variables standing at it
    /// ([`CapabilitySet::vars`](crate::ccl::capabilities::CapabilitySet::vars)): only a rendering of a
    /// polymorphic type reads them ([`compact_type_for_display`]).
    capability_vars: bool,
    /// The functions the walk is inside of, and the closing memo over them
    /// (`src/ccl/design/type-inference.md`, "Where the conversions run"): a
    /// refinement's references to enclosing binders become indices before
    /// `merge_refinements` compares refinements, so a closed cast and a live emitted
    /// function meeting at one variable spell one refinement one way. `key_go` threads
    /// the same type, so a key and a compacted type agree.
    scope: RefinementScope,
    /// How many data-function domains enclose the walk, counting a function whose kind is
    /// not yet known to be compute: a refinement there naming a joined binder has no join
    /// ([`JoinViolation`]).
    data_domain_depth: u32,
    /// `Some` while a sum's candidate compacts, set to `true` when the walk drops a
    /// refinement naming a joined binder from it: the candidate then widens to every
    /// subtype of what remains ([`compact_type_kind`]).
    candidate_widened: Option<bool>,
    /// For each binder the accumulated substitution joins over with no term at the key, the
    /// polarity and the [`data_domain_depth`](Self::data_domain_depth) at the bound whose edge
    /// introduced the join. The join is of that bound's values, so a refinement naming the
    /// binder is judged by where it stands in the bound: a data domain the bound itself is in
    /// does not count, and a position the bound is walked at opposite polarity to is positive
    /// in it. A binder missing here is judged from the root of the walk: one joined before the
    /// walk began, and one with a term at the key, which reads at the target's key in any data
    /// domain.
    join_entries: BTreeMap<Name, (bool, u32)>,
    join_violations: Vec<JoinViolation>,
    /// Each variable's own reads, for [`content_mentions`]. Several bounds can discharge names
    /// from the same holder, so their eligibility checks share its content walk.
    own_content: Rc<std::cell::RefCell<ContentWalk>>,
    /// Whether each bound contributes to its holder's own type, by holder and bound side.
    /// The graph is fixed during this walk, and eligibility is independent of the incoming
    /// substitution, so revisits reuse the decision without splitting its morphism again.
    own_bounds: HashMap<(InferVarId, bool), Rc<Vec<bool>>>,
    /// [`Self::incoming_below`], per variable: the graph is fixed during this walk.
    incoming_below: HashMap<InferVarId, Rc<BTreeSet<InferVarId>>>,
    /// How many times the walk has produced more than a value: a recursive placeholder or its
    /// bound, a join violation, a widened candidate, a refinement naming a joined binder, or a
    /// reuse of a value whose walk did. A memoized value whose walk left the count unchanged is
    /// pure, a function of its key alone, and outlives its walk ([`FixedGraph`]).
    impure: u64,
    /// The memo entries this walk made that are not pure, which [`Self::finish_walk`] drops.
    impure_entries: Vec<(MemoKey, Option<Subst>)>,
}

impl CompactState {
    /// End one compaction's walk in a state a later one continues: take what it reported, and
    /// drop the memoized values only it may read.
    fn finish_walk(&mut self) -> (BTreeMap<InferVarId, CompactType>, Vec<JoinViolation>) {
        debug_assert!(
            self.barriers_in_process.is_empty()
                && self.candidate_widened.is_none()
                && self.data_domain_depth == 0
                && self.join_entries.is_empty()
                && self.scope.enclosing().is_empty(),
            "a compaction's walk ends where it began"
        );
        for (key, under) in self.impure_entries.drain(..) {
            match under {
                None => {
                    self.memo.remove(&key);
                }
                Some(subst) => {
                    if let Some(entries) = self.memo_under.get_mut(&key) {
                        entries.retain(|(s, _)| *s != subst);
                    }
                }
            }
        }
        self.recursive.clear();
        self.barrier_recursive.clear();
        (
            std::mem::take(&mut self.rec_vars),
            std::mem::take(&mut self.join_violations),
        )
    }

    /// The definitions this compaction held, which its value reads: a value reading one serves
    /// only its own compaction ([`Self::impure`]), so the next compaction holds its own.
    fn take_type_lets(&mut self) -> Rc<CompactLets> {
        std::mem::take(&mut self.scope_lets)
    }

    /// The variables standing below `u` along mirrored edges, transitively: what the walk
    /// reads of `u`'s mirrored bounds.
    fn incoming_below(
        &mut self,
        solver: &Solver,
        u: &Rc<crate::ccl::InferVar>,
    ) -> Rc<BTreeSet<InferVarId>> {
        if let Some(below) = self.incoming_below.get(&u.uid) {
            return Rc::clone(below);
        }
        let mut below = BTreeSet::new();
        let mut stack = vec![Rc::clone(u)];
        while let Some(v) = stack.pop() {
            for w in v.bounds(solver).incoming_variables() {
                if below.insert(w.uid) {
                    stack.push(Rc::clone(w));
                }
            }
        }
        let below = Rc::new(below);
        self.incoming_below.insert(u.uid, Rc::clone(&below));
        below
    }

    fn adjacency_cycle_at(
        &mut self,
        solver: &Solver,
        state: &Rc<crate::ccl::InferVar>,
        pos: Position<'_>,
    ) -> bool {
        if state.bounds(solver).incoming_variables().is_empty() {
            return false;
        }
        let walked_at = if pos.invariant { None } else { Some(true) };
        let structural_ancestor = |(v, p, _): &ComponentKey| {
            *v != state.uid
                && walked_at.is_none_or(|at| *p == at)
                && !pos.parents.is_some_and(|parents| parents.contains(*v))
        };
        // Only a structural ancestor outside the current bound chain can close this cycle.
        // Without one, the transitive adjacency set is unnecessary except for rendering.
        if !self.components.expanding_keys().any(structural_ancestor) {
            return false;
        }
        let below = self.incoming_below(solver, state);
        self.components
            .expanding_keys()
            .filter(|k| structural_ancestor(k))
            .any(|(v, _, _)| below.contains(v))
    }

    fn own_bound_flags(
        &mut self,
        solver: &mut Solver,
        uid: InferVarId,
        lower: bool,
        bounds: &[crate::ccl::Bound],
        check: impl Fn(&mut Solver, &crate::ccl::Bound) -> bool,
    ) -> Rc<Vec<bool>> {
        let flags = Rc::clone(
            self.own_bounds
                .entry((uid, lower))
                .or_insert_with(|| Rc::new(bounds.iter().map(|b| check(solver, b)).collect())),
        );
        assert_eq!(
            flags.len(),
            bounds.len(),
            "bound lists stay fixed during compaction"
        );
        flags
    }

    /// Open the scope over the `binders` innermost binders the walk entered ([`Frame`]).
    fn open_frame(&mut self, binders: usize) -> Frame {
        let end = self.scope.enclosing().len();
        let frame = Frame {
            start: end - binders,
            end,
        };
        self.frames.push(frame);
        frame
    }

    /// Close the scope `frame` opened, with the definitions held in a scope over its binders.
    fn close_frame(&mut self, frame: Frame) -> TypeLets {
        let closed = self
            .frames
            .pop()
            .expect("a scope is closed where it was opened");
        debug_assert_eq!(closed.end, frame.end, "scopes close innermost first");
        self.scope_lets
            .lets_at(&self.scope.enclosing()[..frame.end])
    }

    /// Hold the definitions `r`, a refinement forced with its `let` exits held, reads
    /// ([`CompactLets::hold`]), and `r` reading each by the name it is held under.
    fn hold_lets_read_by_refinement(
        &mut self,
        solver: &mut Solver,
        held: Vec<(Name, Rc<HeldTerm>)>,
        r: crate::ccl::Refinement,
    ) -> crate::ccl::Refinement {
        if held.is_empty() {
            return r;
        }
        // The value reads definitions this compaction holds ([`Self::take_type_lets`]).
        self.impure += 1;
        let (subst, _) = Rc::make_mut(&mut self.scope_lets).hold(
            solver,
            held,
            self.scope.enclosing(),
            &self.frames,
        );
        subst.force_refinement(solver, &r)
    }

    fn new(collapse: bool) -> Self {
        CompactState {
            #[cfg(test)]
            expanded: 0,
            #[cfg(test)]
            consulted_expanded: 0,
            components: ComponentWalk::new(COMPONENT_ROUNDS),
            memo: HashMap::new(),
            memo_under: HashMap::new(),
            consulted: HashMap::new(),
            kind_renames: HashMap::new(),
            exact_bounds: HashMap::new(),
            recursive: HashMap::new(),
            barriers_in_process: HashSet::new(),
            barrier_recursive: HashMap::new(),
            rec_vars: BTreeMap::new(),
            scope_lets: Rc::default(),
            frames: Vec::new(),
            collapse,
            capability_vars: false,
            origins: false,
            scope: RefinementScope::default(),
            data_domain_depth: 0,
            candidate_widened: None,
            join_entries: BTreeMap::new(),
            join_violations: Vec::new(),
            own_content: Default::default(),
            own_bounds: HashMap::new(),
            incoming_below: HashMap::new(),
            impure: 0,
            impure_entries: Vec::new(),
        }
    }

    fn into_graph(self, term: CompactType) -> CompactGraph {
        CompactGraph {
            term,
            rec_vars: self.rec_vars,
            join_violations: self.join_violations,
            lets: self.scope_lets,
        }
    }

    fn kind_renames(
        &mut self,
        solver: &mut Solver,
        kind: &Rc<crate::ccl::ty::FunKindVar>,
    ) -> Option<&KindRenames> {
        self.kind_renames
            .entry(kind.uid)
            .or_insert_with(|| kind_renames(solver, kind))
            .as_ref()
    }
}

/// The set `capabilities` states at a position of polarity `pol`, with the capability variables
/// standing there when the walk records them: at an input, the position's own variable, and
/// at an output, every variable flowing into it, which a rendering keeps where it also stands
/// at an input.
fn capabilities_at(
    solver: &mut Solver,
    capabilities: &crate::ccl::capabilities::Capabilities,
    pol: bool,
    subst: &Subst,
    st: &CompactState,
) -> crate::ccl::capabilities::CapabilitySet {
    // Each exception stands at the type its bounds resolve to, whether or not the walk records
    // variables: a monomorphic function's contract states it too.
    let mut set = capabilities.set_in(solver).with_types_resolved(solver);
    if set.any_key(|_| true) {
        let mut known = crate::ccl::capabilities::Capabilities::known(set)
            .restate_keys(&|n| subst.footprint_key(n));
        st.scope.closed_capabilities(&mut known);
        set = known.set_in(solver);
    }
    if st.capability_vars
        && let Some(v) = if pol {
            capabilities.provided_var()
        } else {
            capabilities.accepted_var()
        }
    {
        set.vars = v.sources(solver, pol);
    }
    set
}

/// The resolution of a barrier variable, under `subst_acc`, as a [`CompactType`]: the join
/// of its lower bounds with opaque-dependent positive refinements removed, and the opaque
/// binders still named by negative or invariant refinements.
///
/// A lower bound that reaches `barrier` again is a recursive type. No occurs check keeps
/// that graph from forming: the constrain arm recording a barrier's lower bound runs none.
/// The revisit is a placeholder variable, and the join is recorded under it in
/// `st.rec_vars`, which `coalesce_compact` reports as `CoalesceError::RecursiveType`.
/// Every revisit counts as recursive, including one reached through inference variables
/// alone: the lowers are walked as new positions, so no parent path spans the barrier,
/// and the `Infer` arm treats a cycle through a barrier the same way.
fn join_barrier_lowers(
    solver: &mut Solver,
    barrier: &crate::ccl::InferVar,
    subst_acc: &Subst,
    st: &mut CompactState,
) -> (CompactType, Vec<Name>) {
    if st.barriers_in_process.contains(&barrier.uid) {
        st.impure += 1;
        let placeholder = *st
            .barrier_recursive
            .entry(barrier.uid)
            .or_insert_with(fresh_infer_var_id);
        return (CompactType::from_var(placeholder), Vec::new());
    }
    st.barriers_in_process.insert(barrier.uid);
    // As [`expand_variable`] reads a variable, in its scope.
    let opaque = barrier
        .opaque()
        .expect("a barrier names the binders it hides");
    let subst_acc = subst_acc.binders_in(&barrier.telescope);
    let subst_acc = &*subst_acc.shadow_all(opaque.iter());
    let lowers = barrier.bounds(solver).lower().to_vec();
    let mut joined = CompactType::empty();
    for b in &lowers {
        let inner_acc = b.reading_subst(solver, subst_acc);
        let bc = compact_bound(solver, &b.ty, true, &inner_acc, Position::default(), st);
        joined = CompactType::merge(solver, true, joined, bc);
    }
    let mut escaped = Vec::new();
    joined.resolve_barrier_refinements(
        Variance::Covariant,
        &|term| st.scope_lets.opaque_reads(term, opaque),
        &mut escaped,
    );
    st.barriers_in_process.remove(&barrier.uid);
    if let Some(rec_uid) = st.barrier_recursive.remove(&barrier.uid) {
        st.impure += 1;
        st.rec_vars.insert(rec_uid, joined);
        return (CompactType::from_var(rec_uid), escaped);
    }
    (joined, escaped)
}

/// The resolution of `barrier` in its own context, and the opaque binders it names at a
/// negative position: what `super::barrier::solve_barrier_vars` checks the upper bounds
/// against. A walk of its own, so it reads the graph as it stands and changes nothing.
///
/// A graph, because a lower bound can reach `barrier` again: the resolution is then a
/// recursive type, whose bounds are in `rec_vars`.
pub(super) fn barrier_resolution(
    solver: &mut Solver,
    barrier: &crate::ccl::InferVar,
) -> (CompactGraph, Vec<Name>) {
    let mut st = CompactState::new(true);
    let (term, escaped) = join_barrier_lowers(solver, barrier, &Subst::id(), &mut st);
    let graph = CompactGraph {
        term,
        rec_vars: st.rec_vars,
        join_violations: st.join_violations,
        lets: st.scope_lets,
    };
    (graph, escaped)
}
/// Compact a variable kind's witness range through the shared graph read.
fn var_binder_kind(
    solver: &mut Solver,
    k: &Rc<crate::ccl::ty::FunKindVar>,
    position: usize,
    pol: bool,
    subst_acc: &Subst,
    st: &mut CompactState,
) -> Option<CompactTypeKind> {
    super::kind_range::fold(
        solver,
        k,
        position,
        subst_acc,
        |solver, kind, subst| compact_type_kind(solver, kind, pol, subst, st),
        CompactTypeKind::merge,
    )
}

/// A [`TypeKind`] as a [`CompactTypeKind`]: every type it carries decomposed into the
/// lattice, the kind itself crossing as itself. The one conversion, so a kind reaching the
/// carrier as a Σ's witness and one reaching it as a *kinding constraint* on a free
/// witness become the same thing — which is what lets binding read either.
fn compact_type_kind(
    solver: &mut Solver,
    type_kind: &crate::ccl::ty::TypeKind,
    pol: bool,
    subst_acc: &Subst,
    st: &mut CompactState,
) -> CompactTypeKind {
    use crate::ccl::ty::TypeKind;
    // Variant for variant: every type a kind carries — a candidate, a key bound's parameter
    // — is a position, so it compacts like one. A kind that carries no type has nothing to
    // decompose and crosses as itself.
    match type_kind {
        TypeKind::Family { .. } => {
            unreachable!("a family's kind is a family parameter's, and no witness ranges over it")
        }
        // **A candidate naming a joined binder** is one domain per value of the binder, so
        // the kind over every value is every subtype of the candidate without what it
        // states about the binder (`src/ccl/design/type-inference.md`, "A contribution
        // crosses the binders after its target"). The candidates' kinds then join.
        TypeKind::Enumerated(domains) => {
            let mut joined: Option<CompactTypeKind> = None;
            for d in domains {
                let depth = std::mem::take(&mut st.data_domain_depth);
                let outer = st.candidate_widened.replace(false);
                let candidate = compact_go(solver, d, pol, subst_acc, Position::candidate(), st);
                let widened = std::mem::replace(&mut st.candidate_widened, outer);
                st.data_domain_depth = depth;
                let kind = if widened == Some(true) {
                    CompactTypeKind::SubtypesOf(Box::new(candidate))
                } else {
                    CompactTypeKind::Enumerated(vec![candidate])
                };
                // One sum's candidates are alternatives for its one witness, so they join at
                // either polarity: a meet would intersect them, and a sum in a negative
                // position would compact to the kind admitting nothing.
                joined = Some(match joined {
                    Some(prev) => CompactTypeKind::merge(solver, true, prev, kind),
                    None => kind,
                });
            }
            joined.unwrap_or(CompactTypeKind::Enumerated(Vec::new()))
        }
        TypeKind::SubtypesOf(k) => CompactTypeKind::SubtypesOf(Box::new(compact_go(
            solver,
            k,
            pol,
            subst_acc,
            Position::default(),
            st,
        ))),
        TypeKind::UIntRanges => CompactTypeKind::UIntRanges,
        TypeKind::Type => CompactTypeKind::Type,
    }
}

/// Every kind variable's binder correspondence, one per line. Diagnostic only — the
/// substitution half of [`crate::ccl::ty::dump_kind_vars`], which shows only the edges.
#[cfg(debug_assertions)]
pub fn dump_kind_correspondences(solver: &mut Solver) -> String {
    let mut out = String::new();
    for v in solver.funkind_vars().to_vec() {
        let Some((_, corr)) = kind_renames(solver, &v) else {
            continue;
        };
        if !corr.is_id() {
            out.push_str(&format!("k{}: {}\n", v.uid.0, corr.render_witnesses()));
        }
    }
    out
}

/// `acc` extended with the **binder correspondence** this kind states.
///
/// A kind variable's binders are the positions on it, and everything recorded below it is a
/// collection whose binders correspond to those positions one for one. So a reference to an
/// arm's binder, reaching a consumer, denotes the consumer's — and the map that says so is
/// derivable here and nowhere earlier: it needs an arity, and an arity is what the bounds
/// answer once the kind graph is closed.
///
/// Composed into the accumulated substitution exactly as a Pi binder's rename is, so every
/// bound the walk records below this function is already spelled in this kind's binders.
fn fun_kind_correspondence(
    solver: &mut Solver,
    fun_kind: &crate::ccl::ty::FunKind,
    acc: &Subst,
    st: &mut CompactState,
) -> Subst {
    let crate::ccl::ty::FunKind::Var(k) = fun_kind else {
        return acc.clone();
    };
    match st.kind_renames(solver, k) {
        Some((mine, hop)) => Subst::then(solver, &acc.shadow_witnesses(mine), hop),
        None => acc.clone(),
    }
}

/// [`fun_kind_correspondence`] for a **part** of a function over `k`, reached along a bound
/// chain rather than by entering the function: the occurrences reaching it are renamed onto
/// `k`'s binders, and `acc` then acts on them, discharging them where it does. Entering the
/// function is what shadows `acc`'s mappings for its binders, and a part reached along a chain
/// has not entered it.
fn part_correspondence(
    solver: &mut Solver,
    k: &Rc<crate::ccl::ty::FunKindVar>,
    acc: &Subst,
    st: &mut CompactState,
) -> Subst {
    match st.kind_renames(solver, k) {
        Some((_, hop)) => Subst::then(solver, hop, acc),
        None => acc.clone(),
    }
}

/// `k`'s binders, and the renames onto them of every binder related to `k` that a reference
/// reaching a position of `k`'s function can be spelled in. A kind with zero or unknown
/// arity has no correspondence to read.
fn kind_renames(solver: &mut Solver, k: &Rc<crate::ccl::ty::FunKindVar>) -> Option<KindRenames> {
    let arity = k.arity(solver)?;
    if arity == 0 {
        return None;
    }
    // Built on its own and **composed** onto the accumulator, not inserted into it: a
    // reference already renamed by an outer hop has to be carried on by this one. Inserting
    // leaves the outer entry pointing at a name this hop has since moved, so a chain
    // resolves to its first hop and the walk answers with an intermediate spelling.
    // A bound relates two spellings of one collection, so position *i* is position *i*.
    //
    // This kind's own binders, picked once — every rename below targets one of them.
    let mine = k.binder_ids(solver);
    // **Downward without limit, upward one hop.** A spelling reaching this position can be
    // several relations away, through kinds below kinds below this one, and a reference to the
    // furthest arrives at this position spelled in that kind's binder. Every hop downward says
    // the same thing, that what flowed in is this position's index, so following them to the
    // end is the same statement repeated rather than a new one.
    //
    // Closing over the whole *component* is what does not work, and the direction is why:
    // an edge is recorded on both ends, so expanding upward as well yields `σ_a → σ_b` at
    // one kind and `σ_b → σ_a` at another, and which applies depends on where the walk
    // stands. `lower` is directed away from this kind, so its closure stays a function onto
    // `mine`. A demand above is read and not continued through, for the reason
    // [`var_binder_kind`] gives under *Above*: the kinds below a consumer are the other
    // collections reaching it, siblings of this one rather than more of it.
    let mut stack: Vec<(crate::ccl::ty::FunKind, bool)> =
        k.upper(solver).into_iter().map(|u| (u, false)).collect();
    stack.extend(k.lower(solver).into_iter().map(|l| (l, true)));
    let mut seen: Vec<crate::ccl::ty::FunKindVarId> = vec![k.uid];
    let mut hop = Subst::id();
    while let Some((related, expand)) = stack.pop() {
        if let crate::ccl::ty::FunKind::Var(v) = &related
            && expand
            && !seen.contains(&v.uid)
        {
            seen.push(v.uid);
            stack.extend(v.lower(solver).into_iter().map(|l| (l, true)));
        }
        for (id, mine) in related
            .binder_ids(solver)
            .into_iter()
            .zip(&mine)
            .take(arity)
        {
            if id != *mine {
                hop.insert_witness_rename(&id, mine);
            }
        }
    }
    Some((mine, hop))
}

/// [`compact_go`] on a bound's type `ty` under `subst_acc`, the walk's substitution composed
/// with the bound's edge: a binder the edge joins over with no term at the key enters
/// [`CompactState::join_entries`] at this bound for the walk below it.
fn compact_bound(
    solver: &mut Solver,
    ty: &Type,
    pol: bool,
    subst_acc: &Subst,
    pos: Position<'_>,
    st: &mut CompactState,
) -> CompactType {
    let entered: Vec<Name> = subst_acc
        .unkeyed_joined_binders()
        .filter(|n| !st.join_entries.contains_key(*n))
        .cloned()
        .collect();
    for n in &entered {
        st.join_entries
            .insert(n.clone(), (pol, st.data_domain_depth));
    }
    let ct = compact_go(solver, ty, pol, subst_acc, pos, st);
    for n in &entered {
        st.join_entries.remove(n);
    }
    ct
}

/// Compact `ty` at polarity `pol`, composing `subst_acc` — the substitution
/// accumulated from the edges walked so far — into every refinement predicate
/// materialized along the way. `subst_acc` is `Subst::id()` for ordinary
/// (non-dependent) types, in which case it is a perfect no-op and this behaves
/// exactly as the substitution-free solver. A non-identity accumulator arises
/// from Pi-binder correspondences and dependent-application discharges: each
/// bound edge composes its own `subst` in (`then(edge_subst, subst_acc)`), and
/// the composite is applied where a refinement predicate is reached — the
/// coalesce-time forcing of suspended substitutions (design §3.6).
///
/// **Sibling walk — change the two together.** `key_go`
/// (`src/ccl/infer/solver/spec_key.rs`) traverses `Type` in lockstep with this
/// function: the same polarity flip on a `Fun` domain, the same no-flip on
/// `History` children, the same `then(edge_subst, subst_acc)` composition at a
/// bound edge, the same binder shadowing for a Pi codomain, the same
/// `(uid, pol)` cycle guard. That agreement *is* the soundness argument for a
/// specialization key: a bound the key cannot see is one the clone's own
/// resolution cannot see either, because the clone resolves through this walk
/// over the same edges from the same side. Nothing enforces it, so a new `Type`
/// variant — or a change to how an edge substitution composes, or to where
/// polarity flips — has to be mirrored there in the same change. A divergence is
/// silent, and what it produces is a shared clone whose interior was resolved
/// against a different use's argument.
///
/// `pos` says where the walk stands relative to the position it entered — the bound
/// chain it is following, and whether that position is a data function's domain, where
/// variance does not distinguish the two sides ([`Position`]). Both halves are set at a
/// function's domain from its kind, propagate along a variable's bound chain and through
/// a refinement's base, and reset at every other structural child, because they answer a
/// question about the position and a structural child is a new one.
///
/// One stack frame per type layer and bound edge crossed; the stack grows on demand, as the
/// other solver walks do.
fn compact_go(
    solver: &mut Solver,
    ty: &Type,
    pol: bool,
    subst_acc: &Subst,
    pos: Position<'_>,
    st: &mut CompactState,
) -> CompactType {
    let mut ct = crate::util::ensure_sufficient_stack(|| {
        compact_go_inner(solver, ty, pol, subst_acc, pos, st)
    });
    // A type a variable's bound holds is born where the bound says; the variable's arm
    // records it. Any other type contributes without a recorded birth.
    if st.origins && !stands_for_a_variable(ty) {
        ct.origins = ct.origins.union(ContributionOrigins::unknown());
    }
    ct
}

/// Whether `ty` is a variable, refined or not: what it contributes is its bounds', whose births
/// they record ([`ContributionOrigins`]).
pub(super) fn stands_for_a_variable(ty: &Type) -> bool {
    match ty {
        Type::Infer(_) => true,
        Type::Refinement(base, _) => stands_for_a_variable(base),
        _ => false,
    }
}

/// The body of [`compact_go`].
fn compact_go_inner(
    solver: &mut Solver,
    ty: &Type,
    pol: bool,
    subst_acc: &Subst,
    pos: Position<'_>,
    st: &mut CompactState,
) -> CompactType {
    // **An elimination reads the outermost function** (`crate::ccl::subst::Elim`). A variable
    // or a refinement passes it on to what it stands for and a function consumes it; any other
    // type is not a collection, so nothing is eliminated, and in particular not a collection
    // nested in it, as a feed place type's payload is. The solver and a substitution drop it at
    // the same place (`eliminate_at`, `Subst::eliminate_top`).
    if !matches!(ty, Type::Infer(_) | Type::Refinement(..) | Type::Fun { .. })
        && let Some((_, rest)) = subst_acc.top_elim()
    {
        return compact_go(solver, ty, pol, &rest, pos, st);
    }
    match ty {
        // Not a type — an annotation-position obligation, erased by
        // `normalize_annotation` before any constraint is emitted (see `Type::BoundedHole`).
        Type::BoundedHole(_) | Type::BarrierHole(_) => {
            unreachable!("{ty:?} reached the solver; `normalize_annotation` must erase it")
        }
        // A type `let` stands for its body with the definition discharged, so the body
        // compacts under the discharge, composed ahead of what the edges walked so far give.
        Type::Let(l) => {
            let acc = subst_acc.under_type_let(solver, l);
            compact_go(solver, &l.body, pol, &acc, pos, st)
        }
        // Atomic types contribute a single atom. A term substitution never
        // touches an atom, so `subst_acc` is irrelevant here.
        Type::Base(_)
        | Type::UIntRange(_)
        | Type::DataSource(_)
        | Type::ChanDom(..)
        | Type::Param(_)
        | Type::Txn(_) => CompactType::from_atom(AtomKey::from_type(solver, ty).unwrap()),
        // No bound holds an undetermined type, since `constrain_go` records nothing for one, and
        // a run reads an imported one as a variable (`normalize_annotation`).
        Type::Undetermined(_) => unreachable!("an undetermined type reached compaction: {ty}"),
        // Component `𝑘` compacts under the binders of the `𝑘` components before it, as a
        // codomain compacts under its function's: each is a crossing for what lands below,
        // and a component's binder shadows the accumulated substitution after it.
        Type::DepTuple(cs) => {
            let mut acc = subst_acc.clone();
            let mut components = Vec::with_capacity(cs.len());
            for (k, (name, t)) in cs.iter().enumerate() {
                let frame = (k > 0).then(|| st.open_frame(k));
                let mut component = compact_go(solver, t, pol, &acc, Position::default(), st);
                if let Some(frame) = frame {
                    component.lets = st.close_frame(frame);
                }
                components.push(component);
                st.scope.enter(name.clone().into());
                if let Some(b) = name {
                    acc = acc.shadow(b);
                }
            }
            cs.iter().for_each(|_| st.scope.exit());
            CompactType {
                dep_tuple: Some(CompactDepTuple {
                    names: cs.iter().map(|(n, _)| n.clone()).collect(),
                    components,
                }),
                ..CompactType::value()
            }
        }
        // A domain is an index type, compacted as a data domain is; the body compacts under
        // every binder, as a codomain under its function's.
        Type::Family { binders, body } => {
            let domains = binders
                .iter()
                .map(|(_, t)| compact_go(solver, t, pol, subst_acc, Position::invariant(), st))
                .collect();
            let mut acc = subst_acc.clone();
            for (name, _) in binders {
                st.scope.enter(name.clone().into());
                if let Some(b) = name {
                    acc = acc.shadow(b);
                }
            }
            let frame = (!binders.is_empty()).then(|| st.open_frame(binders.len()));
            let mut body = compact_go(solver, body, pol, &acc, Position::default(), st);
            if let Some(frame) = frame {
                body.lets = st.close_frame(frame);
            }
            binders.iter().for_each(|_| st.scope.exit());
            CompactType {
                family: Some(CompactFamily {
                    names: binders.iter().map(|(n, _)| n.clone()).collect(),
                    domains,
                    body: Box::new(body),
                }),
                ..CompactType::value()
            }
        }
        // A projection holds a term, so a term substitution acts on it, as it does on
        // a predicate: a dependent application's `[c ↦ 𝑎]` turns `σ₁(c)` into `σ₁(𝑎)`.
        //
        // A family's arguments are held terms, substituted and closed as a projection's is.
        // Only Check meets one: a generalized type is born after inference.
        Type::CollectionProjection(_) | Type::FamilyApp(_) => {
            // The held terms are substituted as terms; the witness half has nothing in them
            // to act on.
            // A `let` exit is held, as at a refinement: the term keeps reading the binder.
            let acting = subst_acc
                .without_witnesses()
                .unwrap_or_else(|| subst_acc.clone());
            let mut ty = acting.without_lets().apply_projection_shared(solver, ty);
            if let Type::FamilyApp(app) = &ty
                && let Some(result) = app.known_lookup(solver)
            {
                return compact_go(solver, &result, pol, &acting.only_lets(), pos, st);
            }
            if let Type::CollectionProjection(p) = &ty
                && let Some((keys, frame)) = p.key_view(solver)
            {
                // The witness projection from the domain still reads the collection's definition.
                let frame = Subst::then(solver, &frame, &acting.only_lets());
                return compact_go(solver, &keys, pol, &frame, pos, st);
            }
            let mut held = Vec::new();
            if acting.has_lets() {
                let reads: Vec<Name> = ty
                    .held_terms()
                    .flat_map(|t| crate::ccl::ccl_utils::free_names(t))
                    .collect();
                let enclosing = st.scope.enclosing().to_vec();
                let frames = st.frames.clone();
                st.impure += 1;
                let subst;
                (subst, held) = Rc::make_mut(&mut st.scope_lets).hold(
                    solver,
                    acting.lets_read_by(reads),
                    &enclosing,
                    &frames,
                );
                if !subst.is_id() {
                    ty = subst.apply_projection_shared(solver, &ty);
                }
            }
            // A projection a bound's holder side reads back is that holder's binder
            // (`crate::ccl::subst::Elim::ReadBack`), landing as a reference does.
            if let Type::WitnessRef(_) = &ty {
                return compact_go(solver, &ty, pol, subst_acc, pos, st);
            }
            // Landing closes, as a refinement's does: references to the walk's enclosing
            // binders become indices.
            let mut ty = st.scope.read_atom(ty);
            for term in ty.held_terms_mut() {
                st.scope.close_held(solver, term);
            }
            // The atom reads the definitions it holds through, so a projection reaching the
            // position with a definition discharged is the same atom ([`ClosedAtom::held`]).
            let atom = AtomKey::held(solver, &ty, &held).unwrap_or_else(|| {
                unreachable!("a substitution keeps a holding type's form or reads it back: {ty}")
            });
            CompactType::from_atom(atom)
        }
        // `emit_let` opens a `Poly` and binds at its body; none reaches the solver.
        Type::Poly(_) => unreachable!("a polymorphic type reached `compact`"),
        // A witness reference is an ordinary atom: nullary, standing for one candidate
        // without saying which, matching only itself (see [`AtomKey::Witness`]). The
        // range comes from the variable the occurrence carries, so nothing is looked
        // up by name.
        // **A reference arrives spelled in the binders of whatever it flowed into.** The
        // accumulated substitution carries the correspondence each enclosing kind states
        // ([`fun_kind_correspondence`]), so an arm's binder reaching a consumer is the
        // consumer's by the time it lands in a position.
        Type::WitnessRef(_) => match subst_acc.apply_type_in(solver, ty) {
            Type::WitnessRef(x) => CompactType::from_atom(AtomKey::Witness(x)),
            // The replacement carries the definitions read by a projected collection.
            projected => compact_go(solver, &projected, pol, &Subst::id(), pos, st),
        },
        // Refinements ride the lattice as a refinement set: compact the underlying
        // type, then attach this layer's refinement. Walking a variable's bound
        // that is `Refinement(D, r)` therefore unions `r` into that variable's
        // compacted position — the propagation path. The accumulated
        // substitution is *forced* on the refinement: it rebuilds the predicate
        // with its free binders rewritten (e.g. discharging a dependent
        // application's argument) before the refinement lands in the position.
        // The predicate is an immutable term, so a non-vacuous force builds a
        // fresh predicate from the (freshened) bound's content directly.
        Type::Refinement(inner, refinements) => {
            let mut ct = compact_go(solver, inner, pol, subst_acc, pos, st);
            for r in refinements {
                // **A refinement naming a joined binder** states something per value of the
                // binder. In a sum's candidate the candidate widens; in a data domain there
                // is no join, since each value has its own keys, unless the target's key
                // determines every joined binder it names, which then reads at the key.
                // Elsewhere the join of the values drops it at positive polarity. At negative
                // polarity dropping it narrows the type, and the join keeps only a refinement
                // every value establishes, which this walk does not compute, so it is
                // reported; a term at the key does not answer it, since a parameter is not
                // the key. Data domains and polarity are counted from the bound whose values
                // are joined ([`CompactState::join_entries`]).
                if subst_acc.joins_refinement(r) {
                    st.impure += 1;
                }
                let joined = subst_acc.joined_over_in(&r.predicate);
                let entries = || {
                    joined
                        .iter()
                        .map(|n| st.join_entries.get(n).copied().unwrap_or((true, 0)))
                };
                let in_data_domain = st.candidate_widened.is_none()
                    && entries().any(|(_, depth)| st.data_domain_depth > depth);
                let negative = entries().any(|(entered_pol, _)| pol != entered_pol);
                let at_key = in_data_domain
                    && subst_acc.joins_refinement(r)
                    && !subst_acc.joins_unkeyed_refinement(r);
                if !at_key && subst_acc.joins_refinement(r) {
                    let violation = match &mut st.candidate_widened {
                        Some(widened) => {
                            *widened = true;
                            None
                        }
                        None if in_data_domain => {
                            Some((subst_acc.joined_in(&r.predicate), JoinedPosition::Keys))
                        }
                        None if negative => Some((
                            subst_acc.joined_over_in(&r.predicate),
                            JoinedPosition::Parameter,
                        )),
                        None => None,
                    };
                    if let Some((binders, position)) = violation {
                        st.join_violations.push(JoinViolation {
                            site: subst_acc.join_site(&binders),
                            binders,
                            refinement: r.clone(),
                            position,
                        });
                    }
                    continue;
                }
                // A `let` exit is held: the predicate keeps reading the binder, and the walk
                // holds its definition for coalescing to write around the type ([`CompactLets`]).
                let (r, held) = if at_key {
                    subst_acc
                        .in_data_domain()
                        .force_refinement_holding(solver, r)
                } else {
                    subst_acc.force_refinement_holding(solver, r)
                };
                let r = st.hold_lets_read_by_refinement(solver, held, r);
                // References to the walk's enclosing binders become indices
                // before the refinement is compared or stored.
                let r = st.scope.read(solver, &r);
                ct.refinements
                    .get_or_insert_with(RefinementSet::default)
                    .insert(r);
            }
            ct
        }
        // A bare `Hole` shouldn't reach the solver (emission turns it into a
        // fresh var), but treat it as no contribution for exhaustiveness.
        Type::Hole | Type::SharedHole(_) => CompactType::empty(),
        Type::Fun {
            binder,
            fun_kind,
            domain: d,
            codomain: c,
            capabilities,
        } => {
            // **The kind's binder correspondence rides the walk from here down**, so an
            // arm's occurrences arrive already spelled in this function's binders.
            //
            // **An elimination reaching this function reads it through a term**
            // (`crate::ccl::subst::Elim`): each binder is the witness the value carries, so the
            // function binds none. The correspondence renames an arm's spelling onto this
            // kind's binders first, so the elimination then finds every occurrence.
            let (owned_acc, eliminated) = match subst_acc.top_elim() {
                Some((term, rest)) => (
                    fun_kind_correspondence(solver, fun_kind, &rest, st)
                        .project_witnesses_through(solver, fun_kind, &term),
                    true,
                ),
                None => (
                    fun_kind_correspondence(solver, fun_kind, subst_acc, st),
                    false,
                ),
            };
            let subst_acc = &owned_acc;
            // Function: domain is contravariant, and each child is a new
            // position — which for the parent path mirrors Scala's `Set.empty`
            // argument, cycles spanning only one variable's bound chain and not
            // crossing a function boundary.
            let data_domain = fun_kind.has_data_domain(solver);
            st.data_domain_depth += u32::from(data_domain);
            let dom = {
                let domain = Position::domain_of(solver, fun_kind);
                compact_go(solver, d, !pol, subst_acc, domain, st)
            };
            st.data_domain_depth -= u32::from(data_domain);
            // A Pi binder shadows the accumulated substitution inside the
            // codomain (it binds the name locally), so restrict it there.
            let cod_acc = binder
                .names()
                .fold(subst_acc.clone(), |acc, b| acc.shadow(b));
            // Entering the codomain crosses this function — named or not, it
            // deepens what a refinement landing below closes against.
            st.scope.enter(binder.clone());
            let frame = st.open_frame(1);
            let mut cod = compact_go(solver, c, pol, &cod_acc, Position::default(), st);
            cod.lets = st.close_frame(frame);
            st.scope.exit();
            debug_assert!(
                binder
                    .names()
                    .all(|binder| !refinements_name_binder(&cod, binder)),
                "landing closes: a function's own refinement must reference its binder by index, \
                 not by name"
            );
            // **What the kind states this function binds**, spelled in the binders the walk
            // arrived in. Recovering the list from what landed in the domain instead reads
            // the shape of a position rather than the fact the kind states, and answers a
            // multi-generator comprehension from the arity of its index tuple. Which *name*
            // each position answers to is settled at materialization, where a reference is
            // resolved against the binders in scope (`super::coalesce::coalesce_compact_go`).
            //
            // Substituted for the same reason the domain is: an enclosing kind's
            // correspondence renames a reference in the body, and the binder it refers to
            // moves with it or the function binds a name its body no longer spells.
            //
            // **The kind's children compact here**, at the kind's own polarity and under the
            // substitution the walk reached this function with. A candidate is a *member of
            // the kind's set*, not a type in the domain position: the set is covariant with
            // the function, as the Σ rule has it (`Map(𝐾, 𝑉)`'s kind lies below
            // `Collection(𝑉)`'s for the same reason the map lies below the collection), so a
            // candidate takes the kind's polarity and not the domain's flipped one. A
            // candidate carrying a refinement still needs the accumulated discharges.
            // Only the **name** moves under the walk's substitution; what a binder ranges
            // over is not a name.
            let moved = |solver: &mut Solver, id: crate::ccl::ty::WitnessId| match subst_acc
                .apply_witnesses(solver, &Type::WitnessRef(id))
            {
                Type::WitnessRef(x) => x,
                _ => id,
            };
            let binders: Vec<CompactWitness> = match fun_kind {
                _ if eliminated => Vec::new(),
                // **A width claimed is a width ranged.** A variable states no binders of its
                // own, so both its positions and what each ranges over come from the
                // relations it is in — and this materializes a sum only where those answer
                // every position. An arity is pinned by whatever reached the kind, a demand
                // from *above* among it, and a consumer asking to read something as a
                // width-`n` sum does not make it one ([`crate::ccl::ty::FunKind::admits_sum`]
                // declines the same claim for the same reason). Materializing the positions
                // it does answer would put a binder count in the type that no relation
                // supports; the alternatives at an unanswered position are the universe,
                // which types it `Collection(𝑉)` and loses the extent, and an empty
                // candidate set, which is `Σ (σ : []). σ ⤇ 𝑉` — a type nothing inhabits and
                // one [`crate::ccl::Type::sum_over`] refuses to build.
                crate::ccl::ty::FunKind::Var(v) => fun_kind
                    .binder_ids(solver)
                    .into_iter()
                    .enumerate()
                    .map(|(i, id)| {
                        Some(CompactWitness {
                            id: moved(solver, id),
                            aliases: None,
                            type_kind: var_binder_kind(solver, v, i, pol, subst_acc, st)?,
                        })
                    })
                    .collect::<Option<Vec<_>>>()
                    .unwrap_or_default(),
                stated => stated
                    .witnesses()
                    .iter()
                    .map(|w| CompactWitness {
                        id: moved(solver, *w.id()),
                        aliases: None,
                        type_kind: compact_type_kind(solver, &w.type_kind(), pol, subst_acc, st),
                    })
                    .collect(),
            };
            // A slot carrying binders is a sum by carrying them. The pin need only say data.
            let kind = match fun_kind.resolved_in(solver) {
                _ if eliminated => KindPin::Plain,
                KindPin::Sum(_) => KindPin::Data,
                other => other,
            };
            CompactType {
                fun: Some(CompactFun {
                    kind,

                    capabilities: Rc::new(capabilities_at(solver, capabilities, pol, &cod_acc, st)),
                    binder: binder.clone(),
                    binders,
                    domains_disagree: false,
                    domain: Box::new(dom),
                    combined: None,
                    codomain: Box::new(cod),
                }),
                ..CompactType::value()
            }
        }
        // Tuples and records share the structural `rec` representation,
        // keyed by `Index` and `Name` respectively; a tuple adds its width.
        Type::Tuple(ts) | Type::OpenTuple(ts) => {
            let mut compacted = BTreeMap::new();
            for (i, v) in ts.iter().enumerate() {
                // A plain position reads no earlier component, but uses the same binder
                // coordinates as a dependent component so the two can merge.
                let v = crate::ccl::subst::weaken_pi_binders(solver, v, i as u32);
                compacted.insert(
                    FieldKey::Index(i),
                    compact_go(solver, &v, pol, subst_acc, Position::default(), st),
                );
                st.scope.enter(FunBinder::None);
            }
            ts.iter().for_each(|_| st.scope.exit());
            CompactType {
                rec: Some(compacted),
                width: Some(TupleWidth::of(matches!(ty, Type::OpenTuple(_)), ts.len())),
                ..CompactType::value()
            }
        }
        Type::Record(fs) => {
            let mut compacted = BTreeMap::new();
            for (n, v) in fs {
                compacted.insert(
                    FieldKey::Name(n.clone()),
                    compact_go(solver, v, pol, subst_acc, Position::default(), st),
                );
            }
            CompactType {
                rec: Some(compacted),
                ..CompactType::value()
            }
        }
        Type::Variant(tags, openness) => {
            // Variant payloads are covariant — recurse at the same
            // polarity (no flip, unlike Fun's domain). The merge rule
            // for variants flips records' polarity behaviour, but
            // payload depth is unaffected.
            let mut compacted = BTreeMap::new();
            for (k, v) in tags {
                compacted.insert(
                    k.clone(),
                    compact_go(solver, v, pol, subst_acc, Position::default(), st),
                );
            }
            CompactType {
                var: Some(CompactVariant {
                    tags: compacted,
                    openness: *openness,
                }),
                ..CompactType::value()
            }
        }
        // A history's children compact at the same polarity as the reference —
        // invariant in both (enforced at constraint time, so this is
        // materialization only; see the `CompactType::history_slot` docs).
        // A new position per child. The `kind` (overwrite vs
        // feed) rides along so coalesce rebuilds the same flavour. The value is under the
        // function's binder, which it crosses as a function's codomain does, named or not.
        Type::History {
            function,
            history_kind,
        } => {
            let Type::Fun {
                binder,
                domain,
                codomain: value,
                ..
            } = function.as_ref()
            else {
                unreachable!("a history's function is an unrefined function, got {function}")
            };
            let domain = compact_go(solver, domain, pol, subst_acc, Position::default(), st);
            let value_acc = binder
                .names()
                .fold(subst_acc.clone(), |acc, b| acc.shadow(b));
            st.scope.enter(binder.clone());
            let frame = st.open_frame(1);
            let mut value = compact_go(solver, value, pol, &value_acc, Position::default(), st);
            value.lets = st.close_frame(frame);
            st.scope.exit();
            CompactType {
                history_slot: Some(CompactHistory {
                    name: binder.whole().cloned(),
                    value: Box::new(value),
                    domain: Box::new(domain),
                    kind: *history_kind,
                }),
                ..CompactType::value()
            }
        }
        // Each argument is a new position, compacted at the polarity its variance gives
        // it, and an invariant one at this polarity, as a history's children are, read as
        // an invariant position is ([`Position::invariant`]). A bipolar argument is two
        // sides, its input compacted where the polarity flips and its output where it
        // does not (`NominalDecl::sided_variances`).
        Type::Split { .. } => {
            unreachable!("a split argument stands only in a nominal type, which reads its sides")
        }
        Type::Nominal(decl, args) => {
            let mut sides = Vec::new();
            for (t, v) in args.iter().zip(&decl.body().variances) {
                match v {
                    Variance::Bipolar => {
                        let (input, output) = crate::ccl::nominal::sides(t);
                        sides.push(compact_go(
                            solver,
                            input,
                            !pol,
                            subst_acc,
                            Position::default(),
                            st,
                        ));
                        sides.push(compact_go(
                            solver,
                            output,
                            pol,
                            subst_acc,
                            Position::default(),
                            st,
                        ));
                    }
                    Variance::Invariant => {
                        sides.push(compact_go(
                            solver,
                            t,
                            pol,
                            subst_acc,
                            Position::invariant(),
                            st,
                        ));
                    }
                    other => {
                        let pol = other.polarity(pol);
                        sides.push(compact_go(
                            solver,
                            t,
                            pol,
                            subst_acc,
                            Position::default(),
                            st,
                        ));
                    }
                }
            }
            let args = sides;
            CompactType {
                nominal: DeclMap::from([(decl.clone(), args)]),
                ..CompactType::value()
            }
        }
        // The join of the barrier variable's lower bounds with opaque-dependent positive
        // refinements removed: the narrowest type above each of them that promises
        // nothing about an opaque binder the barrier variable sits outside of. The bounds
        // are joined at positive polarity at either polarity of the reference, because the
        // barrier variable denotes the value its lowers produce. A refinement at a negative
        // position is kept, and `solve_barrier_vars` reports one naming such a binder. The
        // upper bounds are not read here: `solve_barrier_vars` checks them before any
        // compaction, so this walk leaves the graph as it found it.
        Type::Infer(barrier) if barrier.is_barrier() => {
            join_barrier_lowers(solver, barrier, subst_acc, st).0
        }
        Type::Infer(state) => {
            let uid = state.uid;
            // The expansion reads the variable's own telescope. Its memo and component keys
            // describe the same substitution that the expansion receives.
            let in_scope = subst_acc.for_bound_walk(solver, &state.telescope);
            let subst_acc: &Subst = &in_scope;
            let at = (fallback_allowed(pos, st), pos.invariant);
            let names_enclosing = st
                .scope
                .enclosing()
                .iter()
                .any(|b| b.names().next().is_some());
            // A substitution that maps no name the walk below can reach leaves the walk as it
            // is under the identity: a refinement it does not act on keeps its predicate
            // (`Subst::force_refinement`). Witness operations are inert only where the
            // dependency summary rules out every shape they can affect.
            // The dependency summary includes the incoming edges compaction can follow.
            let below = if subst_acc.is_id() && !names_enclosing {
                None
            } else {
                consulted_below(solver, state, pol, at, st)
                    .filter(|reads| !subst_acc.has_witnesses() || !reads.witnesses)
            };
            let memoizable = subst_acc.is_id()
                || below
                    .as_ref()
                    .is_some_and(|reads| !subst_acc.maps_any(&reads.names));
            // The enclosing binders enter the walk only where it closes a refinement or a
            // held term, which rewrites the references to them (`RefinementScope::close`).
            // Under a substitution inert below, a binder the walk below cannot read is a
            // crossing and nothing more, so the key holds it as an unnamed one: the walks
            // under two functions whose binders nothing below reads are one walk.
            let reads = below.as_deref().filter(|_| memoizable);
            let consulted = |name: &Name| reads.is_none_or(|r| r.names.contains(name));
            let enclosing = st
                .scope
                .enclosing()
                .iter()
                .map(|binder| match binder {
                    FunBinder::Whole(name) if consulted(name) => binder.clone(),
                    FunBinder::Parameters(params) if params.iter().flatten().any(consulted) => {
                        FunBinder::Parameters(
                            params.iter().map(|p| p.clone().filter(consulted)).collect(),
                        )
                    }
                    _ => FunBinder::None,
                })
                .collect();
            let memo_key: MemoKey = (uid, pol, enclosing, at.0, at.1);
            // Below this variable the walk reads only the entries for the names it can reach,
            // so it carries only those: the substitution accumulates an entry per binder on
            // the path, and the walk composes it at every bound.
            #[cfg(test)]
            carried_probe::arrive(subst_acc.binder_count());
            let pruned;
            let subst_acc = match &below {
                Some(reads) => {
                    pruned = subst_acc.restricted_to(&reads.names);
                    &pruned
                }
                None => subst_acc,
            };
            #[cfg(test)]
            carried_probe::carry(subst_acc.binder_count());
            // Under a substitution that acts below, the walk reads only its restriction to the
            // names below, which `subst_acc` now is. Where the reads below are unknown,
            // `subst_acc` is the whole substitution, and the result is memoized under that. A
            // component's next round meets each variable below it again under the same
            // substitution, so it reuses the value rather than walking that variable's own
            // components again.
            let memoizable_under = !memoizable;
            // A completed expansion without an active adjacency cycle cannot answer an
            // expansion under one. The recursive edge depends on the current path.
            let adjacency_cycle = st.adjacency_cycle_at(solver, state, pos);
            let memoized = if memoizable {
                st.memo.get(&memo_key)
            } else if memoizable_under {
                st.memo_under
                    .get(&memo_key)
                    .and_then(|done| done.iter().find(|(s, _)| s == subst_acc))
                    .map(|(_, done)| done)
            } else {
                None
            };
            if let Some(done) = memoized
                && !adjacency_cycle
                && st.components.reuse(done.index)
            {
                if !done.pure {
                    st.impure += 1;
                }
                return done.ty.clone();
            }
            // A chain that returns to the position it started from meets the variable as one
            // read along a chain, which the position's opposite-side reading is not part of:
            // a key of its own, expanded below the position.
            let key = (uid, pol, memo_key.3);
            let context = (
                memo_key.2.clone(),
                pos.invariant,
                if memoizable {
                    Subst::id()
                } else {
                    subst_acc.clone()
                },
            );
            let spurious = pos.parents.is_some_and(|p| p.contains(uid));
            if spurious && st.components.expanding(&key) {
                // A cycle along one bound chain, with no structural intermediary, reads the
                // variable's value in its component's last round ([`ComponentWalk`]).
                return st
                    .components
                    .back_edge(&key, &context)
                    .unwrap_or_else(CompactType::empty);
            }
            if !spurious
                && let Some(on_path) = [key, (uid, pol, !memo_key.3)]
                    .into_iter()
                    .find(|k| st.components.expanding(k))
            {
                st.components.recursive_edge(&on_path);
                st.impure += 1;
                // Real recursive cycle: mint a fresh UID to mark this slot.
                // We need only the identifier here — the cycle is surfaced
                // by `coalesce_compact` as a `RecursiveType` error before
                // any level-sensitive code observes it — so we don't
                // allocate a full `InferVar` (no bounds, no level value
                // to defend).
                let placeholder = *st
                    .recursive
                    .entry((uid, pol))
                    .or_insert_with(fresh_infer_var_id);
                return CompactType::from_var(placeholder);
            }
            let impure_before = st.impure;
            let (bound, index, complete) = loop {
                st.components.enter(key, &context);
                let bound = expand_variable(solver, state, pol, subst_acc, pos, st);
                // A value read by key is uniform, the merge of its bounds' values, each carried
                // unchanged; one read under a substitution is not ([`ComponentWalk::exit`]).
                let uniform = memoizable;
                match st.components.exit(&bound, uniform) {
                    Exit::Done {
                        index,
                        memoizable: complete,
                    } => break (bound, index, complete),
                    Exit::Rerun => {}
                    Exit::Unsettled { limit } => panic!(
                        "compaction's values round a cycle of bounds did not settle in \
                         {limit} rounds"
                    ),
                }
            };
            // Recursive types: store the bound under the placeholder
            // variable and emit a reference.
            if let Some(rec_uid) = st.recursive.get(&(uid, pol)) {
                let rec_uid = *rec_uid;
                st.impure += 1;
                st.rec_vars.insert(rec_uid, bound);
                return CompactType::from_var(rec_uid);
            }
            if complete && !adjacency_cycle && (memoizable || memoizable_under) {
                let pure = st.impure == impure_before;
                let done = Memoized {
                    ty: bound.clone(),
                    index,
                    pure,
                };
                if !pure {
                    st.impure_entries.push((
                        memo_key.clone(),
                        memoizable_under.then(|| subst_acc.clone()),
                    ));
                }
                if memoizable {
                    st.memo.insert(memo_key, done);
                } else {
                    let entries = st.memo_under.entry(memo_key).or_default();
                    match entries.iter_mut().find(|(s, _)| s == subst_acc) {
                        Some((_, stale)) => *stale = done,
                        None => entries.push((subst_acc.clone(), done)),
                    }
                }
            }
            bound
        }
    }
}

/// Read a unique type that bounds this variable on both sides. Only
/// whole-variable edges without a substitution carry that proof unchanged.
pub(super) fn exact_bound<T>(
    solver: &Solver,
    state: &Rc<crate::ccl::InferVar>,
    read: impl FnMut(&Type) -> Option<T>,
) -> Option<T> {
    exact_bound_proof(solver, state, read).map(|proof| proof.value)
}

#[derive(Clone)]
struct ExactBound<T> {
    value: T,
    // First stored edge toward the witness on each side. Incoming
    // adjacency can establish the equality but carries no type to merge.
    lower: Option<usize>,
    upper: Option<usize>,
}

fn exact_bound_proof<T>(
    solver: &Solver,
    state: &Rc<crate::ccl::InferVar>,
    mut read: impl FnMut(&Type) -> Option<T>,
) -> Option<ExactBound<T>> {
    fn walk<'s>(
        solver: &'s Solver,
        root: &crate::ccl::InferVar,
        lower: bool,
        mut visit: impl FnMut(&'s Type, Option<usize>) -> bool,
    ) {
        // Keep a shortest path. In a cycle every retained step must
        // bring the walk closer to a concrete bound.
        let mut pending = std::collections::VecDeque::from([(root, None)]);
        let mut seen = HashSet::new();
        while let Some((at, first)) = pending.pop_front() {
            if at.is_barrier() || !seen.insert(at.uid) {
                continue;
            }
            let bounds = at.bounds(solver);
            let side = if lower {
                bounds.lower()
            } else {
                bounds.upper()
            };
            for (i, edge) in side
                .iter()
                .enumerate()
                .filter(|(_, edge)| edge.same_scope())
            {
                let via = if at.uid == root.uid { Some(i) } else { first };
                if let Some(next) = edge.variable() {
                    pending.push_back((next.as_ref(), via));
                } else if !visit(&edge.ty, via) {
                    return;
                }
            }
            if lower {
                pending.extend(
                    bounds
                        .incoming_variables()
                        .iter()
                        .map(|v| (v.as_ref(), None)),
                );
            }
        }
    }

    #[expect(
        clippy::mutable_key_type,
        reason = "type equality does not read solver state"
    )]
    let mut lower = HashMap::new();
    walk(solver, state, true, |ty, edge| {
        lower.entry(ty).or_insert(edge);
        true
    });
    if lower.is_empty() {
        return None;
    }
    let mut exact = None;
    walk(solver, state, false, |ty, upper| {
        if let Some(lower) = lower.remove(ty)
            && let Some(value) = read(ty)
            && exact
                .replace(ExactBound {
                    value,
                    lower,
                    upper,
                })
                .is_some()
        {
            // Two exact types cannot supply a unique witness.
            exact = None;
            return false;
        }
        !lower.is_empty()
    });
    exact
}

/// Test the inequality in its original direction. A key proved to lie in a
/// collection's domain is a lower bound, not a second exact domain. A use
/// accepting anything wider than the domain is likewise not a second domain.
fn subsumed_by_witness(
    solver: &mut Solver,
    bound: &crate::ccl::Bound,
    positive: bool,
    exact: Option<&Type>,
    compare_chain: Option<bool>,
) -> bool {
    let Some(exact) = exact else { return false };
    // A closed witness can also satisfy an edge at a particular argument.
    // A term substitution acts on neither the witness nor a closed endpoint.
    // Joins and eliminations still need their own checks.
    let preserves = |b: &crate::ccl::Bound| {
        b.self_subst.is_term_substitution() && b.ty_subst.is_term_substitution()
    };
    if !preserves(bound) {
        return false;
    }
    let subsumes = |solver: &mut Solver, ty: &Type, positive| {
        if ty == exact {
            return true;
        }
        if !super::generalize::closed_witness(ty) {
            return false;
        }
        let (lower, upper) = if positive { (ty, exact) } else { (exact, ty) };
        super::constrain::proves_closed_subtype(solver, lower, upper)
    };
    let Some(root) = bound.variable() else {
        return bound.ty != *exact && subsumes(solver, &bound.ty, positive);
    };
    let Some(read_both_sides) = compare_chain else {
        return false;
    };

    // The position already states its exact type on this side. A variable
    // contributes no additional shape when all its comparisons
    // hold of that type. Check both sides where an invariant read merges
    // them. Memberships, joins and eliminations retain their own contributions.
    let mut pending = vec![Rc::clone(root)];
    let mut seen = HashSet::new();
    let mut checked_a_bound = false;
    while let Some(v) = pending.pop() {
        if !seen.insert(v.uid) {
            continue;
        }
        let bounds = v.bounds(solver);
        if v.is_barrier() || !bounds.type_kinds.is_empty() {
            return false;
        }
        if positive || read_both_sides {
            pending.extend(bounds.incoming_variables().iter().cloned());
        }
        let sides = [Rc::clone(bounds.lower()), Rc::clone(bounds.upper())];
        for (side, lower) in sides.into_iter().zip([true, false]) {
            if lower != positive && !read_both_sides {
                continue;
            }
            for bound in side.iter() {
                if !preserves(bound) {
                    return false;
                }
                if let Some(next) = bound.variable() {
                    pending.push(Rc::clone(next));
                } else if subsumes(solver, &bound.ty, lower) {
                    checked_a_bound = true;
                } else {
                    return false;
                }
            }
        }
    }
    checked_a_bound
}

/// A variable's value at polarity `pol`: its bounds, walked under `subst_acc`, merged with what
/// it reads of the opposite side and its kinding constraints. The body of [`compact_go`]'s
/// `Infer` arm, which decides where the value comes from.
fn expand_variable(
    solver: &mut Solver,
    state: &Rc<crate::ccl::InferVar>,
    pol: bool,
    subst_acc: &Subst,
    pos: Position<'_>,
    st: &mut CompactState,
) -> CompactType {
    let uid = state.uid;
    #[cfg(test)]
    {
        st.expanded += 1;
        expansions_probe::expand();
    }
    // **A variable states a binder correspondence too**, and it is the only thing
    // that states the one a join needs: two conditional arms are two sums recorded
    // below one variable's kind, each spelled in its own binder, and the kind is what
    // puts those binders in correspondence with the position's. Applied on the way
    // in, exactly as a function's own kind is, so every bound below arrives spelled
    // in the position's binders.
    let mut owned_acc = fun_kind_correspondence(
        solver,
        &crate::ccl::ty::FunKind::Var(Rc::clone(state.fun_kind())),
        subst_acc,
        st,
    );
    // **A part reads its function's binders too.** A variable that is a part of a
    // function over a funkind variable names that function's witnesses, spelled in
    // whichever related sum's binder reached it; the function's correspondence puts
    // them in its own binders, as entering the function does. A part reached along a
    // bound chain is never entered through the function, so it is applied here.
    for k in state.witness_scope_kinds(solver) {
        owned_acc = part_correspondence(solver, &k, &owned_acc, st);
    }
    let subst_acc = &owned_acc;
    // The opposite-polarity fallback below is monomorphization's
    // coalesce-time *read* for a contravariant position. A function
    // domain is negative, so an argument flowing in (`arg <: domain`) is
    // recorded as a *lower* bound of the domain var — but negative
    // coalesce reads *upper* bounds. The fallback recovers the concrete
    // type from the lower side. Choosing a concrete type for a
    // negative-position var that only ever receives `arg` *is*
    // monomorphizing it; the answer is the concrete `arg`.
    //
    // Algebraic subtyping's "principal" answer for such a var is
    // `∀α ⊇ arg. …`, which would need a `Type::ForAll`. Cambra uses
    // implicit, level-based polymorphism and lowers it to concrete code,
    // so the desired output here is the concrete `arg`, not a quantifier
    // — this is a pragmatic fit, not a ban on ever representing `∀`.
    //
    // The read is sound because every variable reaching coalesce is
    // *monomorphically determined* — pinned to one type by its uses, or
    // its bounds collide into `IncompatibleBounds` (never a silent
    // mis-type). This invariant is the structural-collision check; it
    // predates let-polymorphism. A generalized binding's definition is
    // never coalesced in place (the inference engine keeps it aside and
    // coalesces per-use *clones* pinned to one resolved use type);
    // only those clones and the per-use instantiations reach here,
    // each fixed by a single use site.
    let s = state.bounds(solver);
    // `Rc::clone`, not a copy: taking the list out of the `RefCell` is a
    // refcount bump, and this is the walk's hot read.
    let primary_bounds = Rc::clone(if pol { s.lower() } else { s.upper() });
    // When the polarity-correct list is empty we fall back to the
    // opposite-polarity bounds (see the rationale above). Track which
    // polarity the bounds came from so we walk + merge them at THAT
    // polarity — record merge is asymmetric (union at negative,
    // intersection at positive), and using the wrong polarity collapses
    // disjoint-field records to the empty record at coalesce time. Fix
    // for the multi-gen iter-record case: lambda param `__iter_record`
    // accumulates upper bounds (open records `{.0}` and `{.1}`) from
    // projections; we want their negative-polarity union (both fields)
    // when the Var is coalesced at positive polarity, not the
    // positive-polarity intersection (empty).
    //
    // This fallback handles a *bare* under-determined domain var: it
    // materializes the type locally at coalesce from the lower-bound
    // side. The other half of the contravariant-domain story — a
    // *structured* domain whose untouched positions are variables no
    // edge ever reaches, which is a `Proj`'s dense-prefix requirement
    // and nothing else — is recovered separately by `coalesce_node`'s
    // `specialize_projection_domain`. Both Apply edges are one-way (no
    // emit-time reverse whose eager cross-component propagation would
    // cover these halves); see `design/type-inference.md` ("Apply is
    // one-way" and "Closing the single-sided blind spots (no separate
    // pass)").
    let opposite_bounds = Rc::clone(if pol { s.upper() } else { s.lower() });
    // A same-level incoming edge can supply the proof of a lower bound.
    let bound_count = primary_bounds.len() + opposite_bounds.len() + s.incoming_variables().len();
    let proof = (bound_count > 2)
        .then(|| {
            st.exact_bounds
                .entry(uid)
                .or_insert_with(|| {
                    exact_bound_proof(solver, state, |ty| {
                        super::generalize::closed_witness(ty).then(|| ty.clone())
                    })
                })
                .clone()
        })
        .flatten();
    let type_kinds = s.type_kinds.clone();
    let holder = solver.lookup(&uid);
    let own_content = Rc::clone(&st.own_content);
    let renders_as_own = |solver: &mut Solver, b: &crate::ccl::Bound| -> bool {
        holder
            .as_ref()
            .is_none_or(|v| bound_is_own(solver, v, b, &mut own_content.borrow_mut()))
    };
    // Walk bounds, transitively expanding, seeded from the variable's own
    // identity: `from_var` is not a value, so it imposes nothing at any
    // slot and the fold's first step is the identity but for carrying the
    // uid ([`CompactType::refinements`] for why the refinement slot needs the
    // same `None` the shape slots have).
    //
    // Whether this variable is the *position* being materialized, which is
    // the only place the opposite-polarity collapse below may happen
    // ([`fallback_allowed`]).
    let allow_fallback = fallback_allowed(pos, st);
    let new_parents = ParentPath {
        uid,
        prev: pos.parents,
    };
    let mut bound = CompactType::from_var(uid);
    // Adjacency contributes no content. It supplies names for rendering and detects a
    // variable reached again through a structural position rather than along a bound chain.
    let incoming = if st.adjacency_cycle_at(solver, state, pos) {
        state.bounds(solver).incoming_variables().to_vec()
    } else {
        if st.capability_vars && (pol || pos.invariant) {
            bound
                .vars
                .extend(st.incoming_below(solver, state).iter().copied());
        }
        Vec::new()
    };
    let exact = proof.as_ref().map(|proof| &proof.value);
    // Preserve the path supplying the exact domain. A sibling may
    // contribute just a narrower key, even if the domain is several
    // variable edges away. Check every such bound in its own direction.
    let read_invariant = pos.invariant && !st.capability_vars;
    let read_both = st.collapse;
    let compare_chain = |positive: bool, own: &[bool], index: usize| {
        let proof = proof.as_ref()?;
        let source = if positive { proof.lower } else { proof.upper }?;
        (read_invariant && own[source] && source != index).then_some(read_both)
    };
    let primary_own = st.own_bound_flags(solver, uid, pol, &primary_bounds, renders_as_own);
    // Closure checks P <: U for each demand U. When the same rigid or
    // closed P supplies the position, take P & U = P before merging the
    // demands. A result required at one input need not hold at another.
    // Pinning a specialization can deliver the same P more than once.
    let supplied_value = !pol
        && allow_fallback
        && !st.capability_vars
        && !state.is_barrier()
        && incoming.is_empty()
        && opposite_bounds.split_first().is_some_and(|(first, rest)| {
            first.same_scope()
                && (matches!(first.ty, Type::Param(_))
                    || super::generalize::closed_witness(&first.ty))
                && rest.iter().all(|b| {
                    b.same_scope() && crate::ccl::ty::cmp_type_for_term(&first.ty, &b.ty).is_eq()
                })
        });
    for (index, b) in primary_bounds.iter().enumerate() {
        if !primary_own[index]
            || (supplied_value && b.same_scope())
            || subsumed_by_witness(
                solver,
                b,
                pol,
                exact,
                compare_chain(pol, &primary_own, index),
            )
        {
            continue;
        }
        // Compose this edge's morphisms onto the accumulator before
        // descending: a bound reached transitively through `v → w → …`
        // arrives with every edge's morphism composed (design §3.6).
        // Identity edges leave `subst_acc` unchanged (the common case).
        let inner_acc = b.reading_subst(solver, subst_acc);
        let mut bc = compact_bound(solver, &b.ty, pol, &inner_acc, pos.under(&new_parents), st);
        if st.origins && !stands_for_a_variable(&b.ty) {
            bc.origins = ContributionOrigins::born_at(b.origin, &b.ty);
        }
        bound = CompactType::merge(solver, pol, bound, bc);
    }
    if pol {
        for u in &incoming {
            let bc = compact_bound(
                solver,
                &Type::Infer(Rc::clone(u)),
                pol,
                subst_acc,
                pos.under(&new_parents),
                st,
            );
            bound = CompactType::merge(solver, pol, bound, bc);
        }
    }
    // **An edge between two variables is a fact about both.** Inference records `𝑢 <: 𝑣` on
    // both ends when they stand at one level, so the walk above reads the variables below this
    // one at a positive position and above it at a negative one. A data function's domain is
    // invariant, one type at either polarity, so a rendering, which names a parameter by the
    // variables standing together, reads the variables on the other side there too.
    if st.capability_vars && pos.invariant {
        let s = state.bounds(solver);
        let mut partners: Vec<Rc<crate::ccl::InferVar>> = if pol { s.upper() } else { s.lower() }
            .iter()
            .filter_map(crate::ccl::Bound::same_scope_variable)
            .cloned()
            .collect();
        if !pol {
            partners.extend(incoming.iter().cloned());
        }
        for u in partners {
            let bc = compact_go(
                solver,
                &Type::Infer(u),
                pol,
                subst_acc,
                pos.under(&new_parents),
                st,
            );
            bound = CompactType::merge(solver, pol, bound, bc);
        }
    }
    // Whether the *shape* collapse fires: the primary walk produced no
    // concrete (atom / shape) contribution. Without it a variable whose only
    // concrete information lives on the opposite polarity coalesces to
    // `Type::Infer(?N)` instead of its real type — most commonly a fresh
    // lambda param whose Apply-site bound flows in at the opposite polarity
    // from where the lambda is coalesced. This is the coalesce-time read of
    // monomorphization; it is sound because every var reaching coalesce is
    // monomorphically determined (one type or an `IncompatibleBounds`
    // error). See the rationale above, and [`fallback_allowed`] for why it
    // happens only at a position.
    let no_concrete = {
        let CompactType {
            atoms,
            rec,
            width: _,
            fun,
            history_slot,
            dep_tuple,
            family,
            nominal,
            var,
            // A sum is a shape: it is what the position *is*, and it
            // determines the position as much as an atom does.
            // Not shape. These are carried across the fallback explicitly
            // below, rather than deciding whether it fires.
            vars: _,
            refinements: _,
            kinds: _,
            nominal_conflict: _,
            met_refinements: _,
            origins: _,
            // The type `let`s around a position wrap it; they are not content.
            lets: _,
        } = &bound;
        // A variant shape counts as concrete only at a **positive**
        // position, where it is the value's own tags — read off the lower
        // bounds, it is what the thing *is*, and the fallback firing past
        // it would overwrite the value with its own upper bound (a bounded
        // annotation reading back as the binder's type).
        //
        // At a negative position it is not a determination at all: an arm
        // binder's upper bounds are the arms the body can *handle*, so
        // stopping here would make a domain the sum of everything the
        // `match` accepts rather than the argument it was given. That
        // direction still needs the argument the fallback finds.
        //
        // **Inside an invariant position** both readings are one: a data domain's
        // variant — the positional union `++` builds — is the domain itself, not the
        // arms anything handles, so it determines the position at either polarity.
        let var_is_shape = (pol || pos.invariant) && var.is_some();
        atoms.is_empty()
            && rec.is_none()
            && fun.is_none()
            && history_slot.is_none()
            && dep_tuple.is_none()
            && family.is_none()
            && nominal.is_empty()
            && !var_is_shape
    };
    // The two rules that read the opposite side, and they are not the same rule.
    //
    // The **shape collapse** is a choice, so it fires only at the position the
    // walk entered, and only where the polarity-correct walk found no shape for
    // it to overwrite.
    //
    // The **merge** is a narrowing: both sides narrow a negative position — the
    // requirement side records what the uses demand, the value side what
    // actually arrives — so it fires there whether or not the shape needed
    // recovering (`src/ccl/design/type-inference.md`, "The collapse happens at
    // the position"). Inside an invariant position it fires however the walk
    // arrived, where elsewhere it fires only at a position: a data domain
    // reached along a bound chain is the same domain as one entered
    // structurally, and invariance leaves no variance to tell the two readings
    // apart, so gating this one on `allow_fallback` gives one variable two
    // answers at one polarity and the invariance check rejects the position
    // against itself (`src/ccl/design/type-inference.md`, "An invariant position
    // reads both sides however the walk reached it").
    //
    // Both stay under `st.collapse`, which suppresses the opposite side
    // walk-wide for [`compact_type_polarity_only`] — a caller whose question is
    // what reached the position, for which a demand is not an answer.
    let collapse = allow_fallback && no_concrete;
    let merge = !pol && (allow_fallback || (st.collapse && pos.invariant));
    let read_opposite = collapse || merge;
    let mut recovered: Option<CompactType> = None;
    if read_opposite {
        let opposite_own = st.own_bound_flags(solver, uid, !pol, &opposite_bounds, renders_as_own);
        for (index, b) in opposite_bounds.iter().enumerate() {
            if !opposite_own[index]
                || subsumed_by_witness(
                    solver,
                    b,
                    !pol,
                    exact,
                    compare_chain(!pol, &opposite_own, index),
                )
            {
                continue;
            }
            let inner_acc = b.reading_subst(solver, subst_acc);
            let mut bc =
                compact_bound(solver, &b.ty, !pol, &inner_acc, pos.under(&new_parents), st);
            if st.origins && !stands_for_a_variable(&b.ty) {
                bc.origins = ContributionOrigins::born_at(b.origin, &b.ty);
            }
            recovered = Some(match recovered {
                None => bc,
                Some(acc) => CompactType::merge(solver, !pol, acc, bc),
            });
        }
        if !pol {
            for u in &incoming {
                let bc = compact_bound(
                    solver,
                    &Type::Infer(Rc::clone(u)),
                    !pol,
                    subst_acc,
                    pos.under(&new_parents),
                    st,
                );
                recovered = Some(match recovered {
                    None => bc,
                    Some(acc) => CompactType::merge(solver, !pol, acc, bc),
                });
            }
        }
    }
    match (recovered, no_concrete) {
        (Some(mut recovered), true) => {
            // Carry what the polarity-correct walk *did* find — variable
            // identities and refinement demands — across without letting
            // it into the structural fold.
            //
            // Replacing rather than meeting is what an *undetermined*
            // position needs, and the difference is that the collapse here is
            // a choice rather than a narrowing: there is no settled structure
            // for the two sides to narrow jointly. A negative position reaches
            // this arm holding at most a variant shape, and that shape is the
            // arms the body can handle rather than anything that flowed in, so
            // meeting would intersect those tags into the domain. (At a
            // positive position `no_concrete` implies there is no shape at all
            // to lose.) A variant the walk reaches *under* a settled shape is a
            // different position and does meet — the arm below.
            //
            // Refinements union instead of intersecting: a demanded
            // predicate is checked against the value the fallback found,
            // so both hold of it.
            recovered.vars.extend(std::mem::take(&mut bound.vars));
            if let Some(demanded) = bound.refinements.take() {
                recovered
                    .refinements
                    .get_or_insert_with(RefinementSet::default)
                    .extend(demanded);
            }
            bound = recovered;
        }
        // Both sides are narrowings of a structure the primary walk already
        // settled, so the reading is their meet — which is what merging at the
        // position's own polarity computes. One rule covers every slot: a
        // refinement set narrows a position exactly as a record's fields do,
        // and the negative merge unions both.
        //
        // A variant in a child slot meets here too: the value side of a `case _:`
        // demand is a producer and so closed, and the meet keeps the value's tags
        // and closes the marker (`a_settled_negative_position_keeps_a_closed_side_s_tags`).
        (Some(recovered), false) => {
            bound = CompactType::merge(solver, pol, bound, recovered);
        }
        (None, _) => {}
    }
    // The variable's kinding constraints join its identity: they are facts
    // about what this position resolves to, and coalesce reads them there.
    for k in type_kinds {
        if !bound.kinds.contains(&k) {
            bound.kinds.push(k);
        }
    }
    bound
}

/// Counts the substitution entries compaction's walk brings to each variable it reaches, and
/// those it carries on below the variable once pruned, so a test can assert that the walk
/// carries only what the names below read
/// (`a_walk_carries_no_entry_the_names_below_do_not_read`).
///
/// Thread-local, because `cargo test` runs tests concurrently in one process.
#[cfg(test)]
mod carried_probe {
    use std::cell::Cell;

    thread_local! {
        static ARRIVED: Cell<usize> = const { Cell::new(0) };
        static CARRIED: Cell<usize> = const { Cell::new(0) };
    }

    pub fn arrive(entries: usize) {
        ARRIVED.with(|c| c.set(c.get() + entries));
    }

    pub fn carry(entries: usize) {
        CARRIED.with(|c| c.set(c.get() + entries));
    }

    /// Run `body`, returning how many entries the walks it ran brought to a variable and how
    /// many they carried on, each summed over every variable reached.
    pub fn count(body: impl FnOnce()) -> (usize, usize) {
        ARRIVED.with(|c| c.set(0));
        CARRIED.with(|c| c.set(0));
        body();
        (ARRIVED.with(Cell::get), CARRIED.with(Cell::get))
    }
}

/// How many variables compaction expands ([`expand_variable`]), for tests that bound how the walk
/// grows. Thread-local, because `cargo test` runs tests concurrently in one process.
#[cfg(test)]
pub(in crate::ccl::infer) mod expansions_probe {
    use std::cell::Cell;

    thread_local! {
        static EXPANDED: Cell<usize> = const { Cell::new(0) };
    }

    pub fn expand() {
        EXPANDED.with(|c| c.set(c.get() + 1));
    }

    /// Run `body`, returning how many variables the compactions it ran expanded.
    pub fn count(body: impl FnOnce()) -> usize {
        EXPANDED.with(|c| c.set(0));
        body();
        EXPANDED.with(Cell::get)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn transaction_domain_atoms_keep_their_realms() {
        let default = Type::default_txn_for_tests();
        let inventory = NominalDecl::declared(
            "Inventory".into(),
            Vec::new(),
            chl_parser::ast::Span::new(chl_parser::FileId::ROOT, 0, 0),
            false,
        );
        let named = Type::txn(Type::Nominal(inventory, Vec::new()));
        let mut solver = Solver::new();
        let [default_atom, named_atom] =
            [&default, &named].map(|ty| AtomKey::from_type(&mut solver, ty).unwrap());
        assert_ne!(default_atom, named_atom);
        assert_eq!(default_atom.to_type(), default);
        assert_eq!(named_atom.to_type(), named);
        assert_eq!(AtomKey::from_type(&mut solver, &named), Some(named_atom));
    }

    #[test]
    fn a_bound_naming_an_enclosing_binder_keeps_it_in_the_key() {
        fn rendered(order: &[&str], through_partner: bool) -> String {
            use crate::ccl::infer_var::{Bound, InferVar, Telescope};
            use crate::ccl::{BaseType, BinOpKind, CompareKind, Name, Refinement, TypedExpr};
            let solver = &mut Solver::new();
            let int = Type::Base(BaseType::Int);
            let a = Name::raw("a");
            let tel = Telescope::empty()
                .extended(a.clone())
                .extended(Name::raw("b"));
            let v = InferVar::fresh_in(solver, 0, &tel);
            let u = InferVar::fresh_in(solver, 0, &tel);
            let pred = TypedExpr::binop(
                TypedExpr::var(Name::elem()),
                BinOpKind::Compare(CompareKind::Equals),
                TypedExpr::var(a.clone()).with_ty(int.clone()),
            );
            u.bounds_mut(solver)
                .lower_mut()
                .push(Bound::conc(Type::refined_one(
                    int.clone(),
                    Refinement::born(HeldTerm::new(pred)),
                )));
            let result = if through_partner {
                // Record the edge through ordinary closure, which delivers its content to v.
                constrain_subtype(
                    solver,
                    &Type::Infer(Rc::clone(&u)),
                    &Type::Infer(Rc::clone(&v)),
                    &mut ConstrainCache::new(),
                )
                .unwrap();
                v
            } else {
                u
            };
            let f = |n: &str| {
                let mut t = Type::fun(int.clone(), Type::Infer(Rc::clone(&result)));
                if let Type::Fun { binder, .. } = &mut t {
                    *binder = FunBinder::Whole(Name::raw(n));
                }
                t
            };
            // ((f0, f1), (f2,)): f1 and f2 both stand under two crossings.
            let ty = Type::Tuple(vec![
                Type::Tuple(vec![f(order[0]), f(order[1])]),
                Type::Tuple(vec![f(order[2])]),
            ]);
            let g = if through_partner {
                compact_type_for_display(solver, &ty)
            } else {
                compact_type(solver, &ty)
            };
            coalesce_compact(solver, &g).unwrap().to_string()
        }

        for through_partner in [false, true] {
            assert_eq!(
                rendered(&["x", "a", "b"], through_partner),
                "(((Int ⇒ {Int | __elem == a}), ((a: Int) ⇒ {Int | __elem == a})), \
             ((Int ⇒ {Int | __elem == a})))",
            );
            assert_eq!(
                rendered(&["x", "b", "a"], through_partner),
                "(((Int ⇒ {Int | __elem == a}), (Int ⇒ {Int | __elem == a})), (((a: Int) ⇒ {Int | __elem == a})))",
            );
        }
    }

    #[test]
    fn unread_enclosing_names_share_a_compaction() {
        use crate::ccl::infer_var::{Bound, InferVar};

        let solver = &mut Solver::new();
        let var = InferVar::fresh(solver, 0);
        var.bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(Type::Base(BaseType::Int)));
        let ty = Type::Infer(var);
        let mut state = CompactState::new(true);
        for binder in [
            FunBinder::Whole(Name::raw("a")),
            FunBinder::Whole(Name::raw("b")),
            FunBinder::Parameters(vec![Some(Name::raw("a")), None]),
            FunBinder::Parameters(vec![None, None]),
            FunBinder::None,
        ] {
            state.scope.enter(binder);
            compact_walk(solver, &ty, &mut state);
            state.scope.exit();
        }
        assert_eq!(state.expanded, 1);
    }

    #[test]
    fn unwinding_ends_a_fixed_graph_read() {
        let solver = &mut Solver::new();
        let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            reading_fixed_graph(solver, |solver| {
                solver.write(|solver| solver.read(|_| panic!("end the nested read")));
            });
        }));
        assert!(unwound.is_err());
        assert!(!solver.is_reading());
        assert!(solver.fixed_graph.is_none());
        reading_fixed_graph(solver, |solver| assert!(solver.fixed_graph.is_some()));
    }

    #[test]
    fn only_diagnostic_compaction_collects_contribution_origins() {
        use crate::ccl::infer_var::{Bound, InferVar, Origin};
        use crate::ccl::provenance::NodeId;

        let solver = &mut Solver::new();
        let var = InferVar::fresh(solver, 0);
        let origin = Origin::Node(NodeId::fresh());
        let int = Type::Base(BaseType::Int);
        var.bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(int.clone()).with_origin(Some(origin)));
        let ty = Type::Infer(var);
        let ordinary = compact_type(solver, &ty);
        assert_eq!(ordinary.term.origins.contributions().count(), 0);
        let diagnostic = compact_type_with_origins(solver, &ty);
        assert_eq!(
            diagnostic.term.origins.contributions().collect::<Vec<_>>(),
            vec![(origin, &int)]
        );
    }

    /// `depth` comprehensions, each filtering the one inside it.
    fn filters(depth: usize) -> String {
        let mut source = "[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]".to_string();
        for k in 1..=depth {
            source = format!("[x for x in {source} if x > {k}]");
        }
        source
    }

    /// `sum` over `depth` comprehensions, each filtering the one inside it.
    fn nested_filters(depth: usize) -> String {
        format!("sum({})\n", filters(depth))
    }

    /// The sums of the groups of `depth` nested filters.
    fn grouped_nested_filters(depth: usize) -> String {
        format!(
            "[sum(g) for g in groupby({}, \\x -> x // 2)]\n",
            filters(depth)
        )
    }

    /// `program` as inference receives it.
    fn lowered(
        program: &str,
    ) -> (
        crate::ccl::Expr,
        crate::ccl::infer::solver::traits::InstanceTable,
    ) {
        let mut lctx = crate::ccl::lower::LoweringContext::default();
        let lowered = crate::ccl::lower::modules::lower_program(
            &crate::ccl::load::LoadedProgram::test(program),
            &mut lctx,
        )
        .into_result()
        .expect("the program lowers");
        let expr = crate::ccl::opaque_output::run(crate::ccl::comprehension::run(
            crate::ccl::mut_read::run(crate::ccl::anf::run(crate::ccl::uniquify::run(lowered))),
            lctx.shared_holes(),
        ));
        (expr, lctx.take_instances())
    }

    /// Variables compaction expands inferring `program`.
    fn expansions(program: &str) -> usize {
        let (mut expr, instances) = lowered(program);
        let mut ictx = crate::ccl::infer::TypeInferenceContext::with_instances(instances);
        let mut typed = false;
        let expanded = expansions_probe::count(|| {
            typed = crate::ccl::infer::infer(&mut expr, &mut ictx).is_ok()
        });
        assert!(typed, "the program type-checks:\n{program}");
        expanded
    }

    /// Each filter under a group-by puts a cycle of bounds inside the one the filter outside it
    /// reads, and every value in it is read under the filters' substitution. A round of the
    /// outer cycle meets the inner one again under the same substitution and reuses its values,
    /// so each filter adds a bounded number of expansions.
    #[test]
    fn expansions_grow_linearly_per_filter_under_a_group_by() {
        const SHORT: usize = 3;
        const LONG: usize = 5;
        let short = expansions(&grouped_nested_filters(SHORT));
        let long = expansions(&grouped_nested_filters(LONG));
        assert!(
            long <= 3 * short,
            "{LONG} nested filters expand {long} variables against {short} for {SHORT}"
        );
    }

    /// Bounds recorded inferring `program`.
    fn bounds_recorded(program: &str) -> usize {
        let (mut expr, instances) = lowered(program);
        let mut ictx = crate::ccl::infer::TypeInferenceContext::with_instances(instances);
        let mut typed = false;
        let recorded = crate::ccl::infer::solver::constrain::bounds_probe::count(|| {
            typed = crate::ccl::infer::infer(&mut expr, &mut ictx).is_ok()
        });
        assert!(typed, "the program type-checks:\n{program}");
        recorded
    }

    /// Each filter's binders compose onto the substitutions of every edge inside it. An edge
    /// that kept the entries no variable can act on would record one constraint once per path
    /// (`Subst::acting_on`): the bounds recorded then grow about threefold per level of
    /// nesting, and a debug build takes a minute at five levels. Restricted, they grow about
    /// twofold per level, so two more levels take at most six times the bounds.
    #[test]
    fn bounds_grow_twofold_per_nested_filter() {
        const SHORT: usize = 3;
        const LONG: usize = 5;
        let short = bounds_recorded(&nested_filters(SHORT));
        let long = bounds_recorded(&nested_filters(LONG));
        assert!(
            long <= 6 * short,
            "{LONG} nested filters record {long} bounds against {short} for {SHORT}"
        );
    }

    /// A width merge is associative, commutative and idempotent at both polarities, so a
    /// position's width does not depend on the order its bounds arrive in: in particular two
    /// closed widths conflict in a join whatever open width arrives between them. A conflict
    /// is compared by kind, its pair being the first two widths found, for the diagnostic.
    #[test]
    fn tuple_width_merge_is_order_independent() {
        let same = |a: &TupleWidth, b: &TupleWidth| match (a, b) {
            (TupleWidth::Conflict(_), TupleWidth::Conflict(_)) => true,
            _ => a == b,
        };
        // The widths merges at either polarity produce from these, closed under merging.
        let mut universe: Vec<TupleWidth> = (1..=3)
            .flat_map(|n| [TupleWidth::of(false, n), TupleWidth::of(true, n)])
            .collect();
        let mut i = 0;
        while i < universe.len() {
            for j in 0..=i {
                for pol in [true, false] {
                    let m = TupleWidth::merge(pol, universe[i].clone(), universe[j].clone());
                    if !universe.iter().any(|w| same(w, &m)) {
                        universe.push(m);
                    }
                }
            }
            i += 1;
        }
        for pol in [true, false] {
            let merge =
                |a: &TupleWidth, b: &TupleWidth| TupleWidth::merge(pol, a.clone(), b.clone());
            for a in &universe {
                assert!(same(&merge(a, a), a), "{pol}: {a:?}");
                for b in &universe {
                    assert!(same(&merge(a, b), &merge(b, a)), "{pol}: {a:?} {b:?}");
                    for c in &universe {
                        assert!(
                            same(&merge(&merge(a, b), c), &merge(a, &merge(b, c))),
                            "{pol}: ({a:?} {b:?}) {c:?}"
                        );
                    }
                }
            }
        }
    }
    use crate::ccl::Label;
    use crate::ccl::Occurrence;
    use crate::ccl::infer::solver::{
        CoalesceError, ConstrainCache, coalesce_compact, constrain_subtype, fresh_var,
    };
    use crate::ccl::{BaseType, Lit, Refinement, TypedExpr};

    #[test]
    fn a_walk_carries_no_entry_the_names_below_do_not_read() {
        use crate::ccl::infer_var::{InferVar, Telescope};

        let solver = &mut Solver::new();
        let unused = Name::fresh("unused");
        let scope = Telescope::empty().extended(unused.clone());
        let var = InferVar::fresh_in(solver, 0, &scope);
        var.bounds_mut(solver)
            .lower_mut()
            .push(crate::ccl::Bound::conc(Type::Base(BaseType::Int)));
        let placed = Type::Infer(var);
        let frame = Subst::discharge(unused, TypedExpr::lit(Lit::int(1)));
        let mut read = |subst| {
            compact_go(
                solver,
                &placed,
                true,
                subst,
                Position::default(),
                &mut CompactState::new(false),
            )
        };
        let identity = Subst::id();
        let plain = read(&identity);
        let (arrived, carried) = carried_probe::count(|| assert_eq!(read(&frame), plain));
        assert!(
            arrived > 0,
            "the variable is read under a nonempty substitution"
        );
        assert_eq!(
            carried, 0,
            "the variable's bounds read no substituted names"
        );
    }

    #[test]
    fn consulted_names_include_unresolved_predicate_type_scopes() {
        use crate::ccl::infer_var::{InferVar, Telescope};
        let solver = &mut Solver::new();
        let hidden = Name::raw("hidden");
        let slot = InferVar::fresh_in(solver, 0, &Telescope::empty().extended(hidden.clone()));
        let predicate = TypedExpr::var("p").with_ty(Type::Infer(slot));
        let root = fresh_var(solver, 0);
        let Type::Infer(v) = &root else {
            unreachable!()
        };
        v.bounds_mut(solver)
            .lower_mut()
            .push(crate::ccl::Bound::conc(Type::refined(
                Type::Base(BaseType::Int),
                RefinementSet::one(Refinement::born(HeldTerm::new(predicate))),
            )));
        let reads = consulted_below(
            solver,
            v,
            true,
            (false, false),
            &mut CompactState::new(false),
        )
        .unwrap();
        assert!(reads.names.contains(&hidden));
    }

    #[test]
    fn consulted_names_include_witness_substitution_payloads() {
        use crate::ccl::infer_var::{InferVar, Telescope, WitnessScope};
        use crate::ccl::ty::{CollectionProjection, TypeKind, Witness};

        let solver = &mut Solver::new();
        let name = Name::raw("collection");
        let witness = *Witness::mint(TypeKind::UIntRanges).id();
        let term = HeldTerm::new(TypedExpr::var(name.clone()));
        let projection = Type::CollectionProjection(CollectionProjection::witness_at(term, 0));
        let source = InferVar::fresh(solver, 0);
        source.place_under(solver, WitnessScope::Binders(vec![witness]));
        source
            .bounds_mut(solver)
            .lower_mut()
            .push(crate::ccl::Bound::conc(Type::WitnessRef(witness)));
        let root = InferVar::fresh_in(solver, 0, &Telescope::empty().extended(name.clone()));
        root.bounds_mut(solver)
            .lower_mut()
            .push(crate::ccl::Bound::suspended_on(
                &source,
                Subst::discharge_witness(&witness, &projection),
            ));

        let reads = ConsultedNames::new().below(solver, &root, true).unwrap();
        assert!(reads.names.contains(&name));
    }

    #[rstest::rstest]
    #[case::transparent_let(true)]
    #[case::premise(false)]
    fn only_a_source_definition_identifies_a_free_collection_read(#[case] source: bool) {
        use super::super::held::LexicalDefinition;
        use crate::ccl::ty::CollectionProjection;

        let solver = &mut Solver::new();
        let name = Name::fresh("collection");
        let sum = Type::list_of(Type::Base(BaseType::Int));
        let input = Name::fresh("input");
        let input_value = TypedExpr::var("source").with_ty(sum.clone());
        let original = HeldTerm::new(input_value.clone_preserving_ids());
        solver
            .lexical_definitions
            .insert(input.clone(), LexicalDefinition::source(input_value));
        let value = TypedExpr::var(input).with_ty(sum.clone());
        let definition = if source {
            LexicalDefinition::source(value)
        } else {
            LexicalDefinition::prepared(HeldTerm::new(value))
        };
        let project = |term| Type::CollectionProjection(CollectionProjection::witness_at(term, 0));
        let direct = project(original);
        let read = project(HeldTerm::new(TypedExpr::var(name.clone()).with_ty(sum)));
        solver.lexical_definitions.insert(name, definition);
        assert_eq!(
            super::super::constrain::projections_equal(solver, &direct, &read),
            source
        );
        assert_eq!(
            ClosedAtom::new(solver, &direct) == ClosedAtom::new(solver, &read),
            source
        );
    }

    #[test]
    fn compacting_a_discharged_witness_keeps_its_collection_definition() {
        use crate::ccl::ty::{CollectionProjection, TypeKind, Witness};

        let solver = &mut Solver::new();
        let witness = *Witness::mint(TypeKind::UIntRanges).id();
        let sum = Type::list_of(Type::Base(BaseType::Int));
        let name = Name::raw("collection");
        let definition = HeldTerm::new(
            TypedExpr::apply(
                TypedExpr::var("source").with_ty(sum.clone()),
                TypedExpr::var("elements").with_ty(Type::fun(sum.clone(), sum.clone())),
            )
            .with_ty(sum.clone()),
        );
        let projected = Type::CollectionProjection(CollectionProjection::witness_at(
            HeldTerm::new(TypedExpr::var(name.clone()).with_ty(sum)),
            0,
        ));
        let exit = Subst::let_exit(name, definition);
        let discharge = Subst::then(
            solver,
            &Subst::discharge_witness(&witness, &projected),
            &exit,
        );
        let held = exit.apply_type_in(solver, &projected);
        assert!(matches!(held, Type::Let(_)));

        let mut compact = |ty: &Type, subst: &Subst| {
            compact_go(
                solver,
                ty,
                true,
                subst,
                Position::default(),
                &mut CompactState::new(false),
            )
        };
        assert_eq!(
            compact(&Type::WitnessRef(witness), &discharge),
            compact(&held, &Subst::id()),
        );
    }

    #[test]
    fn compacting_a_type_let_through_a_bound_preserves_its_rename() {
        use super::super::test_helpers::dep_pred;
        use crate::ccl::infer_var::{InferVar, Telescope};
        let solver = &mut Solver::new();
        let x = Name::raw("outside");
        let y = Name::raw("caller");
        let predicate = Type::refined(
            Type::Base(BaseType::Int),
            RefinementSet::one(Refinement::born(dep_pred("alias"))),
        );
        let ty = Type::Let(Rc::new(crate::ccl::ty::TypeLet::new(
            Name::raw("alias"),
            HeldTerm::new(TypedExpr::var(x.clone())),
            predicate,
        )));
        let var = InferVar::fresh_in(solver, 1, &Telescope::empty().extended(x.clone()));
        var.bounds_mut(solver)
            .lower_mut()
            .push(crate::ccl::Bound::conc(ty.clone()));
        let rename = Subst::rename(x.clone(), y.clone());
        for ty in [ty, Type::Infer(var)] {
            let mut st = CompactState::new(false);
            st.capability_vars = true;
            let result = compact_go(solver, &ty, true, &rename, Position::default(), &mut st);
            let reads: BTreeSet<_> = result
                .refinements
                .unwrap()
                .iter()
                .flat_map(crate::ccl::subst::refinement_free_vars)
                .collect();
            assert!(
                reads.contains(&y) && !reads.contains(&x),
                "{ty:?}: {reads:?}"
            );
        }
    }

    #[test]
    fn compacting_an_invariant_bound_preserves_its_refinement_rename() {
        use super::super::test_helpers::dep_pred;
        use crate::ccl::infer_var::{InferVar, Telescope};
        let solver = &mut Solver::new();
        let x = Name::raw("outside");
        let y = Name::raw("caller");
        let scope = Telescope::empty().extended(x.clone());
        let lower = InferVar::fresh_in(solver, 1, &scope);
        let upper = InferVar::fresh_in(solver, 1, &scope);
        let ty = Type::refined(
            Type::Base(BaseType::Int),
            RefinementSet::one(Refinement::born(dep_pred("outside"))),
        );
        constrain_subtype(
            solver,
            &Type::Infer(Rc::clone(&lower)),
            &Type::Infer(Rc::clone(&upper)),
            &mut ConstrainCache::new(),
        )
        .unwrap();
        constrain_subtype(
            solver,
            &ty,
            &Type::Infer(Rc::clone(&upper)),
            &mut ConstrainCache::new(),
        )
        .unwrap();
        for ty in [Type::Infer(upper), Type::Infer(lower)] {
            let mut st = CompactState::new(false);
            st.capability_vars = true;
            let result = compact_go(
                solver,
                &ty,
                true,
                &Subst::rename(x.clone(), y.clone()),
                Position::invariant(),
                &mut st,
            );
            let reads: BTreeSet<_> = result
                .refinements
                .unwrap()
                .iter()
                .flat_map(crate::ccl::subst::refinement_free_vars)
                .collect();
            assert!(
                reads.contains(&y) && !reads.contains(&x),
                "{ty:?}: {reads:?}"
            );
        }
    }

    #[test]
    fn a_data_domain_uses_the_exact_key_proved_by_an_incoming_edge() {
        use crate::ccl::{Bound, InferVar};

        let solver = &mut Solver::new();
        let source = InferVar::fresh(solver, 1);
        let domain = InferVar::fresh(solver, 1);
        let keys = Type::UIntRange(2);
        source
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(keys.clone()));
        source
            .bounds_mut(solver)
            .upper_mut()
            .push(Bound::conc(Type::Infer(Rc::clone(&domain))));
        domain.record_incoming_variable(solver, source);
        domain.bounds_mut(solver).upper_mut().extend([
            Bound::conc(keys.clone()),
            Bound::conc(Type::Base(BaseType::UInt)),
        ]);

        let int = Type::Base(BaseType::Int);
        let ty = Type::data_fun(Type::Infer(domain), int.clone());
        let graph = compact_type_polarity_only(solver, &ty);
        assert_eq!(
            coalesce_compact(solver, &graph).unwrap(),
            Type::data_fun(keys, int),
        );
    }

    #[rstest::rstest]
    #[case::same_scope(false)]
    #[case::under_a_rename(true)]
    fn a_data_domain_checks_transitive_upper_bounds_against_its_exact_key(#[case] renamed: bool) {
        use crate::ccl::{Bound, InferVar, infer_var::Telescope};

        let solver = &mut Solver::new();
        let key = Name::fresh("k");
        let domain = InferVar::fresh_in(solver, 1, &Telescope::empty().extended(key.clone()));
        let index = if renamed {
            Name::fresh("i")
        } else {
            key.clone()
        };
        let demand = InferVar::fresh_in(solver, 1, &Telescope::empty().extended(index.clone()));
        let frame = if renamed {
            Subst::rename(index, key)
        } else {
            Subst::id()
        };
        let use_bound = Bound::with_subst(solver, Type::Infer(Rc::clone(&demand)), frame);
        let keys = Type::UIntRange(2);
        domain
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(keys.clone()));
        domain
            .bounds_mut(solver)
            .upper_mut()
            .extend([Bound::conc(keys.clone()), use_bound]);
        demand
            .bounds_mut(solver)
            .upper_mut()
            .push(Bound::conc(Type::Base(BaseType::UInt)));

        let int = Type::Base(BaseType::Int);
        let ty = Type::data_fun(Type::Infer(Rc::clone(&domain)), int.clone());
        let graph = compact_type_polarity_only(solver, &ty);
        assert_eq!(
            coalesce_compact(solver, &graph).unwrap(),
            Type::data_fun(keys.clone(), int.clone()),
        );

        // The caller's keys may reach a fresh parameter through whole-variable
        // edges in both directions. They still specify its exact domain.
        let parameter = InferVar::fresh_in(solver, 1, &domain.telescope);
        parameter
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(Type::Infer(Rc::clone(&domain))));
        parameter.bounds_mut(solver).upper_mut().extend([
            Bound::conc(Type::Infer(domain)),
            Bound::conc(Type::Base(BaseType::UInt)),
        ]);
        let parameter = Type::data_fun(Type::Infer(parameter), int.clone());
        let graph = compact_type(solver, &parameter);
        assert_eq!(
            coalesce_compact(solver, &graph).unwrap(),
            Type::data_fun(keys, int),
        );

        demand
            .bounds_mut(solver)
            .upper_mut()
            .push(Bound::conc(Type::UIntRange(1)));
        let graph = compact_type_polarity_only(solver, &ty);
        assert!(matches!(
            coalesce_compact(solver, &graph),
            Err(CoalesceError::DomainJoinConflict { .. }),
        ));
    }

    #[test]
    fn an_incoming_subtype_contributes_only_at_positive_or_invariant_positions() {
        let solver = &mut Solver::new();
        let source = crate::ccl::InferVar::fresh(solver, 1);
        let target = crate::ccl::InferVar::fresh(solver, 1);
        let ty = Type::Infer(Rc::clone(&target));
        constrain_subtype(
            solver,
            &Type::Infer(Rc::clone(&source)),
            &ty,
            &mut ConstrainCache::new(),
        )
        .unwrap();

        let both = BTreeSet::from([source.uid, target.uid]);
        let compute = compact_type_for_display(solver, &Type::fun(ty.clone(), ty.clone()));
        let compute = compute.term.fun.unwrap();
        assert_eq!(compute.domain.vars, BTreeSet::from([target.uid]));
        assert_eq!(compute.codomain.vars, both);
        let data = compact_type_for_display(solver, &Type::data_fun(ty.clone(), ty));
        assert_eq!(data.term.fun.unwrap().domain.vars, both);
    }

    #[test]
    fn consulted_names_follow_incoming_adjacency_at_the_selected_polarity() {
        use super::super::test_helpers::dep_pred;
        use crate::ccl::infer_var::{InferVar, Telescope};
        let solver = &mut Solver::new();
        let name = Name::raw("x");
        let scope = Telescope::empty().extended(name.clone());
        let source = InferVar::fresh_in(solver, 0, &scope);
        let target = InferVar::fresh_in(solver, 0, &scope);
        source
            .bounds_mut(solver)
            .lower_mut()
            .push(crate::ccl::Bound::conc(Type::refined(
                Type::Base(BaseType::Int),
                RefinementSet::one(Refinement::born(dep_pred("x"))),
            )));
        target.record_incoming_variable(solver, source);

        let mut st = CompactState::new(true);
        for (pol, at, expected) in [
            (true, (false, false), true),
            (false, (false, false), false),
            (false, (false, true), true),
        ] {
            let reads = consulted_below(solver, &target, pol, at, &mut st).unwrap();
            assert_eq!(reads.names.contains(&name), expected, "{pol:?} {at:?}");
        }
    }

    #[test]
    fn consulted_names_close_under_a_cycle_s_edges() {
        use super::super::test_helpers::dep_pred;
        use crate::ccl::infer_var::{InferVar, Telescope};
        let solver = &mut Solver::new();
        let names = |ns: &[&str]| ns.iter().map(|n| Name::raw(*n)).collect::<BTreeSet<_>>();
        let scope = ["x", "y", "z", "a", "b"]
            .into_iter()
            .fold(Telescope::empty(), |s, n| s.extended(Name::raw(n)));
        let fresh = |solver: &mut Solver| InferVar::fresh_in(solver, 0, &scope);
        let seed = |solver: &mut Solver, v: &Rc<InferVar>, name| {
            v.bounds_mut(solver)
                .lower_mut()
                .push(crate::ccl::Bound::conc(Type::refined(
                    Type::Base(BaseType::Int),
                    RefinementSet::one(Refinement::born(dep_pred(name))),
                )));
        };
        let edge = |solver: &mut Solver, from: &Rc<InferVar>, to: &Rc<InferVar>, subst| {
            from.bounds_mut(solver)
                .lower_mut()
                .push(crate::ccl::Bound::suspended_on(to, subst));
        };
        // The two edges compose from the leaf back to its holder: x -> y -> z.
        let a = fresh(solver);
        let b = fresh(solver);
        seed(solver, &a, "x");
        edge(solver, &a, &b, Subst::rename("y", "z"));
        edge(solver, &b, &a, Subst::rename("x", "y"));
        let mut st = CompactState::new(false);
        assert_eq!(
            consulted_below(solver, &a, true, (false, false), &mut st)
                .unwrap()
                .names,
            names(&["x", "z"])
        );
        assert_eq!(
            consulted_below(solver, &b, true, (false, false), &mut st)
                .unwrap()
                .names,
            names(&["y", "z"])
        );
        assert_eq!(st.consulted_expanded, 2);

        // One cycle's image feeds the other until both have closed.
        let a = fresh(solver);
        seed(solver, &a, "x");
        edge(solver, &a, &a, Subst::rename("y", "z"));
        edge(solver, &a, &a, Subst::rename("x", "y"));
        assert_eq!(
            consulted_below(
                solver,
                &a,
                true,
                (false, false),
                &mut CompactState::new(false)
            )
            .unwrap()
            .names,
            names(&["x", "y", "z"])
        );

        let a = fresh(solver);
        seed(solver, &a, "a");
        edge(
            solver,
            &a,
            &a,
            Subst::discharge("a", TypedExpr::var("b").with_ty(Type::Base(BaseType::Int))),
        );
        assert_eq!(
            consulted_below(
                solver,
                &a,
                true,
                (false, false),
                &mut CompactState::new(false)
            )
            .unwrap()
            .names,
            names(&["a", "b"])
        );
    }

    /// `?w1 :> ?v` and `?w2 :> ?v‹x ↦ y›`, with `?v :> 𝐵` for a barrier `𝐵` whose lower
    /// `{Int | __elem == x} ⇒ Int` names `x`. Compaction reaches `?v` once per walk, under
    /// each bound's substitution, and reuses its result only where the substitution acts on
    /// none of the names below it: those include the barrier's lowers, which `compact_go`
    /// joins ([`join_barrier_lowers`]). Read past the barrier, `?w2` would take `?w1`'s `x`.
    #[test]
    fn a_memoized_variable_s_names_include_its_barrier_s_lowers() {
        use crate::ccl::infer::solver::test_helpers::dep_pred;
        let solver = &mut Solver::new();
        let int = || Type::Base(BaseType::Int);
        // The barrier stands under `x`, which its lower bound names.
        let barrier = crate::ccl::InferVar::barrier(
            solver,
            0,
            &crate::ccl::infer_var::Telescope::empty().extended(Name::raw("x")),
            Rc::from([]),
        );
        let b = Type::Infer(Rc::clone(&barrier));
        let lower = Type::fun(
            Type::refined_one(int(), Refinement::born(dep_pred("x"))),
            int(),
        );
        let mut cache = ConstrainCache::new();
        constrain_subtype(solver, &lower, &b, &mut cache).expect("the lower flows in");
        // `?v` stands under `x` too, which what flows into it names.
        let v = Type::Infer(crate::ccl::InferVar::fresh_in(
            solver,
            0,
            &crate::ccl::infer_var::Telescope::empty().extended(Name::raw("x")),
        ));
        constrain_subtype(solver, &b, &v, &mut cache).expect("the barrier flows into ?v");
        // Each `?w` stands under the binder its substitution leaves `?v`'s `x` as.
        let mut below = |subst: Subst, binder: &str| {
            let w = Type::Infer(crate::ccl::InferVar::fresh_in(
                solver,
                0,
                &crate::ccl::infer_var::Telescope::empty().extended(Name::raw(binder)),
            ));
            let Type::Infer(state) = &w else {
                unreachable!()
            };
            let bound = crate::ccl::Bound::with_subst(solver, v.clone(), subst);
            state.bounds_mut(solver).lower_mut().push(bound);
            w
        };
        let (w1, w2) = (below(Subst::id(), "x"), below(Subst::rename("x", "y"), "y"));
        let mut read = |ty: &Type| {
            {
                let c = compact_type(solver, ty);
                coalesce_compact(solver, &c)
            }
            .expect("coalesces")
            .to_string()
        };
        let both = read(&Type::Tuple(vec![w1.clone(), w2.clone()]));
        assert_eq!(both, format!("({}, {})", read(&w1), read(&w2)));
        assert!(read(&w2).contains('y'), "{}", read(&w2));
    }

    #[test]
    fn bound_eligibility_is_shared_across_views_and_polarities() {
        use crate::ccl::infer_var::{InferVar, Telescope};
        let solver = &mut Solver::new();
        let x = Name::raw("x");
        let telescope = Telescope::empty().extended(x.clone());
        let variable = InferVar::fresh_in(solver, 0, &telescope);
        let int = Type::Base(BaseType::Int);
        let predicate = TypedExpr::var(x.clone()).with_ty(Type::Base(BaseType::Bool));
        variable
            .bounds_mut(solver)
            .lower_mut()
            .push(crate::ccl::Bound::conc(Type::refined_one(
                int.clone(),
                Refinement::born(HeldTerm::new(predicate)),
            )));
        variable
            .bounds_mut(solver)
            .upper_mut()
            .push(crate::ccl::Bound::conc(int.clone()));
        let edge = crate::ccl::Bound::edge(
            solver,
            Subst::discharge(x.clone(), TypedExpr::lit(Lit::Bool(true))),
            crate::ccl::infer::lit_singleton(&Lit::int(7)),
            Subst::id(),
        );
        variable.bounds_mut(solver).lower_mut().push(edge);
        let view = |solver: &mut Solver, name: &str| {
            let name = Name::raw(name);
            let holder = InferVar::fresh_in(solver, 0, &Telescope::empty().extended(name.clone()));
            let bound = crate::ccl::Bound::with_subst(
                solver,
                Type::Infer(Rc::clone(&variable)),
                Subst::rename(x.clone(), name),
            );
            holder.bounds_mut(solver).lower_mut().push(bound);
            Type::Infer(holder)
        };
        let parts = vec![
            view(solver, "y"),
            view(solver, "z"),
            Type::fun(Type::Infer(Rc::clone(&variable)), Type::Infer(variable)),
        ];
        let read = |solver: &mut Solver, ty: &Type| {
            let graph = compact_type(solver, ty);
            coalesce_compact(solver, &graph).expect("the type coalesces")
        };
        let separately = Type::Tuple(parts.iter().map(|t| read(solver, t)).collect());
        let together = read(solver, &Type::Tuple(parts));
        assert_eq!(
            together, separately,
            "one walk preserves each view and both bound sides"
        );
        let rendered = together.to_string();
        assert!(
            rendered.contains('y') && rendered.contains('z') && rendered.contains('x'),
            "{rendered}"
        );
        assert!(
            !rendered.contains('7'),
            "an instance's bound does not bound its template: {rendered}"
        );
    }

    #[test]
    fn a_witness_operation_does_not_repeat_a_scalar_bound_graph() {
        let solver = &mut Solver::new();
        let kind = crate::ccl::ty::FunKindVar::fresh(
            solver,
            0,
            &crate::ccl::infer_var::Telescope::empty(),
        );
        let collection = HeldTerm::new(TypedExpr::var("xs"));
        let edge = Subst::kind_elim(&kind, &collection);
        let (root, nodes) = super::super::test_helpers::diamond_bound_graph(
            solver,
            16,
            Type::Base(BaseType::Int),
            &edge,
        );
        let mut state = CompactState::new(false);
        let result = compact_go(
            solver,
            &root,
            true,
            &Subst::id(),
            Position::default(),
            &mut state,
        );
        assert!(result.atoms.contains(&AtomKey::Prim(BaseType::Int)));
        assert_eq!(result.vars.len(), nodes);
        assert!(
            state.expanded <= nodes,
            "{} expansions for {nodes} variables",
            state.expanded
        );
    }

    #[test]
    fn an_opened_collections_element_bound_must_hold_at_every_key() {
        use crate::ccl::{Bound, InferVar};

        let solver = &mut Solver::new();
        let collection = InferVar::fresh(solver, 1);
        collection.fun_kind().stamp_data(solver);
        let selected = HeldTerm::new(TypedExpr::var("xs"));
        let view = InferVar::fresh(solver, 1);
        let opened = Bound::edge(
            solver,
            Subst::eliminating(selected),
            Type::Infer(Rc::clone(&view)),
            Subst::id(),
        );
        collection.bounds_mut(solver).upper_mut().push(opened);
        let source = Type::Infer(collection);
        let int = Type::Base(BaseType::Int);
        let mut demand = |domain, element| {
            view.bounds_mut(solver)
                .set_upper(vec![Bound::conc(Type::data_fun(domain, element))]);
            unboxed_element_bound(solver, &source, 0)
        };
        assert!(demand(Type::UIntRange(1), int.clone()).is_none());
        let witness = crate::ccl::ty::Witness::mint(crate::ccl::ty::TypeKind::UIntRanges);
        assert!(demand(Type::Hole, Type::WitnessRef(*witness.id())).is_none());
        assert!(
            demand(Type::Hole, int)
                .unwrap()
                .elements
                .atoms
                .contains(&AtomKey::Prim(BaseType::Int))
        );
    }

    #[test]
    fn an_unnamed_function_kind_still_reads_a_top_elimination() {
        let solver = &mut Solver::new();
        let shared = fresh_var(solver, 0);
        let Type::Infer(v) = &shared else {
            unreachable!()
        };
        let fun_kind = crate::ccl::ty::FunKind::fresh_var(
            solver,
            0,
            &crate::ccl::infer_var::Telescope::empty(),
        );
        v.bounds_mut(solver)
            .lower_mut()
            .push(crate::ccl::Bound::conc(Type::Fun {
                binder: FunBinder::None,
                fun_kind,
                domain: Box::new(Type::Base(BaseType::Int)),
                codomain: Box::new(Type::Base(BaseType::Int)),
                capabilities: crate::ccl::capabilities::Capabilities::none(),
            }));
        let mut st = CompactState::new(false);
        let original = compact_go(
            solver,
            &shared,
            true,
            &Subst::id(),
            Position::default(),
            &mut st,
        );
        let through = Subst::eliminating(HeldTerm::new(TypedExpr::var("xs")));
        let eliminated = compact_go(
            solver,
            &shared,
            true,
            &through,
            Position::default(),
            &mut st,
        );
        assert_eq!(original.fun.unwrap().kind, KindPin::Unpinned);
        assert_eq!(eliminated.fun.unwrap().kind, KindPin::Plain);
    }

    #[test]
    fn witness_mappings_keep_their_distinct_results() {
        use crate::ccl::ty::{TypeKind, Witness};
        let solver = &mut Solver::new();
        let source = *Witness::mint(TypeKind::UIntRanges).id();
        let first = *Witness::mint(TypeKind::UIntRanges).id();
        let second = *Witness::mint(TypeKind::UIntRanges).id();
        let shared = fresh_var(solver, 0);
        let Type::Infer(var) = &shared else {
            unreachable!()
        };
        var.place_under(
            solver,
            crate::ccl::infer_var::WitnessScope::Binders(vec![source]),
        );
        var.bounds_mut(solver)
            .lower_mut()
            .push(crate::ccl::Bound::conc(Type::WitnessRef(source)));
        let mut state = CompactState::new(false);
        for target in [first, second, first] {
            let result = compact_go(
                solver,
                &shared,
                true,
                &Subst::rename_witness(&source, &target),
                Position::default(),
                &mut state,
            );
            assert_eq!(result.atoms, BTreeSet::from([AtomKey::Witness(target)]));
        }
    }

    #[test]
    fn witness_dependencies_survive_a_cached_cycle() {
        let solver = &mut Solver::new();
        let source = *crate::ccl::ty::Witness::mint(crate::ccl::ty::TypeKind::UIntRanges).id();
        let a = fresh_var(solver, 0);
        let b = fresh_var(solver, 0);
        let (Type::Infer(av), Type::Infer(bv)) = (&a, &b) else {
            unreachable!()
        };
        for v in [av, bv] {
            v.place_under(
                solver,
                crate::ccl::infer_var::WitnessScope::Binders(vec![source]),
            );
        }
        av.bounds_mut(solver)
            .lower_mut()
            .push(crate::ccl::Bound::conc(b.clone()));
        av.bounds_mut(solver)
            .lower_mut()
            .push(crate::ccl::Bound::conc(Type::WitnessRef(source)));
        bv.bounds_mut(solver)
            .lower_mut()
            .push(crate::ccl::Bound::conc(a.clone()));
        let mut state = CompactState::new(false);
        for v in [av, bv] {
            assert!(
                consulted_below(solver, v, true, (false, false), &mut state)
                    .unwrap()
                    .witnesses
            );
        }
        assert_eq!(
            state.consulted_expanded, 2,
            "a completed cycle is shared by both queries"
        );
    }

    #[test]
    fn a_cycle_can_reuse_a_read_through_a_kind_without_binders() {
        use crate::ccl::infer_var::{Bound, Telescope, WitnessScope};
        use crate::ccl::ty::{FunKind, FunKindVar, TypeKind, Witness};
        let solver = &mut Solver::new();
        let plain = FunKindVar::fresh(solver, 0, &Telescope::empty());
        plain.record(solver, FunKind::Data(None), true);
        let witness = *Witness::mint(TypeKind::UIntRanges).id();
        let a = fresh_var(solver, 0);
        let b = fresh_var(solver, 0);
        let (Type::Infer(av), Type::Infer(bv)) = (&a, &b) else {
            unreachable!()
        };
        for var in [av, bv] {
            var.place_under(solver, WitnessScope::Binders(vec![witness]));
        }
        av.bounds_mut(solver)
            .lower_mut()
            .push(Bound::suspended_on(bv, Subst::onto(&plain)));
        av.bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(Type::WitnessRef(witness)));
        bv.bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(a.clone()));

        let mut state = CompactState::new(false);
        let first = compact_walk(solver, &a, &mut state);
        let expanded = state.expanded;
        let second = compact_walk(solver, &b, &mut state);
        assert_eq!(second.atoms, BTreeSet::from([AtomKey::Witness(witness)]));
        assert_eq!(second, first);
        assert_eq!(state.expanded, expanded);
    }

    /// A dependent tuple compacts component by component: two α-variants of
    /// `(a : Int) × {Int | __elem == a}` flowing into one variable meet in one dependent-tuple
    /// slot, each component closed against the binder before it, and coalescing reads the
    /// tuple back.
    #[test]
    fn a_dependent_tuple_compacts_componentwise_and_coalesces_back() {
        use crate::ccl::infer::solver::simplify_type;
        use crate::ccl::{BinOpKind, CompareKind};
        let solver = &mut Solver::new();
        let int = || Type::Base(BaseType::Int);
        let tuple = |solver: &mut Solver, binder: &str| {
            let a = Name::fresh(binder);
            let elem_is_a = TypedExpr::binop(
                TypedExpr::var(Name::elem()).with_ty(int()),
                BinOpKind::Compare(CompareKind::Equals),
                TypedExpr::var(a.clone()).with_ty(int()),
            )
            .with_ty(Type::Base(BaseType::Bool));
            Type::dep_tuple_in(
                solver,
                vec![
                    (Some(a), int()),
                    (
                        None,
                        Type::refined_one(int(), Refinement::born(HeldTerm::new(elem_is_a))),
                    ),
                ],
            )
        };
        let v = fresh_var(solver, 0);
        let mut cache = ConstrainCache::new();
        {
            let tuple_a = tuple(solver, "a");
            constrain_subtype(solver, &tuple_a, &v, &mut cache)
        }
        .expect("the first copy flows in");
        {
            let tuple_b = tuple(solver, "b");
            constrain_subtype(solver, &tuple_b, &v, &mut cache)
        }
        .expect("and the second");
        let compact = compact_type(solver, &v);
        let components = compact.term.dep_tuple.as_ref().map(|d| d.components.len());
        assert_eq!(components, Some(2), "{:?}", compact.term);
        let back = coalesce_compact(solver, &simplify_type(compact)).expect("one tuple coalesces");
        assert_eq!(
            back.without_pi_names(),
            tuple(solver, "c").without_pi_names(),
            "{back}"
        );
    }

    /// Two copies of `(i : Int) × {Int | i}` that differ only in the predicate
    /// reference's type slot, stored as:
    ///
    ///   a: DepTuple[ (i, Int), (–, {Int | #0 : _  }) ]
    ///   b: DepTuple[ (i, Int), (–, {Int | #0 : Int}) ]
    ///
    /// `Type ==` ignores type slots inside a predicate, so the two are equal; their
    /// compactions must be too.
    #[test]
    fn a_dependent_tuple_compaction_agrees_with_type_equality() {
        let solver = &mut Solver::new();
        let mut tuple = |slot: Type| {
            let i = Name::fresh("i");
            let pred = TypedExpr::var(i.clone()).with_ty(slot);
            Type::dep_tuple_in(
                solver,
                vec![
                    (Some(i), Type::Base(BaseType::Int)),
                    (
                        None,
                        Type::refined_one(
                            Type::Base(BaseType::Int),
                            Refinement::born(HeldTerm::new(pred)),
                        ),
                    ),
                ],
            )
        };
        let (a, b) = (tuple(Type::Hole), tuple(Type::Base(BaseType::Int)));
        assert_eq!(a.without_pi_names(), b.without_pi_names());
        let mut compacted = |t: &Type| {
            let v = fresh_var(solver, 0);
            constrain_subtype(solver, t, &v, &mut ConstrainCache::new())
                .expect("the tuple flows in");
            compact_type(solver, &v).term
        };
        assert!(compacted(&a).equiv(&compacted(&b)));
    }

    /// A negative position's reading is the meet of both sides: the requirement side
    /// says what the uses demand, the value side what actually arrives, and the
    /// position accepts only what satisfies both.
    ///
    /// One rule covers every slot, so the two cases here differ only in which slot
    /// carries the value side's contribution. The refinement case is the reachable
    /// one — the trait sweep deposits a bare `Type::Base` on every operand place it
    /// resolves, which settles the shape and establishes no refinement, so without
    /// the meet a data domain and its own binder's occurrences spell one invariant
    /// position two ways (`src/ccl/design/type-inference.md`, "The collapse happens
    /// at the position").
    #[test]
    fn a_negative_position_meets_both_sides() {
        let solver = &mut Solver::new();
        let int = || Type::Base(BaseType::Int);
        let field = |n: &str| (Label::new(n), int());
        // `demand` is what the body asks of the variable; `value` is what reaches it.
        // `negative` places it at a function's domain rather than its codomain.
        let mut read_at = |value: Type, demand: Type, negative: bool| {
            let v = fresh_var(solver, 0);
            let mut cache = ConstrainCache::new();
            constrain_subtype(solver, &value, &v, &mut cache).expect("the value flows in");
            constrain_subtype(solver, &v, &demand, &mut cache).expect("and meets the demand");
            let f = if negative {
                Type::fun(v, int())
            } else {
                Type::fun(int(), v)
            };
            let slot = compact_type(solver, &f).term.fun.expect("a function slot");
            let read = if negative { slot.domain } else { slot.codomain };
            read.as_ref().clone()
        };
        let mut domain_of = |value: Type, demand: Type| read_at(value, demand, true);

        // Refinements: the demand settles the shape and carries none of its own.
        let refined = domain_of(crate::ccl::infer::lit_singleton(&Lit::int(1)), int());
        assert!(
            refined.atoms.contains(&AtomKey::Prim(BaseType::Int)),
            "the demand still settles the shape"
        );
        assert_eq!(
            refined.refinements.as_ref().map(RefinementSet::len),
            Some(1),
            "and the singleton the value establishes narrows it further"
        );

        // Record width, the same rule one slot over: a body that reads `a` demands
        // only `a`, and the value's `b` survives because the negative merge unions
        // fields exactly as it unions refinements.
        let wide = domain_of(
            Type::Record(vec![field("a"), field("b")]),
            Type::Record(vec![field("a")]),
        );
        let fields = wide.rec.expect("a record shape");
        assert!(
            fields.contains_key(&FieldKey::Name("a".into()))
                && fields.contains_key(&FieldKey::Name("b".into())),
            "both the demanded field and the one only the value carries: {fields:?}"
        );

        // A **positive** position is unaffected: its polarity-correct side is already
        // the value's own facts, and a demand is not one. Both slots say so by what a
        // positive merge would have done instead — intersect, erasing the singleton the
        // value establishes and the field the body never reads.
        let produced = read_at(crate::ccl::infer::lit_singleton(&Lit::int(1)), int(), false);
        assert_eq!(
            produced.refinements.as_ref().map(RefinementSet::len),
            Some(1),
            "the value's singleton survives a demand carrying none"
        );
        let produced_wide = read_at(
            Type::Record(vec![field("a"), field("b")]),
            Type::Record(vec![field("a")]),
            false,
        );
        let produced_fields = produced_wide.rec.expect("a record shape");
        assert!(
            produced_fields.contains_key(&FieldKey::Name("b".into())),
            "the field the demand omits survives: {produced_fields:?}"
        );
    }

    /// The negative merge's one-side-open case: a `case _:` demand is open and the
    /// value side is a producer and so closed, so the reading is the value's tags,
    /// closed. `` `other `` is a tag the position carries, though the demand does not
    /// name it.
    ///
    /// The variant sits **under** a record field because that is what makes the outer
    /// position settled. A bare variant demand leaves the position undetermined, which
    /// takes the replacement instead and drops the demand whole.
    #[test]
    fn a_settled_negative_position_keeps_a_closed_side_s_tags() {
        let solver = &mut Solver::new();
        let int = || Type::Base(BaseType::Int);
        let arm = |n: &str, t: Type| (FieldKey::Name(n.into()), t);
        let rec = |t: Type| Type::Record(vec![("f".into(), t)]);
        let dom = fresh_var(solver, 0);
        let mut cache = ConstrainCache::new();
        let value = Type::Variant(
            vec![arm("some", int()), arm("other", Type::Base(BaseType::Unit))],
            Openness::Closed,
        );
        let demand = Type::Variant(
            vec![arm("absent", int()), arm("some", int())],
            Openness::Open,
        );
        constrain_subtype(solver, &rec(value), &dom, &mut cache).expect("the value flows in");
        constrain_subtype(solver, &dom, &rec(demand), &mut cache).expect("and meets the demand");
        let read = compact_type(solver, &Type::fun(dom, int()))
            .term
            .fun
            .expect("a function slot")
            .domain
            .as_ref()
            .clone();
        let field = read
            .rec
            .as_ref()
            .and_then(|m| m.get(&FieldKey::Name("f".into())))
            .expect("the record's field");
        let variant = field.var.as_ref().expect("a variant shape");
        assert_eq!(
            variant.openness,
            Openness::Closed,
            "the open demand's marker does not survive the meet"
        );
        assert_eq!(
            variant.tags.keys().collect::<Vec<_>>(),
            vec![
                &FieldKey::Name("other".into()),
                &FieldKey::Name("some".into())
            ],
            "and the value's tag the demand does not name is kept: {:?}",
            variant.tags
        );
    }

    /// The landing-closes check asks whether a refinement holds a **free**
    /// reference to the function's binder. A predicate that binds the same
    /// spelling itself holds none, so the check must not fire on it — the
    /// distinction a walk without a scope cannot make.
    #[test]
    fn a_predicate_binding_the_binder_s_spelling_holds_no_free_reference() {
        let binder = Name::raw("x");
        // `λ x → x`: the reference resolves to the predicate's own binder.
        let refined = |p: TypedExpr| CompactType {
            refinements: Some(RefinementSet::from_iter([Refinement::born(HeldTerm::new(
                p,
            ))])),
            ..Default::default()
        };
        let shadowed = refined(TypedExpr::lambda(
            binder.clone(),
            Occurrence::mint(),
            Type::Base(BaseType::Int),
            TypedExpr::var(binder.clone()),
        ));
        assert!(
            !refinements_name_binder(&shadowed, &binder),
            "a binder the predicate introduces is not a reference to the function's"
        );

        // The same spelling, unbound: a genuine free reference.
        let free = refined(TypedExpr::var(binder.clone()));
        assert!(
            refinements_name_binder(&free, &binder),
            "a free reference by name is what the invariant forbids"
        );
    }

    /// **A refinement is part of a data domain, so a join may not acquire one.** The
    /// contravariant meet a `fun` slot's domain takes *unions* refinements, so a domain
    /// carrying a filter and one carrying none merge to the filtered domain — and the joined
    /// collection then denotes rows filtered by a predicate only one side owed. That is the
    /// wrong-answer half of the losslessness `FunKind::Data` exists to enforce.
    ///
    /// Reported as a domain conflict rather than by dropping the refinement, which is the
    /// other wrong answer: it loses a filter the program wrote.
    ///
    /// A distinct domain *shape* needs no test here — it survives the meet as two denoted
    /// domains and the guard already counts it. A refinement is the case the meet *resolves*,
    /// which is why it has to be compared before merging.
    #[test]
    fn a_data_join_does_not_acquire_one_sides_domain_refinement() {
        let solver = &mut Solver::new();
        let filtered_domain = CompactType {
            refinements: Some(RefinementSet::one(Refinement::born(HeldTerm::new(
                TypedExpr::lit(Lit::Bool(true)),
            )))),
            ..CompactType::from_atom(AtomKey::UIntRange(2))
        };
        let data_fun = |domain: CompactType| CompactType {
            fun: Some(CompactFun {
                binders: Vec::new(),
                capabilities: Default::default(),
                binder: FunBinder::None,
                kind: KindPin::Data,
                domains_disagree: false,
                domain: Box::new(domain),
                combined: None,
                codomain: Box::new(CompactType::from_atom(AtomKey::Prim(BaseType::Int))),
            }),
            ..Default::default()
        };
        // Positive polarity: the join a conditional's two arms build.
        let merged = CompactType::merge(
            solver,
            true,
            data_fun(filtered_domain),
            data_fun(CompactType::from_atom(AtomKey::UIntRange(2))),
        );
        assert!(
            merged.fun.expect("fun slot present").domains_disagree,
            "a data join must not acquire a refinement only one side carried"
        );
    }

    /// The control: two data functions over the *same* refined domain join without
    /// conflict. The rule is about a refinement one side lacks, not about refinements.
    #[test]
    fn a_data_join_over_one_refined_domain_is_fine() {
        let solver = &mut Solver::new();
        let refined = || CompactType {
            refinements: Some(RefinementSet::one(Refinement::born(HeldTerm::new(
                TypedExpr::lit(Lit::Bool(true)),
            )))),
            ..CompactType::from_atom(AtomKey::UIntRange(2))
        };
        let data_fun = |domain: CompactType| CompactType {
            fun: Some(CompactFun {
                binders: Vec::new(),
                capabilities: Default::default(),
                binder: FunBinder::None,
                kind: KindPin::Data,
                domains_disagree: false,
                domain: Box::new(domain),
                combined: None,
                codomain: Box::new(CompactType::from_atom(AtomKey::Prim(BaseType::Int))),
            }),
            ..Default::default()
        };
        let merged = CompactType::merge(solver, true, data_fun(refined()), data_fun(refined()));
        assert_eq!(merged.fun.expect("fun slot present").kind, KindPin::Data);
    }

    /// Two atoms in a merged data domain are two domains even when the inputs agree.
    #[test]
    fn a_data_domain_denoting_two_atoms_disagrees_after_merge() {
        let solver = &mut Solver::new();
        let mut f = compact_type(
            solver,
            &Type::data_fun(Type::UIntRange(2), Type::default_txn_for_tests()),
        )
        .term;
        let slot = f.fun.as_mut().expect("a function slot");
        slot.domain.atoms.insert(AtomKey::UIntRange(3));
        let merged = CompactType::merge(solver, true, f.clone(), f);
        assert!(merged.fun.expect("fun slot present").domains_disagree);
    }

    /// A variable beside a single range atom still denotes that range, and a variable alone
    /// denotes nothing. The join over `UIntRanges` is where the difference shows: the
    /// candidate is admitted, so the kind stays `UIntRanges` rather than rising to the
    /// universe.
    #[test]
    fn a_variable_beside_a_range_atom_denotes_the_range() {
        let solver = &mut Solver::new();
        let range_and_var = CompactType {
            vars: BTreeSet::from([InferVarId(0)]),
            ..CompactType::from_atom(AtomKey::UIntRange(2))
        };
        assert!(denotes_a_uint_range(solver, &range_and_var));
        assert!(!denotes_a_uint_range(
            solver,
            &CompactType::from_var(InferVarId(0))
        ));
        assert!(matches!(
            CompactTypeKind::merge(
                solver,
                true,
                CompactTypeKind::Enumerated(vec![range_and_var]),
                CompactTypeKind::UIntRanges,
            ),
            CompactTypeKind::UIntRanges
        ));
    }

    /// A sum's candidates are alternatives for its one witness, so they join wherever the sum
    /// stands: in a function's domain, a negative position, the sum keeps both candidates
    /// rather than intersecting them to the kind admitting nothing.
    #[test]
    fn a_sum_in_a_domain_keeps_its_candidates() {
        use crate::ccl::ty::TypeKind;
        let solver = &mut Solver::new();
        let int = Type::Base(BaseType::Int);
        let sum = Type::sum_over(
            TypeKind::Enumerated(vec![Type::UIntRange(2), Type::UIntRange(3)]),
            None,
            int.clone(),
        );
        let candidates = |ct: &CompactType| match &ct.fun {
            Some(CompactFun { binders, .. }) => match binders.as_slice() {
                [witness] => match &witness.type_kind {
                    CompactTypeKind::Enumerated(cs) => cs.len(),
                    other => panic!("a two-candidate sum's kind: {other:?}"),
                },
                other => panic!("a sum binds one witness: {other:?}"),
            },
            None => panic!("a sum compacts to a function: {ct:?}"),
        };
        assert_eq!(candidates(&compact_type(solver, &sum).term), 2);
        let in_domain = compact_type(solver, &Type::fun(sum, int)).term;
        let domain = &in_domain.fun.as_ref().expect("a function").domain;
        assert_eq!(candidates(domain), 2);
    }

    #[test]
    fn a_merged_sum_binds_a_domain_contributed_under_the_other_name() {
        let solver = &mut Solver::new();
        let sum = || {
            Type::sum_over(
                crate::ccl::ty::TypeKind::UIntRanges,
                None,
                Type::Base(BaseType::Int),
            )
        };
        let first = sum();
        let second = sum();
        let domain = first.domain();
        let mut first = compact_type(solver, &first).term;
        let second = compact_type(solver, &second).term;
        // The first slot states its kind before a bound has reached its domain.
        *first.fun.as_mut().expect("sum function").domain = CompactType::empty();

        let merged = CompactType::merge(solver, true, first, second);
        let ty = super::super::coalesce::coalesce_position(solver, &merged, true).unwrap();
        assert_eq!(ty.domain(), domain);
        assert!(!crate::ccl::ty::has_free_witness_ref(&ty, &[]));
    }

    /// Compact merge at positive polarity unions tags.
    #[test]
    fn compact_merge_variants_positive_unions() {
        let solver = &mut Solver::new();
        let int_a = CompactType {
            var: Some(CompactVariant::closed(
                [(FieldKey::Name("A".into()), CompactType::default())]
                    .into_iter()
                    .collect(),
            )),
            ..Default::default()
        };
        let int_b = CompactType {
            var: Some(CompactVariant::closed(
                [(FieldKey::Name("B".into()), CompactType::default())]
                    .into_iter()
                    .collect(),
            )),
            ..Default::default()
        };
        let merged = CompactType::merge(solver, true, int_a, int_b);
        let var = merged.var.expect("variant present");
        assert!(var.tags.contains_key(&FieldKey::Name("A".into())));
        assert!(var.tags.contains_key(&FieldKey::Name("B".into())));
    }

    /// Compact merge at negative polarity intersects tags.
    #[test]
    fn compact_merge_variants_negative_intersects() {
        let solver = &mut Solver::new();
        let int_ab = CompactType {
            var: Some(CompactVariant::closed(
                [
                    (FieldKey::Name("A".into()), CompactType::default()),
                    (FieldKey::Name("B".into()), CompactType::default()),
                ]
                .into_iter()
                .collect(),
            )),
            ..Default::default()
        };
        let int_bc = CompactType {
            var: Some(CompactVariant::closed(
                [
                    (FieldKey::Name("B".into()), CompactType::default()),
                    (FieldKey::Name("C".into()), CompactType::default()),
                ]
                .into_iter()
                .collect(),
            )),
            ..Default::default()
        };
        let merged = CompactType::merge(solver, false, int_ab, int_bc);
        let var = merged.var.expect("variant present");
        assert!(!var.tags.contains_key(&FieldKey::Name("A".into())));
        assert!(var.tags.contains_key(&FieldKey::Name("B".into())));
        assert!(!var.tags.contains_key(&FieldKey::Name("C".into())));
    }

    /// Openness meets: `Open` survives only when both sides are open.
    ///
    /// An open arm set imposes no requirement on the tag set, so a closed side
    /// meeting it contributes the requirement and the result is closed. A
    /// *producer* is always closed, which is why a positive merge cannot come out
    /// open however the tags combine.
    #[test]
    fn compact_merge_variants_meets_openness() {
        let solver = &mut Solver::new();
        let arms = |openness| CompactType {
            var: Some(CompactVariant {
                tags: [(FieldKey::Name("A".into()), CompactType::default())]
                    .into_iter()
                    .collect(),
                openness,
            }),
            ..Default::default()
        };
        let openness_of = |ct: CompactType| ct.var.expect("variant present").openness;
        for pol in [true, false] {
            assert_eq!(
                openness_of(CompactType::merge(
                    solver,
                    pol,
                    arms(Openness::Open),
                    arms(Openness::Open)
                )),
                Openness::Open
            );
            assert_eq!(
                openness_of(CompactType::merge(
                    solver,
                    pol,
                    arms(Openness::Open),
                    arms(Openness::Closed)
                )),
                Openness::Closed
            );
            assert_eq!(
                openness_of(CompactType::merge(
                    solver,
                    pol,
                    arms(Openness::Closed),
                    arms(Openness::Open)
                )),
                Openness::Closed
            );
        }
        // `None` is the merge identity for the whole variant component, openness
        // included: an absent arm set has no openness to contribute, so the
        // present side passes through rather than being closed by a default.
        assert_eq!(
            openness_of(CompactType::merge(
                solver,
                true,
                CompactType::default(),
                arms(Openness::Open)
            )),
            Openness::Open
        );
    }

    #[test]
    fn a_meet_of_open_variants_keeps_both_payload_demands() {
        let solver = &mut Solver::new();
        let open = |tag: &str, base| CompactType {
            var: Some(CompactVariant {
                tags: [(
                    FieldKey::Name(tag.into()),
                    CompactType {
                        atoms: [AtomKey::Prim(base)].into_iter().collect(),
                        ..Default::default()
                    },
                )]
                .into_iter()
                .collect(),
                openness: Openness::Open,
            }),
            ..Default::default()
        };
        let merged = CompactType::merge(
            solver,
            false,
            open("a", BaseType::Int),
            open("b", BaseType::String),
        );
        let variant = merged.var.expect("a variant shape");
        assert_eq!(variant.openness, Openness::Open);
        assert_eq!(variant.tags.len(), 2);
        assert!(
            variant.tags[&FieldKey::Name("a".into())]
                .atoms
                .contains(&AtomKey::Prim(BaseType::Int))
        );
        assert!(
            variant.tags[&FieldKey::Name("b".into())]
                .atoms
                .contains(&AtomKey::Prim(BaseType::String))
        );
    }

    /// Payload-depth polarity for variant merge: payloads at matching
    /// tags must recurse at the *outer* variant polarity (covariant
    /// depth), NOT the flipped polarity used to pick "union vs
    /// intersect tags". The two are independent and the helper has to
    /// thread them separately.
    ///
    /// To make the difference visible we use records as payloads —
    /// record-field merging is itself polarity-sensitive (pos =
    /// intersect, neg = union). At positive variant polarity the
    /// payload should merge at pos → record fields intersect.
    #[test]
    fn compact_merge_variants_propagates_outer_polarity_to_payloads() {
        let solver = &mut Solver::new();
        // Both sides have tag "A". Payload on lhs: CompactType { rec:
        // {a: ?} }, payload on rhs: CompactType { rec: {b: ?} }.
        let payload_a = CompactType {
            rec: Some(
                [(FieldKey::Name("a".into()), CompactType::default())]
                    .into_iter()
                    .collect(),
            ),
            ..Default::default()
        };
        let payload_b = CompactType {
            rec: Some(
                [(FieldKey::Name("b".into()), CompactType::default())]
                    .into_iter()
                    .collect(),
            ),
            ..Default::default()
        };
        let lhs = CompactType {
            var: Some(CompactVariant::closed(
                [(FieldKey::Name("A".into()), payload_a)]
                    .into_iter()
                    .collect(),
            )),
            ..Default::default()
        };
        let rhs = CompactType {
            var: Some(CompactVariant::closed(
                [(FieldKey::Name("A".into()), payload_b)]
                    .into_iter()
                    .collect(),
            )),
            ..Default::default()
        };
        // Outer positive variant merge: tags union (one tag A here).
        // Payload depth covariant → payload merges at pos → record
        // fields intersect → empty rec map (no field in both).
        let merged = CompactType::merge(solver, true, lhs, rhs);
        let var = merged.var.expect("variant present");
        let payload = var.tags.get(&FieldKey::Name("A".into())).expect("tag A");
        let rec = payload.rec.as_ref().expect("payload rec present");
        assert!(
            rec.is_empty(),
            "positive payload merge intersects fields; got {rec:?}"
        );
    }

    /// A function slot of `kind` over one record domain with `fields`.
    fn fun_over(kind: KindPin, fields: &[&str]) -> CompactType {
        let int = || CompactType::from_atom(AtomKey::Prim(BaseType::Int));
        let mut rec = BTreeMap::new();
        for f in fields {
            rec.insert(FieldKey::Name((*f).into()), int());
        }
        CompactType {
            fun: Some(CompactFun {
                binders: Vec::new(),
                capabilities: Default::default(),
                binder: FunBinder::None,
                kind,
                domains_disagree: false,
                domain: Box::new(CompactType {
                    rec: Some(rec),
                    ..CompactType::value()
                }),
                combined: None,
                codomain: Box::new(int()),
            }),
            ..CompactType::value()
        }
    }

    fn as_graph(term: CompactType) -> CompactGraph {
        CompactGraph {
            term,
            rec_vars: BTreeMap::new(),
            join_violations: Vec::new(),
            lets: Default::default(),
        }
    }

    /// A `Data` bound and two undetermined-kind bounds over distinct domains at
    /// one position: the kinds join to `Data`, so all three domains *are* the
    /// data and no single one of them holds it — every association rejects.
    ///
    /// Reading the kind to pick the domain rule made the association decide
    /// that. An undetermined pair took the contravariant meet, `{a} ⊓ {b}` is
    /// `{a, b}`, and that deduplicated against the data bound's own `{a, b}` —
    /// so one association accepted a collection over `{a, b}` for a join of
    /// three collections over `{a, b}`, `{a}`, and `{b}`.
    #[test]
    fn undetermined_kinds_join_without_deciding_the_domain_rule() {
        let solver = &mut Solver::new();
        let data = fun_over(KindPin::Data, &["a", "b"]);
        let u1 = fun_over(KindPin::Unpinned, &["a"]);
        let u2 = fun_over(KindPin::Unpinned, &["b"]);
        for (x, y, z) in [
            (data.clone(), u1.clone(), u2.clone()),
            (u1.clone(), data.clone(), u2.clone()),
            (u1.clone(), u2.clone(), data.clone()),
        ] {
            let associations = [
                {
                    let merged = CompactType::merge(solver, true, x.clone(), y.clone());
                    CompactType::merge(solver, true, merged, z.clone())
                },
                {
                    let merged = CompactType::merge(solver, true, y, z);
                    CompactType::merge(solver, true, x, merged)
                },
            ];
            for merged in associations {
                let err = coalesce_compact(solver, &as_graph(merged))
                    .expect_err("three distinct data domains have no single join");
                assert!(
                    matches!(err, CoalesceError::DomainJoinConflict { .. }),
                    "expected a domain-join conflict; got {err:?}"
                );
            }
        }
    }

    /// Two undetermined-kind bounds over distinct domains still join: the merge keeps the
    /// kind unpinned, and the resolved kind's rule — here the compute-function default nothing
    /// pinned away from — applies once at coalesce, meeting the domains contravariantly.
    #[test]
    fn two_undetermined_kinds_join_to_a_compute_function_over_the_met_domain() {
        let solver = &mut Solver::new();
        let merged = CompactType::merge(
            solver,
            true,
            fun_over(KindPin::Unpinned, &["a"]),
            fun_over(KindPin::Unpinned, &["b"]),
        );
        assert_eq!(
            merged.fun.as_ref().map(|f| f.kind.clone()),
            Some(KindPin::Unpinned),
            "an unpinned kind stays unpinned through the merge"
        );
        let ty = coalesce_compact(solver, &as_graph(merged)).expect("the domains meet");
        let Type::Fun {
            fun_kind, domain, ..
        } = &ty
        else {
            panic!("expected a function; got {ty}");
        };
        assert_eq!(*fun_kind, crate::ccl::ty::FunKind::Compute);
        assert_eq!(
            *domain,
            Box::new(Type::Record(vec![
                ("a".into(), Type::Base(BaseType::Int)),
                ("b".into(), Type::Base(BaseType::Int)),
            ])),
            "the met domain is the union of the two records' fields"
        );
    }

    /// Two domains agree at every position or are two domains: a tuple component that differs
    /// makes the tuples differ, as the whole domain would.
    #[test]
    fn data_domains_differing_in_a_component_disagree() {
        let solver = &mut Solver::new();
        let mut domain = |n: usize| {
            compact_type(
                solver,
                &Type::tuple(vec![Type::index_range(1), Type::index_range(n)]),
            )
            .term
        };
        assert!(data_domains_disagree(&domain(1), &domain(2)));
        assert!(!data_domains_disagree(&domain(2), &domain(2)));
    }

    #[test]
    fn data_domain_agreement_visits_every_structural_shape() {
        let solver = &mut Solver::new();
        let int = Type::Base(BaseType::Int);
        let parameter = crate::ccl::TypeParam::declared("T");
        let span = chl_parser::ast::Span::new(chl_parser::FileId::ROOT, 0, 0);
        let nominal = NominalDecl::declared("N".into(), vec![Rc::clone(&parameter)], span, false);
        nominal
            .define(vec![crate::ccl::nominal::NominalCtor::unwritten(
                "new".into(),
                span,
                vec![(None, Type::Param(parameter))],
            )])
            .unwrap();

        type Wrap = Box<dyn Fn(&mut Solver, Type) -> Type>;
        let wrappers: Vec<Wrap> = vec![
            Box::new(|_, t| Type::Variant(vec![(FieldKey::Name("a".into()), t)], Openness::Closed)),
            Box::new(move |_, t| Type::Nominal(Rc::clone(&nominal), vec![t])),
            Box::new(|_, t| Type::fun(t, Type::Base(BaseType::Int))),
            Box::new(|_, t| Type::fun(Type::Base(BaseType::Int), t)),
            Box::new(|_, t| Type::history(t, Type::Base(BaseType::Int), HistoryKind::Overwrite)),
            Box::new(|_, t| Type::history(Type::Base(BaseType::Int), t, HistoryKind::Overwrite)),
            Box::new(|s, t| Type::family(s, vec![(Name::raw("k"), Type::Base(BaseType::Int))], t)),
        ];
        for wrap in wrappers {
            let a = wrap(solver, Type::UIntRange(1));
            let a = compact_type(solver, &a).term;
            let b = wrap(solver, Type::UIntRange(2));
            let b = compact_type(solver, &b).term;
            assert!(
                data_domains_disagree(&a, &b),
                "different domains: {a:?}, {b:?}"
            );
            assert!(!data_domains_disagree(&a, &a));
            let unknown = wrap(solver, Type::Hole);
            let unknown = compact_type(solver, &unknown).term;
            assert!(
                !data_domains_disagree(&a, &unknown),
                "an unresolved child is no disagreement"
            );
        }
        let one_tag = Type::Variant(
            vec![(FieldKey::Name("a".into()), int.clone())],
            Openness::Closed,
        );
        let other_tag = Type::Variant(vec![(FieldKey::Name("b".into()), int)], Openness::Closed);
        assert!(data_domains_disagree(
            &compact_type(solver, &one_tag).term,
            &compact_type(solver, &other_tag).term
        ));
    }

    #[test]
    fn an_unpinned_function_kind_does_not_distinguish_data_domains() {
        let solver = &mut Solver::new();
        let int = Type::Base(BaseType::Int);
        let compute = compact_type(solver, &Type::fun(int.clone(), int.clone())).term;
        let data = compact_type(solver, &Type::data_fun(int.clone(), int)).term;
        let mut unpinned = compute.clone();
        unpinned.fun.as_mut().unwrap().kind = KindPin::Unpinned;
        assert!(!data_domains_disagree(&compute, &unpinned));
        assert!(!data_domains_disagree(&data, &unpinned));
        assert!(data_domains_disagree(&compute, &data));

        let sum = compact_type(
            solver,
            &Type::sum_over(
                crate::ccl::TypeKind::UIntRanges,
                None,
                Type::Base(BaseType::Int),
            ),
        )
        .term;
        let function = unpinned.fun.as_mut().unwrap();
        *function.domain = CompactType::default();
        assert!(!data_domains_disagree(&unpinned, &sum));
        unpinned.fun.as_mut().unwrap().kind = KindPin::Compute;
        assert!(data_domains_disagree(&unpinned, &sum));
    }

    /// A function pinned `Data` admits a plain collection and a sum, so beside a `Plain` one over
    /// the same domain and codomain it is no disagreement, at the top and in a component.
    #[test]
    fn a_data_pinned_function_kind_does_not_distinguish_data_domains() {
        let solver = &mut Solver::new();
        let int = Type::Base(BaseType::Int);
        let plain = compact_type(solver, &Type::data_fun(int.clone(), int.clone())).term;
        assert_eq!(plain.fun.as_ref().unwrap().kind, KindPin::Plain);
        let mut data = plain.clone();
        data.fun.as_mut().unwrap().kind = KindPin::Data;
        assert!(!data_domains_disagree(&plain, &data));
        let in_a_tuple = |f: &CompactType| CompactType {
            rec: Some(
                [
                    (FieldKey::Index(0), f.clone()),
                    (FieldKey::Index(1), f.clone()),
                ]
                .into_iter()
                .collect(),
            ),
            ..CompactType::value()
        };
        assert!(!data_domains_disagree(
            &in_a_tuple(&plain),
            &in_a_tuple(&data)
        ));
        let mut compute = plain.clone();
        compute.fun.as_mut().unwrap().kind = KindPin::Compute;
        assert!(data_domains_disagree(&compute, &data));
    }

    #[test]
    fn local_sum_binder_identities_do_not_distinguish_data_domains() {
        let solver = &mut Solver::new();
        let mut sum = |value| {
            compact_type(
                solver,
                &Type::sum_over(crate::ccl::TypeKind::UIntRanges, None, value),
            )
            .term
        };
        let a = sum(Type::Base(BaseType::Int));
        let b = sum(Type::Base(BaseType::Int));
        let c = sum(Type::Base(BaseType::String));
        assert!(!data_domains_disagree(&a, &b));
        assert!(data_domains_disagree(&a, &c));
    }

    #[test]
    fn redundant_plain_and_dependent_tuples_denote_one_data_domain() {
        let solver = &mut Solver::new();
        let plain = compact_type(
            solver,
            &Type::Tuple(vec![Type::UIntRange(2), Type::UIntRange(3)]),
        )
        .term;
        let dependent = CompactType {
            dep_tuple: Some(CompactDepTuple {
                names: vec![None, None],
                components: plain.rec.as_ref().unwrap().values().cloned().collect(),
            }),
            ..CompactType::value()
        };
        let combined = CompactType::merge(solver, false, plain.clone(), dependent.clone());
        assert!(!data_domains_disagree(&combined, &plain));
        assert!(!data_domains_disagree(&combined, &dependent));
        assert!(combined.equiv(&plain));
        let different = compact_type(
            solver,
            &Type::Tuple(vec![Type::UIntRange(2), Type::UIntRange(4)]),
        )
        .term;
        assert!(data_domains_disagree(&combined, &different));
    }

    #[test]
    fn enumerated_data_domain_kinds_ignore_candidate_order() {
        let solver = &mut Solver::new();
        let mut kind = |ranges: &[u64]| {
            CompactTypeKind::Enumerated(
                ranges
                    .iter()
                    .map(|n| compact_type(solver, &Type::UIntRange(*n)).term)
                    .collect(),
            )
        };
        assert!(kind(&[1, 2]).equiv_in(&kind(&[2, 1]), Comparison::DataDomain));
        assert!(!kind(&[1, 2]).equiv_in(&kind(&[1, 3]), Comparison::DataDomain));
    }

    /// The merge is commutative under `CompactType`'s own equality, including once
    /// a positive join has accumulated two domain alternatives. Appending them into
    /// a `Vec` broke this: `CompactFun`'s derived `PartialEq` compares positionally,
    /// so the two arrival orders produced unequal slots — and structural equality is
    /// load-bearing where types are identities.
    #[test]
    fn a_positive_join_of_two_domains_is_order_insensitive() {
        let solver = &mut Solver::new();
        let fun = |dom: BaseType| CompactType {
            fun: Some(CompactFun {
                binders: Vec::new(),
                capabilities: Default::default(),
                binder: FunBinder::None,
                kind: KindPin::Data,
                domains_disagree: false,
                domain: Box::new(CompactType::from_atom(AtomKey::Prim(dom))),
                combined: None,
                codomain: Box::new(CompactType::from_atom(AtomKey::Prim(BaseType::Int))),
            }),
            ..CompactType::value()
        };
        let a = fun(BaseType::Int);
        let b = fun(BaseType::String);
        let ab = CompactType::merge(solver, true, a.clone(), b.clone());
        let ba = CompactType::merge(solver, true, b, a);
        assert_eq!(
            ab, ba,
            "the merged slot does not depend on which arrived first"
        );
        // Two *plain* collections over distinct domains have no join: entering a sum is a
        // term, so nothing here builds one (`design/type-inference.md`, "Only a term
        // builds a sum"). What the order-insensitivity claim protects is that the
        // rejection is the same rejection either way.
        for merged in [ab, ba] {
            let err = coalesce_compact(solver, &as_graph(merged))
                .expect_err("two distinct data domains have no single join");
            assert!(
                matches!(err, CoalesceError::DomainJoinConflict { .. }),
                "expected a domain-join conflict; got {err:?}"
            );
        }
    }

    /// `None` and `Some(empty)` in the refinement slot are different merges, which is
    /// what [`CompactType::value`] exists to keep apart. A bare variable knows
    /// nothing about refinements, so a sibling bound's refinement passes through; a value
    /// that carries no refinement guarantees nothing, and an empty set is absorbing
    /// under the positive intersect, so the same refinement is erased.
    #[test]
    fn a_bare_variable_is_refinement_neutral_and_an_unrefined_value_is_not() {
        use crate::ccl::Refinement;
        use crate::ccl::infer::solver::test_helpers::dep_pred;
        let solver = &mut Solver::new();

        let refinement = Refinement::born(dep_pred("x"));
        let refined = CompactType {
            refinements: Some(RefinementSet::one(refinement.clone())),
            ..CompactType::value()
        };
        assert_eq!(
            CompactType::merge(
                solver,
                true,
                CompactType::from_var(fresh_infer_var_id()),
                refined.clone()
            )
            .refinements,
            Some(RefinementSet::one(refinement)),
            "a bare variable must not erase a sibling bound's refinement"
        );
        assert_eq!(
            CompactType::merge(solver, true, CompactType::value(), refined).refinements,
            Some(RefinementSet::new()),
            "a value carrying no refinement erases it: an empty set is absorbing under intersect"
        );
    }

    #[test]
    fn mirrored_cycle_detection_does_not_depend_on_other_positions() {
        let solver = &mut Solver::new();
        let u = Type::Infer(crate::ccl::InferVar::fresh(solver, 0));
        let v = Type::Infer(crate::ccl::InferVar::fresh(solver, 0));
        let r = Type::Infer(crate::ccl::InferVar::fresh(solver, 0));
        let mut cache = ConstrainCache::new();
        constrain_subtype(solver, &u, &v, &mut cache).unwrap();
        constrain_subtype(solver, &u, &Type::fun(v.clone(), r), &mut cache).unwrap();
        let forward = compact_type(solver, &Type::Tuple(vec![u.clone(), v.clone()]));
        let backward = compact_type(solver, &Type::Tuple(vec![v, u]));
        assert_eq!(forward.rec_vars.is_empty(), backward.rec_vars.is_empty());
    }

    /// A barrier variable `𝐵` whose lower bound `Int ⇒ 𝐵` reaches `𝐵` through structure
    /// alone, with no inference variable on the cycle to stop the walk. The constrain arm
    /// that records a barrier's lower bound runs no occurs check, so nothing keeps this
    /// graph from forming. Compacting `𝐵` terminates, and coalescing reports the cycle as
    /// a recursive type.
    fn barrier_with_a_self_reaching_lower(solver: &mut Solver) -> Rc<crate::ccl::InferVar> {
        let barrier =
            crate::ccl::infer_var::test_barrier(solver, Rc::from([]), Vec::new(), Vec::new());
        let b = Type::Infer(Rc::clone(&barrier));
        let lower = Type::fun(Type::Base(BaseType::Int), b.clone());
        constrain_subtype(solver, &lower, &b, &mut ConstrainCache::new())
            .expect("the lower flows in");
        barrier
    }

    /// The barrier arm of `compact_go`.
    #[test]
    fn a_barrier_reaching_itself_through_its_lower_is_a_recursive_type() {
        let solver = &mut Solver::new();
        let barrier = barrier_with_a_self_reaching_lower(solver);
        let compact = compact_type(solver, &Type::Infer(barrier));
        assert!(
            matches!(
                coalesce_compact(solver, &compact),
                Err(CoalesceError::RecursiveType { .. })
            ),
            "{compact:?}"
        );
    }

    /// The same cycle read by [`barrier_resolution`], what `solve_barrier_vars` checks
    /// the upper bounds against. It returns, and names no opaque binder.
    #[test]
    fn a_barrier_resolution_reaching_itself_through_its_lower_terminates() {
        let solver = &mut Solver::new();
        let barrier = barrier_with_a_self_reaching_lower(solver);
        let (_, escaped) = barrier_resolution(solver, &barrier);
        assert!(escaped.is_empty(), "{escaped:?}");
    }
}

#[cfg(test)]
mod refinement_closing_tests {
    use super::*;
    use crate::ccl::infer::solver::test_helpers::dep_pred;
    use crate::ccl::ty::FunKind;
    use crate::ccl::{Refinement, TypedExprNode};

    fn dep_fun(binder: &str) -> Type {
        Type::Fun {
            binder: FunBinder::Whole(Name::raw(binder)),
            fun_kind: FunKind::Data(None),
            domain: Box::new(Type::UIntRange(3)),
            codomain: Box::new(Type::refined_one(
                Type::Base(BaseType::Int),
                Refinement::born(dep_pred(binder)),
            )),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        }
    }

    /// **Acceptance: merging α-variant dependent bounds is canonical.**
    /// Without closing against the walk's enclosing binders, the merged fun
    /// shape kept the *first arrival's* binder while the refinement sets unioned
    /// both α-copies of one constraint, coalescing to the order-dependent — and
    /// dangling — `(𝑥: 𝐷) ⤇ {{Int | __elem == 𝑥} | __elem == 𝑦}`. With each
    /// refinement closed against them as it lands (`CompactState::scope`),
    /// α-variants compact identically: the copies dedup and nothing dangles. The
    /// binder *slot* is display metadata and still follows arrival
    /// (`na.or(nb)`), so the equality is modulo `without_pi_names`.
    #[test]
    fn alpha_variant_bound_merge_is_canonical() {
        use crate::ccl::infer::solver::{
            ConstrainCache, coalesce_compact, constrain_subtype, fresh_var, simplify_type,
        };
        let solver = &mut Solver::new();
        let mut coalesce_with_order = |first: &Type, second: &Type| {
            let v = fresh_var(solver, 0);
            constrain_subtype(solver, &v, first, &mut ConstrainCache::new()).unwrap();
            constrain_subtype(solver, &v, second, &mut ConstrainCache::new()).unwrap();
            {
                let c = simplify_type(compact_type(solver, &v));
                coalesce_compact(solver, &c)
            }
            .unwrap()
        };
        let (fx, fy) = (dep_fun("x"), dep_fun("y"));
        let a = coalesce_with_order(&fx, &fy);
        let b = coalesce_with_order(&fy, &fx);
        assert_eq!(
            a.without_pi_names(),
            b.without_pi_names(),
            "an α-variant merge must be arrival-order-independent"
        );
        // The α-copies collapsed: one refinement, spelled as the index, nothing
        // dangling.
        let Type::Fun { codomain, .. } = &a else {
            panic!("expected a function, got {a}");
        };
        let Type::Refinement(base, refinements) = &**codomain else {
            panic!("expected a refined codomain, got {codomain}");
        };
        assert!(
            !matches!(&**base, Type::Refinement(..)),
            "a refinement's base is never itself refined under `RefinementSet`, got {codomain}"
        );
        let Some(r) = refinements.sole() else {
            panic!(
                "the two α-copies of one constraint must dedup to one refinement, got {codomain}"
            );
        };
        assert!(
            crate::ccl::subst::type_free_vars(&a).is_empty(),
            "no refinement may dangle on a free binder name: {a}"
        );
        let TypedExprNode::BinOp { right, .. } = &r.predicate.node else {
            panic!(
                "expected the dependent refinement, got {}",
                crate::ccl::symbolic::symbolic(&r.predicate)
            );
        };
        assert!(
            matches!(&right.node, TypedExprNode::Var(n) if n.pi_bound_index() == Some(0)),
            "the refinement's binder reference lands as the index #0"
        );
    }

    /// **Acceptance: closing against the walk's enclosing binders keeps distinct
    /// binders distinct.** A predicate referencing the *inner* binder denotes a
    /// different type from one referencing the *outer*, and the two must not
    /// compact alike. Conflating them shares a specialization silently: two
    /// uses reach one clone whose interior was resolved against the other's
    /// argument.
    #[test]
    fn closing_keeps_distinct_binders_distinct() {
        let solver = &mut Solver::new();
        let nested = |referenced: &str| Type::Fun {
            binder: FunBinder::Whole(Name::raw("x")),
            fun_kind: FunKind::Data(None),
            domain: Box::new(Type::UIntRange(3)),
            codomain: Box::new(Type::Fun {
                binder: FunBinder::Whole(Name::raw("y")),
                fun_kind: FunKind::Data(None),
                domain: Box::new(Type::UIntRange(4)),
                codomain: Box::new(Type::refined_one(
                    Type::Base(BaseType::Int),
                    Refinement::born(dep_pred(referenced)),
                )),
                capabilities: crate::ccl::capabilities::Capabilities::none(),
            }),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        assert_ne!(
            compact_type(solver, &nested("y")).term,
            compact_type(solver, &nested("x")).term,
            "closing against the walk's enclosing binders must not conflate the inner and \
             outer Pi binders"
        );
    }
}

#[cfg(test)]
mod refinement_slot_tests {
    use super::*;

    /// The two contributions that are not values carry no refinement slot, and the
    /// checker accepts them: a hole imposes nothing and a bare variable's whole
    /// content is its identity.
    #[test]
    fn a_hole_and_a_bare_variable_need_no_refinement_slot() {
        assert!(refinement_slot_present(&CompactType::empty()));
        assert!(refinement_slot_present(&CompactType::from_var(InferVarId(
            0
        ))));
    }

    /// The violation the post-condition exists for, which no test program
    /// reaches and nothing in the type system forbids: content with the slot
    /// absent, which merges as the identity and absorbs a sibling's refinements.
    #[test]
    fn content_without_a_refinement_slot_is_rejected() {
        let bad = CompactType {
            refinements: None,
            ..CompactType::from_atom(AtomKey::Prim(BaseType::Int))
        };
        assert!(!refinement_slot_present(&bad));
        assert!(refinement_slot_present(&CompactType::from_atom(
            AtomKey::Prim(BaseType::Int)
        )));
    }

    /// Nested, so a violation below the root is caught: the walk builds every
    /// payload from the same arms.
    #[test]
    fn a_violation_below_the_root_is_rejected() {
        let bad = CompactType {
            refinements: None,
            ..CompactType::from_atom(AtomKey::Prim(BaseType::Int))
        };
        let outer = CompactType {
            rec: Some([(FieldKey::Index(0), bad)].into_iter().collect()),
            ..CompactType::value()
        };
        assert!(!refinement_slot_present(&outer));
    }
}

#[cfg(test)]
mod instance_bound_tests {
    use super::*;
    use crate::ccl::infer::solver::coalesce_compact;
    use crate::ccl::infer::solver::test_helpers::dep_pred;
    use crate::ccl::infer_var::{Bound, InferVar, Telescope};
    use crate::ccl::{Lit, Refinement, TypedExpr};

    fn resolve(solver: &mut Solver, v: &Rc<InferVar>) -> String {
        let graph = compact_type(solver, &Type::Infer(Rc::clone(v)));
        match coalesce_compact(solver, &graph) {
            Ok(t) => t.to_string(),
            Err(e) => format!("coalesce error: {e:?}"),
        }
    }

    /// A bound on an instance is its holder's own when its content, read back through the
    /// holder side's renames, names only the holder's binders: `{Int | __elem == k}` under
    /// `[j → k, x ↦ 0]` is the holder's `{Int | __elem == j}`.
    #[test]
    fn an_instance_bound_under_a_rename_is_the_holder_s_own() {
        let solver = &mut Solver::new();
        let (j, k, x) = (Name::raw("j"), Name::raw("k"), Name::raw("x"));
        let v = InferVar::fresh_in(
            solver,
            0,
            &Telescope::empty().extended(j.clone()).extended(x.clone()),
        );
        let holder_side = Subst::then(
            solver,
            &Subst::rename(j, k),
            &Subst::discharge(x, TypedExpr::lit(Lit::int(0))),
        );
        let bound = Bound::edge(
            solver,
            holder_side,
            Type::refined_one(Type::Base(BaseType::Int), Refinement::born(dep_pred("k"))),
            Subst::id(),
        );
        v.bounds_mut(solver).lower_mut().push(bound);
        let resolved = resolve(solver, &v);
        assert!(resolved.contains("== j"), "{resolved}");
    }

    /// A name a function type inside an instance bound binds is not a name the bound reads from
    /// outside: `(k: Int) ⇒ ?c` with `?c :> {Int | __elem == k}` under `[x ↦ 0]` is the holder's
    /// own.
    #[test]
    fn an_instance_bound_s_dependent_function_is_the_holder_s_own() {
        let solver = &mut Solver::new();
        let (k, x) = (Name::raw("k"), Name::raw("x"));
        let v = InferVar::fresh_in(solver, 0, &Telescope::empty().extended(x.clone()));
        let codomain = InferVar::fresh_in(solver, 0, &Telescope::empty().extended(k.clone()));
        codomain
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(Type::refined_one(
                Type::Base(BaseType::Int),
                Refinement::born(dep_pred("k")),
            )));
        let f = Type::pi(k, Type::Base(BaseType::Int), Type::Infer(codomain));
        let bound = Bound::edge(
            solver,
            Subst::discharge(x, TypedExpr::lit(Lit::int(0))),
            f,
            Subst::id(),
        );
        v.bounds_mut(solver).lower_mut().push(bound);
        let resolved = resolve(solver, &v);
        assert!(resolved.contains("__elem =="), "{resolved}");
    }
}
