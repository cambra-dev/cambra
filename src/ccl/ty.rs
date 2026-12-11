//! The CCL [`Type`] lattice, its [`Refinement`] subset-type carrier, and the
//! type-blind structural equality / hashing on refinement predicate terms.

use crate::ccl::infer::solver::Closed;
use crate::ccl::infer::solver::Solver;
use crate::ccl::infer::solver::Vars;
use crate::ccl::infer::solver::var::{Solved, SolverVar, VarState};
use crate::ccl::subst::Subst;
use std::borrow::Cow;
use std::cell::RefCell;
use std::fmt;
use std::num::NonZeroU32;
use std::rc::Rc;
use std::sync::atomic::{AtomicU32, Ordering};

use smol_str::SmolStr;

use crate::ccl::{
    BaseType, InferVar, Label, Lit, ProjKey, TypedExpr, TypedExprNode, ccl_utils, symbolic,
};

/// The introduction level riding a [`Type::ChanDom`] — deliberately
/// **identity-transparent**: two channel domains denote the same channel iff
/// their *names* match. The level is bookkeeping for `freshen_above`'s
/// quantification decision only, and one name is legitimately observed at
/// different levels (a pass-1 `At(use)` instantiation and a pass-2 `Preserve`
/// clone rename of the same logical instantiation). Comparing or hashing it
/// would split one channel into two atoms — every `PartialEq`/`Ord`/`Hash`
/// here says "equal".
#[derive(Debug, Clone, Copy)]
pub struct ChanLevel(pub crate::ccl::Level);

impl PartialEq for ChanLevel {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}
impl Eq for ChanLevel {}
impl PartialOrd for ChanLevel {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for ChanLevel {
    fn cmp(&self, _: &Self) -> std::cmp::Ordering {
        std::cmp::Ordering::Equal
    }
}
impl std::hash::Hash for ChanLevel {
    fn hash<H: std::hash::Hasher>(&self, _: &mut H) {}
}

/// Identifies a field inside a structural record/tuple, or a variant tag.
///
/// `Index` is used for tuple-shaped records (positional projection);
/// `Name` for named-field records. Compaction keeps both in one keyed slot, with a
/// tuple's width beside it, and the tuple-vs-record distinction is materialized at
/// coalesce time.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FieldKey {
    /// Positional field (tuple index).
    Index(usize),
    /// Named field, or a tag.
    Name(Label),
}

impl fmt::Display for FieldKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            // Positional keys render as a bare index, matching tuple/record
            // projection (`.0`, `.1`); the dot prefix in tag/field contexts
            // is supplied by the caller, so a positional sum reads `.0`, `.1`.
            FieldKey::Index(n) => write!(f, "{n}"),
            FieldKey::Name(s) => write!(f, "{s}"),
        }
    }
}

/// A set of [`FieldKey`]-keyed arms in canonical (key) order.
///
/// The carrier for the arms of a tagged sum wherever one is represented: the
/// per-variant extents of a union, its per-variant predicates, and the payload
/// columns of a union value. Those three have to agree about *which* arm is
/// which, and keying them all on the tag is what makes that agreement structural
/// rather than an ordering convention each site restates.
///
/// **Why keyed rather than positional.** A tag's position within a sum is
/// relative to that sum's own key set, so it is *not* stable under width
/// subtyping: `[b] <: [a, b]` is a legal instance of the variant width rule, but
/// `b` sits at position 0 in the subtype and position 1 in the supertype. A
/// positional encoding therefore has to renumber on subsumption — and since a
/// sum's arm set is part of its runtime layout, "renumber" means rebuilding the
/// value. Keying on the tag removes the renumbering entirely: an arm is found by
/// name, and a key the map does not carry is simply absent, which is exactly what
/// width subtyping means (that arm cannot occur).
///
/// **Canonical order is still maintained**, because the arms of a sum are also
/// consumed positionally in places where that positional identity is load-bearing
/// (per-variant release pairs a predicate arm with its source sub-extent). Sorted
/// order makes structural equality agree with key-set equality and keeps the
/// pairing well-defined; it does not decide *identity*.
///
/// [`FieldKey::Index`] keys make an anonymous positional sum (`a ++ b`, and the
/// domain of the union-of-restricts fan-out) the degenerate case of the same
/// structure, so named and positional sums share one representation — mirroring
/// [`Type::Variant`], which already keys on [`FieldKey`] for both.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TagMap<T>(Vec<(FieldKey, T)>);

impl<T> TagMap<T> {
    /// An empty map — a sum with no arms.
    pub fn new() -> Self {
        TagMap(Vec::new())
    }

    /// Build an **anonymous positional sum**: arm `i` keyed [`FieldKey::Index`]`(i)`.
    ///
    /// The `a ++ b` / union-of-restricts case, where a tag *is* its position, so
    /// this is the one place a positional vector legitimately becomes a `TagMap`.
    /// `Index` keys sort numerically, so the canonical order matches the input.
    pub fn from_positional(arms: Vec<T>) -> Self {
        TagMap(
            arms.into_iter()
                .enumerate()
                .map(|(i, v)| (FieldKey::Index(i), v))
                .collect(),
        )
    }

    /// The arms in canonical order, dropping their tags.
    pub fn into_values(self) -> Vec<T> {
        self.0.into_iter().map(|(_, v)| v).collect()
    }

    /// Build from arms in any order, sorting into canonical order.
    ///
    /// # Panics
    /// If a key repeats — an arm set with a duplicate tag has no meaning (which of
    /// the two would a value with that tag belong to?). Checked in every build: one
    /// pass over the vector the line above just sorted.
    pub fn from_arms(mut arms: Vec<(FieldKey, T)>) -> Self {
        arms.sort_by(|(a, _), (b, _)| a.cmp(b));
        assert!(
            arms.windows(2).all(|w| w[0].0 != w[1].0),
            "TagMap: duplicate tag in arm set"
        );
        TagMap(arms)
    }

    /// The arm for `key`, or `None` when this sum carries no such arm.
    ///
    /// `None` is the width-subtyping case and is not an error: a producer of
    /// fewer tags is a subtype, so a consumer asking for a tag it handles but the
    /// producer never emits gets nothing, which is correct.
    pub fn get(&self, key: &FieldKey) -> Option<&T> {
        self.position(key).map(|i| &self.0[i].1)
    }

    /// Mutable access to the arm for `key`.
    pub fn get_mut(&mut self, key: &FieldKey) -> Option<&mut T> {
        self.position(key).map(|i| &mut self.0[i].1)
    }

    /// The arm for `key`, inserting `default()` first if this sum lacks it.
    ///
    /// The "widen by one tag" operation: merging two sums keyed on different tag
    /// sets grows the result to their union, so a missing arm is created rather
    /// than being an error.
    pub fn get_or_insert_with(&mut self, key: FieldKey, default: impl FnOnce() -> T) -> &mut T {
        let i = match self.0.binary_search_by(|(k, _)| k.cmp(&key)) {
            Ok(i) => i,
            Err(i) => {
                self.0.insert(i, (key, default()));
                i
            }
        };
        &mut self.0[i].1
    }

    /// The canonical position of `key`'s arm.
    ///
    /// Positions are only meaningful *within this map*; never compare one against
    /// a position taken from a different sum (that is the renumbering hazard the
    /// keying exists to remove).
    pub fn position(&self, key: &FieldKey) -> Option<usize> {
        self.0.binary_search_by(|(k, _)| k.cmp(key)).ok()
    }

    /// Number of arms.
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether this sum has no arms.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Arms in canonical order.
    pub fn iter(&self) -> impl Iterator<Item = (&FieldKey, &T)> {
        self.0.iter().map(|(k, v)| (k, v))
    }

    /// Mutable arms in canonical order.
    pub fn iter_mut(&mut self) -> impl Iterator<Item = (&FieldKey, &mut T)> {
        self.0.iter_mut().map(|(k, v)| (&*k, v))
    }

    /// The tags, in canonical order.
    pub fn keys(&self) -> impl Iterator<Item = &FieldKey> {
        self.0.iter().map(|(k, _)| k)
    }

    /// The arms, in canonical order.
    pub fn values(&self) -> impl Iterator<Item = &T> {
        self.0.iter().map(|(_, v)| v)
    }

    /// Rebuild with each arm mapped, preserving tags (and so canonical order).
    pub fn map<U>(&self, mut f: impl FnMut(&FieldKey, &T) -> U) -> TagMap<U> {
        TagMap(self.0.iter().map(|(k, v)| (k.clone(), f(k, v))).collect())
    }
}

impl<T> Default for TagMap<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T> FromIterator<(FieldKey, T)> for TagMap<T> {
    fn from_iter<I: IntoIterator<Item = (FieldKey, T)>>(iter: I) -> Self {
        Self::from_arms(iter.into_iter().collect())
    }
}

impl<T> IntoIterator for TagMap<T> {
    type Item = (FieldKey, T);
    type IntoIter = std::vec::IntoIter<(FieldKey, T)>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

/// Whether a [`Type::Variant`]'s listed arms are the **whole** arm set, or only the
/// part the type commits to.
///
/// A record needs no such distinction, because record width subtyping already gives
/// it: a producer with *extra* fields is a *subtype*, so demanding
/// `producer <: Record({core})` pins the core and lets the extras through. For a sum the
/// subtyping runs the other way — fewer tags is the subtype — so a producer with
/// extra tags is a **supertype**, and no closed judgment can both allow those extras
/// and still say anything about the arms it *does* share.
///
/// That is exactly what a `match` with a `case _:` needs. Its arms describe a
/// consumer, so each arm's payload binder has to receive the scrutinee's payload at
/// that tag (an edge *into* the binder), while the scrutinee stays free to carry tags
/// no arm names (no constraint on the tag *set*). On the tag axis the scrutinee is
/// the supertype; on the payload axis its payload sits *below* the binder. One
/// closed subtyping judgment cannot point both ways, so the arm set is marked
/// [`Open`](Self::Open) and the width rule skips the missing-tag rejection while
/// keeping the per-tag recursion.
///
/// **Openness is a property of a demand, never of a value.** Every *producer* of a
/// sum — a constructor, an annotation, anything a value flows out of — is
/// [`Closed`](Self::Closed): it knows its own tags. Only a consumer's expectation is
/// open, so `Open` appears on the right of a subtyping edge and nowhere else.
///
/// It survives compaction and coalescing (`CompactVariant` carries it) rather than
/// being flattened there, because a **diagnostic** naming a demand goes through that
/// same round-trip: a report closing the arm set would say the scrutinee failed to
/// *be* that sum, where what it failed was to be a subtype of a partial one. The
/// rendering keeps the two apart with a trailing `| …`.
///
/// Nothing else reads it. [`Extent`](crate::interpreter::Extent) has no counterpart. A
/// node's coalesced type can carry it: a function whose domain demands an arm set
/// is stamped with that demand.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub enum Openness {
    /// These arms and no others. The default, and what every sum *value* has.
    #[default]
    Closed,
    /// These arms, and possibly more this type says nothing about.
    ///
    /// Only ever demanded, never produced. A subtype may carry tags absent from an
    /// open arm set; the shared arms still constrain pointwise.
    Open,
}

impl Openness {
    /// Whether a subtype may carry tags this arm set does not list.
    pub fn permits_extra_tags(self) -> bool {
        matches!(self, Openness::Open)
    }
}

/// Whether a [`Type::Fun`] is a **compute function** or a **collection** — the
/// compute-function vs data-function distinction.
///
/// - [`FunKind::Compute`] — `α ⇒ β`: the domain is only the inputs the function
///   accepts. No data sits behind it, so shrinking the domain only
///   under-promises; the contravariant meet at a control-flow join is a sound,
///   lossy simplification.
/// - [`FunKind::Data`] — `α ⤇ β`: the domain is a *collection*'s index set.
///   The domain *is* the data map, so a lossy domain is lost data;
///   joins of data functions must be lossless — never a meet. Two collections over
///   distinct domains have no common type at all; the sum that keeps both is
///   entered by `box`, a term ([`Builtin::Box`](crate::ccl::Builtin)), not by the join.
///
/// Set at introduction (list literals, comprehensions, `++`, registered
/// sources, and every `History` erasure are `Data`; `lambda`/`def` are
/// `Compute`). A rebuilt or erased function type is `Data` iff it types a
/// collection, and `Compute` iff it types something that is called. The domain
/// decides nothing: both kinds carry every domain type, so a rewrite that mints a
/// type takes the kind from the construct it is building, and a rewrite that
/// rebuilds one carries the kind it was handed ([`Type::fun_like`]). See
/// `design/type-inference.md`,
/// "4.6 Data vs compute functions".
///
/// FunKind is **inferred** (see `design/type-inference.md`,
/// "4.6 Data vs compute functions"):
/// where the structure fixes it (a list literal is `Data`, a scalar op is
/// `Compute`) a concrete kind is stamped; where it depends on use or on an
/// unresolved source (a map/comprehension) a [`FunKind::Var`] is minted and the
/// solver resolves it, like a type variable.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum FunKind {
    /// A compute function (`⇒`): lossy meet at a join is fine.
    Compute,
    /// A data function / collection (`⤇`): the domain is data; joins must be lossless.
    ///
    /// Carries the **Σ binders** of the sum this function is, when it is one: a
    /// `Σ (σ : 𝐾). σ ⤇ 𝑉` is a data function binding `σ` over its domain, and the binder
    /// rides the function the way the Pi binder (`Fun::binder`) rides it over the codomain. A
    /// plain collection carries none (`None`; an empty list is not a state). A sum and a
    /// plain collection are distinct types with no common upper bound in either direction.
    /// Behind `Option<Rc<…>>` so the slot costs a plain collection one niche-optimized
    /// pointer: `FunKind` sits in every `Type::Fun`, and `Type` is cloned pervasively.
    Data(Option<Rc<Vec<Witness>>>),
    /// An unresolved kind, pinned down by the solver at coalesce. Identity is by
    /// the variable's `uid`, so `FunKind` (and `Type`) keep deriving
    /// `PartialEq`/`Eq`/`Hash` — the [`FunKindVar`] impls compare by `uid` only.
    Var(Rc<FunKindVar>),
}

/// The entries of `subst` that act on `k`, the far side of a funkind edge, as a type edge keeps
/// the entries that act on its content (`Subst::acting_on_type`): the entries for a variable's
/// telescope, and the entries acting on the types a sum's binders range over. A compute function
/// and a plain collection hold no type, so no binder entry acts on them. The witness half and the
/// eliminations are kept whole.
fn acting_on_kind<'a>(k: &FunKind, subst: &'a Subst) -> Cow<'a, Subst> {
    match k {
        FunKind::Var(v) => subst.binders_in(&v.telescope),
        FunKind::Data(Some(ws)) => {
            let mut tys = Vec::new();
            for w in ws.iter() {
                w.map_types(|t| {
                    tys.push(t.clone());
                    t.clone()
                });
            }
            let mut keep = std::collections::BTreeSet::new();
            for t in &tys {
                keep.extend(subst.acting_on_type(t).binders().cloned());
            }
            subst.binders_where(|b| keep.contains(b))
        }
        FunKind::Compute | FunKind::Data(None) => subst.binders_where(|_| false),
    }
}

impl FunKind {
    /// The Σ binders this kind carries — empty for everything but a sum-carrying
    /// [`FunKind::Data`]. Outermost first.
    pub fn witnesses(&self) -> &[Witness] {
        match self {
            FunKind::Data(Some(ws)) => ws,
            _ => &[],
        }
    }

    /// The binders and kinds stated by a concrete sum; none for a kind variable.
    ///
    /// A variable has binder IDs once its arity is known, but its candidate kinds still
    /// depend on the bound graph. Use `binder_ids` for correspondence and this query for
    /// the stated kind premise. See `src/ccl/design/type-inference.md`, "The Σ rule".
    pub fn sum_binders(&self) -> Option<Rc<Vec<Witness>>> {
        match self {
            FunKind::Data(Some(ws)) if !ws.is_empty() => Some(Rc::clone(ws)),
            _ => None,
        }
    }

    /// The binders a function of this kind **states**, with what each ranges over.
    ///
    /// A variable states none. It has binder *identities* once its arity is known
    /// ([`binder_ids`](Self::binder_ids)), but what they range over is the merge of what
    /// reached each position, which compaction answers — so a variable that reported a range
    /// here would be answering a question that is not the kind graph's, and the two answers
    /// would differ by whatever each walk did instead.
    ///
    /// Two *related* kinds have **corresponding** binders and not shared ones: what carries a
    /// reference from one to the other is the substitution the relating edge draws, which is
    /// what makes a reference correct across a change of context without every context
    /// having to agree on a name.
    pub fn named_binders(&self) -> Vec<Witness> {
        match self {
            FunKind::Var(_) => Vec::new(),
            other => other.witnesses().to_vec(),
        }
    }

    /// The identities of the binders a function of this kind is over, one per position —
    /// available whether or not the kind states what they range over.
    pub fn binder_ids(&self, solver: &mut Solver) -> Vec<WitnessId> {
        match self {
            FunKind::Var(v) => v.binder_ids(solver),
            other => other.witnesses().iter().map(|w| *w.id()).collect(),
        }
    }

    /// Mutable analog of [`witnesses`](Self::witnesses) — copy-on-write through the
    /// `Rc`, for a whole-type walk that rewrites every position together.
    pub fn witnesses_mut(&mut self) -> &mut [Witness] {
        match self {
            FunKind::Data(Some(ws)) => Rc::make_mut(ws).as_mut_slice(),
            _ => &mut [],
        }
    }

    /// The display arrow for this kind: `⇒` for compute, `⤇` for data. A variable
    /// renders by its pin, so a consumer function reads as the collection it is; an
    /// unpinned one renders `⇒`.
    pub fn arrow(&self, solver: &Solver) -> &'static str {
        match self {
            FunKind::Compute => "⇒",
            FunKind::Data(..) => "⤇",
            // Every data spelling reads as a collection: `Data` is data with plain-vs-sum
            // still open, and `Plain` and `Sum` are the two ways it settles. Rendering
            // those as `⇒` printed a collection as a compute function.
            FunKind::Var(v) if v.resolved_in(solver).is_data() => "⤇",
            FunKind::Var(_) => "⇒",
        }
    }

    /// This kind **as far as anything has determined it** — the one lattice a function's
    /// kind is answered in, whether it was written down or inferred.
    ///
    /// A concrete kind is its own answer; a variable's is what its component was pinned to.
    /// There is no second encoding of these states, so no phase can lose a distinction an
    /// earlier one made by translating between two spellings of the lattice.
    pub fn resolved_in(&self, vars: &dyn Vars) -> KindPin {
        match self {
            FunKind::Compute => KindPin::Compute,
            FunKind::Data(None) => KindPin::Plain,
            FunKind::Data(Some(ws)) => KindPin::Sum(ws.len()),
            FunKind::Var(v) => v.resolved_in(vars),
        }
    }

    /// [`Self::resolved_in`] outside every typing run, through
    /// [`Closed`](crate::ccl::infer::solver::Closed).
    pub fn resolved(&self) -> KindPin {
        self.resolved_in(&Closed::default())
    }

    /// Whether a function of this kind has **its domain as its data**: every kind but one
    /// known to be a compute function's. A joined binder's refinement on such a domain states the
    /// collection's keys, which have no join, so it is kept rather than dropped
    /// ([`crate::ccl::subst::Mapping::Join`]). A kind nothing has settled counts, so an
    /// undecided domain is reported rather than widened.
    pub fn has_data_domain(&self, vars: &dyn Vars) -> bool {
        !matches!(self.resolved_in(vars), KindPin::Compute)
    }

    /// Whether a function of this kind may be **a sum** — its slot is filled, or its
    /// variable has not yet been narrowed away from one.
    ///
    /// `Data(None)` answers `false`: a plain collection and a sum are two of the three
    /// concrete kinds, and neither is below the other, so a phase that forms a sum from a
    /// plain collection is performing an edge `constrain_fun_kind` refuses.
    pub fn admits_sum(&self, solver: &Solver) -> bool {
        match self {
            FunKind::Compute => false,
            FunKind::Data(slot) => slot.is_some(),
            // **Unpinned is not a licence.** Nothing determined this kind, so it is not
            // known to be data at all, let alone a sum; admitting one here wraps a function
            // whose kind no value ever settled.
            FunKind::Var(v) => matches!(v.resolved_in(solver), KindPin::Data | KindPin::Sum(_)),
        }
    }

    /// How many binders a function of this kind is over, where anything has said.
    pub fn arity(&self, vars: &dyn Vars) -> Option<usize> {
        self.resolved_in(vars).arity()
    }

    /// A fresh inferred kind (a new [`FunKindVar`] with empty bounds), owned by `solver`, for
    /// a function standing at `level`.
    pub fn fresh_var(
        solver: &mut Solver,
        level: crate::ccl::infer_var::Level,
        telescope: &crate::ccl::infer_var::Telescope,
    ) -> FunKind {
        FunKind::Var(FunKindVar::fresh(solver, level, telescope))
    }

    /// A fresh kind variable **pinned to `Data`** — a consumer's function, polymorphic in
    /// the slot but a collection by construction (`src/ccl/design/type-inference.md`,
    /// "Consuming a sum: pinning the consumer's kind"). The kind equation relates it to
    /// a plain collection and to a sum alike; a compute function flowing in is the conflict.
    pub fn fresh_data() -> FunKind {
        FunKind::Var(FunKindVar::unowned_data(None))
    }

    /// [`fresh_data`](Self::fresh_data) for a function an annotation's normalization mints at
    /// `level`.
    pub fn fresh_data_at(
        solver: &mut Solver,
        level: crate::ccl::infer_var::Level,
        telescope: &crate::ccl::infer_var::Telescope,
    ) -> FunKind {
        let v = FunKindVar::fresh(solver, level, telescope);
        v.stamp_data(solver);
        FunKind::Var(v)
    }

    /// An annotation's **funkind hole**: a data function whose funkind the program left to
    /// inference, written `_ |=> 𝑇` (`docs/chl-spec.md`, "6.3 Direction: collection types
    /// \[Decided\]"). It admits a plain collection and a sum alike, as
    /// [`fresh_data`](Self::fresh_data) does. A lowered annotation is a value that every
    /// use of a type alias or a trait's signature clones, so the variable is a marker:
    /// normalization replaces it with a fresh data funkind at each occurrence, and nothing
    /// relates two occurrences through it.
    pub fn data_hole() -> FunKind {
        FunKind::Var(FunKindVar::unowned_data(Some(FunKindHole::Written)))
    }
}

/// Stable identity of a [`FunKindVar`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FunKindVarId(pub(crate) u32);

impl fmt::Display for FunKindVarId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "\u{03ba}{}", self.0)
    }
}

static FUN_KIND_VAR_COUNTER: AtomicU32 = AtomicU32::new(0);

/// The id the next funkind variable minted will take: every one already minted has a smaller one.
#[cfg(debug_assertions)]
pub(crate) fn next_fun_kind_var_id() -> FunKindVarId {
    FunKindVarId(FUN_KIND_VAR_COUNTER.load(Ordering::Relaxed))
}

/// Which inference variable owns each kind variable, for the dump — the reverse of
/// [`crate::ccl::InferVar::fun_kind`].
#[cfg(debug_assertions)]
fn kind_var_owners(solver: &Solver) -> std::collections::HashMap<u32, Vec<String>> {
    let mut out: std::collections::HashMap<u32, Vec<String>> = std::collections::HashMap::new();
    for v in solver.infer_vars() {
        out.entry(v.fun_kind().uid.0)
            .or_default()
            .push(format!("?{}", v.uid.0));
    }
    out
}

/// A one-line rendering of every funkind variable `solver` minted. Diagnostic only.
///
/// Debug-only: nothing outside a diagnostic consults it.
#[cfg(debug_assertions)]
pub fn dump_kind_vars(solver: &Solver) -> String {
    solver
        .funkind_vars()
        .iter()
        .map(|v| {
            let owners = kind_var_owners(solver);
            match owners.get(&v.uid.0) {
                Some(os) => format!("{} owner={}", v.debug_dump(solver), os.join(",")),
                None => format!("{} owner=-", v.debug_dump(solver)),
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
}

/// What a [`FunKindVar`] has been pinned to.
///
/// `Data` and `Compute` are **incomparable**, so a kind edge fixes a variable
/// rather than bounding it, and there is nothing to accumulate but which of the
/// two points something pinned it to. An [`crate::ccl::InferVar`] carries polar
/// bound *lists*; this carries one of four states, and since no [`Type`] sits
/// inside, a `FunKindVar` never forms a cycle.
#[derive(Debug, Default, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum KindPin {
    /// Nothing pinned this kind: any of the three concrete kinds still satisfies it.
    #[default]
    Unpinned,
    /// Pinned to `Compute`.
    Compute,
    /// Pinned to **data**, with plain-vs-sum still open — what a consumer is minted at
    /// ([`FunKind::fresh_data`]). It excludes `Compute` and nothing else.
    Data,
    /// Pinned to a plain collection, [`FunKind::Data`] with no slot.
    Plain,
    /// Pinned to a sum over this many binders.
    ///
    /// The **arity**, not the binders. Whether a function is over binders and how many are
    /// facts about its kind — presence is what makes a sum and a plain function unrelatable —
    /// but *which* binder is not: a variable picks its binder names where its arity becomes
    /// known ([`FunKindVar::binder_ids`]), so naming them here would be a second answer.
    Sum(usize),
    /// Pinned to two kinds at once — read at coalesce
    /// ([`FunKind::resolved`]).
    Conflict,
}

impl KindPin {
    /// The join in the semilattice bottomed at `Unpinned` and topped by `Conflict`, with
    /// two chains between them: `Compute` alone, and `Data` below both `Plain` and every
    /// `Sum(𝑛)`. Points on different chains — and two `Sum`s of unequal arity — join to
    /// `Conflict`.
    ///
    /// Commutative, associative, and idempotent, which is what makes a
    /// variable's pin independent of the order the pins arrive in: every reader
    /// folds the same set and no fold step reads a value a later step can
    /// change.
    pub fn join(self, other: KindPin) -> KindPin {
        use KindPin::{Compute, Conflict, Data, Plain, Sum, Unpinned};
        match (self, other) {
            (Unpinned, p) | (p, Unpinned) => p,
            (Conflict, _) | (_, Conflict) => Conflict,
            (Compute, Compute) => Compute,
            // A compute function meeting data, in any of its three spellings.
            (Compute, _) | (_, Compute) => Conflict,
            // `Data` says only "not a compute function", so anything data refines it.
            (Data, p) | (p, Data) => p,
            (Plain, Plain) => Plain,
            // **A plain collection and a sum do not merge.** Neither is below the other:
            // entering a sum is a term, and a sum is not a collection with the choice
            // forgotten. One function required to be both is the same contradiction a
            // compute function meeting a collection is.
            (Plain, Sum(_)) | (Sum(_), Plain) => Conflict,
            // **Two sums at one kind are one consumption reached twice.** Their arities
            // must agree; a disagreement is a mismatch between the two types, not a state
            // to reconcile.
            (Sum(a), Sum(b)) if a == b => Sum(a),
            (Sum(_), Sum(_)) => Conflict,
        }
    }

    /// Whether this pin admits only data — a collection, in either spelling.
    pub fn is_data(&self) -> bool {
        matches!(self, KindPin::Data | KindPin::Plain | KindPin::Sum(_))
    }

    /// How many binders this pin is over, where it says.
    ///
    /// **A plain collection binds nothing, and that is an answer.** `Plain` is one of the
    /// three settled points, so its arity is zero rather than unknown. `Data` is the genuine
    /// absence: data with plain-vs-sum still open.
    pub fn arity(&self) -> Option<usize> {
        match self {
            KindPin::Sum(n) => Some(*n),
            KindPin::Plain => Some(0),
            _ => None,
        }
    }
}

/// What a [`FunKindVar`] has recorded — polar bounds, like any other variable's.
///
/// A kind's class supplies its category and binder arity. A construction or bound supplies
/// a witness range. Recording a contribution can also deliver it to a shallower kind
/// through an existing edge.
#[derive(Default)]
struct FunKindBounds {
    /// What **construction** said this kind is, before any edge.
    ///
    /// A consumer's function is data by construction ([`FunKind::fresh_data`]) with
    /// plain-vs-sum still open, and no `FunKind` spells that — `Data(None)` is already the
    /// plain collection. So it is a stamp rather than a bound: a fact about how the variable
    /// was made, folded in beside what the edges recorded.
    stamped: KindPin,
    /// Kinds recorded **below** this variable — what has flowed into it — each with the
    /// substitution its edge was recorded under ([`FunKindVar::record_under`]).
    lower: Vec<KindBound>,
    /// Kinds recorded **above** it — what it must satisfy — each with the substitution its
    /// edge was recorded under.
    upper: Vec<KindBound>,
    /// Incoming bound incidences that can deliver facts when this kind becomes shallower.
    incoming: Vec<KindDelivery>,
    /// This kind's binder names, one per position, picked where the arity became known.
    ///
    /// Not an `Option` per slot: a name is picked for every position at once, because the
    /// arity is what says how many there are, and nothing before it can name any of them.
    settled: Vec<crate::ccl::infer_var::WitnessBinderId>,
}

struct KindDelivery {
    source: Rc<FunKindVar>,
    lower: bool,
    bounds_read: usize,
}

/// A bound on a live kind. A proxy shares the edge's substitution for the entries that
/// still act on its projected operand.
#[derive(Clone)]
pub(crate) struct KindBound {
    pub(crate) other: FunKind,
    frame: Option<Rc<Subst>>,
}

impl KindBound {
    fn new(other: FunKind, frame: Subst) -> Self {
        Self {
            other,
            frame: (frame != Subst::id()).then(|| Rc::new(frame)),
        }
    }

    pub(crate) fn frame(&self) -> Cow<'_, Subst> {
        match &self.frame {
            Some(frame) => Cow::Borrowed(frame),
            None => Cow::Owned(Subst::id()),
        }
    }

    pub(crate) fn with_kind(&self, other: FunKind) -> Self {
        Self {
            other,
            frame: self.frame.clone(),
        }
    }

    /// Lower bounds and concrete upper bounds can supply a witness range.
    pub(crate) fn may_supply_range(&self, lower: bool) -> bool {
        lower || !matches!(&self.other, FunKind::Var(_))
    }
}

/// A kind-inference variable — an unknown [`FunKind`], and **the identity of the binders the
/// function it kinds is over**: binder *i* is [`binder_ids`](Self::binder_ids)`[i]`, picked where
/// the arity becomes known.
///
/// The two eliminations cannot know a function's kind: applying a value and destructuring a
/// function are one node for a collection and for a compute function alike. Each mints one of
/// these, and the kinds that reach it are recorded as bounds.
///
/// Bounds are **not identity**. Two variables related by an edge have *corresponding*
/// binders, not the same ones — which is what the Σ rule reads — and a substitution maps
/// between them, derived once the kind graph is closed and the arities are known.
///
/// The handle carries what is fixed when the variable is minted: what every solver variable has
/// ([`SolverVar`]), its identity also each binder's with a position, and its sort's part
/// ([`FunKindVarFixed`]). What a run records on it lives in the run's
/// [`Solver`](crate::ccl::infer::solver::Solver) ([`FunKindState`]).
pub type FunKindVar = SolverVar<FunKind>;

impl Solved for FunKind {
    type Id = FunKindVarId;
    type Fixed = FunKindVarFixed;
    fn next_id() -> FunKindVarId {
        FunKindVarId(FUN_KIND_VAR_COUNTER.fetch_add(1, Ordering::Relaxed))
    }
    fn key(id: FunKindVarId) -> u32 {
        id.0
    }
    fn fmt_var(id: FunKindVarId, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "κ{}", id.0)
    }
}

/// What a funkind variable carries besides what every solver variable has, fixed where it is
/// minted.
#[derive(Clone)]
pub struct FunKindVarFixed {
    /// Which kind of type declares this hole, when the variable is a placeholder.
    hole: Option<FunKindHole>,
    /// What construction said this kind is: data, for a consumer's function
    /// ([`FunKind::fresh_data`]) and an annotation's funkind hole, which lowering mints before
    /// any run. A run can stamp it data later ([`FunKindVar::stamp_data`]).
    minted: KindPin,
    /// The kind whose binders this one binds, where it binds another's: an extrusion's proxy
    /// binds its original's ([`FunKindVar::proxy`]), as a type variable's proxy keeps its
    /// original's telescope. Binder names belong to the function, and a proxy changes only the
    /// level it is read at, so the function type it stands in, whose parts name those binders,
    /// stays closed, and nothing crossing the link is renamed. `None` for a kind naming its own.
    binders_of: Option<Rc<FunKindVar>>,
    /// Names declared by a quantified kind, rather than allocated by a run.
    quantified_binders: Option<Rc<[WitnessId]>>,
}

#[derive(Clone, Copy)]
enum FunKindHole {
    Written,
}

impl FunKindVarFixed {
    /// These facts, binding `owner`'s binders: a copy of a proxy binds the binders of its
    /// original's copy, or of its original where the copy leaves that in place.
    pub(crate) fn binding_binders_of(self, owner: Rc<FunKindVar>) -> Self {
        debug_assert!(
            owner.fixed.binders_of.is_none(),
            "the kind a kind binds the binders of binds its own"
        );
        FunKindVarFixed {
            binders_of: Some(owner),
            ..self
        }
    }
}

/// What a run has recorded on a [`FunKindVar`].
#[derive(Default)]
pub struct FunKindState {
    bounds: FunKindBounds,
}

/// The facts a component of related funkind variables shares, held by the solver as classes of
/// variables rather than on any variable, so a kind names no other kind to share them.
///
/// Two equivalences, since a copy shares less than an edge does. A kind edge relates two
/// spellings of one collection, so the two share what the kind resolves to: the **pin** class
/// joins its members' points. A copy shares *which binder each position is* and nothing about
/// what the kind resolves to: a pin the definition site acquires later must not reach the
/// instantiation (`copy_var`). So the **name** class, over edges and copies, holds the binder
/// positions and the members whose binders a reference may name.
#[derive(Default)]
pub struct KindClasses {
    /// Each variable's node in both union-finds.
    index: std::collections::HashMap<FunKindVarId, usize>,
    pin_parent: Vec<usize>,
    pin: Vec<PinFacts>,
    name_parent: Vec<usize>,
    names: Vec<NameFacts>,
}

/// What a pin class's members say the kind is.
#[derive(Default, Clone)]
struct PinFacts {
    /// The join of every point recorded on a member: its construction stamp, a stamp since,
    /// and each concrete kind an edge relates it to.
    pin: KindPin,
    /// How many members the class has.
    size: usize,
}

/// Which binder each name a name class's members have minted is, and the members.
#[derive(Default, Clone)]
struct NameFacts {
    positions: std::collections::HashMap<WitnessId, usize>,
    members: std::collections::HashSet<FunKindVarId>,
}

impl NameFacts {
    /// A witness name identifies one position throughout a name class.
    fn record_position(&mut self, witness: WitnessId, position: usize) {
        use std::collections::hash_map::Entry;
        match self.positions.entry(witness) {
            Entry::Vacant(entry) => {
                entry.insert(position);
            }
            Entry::Occupied(entry) => {
                assert_eq!(
                    *entry.get(),
                    position,
                    "witness {witness:?} occupies two positions in one funkind name class"
                );
            }
        }
    }
}

impl KindClasses {
    /// `var`'s node, made with its construction stamp and its names where it has none yet.
    fn node(&mut self, var: &FunKindVar, names: &[WitnessId]) -> usize {
        if let Some(&n) = self.index.get(&var.uid) {
            return n;
        }
        let n = self.pin_parent.len();
        self.index.insert(var.uid, n);
        self.pin_parent.push(n);
        self.pin.push(PinFacts {
            pin: var.fixed.minted.clone(),
            size: 1,
        });
        self.name_parent.push(n);
        let mut facts = NameFacts {
            members: std::collections::HashSet::from([var.uid]),
            ..NameFacts::default()
        };
        for (i, w) in names.iter().enumerate() {
            facts.record_position(*w, i);
        }
        self.names.push(facts);
        n
    }

    fn find(parent: &[usize], mut n: usize) -> usize {
        while parent[n] != n {
            n = parent[n];
        }
        n
    }

    fn pin_root(&self, var: &FunKindVar) -> Option<usize> {
        self.index
            .get(&var.uid)
            .map(|&n| Self::find(&self.pin_parent, n))
    }

    fn name_root(&self, var: &FunKindVar) -> Option<usize> {
        self.index
            .get(&var.uid)
            .map(|&n| Self::find(&self.name_parent, n))
    }

    /// Join the pin classes of `a` and `b`, and their name classes.
    fn relate(&mut self, a: usize, b: usize) {
        let (ra, rb) = (
            Self::find(&self.pin_parent, a),
            Self::find(&self.pin_parent, b),
        );
        if ra != rb {
            // The smaller class joins the larger, so no node is more than `log₂ 𝑛` steps from its
            // root. Which root stays does not matter: the pin join is commutative.
            let (keep, gone) = if self.pin[ra].size >= self.pin[rb].size {
                (ra, rb)
            } else {
                (rb, ra)
            };
            self.pin_parent[gone] = keep;
            let moved = std::mem::take(&mut self.pin[gone]);
            let into = &mut self.pin[keep];
            into.pin = into.pin.clone().join(moved.pin);
            into.size += moved.size;
        }
        self.copied(a, b);
    }

    /// Join the name classes of `a` and `b`.
    fn copied(&mut self, a: usize, b: usize) {
        let (ra, rb) = (
            Self::find(&self.name_parent, a),
            Self::find(&self.name_parent, b),
        );
        if ra != rb {
            // The smaller class joins the larger, so no node is more than `log₂ 𝑛` steps from its
            // root and each member and position moves at most log₂ n times.
            // A name common to both classes denotes the same position.
            let (keep, gone) = if self.names[ra].members.len() >= self.names[rb].members.len() {
                (ra, rb)
            } else {
                (rb, ra)
            };
            self.name_parent[gone] = keep;
            let moved = std::mem::take(&mut self.names[gone]);
            let into = &mut self.names[keep];
            for (w, i) in moved.positions {
                into.record_position(w, i);
            }
            into.members.extend(moved.members);
        }
    }
}

impl FunKindState {
    pub(crate) fn names_mut(&mut self) -> &mut Vec<crate::ccl::infer_var::WitnessBinderId> {
        &mut self.bounds.settled
    }
}

/// One entry per field of a [`FunKindVar`] and of the [`FunKindState`] a run holds for it, for a
/// copy of a funkind variable to name each field it carries or leaves, with why
/// ([`FunKindVar::fields`]). A field added to either fails to compile in `fields`, and then at
/// every copy that destructures this.
pub(crate) struct FunKindVarFields {
    pub(crate) uid: (),
    pub(crate) hole: (),
    pub(crate) minted: (),
    pub(crate) binders_of: (),
    pub(crate) quantified_binders: (),
    pub(crate) home: (),
    pub(crate) level: (),
    pub(crate) bounds: (),
}

impl FunKindVar {
    /// [`FunKindVarFields`], listed by destructuring this funkind variable and its state in
    /// `solver` exhaustively.
    pub(crate) fn fields(&self, solver: &Solver) -> FunKindVarFields {
        let SolverVar {
            uid: _,
            home: _,
            initial_level: _,
            telescope: _,
            fixed:
                FunKindVarFixed {
                    hole: _,
                    minted: _,
                    binders_of: _,
                    quantified_binders: _,
                },
        } = self;
        let VarState {
            lowered_to: _,
            own: _,
        } = solver.var_state(self);
        let FunKindState { bounds: _ } = solver.funkind_state(self);
        FunKindVarFields {
            uid: (),
            hole: (),
            minted: (),
            binders_of: (),
            quantified_binders: (),
            home: (),
            level: (),
            bounds: (),
        }
    }
}

impl FunKindVar {
    /// Mint a fresh funkind variable owned by `solver`, with nothing recorded, for an owner
    /// standing at `level` in `telescope`. The owner is the variable it is the funkind of, or the
    /// annotation's function it was minted for: a freshening copies a funkind variable only above
    /// its cutoff, as it copies a type variable, so an instantiation leaves an outer definition's
    /// funkind variable its own (`src/ccl/design/type-inference.md`, "Funkind variables are
    /// copied by level").
    pub fn fresh(
        solver: &mut Solver,
        level: crate::ccl::infer_var::Level,
        telescope: &crate::ccl::infer_var::Telescope,
    ) -> Rc<FunKindVar> {
        FunKindVar::mint(
            solver,
            level,
            telescope.clone(),
            FunKindVarFixed {
                hole: None,
                minted: KindPin::Unpinned,
                binders_of: None,
                quantified_binders: None,
            },
            FunKindState::default(),
        )
    }

    /// Mint a proxy of `original` at `level`: a fresh funkind variable in `original`'s
    /// telescope that binds `original`'s binders ([`FunKindVarFixed::binders_of`]). The caller
    /// relates the two by the edges the extrusion's polarity draws.
    pub fn proxy(
        solver: &mut Solver,
        level: crate::ccl::infer_var::Level,
        original: &Rc<FunKindVar>,
    ) -> Rc<FunKindVar> {
        FunKindVar::mint(
            solver,
            level,
            original.telescope.clone(),
            FunKindVarFixed {
                hole: None,
                minted: KindPin::Unpinned,
                binders_of: Some(Rc::clone(original.binders_owner())),
                quantified_binders: None,
            },
            FunKindState::default(),
        )
    }

    /// The kind naming this one's binders: this one, or the kind it binds the binders of.
    pub(crate) fn binders_owner(self: &Rc<Self>) -> &Rc<FunKindVar> {
        self.binders_of().map_or(self, |kind| kind.binders_owner())
    }

    /// The owner that respells the same witness positions as this kind.
    pub(crate) fn shared_binders_owner(self: &Rc<Self>, vars: &dyn Vars) -> &Rc<Self> {
        let owner = self.binders_owner();
        if Rc::ptr_eq(self, owner) {
            return self;
        }
        let classes = vars.kind_classes();
        if self.same_component(vars, owner)
            && classes
                .pin_root(self)
                .is_some_and(|root| classes.pin_root(owner) == Some(root))
        {
            owner
        } else {
            self
        }
    }

    /// [`Self::binders_owner`], borrowed. A scheme can reach the owner through a captured view.
    fn names_owner(&self) -> &FunKindVar {
        self.fixed
            .binders_of
            .as_deref()
            .map_or(self, Self::names_owner)
    }

    /// The kind whose binders this one binds where it is not their owner
    /// ([`FunKindVarFixed::binders_of`]).
    pub(crate) fn binders_of(&self) -> Option<&Rc<FunKindVar>> {
        self.fixed.binders_of.as_ref()
    }

    /// Mint a data funkind variable outside every run, as lowering does: a mark in the program
    /// that a run's normalization replaces with a kind of its own
    /// (`InferCtx::normalize_fun_kind_in`), so no run records anything on it.
    fn unowned_data(hole: Option<FunKindHole>) -> Rc<FunKindVar> {
        SolverVar::unowned(FunKindVarFixed {
            hole,
            minted: KindPin::Data,
            binders_of: None,
            quantified_binders: None,
        })
    }

    /// This variable as its run closes it ([`crate::ccl::infer`]'s `Closer`): a variable no run
    /// minted, minted alike, which every solver reads as nothing recorded, as it reads
    /// lowering's marks. Where this one binds another's binders, the copy binds those of
    /// `binders_of`, the other's closed copy.
    pub(crate) fn closed(&self, binders_of: Option<Rc<FunKindVar>>) -> Rc<FunKindVar> {
        SolverVar::unowned(FunKindVarFixed {
            hole: self.fixed.hole,
            minted: self.fixed.minted.clone(),
            binders_of,
            quantified_binders: self.fixed.quantified_binders.clone(),
        })
    }

    /// Declare a kind symbol with no solver state. The pin and binder names are
    /// part of the declaration, not a reading of a run.
    pub(crate) fn quantified(
        level: crate::ccl::Level,
        telescope: crate::ccl::infer_var::Telescope,
        pin: KindPin,
        names: Vec<WitnessId>,
        owner: Option<Rc<FunKindVar>>,
    ) -> Rc<FunKindVar> {
        SolverVar::declare(
            level,
            telescope,
            FunKindVarFixed {
                hole: None,
                minted: pin,
                binders_of: owner,
                quantified_binders: Some(names.into()),
            },
        )
    }

    pub(crate) fn quantified_pin(&self) -> KindPin {
        assert!(self.is_quantified());
        self.fixed.minted.clone()
    }

    pub(crate) fn has_quantified_names(&self) -> bool {
        !self.declared_binder_ids().is_empty()
    }

    /// Witness names stated by the kind declaration itself.
    pub(crate) fn declared_binder_ids(&self) -> &[WitnessId] {
        self.fixed.quantified_binders.as_deref().unwrap_or_default()
    }

    /// Instantiate a declared kind (not an inference variable's recorded facts).
    pub(crate) fn instantiate_quantified(
        &self,
        solver: &mut Solver,
        level: crate::ccl::Level,
        telescope: crate::ccl::infer_var::Telescope,
        owner: Option<Rc<FunKindVar>>,
    ) -> Rc<FunKindVar> {
        assert!(self.is_quantified());
        SolverVar::mint(
            solver,
            level,
            telescope,
            FunKindVarFixed {
                hole: None,
                minted: self.fixed.minted.clone(),
                binders_of: owner,
                quantified_binders: None,
            },
            FunKindState::default(),
        )
    }

    fn bounds<'s>(&self, vars: &'s dyn Vars) -> &'s FunKindBounds {
        &vars.funkind_state(self).bounds
    }

    /// Record `k` below (or above) this variable, with no substitution between the two.
    pub fn record(self: &Rc<Self>, solver: &mut Solver, k: FunKind, lower: bool) {
        self.record_under(solver, k, lower, Subst::id());
    }

    /// Record `k` below (or above) this variable across an edge whose far side is read under
    /// `subst`: the substitution that takes `k`'s function, as the edge relates it, into this
    /// variable's frame — what the type bound recorded at the same edge renders
    /// (`Bound::render_subst`). A sum's candidates read across the edge are read under it, as
    /// the bound's content is ([`Self::lower_edges`]). Deduplicated by the point it denotes
    /// and the substitution, so one edge drawn twice records once.
    pub fn record_under(
        self: &Rc<Self>,
        solver: &mut Solver,
        k: FunKind,
        lower: bool,
        subst: Subst,
    ) {
        self.record_bound(solver, KindBound::new(k, subst), lower);
    }

    pub(crate) fn record_bound(
        self: &Rc<Self>,
        solver: &mut Solver,
        mut bound: KindBound,
        lower: bool,
    ) {
        // A variable against itself says nothing, and recording it makes every reader walk
        // a cycle to find that out.
        if matches!(&bound.other, FunKind::Var(v) if v.uid == self.uid) {
            return;
        }
        // A kind names nothing deeper than itself, so an edge to a deeper kind is stored on that
        // kind alone, as a type variable's bound to a shallower variable is.
        if let FunKind::Var(other) = &bound.other
            && other.home().is_some()
            && other.level(solver) > self.level(solver)
        {
            // A proxy's own link is that edge. Any other edge to a deeper kind is drawn to that
            // kind's proxy at this level, which reads what the deeper kind knows on this edge's
            // side and binds its binders.
            let proxy_of_other = self.binders_of().is_some()
                && self.binders_owner().uid == other.binders_owner().uid;
            if !proxy_of_other {
                let level = self.level(solver);
                let proxy =
                    crate::ccl::infer::solver::constrain::proxy_of(solver, other, &[lower], level);
                bound.other = FunKind::Var(proxy);
                self.record_bound(solver, bound, lower);
                return;
            }
            // A proxy's link to its original is stored on the original, the deeper end, as an edge
            // to a shallower variable is: on the side opposite this one's.
            other.record_bound(
                solver,
                bound.with_kind(FunKind::Var(Rc::clone(self))),
                !lower,
            );
            return;
        }
        if let Some(frame) = &bound.frame
            && let Cow::Owned(restricted) = acting_on_kind(&bound.other, frame)
        {
            bound.frame = (restricted != Subst::id()).then(|| Rc::new(restricted));
        }
        if self.recorded_bounds(solver, lower).iter().any(|edge| {
            same_fun_kind(solver, &edge.other, &bound.other) && edge.frame == bound.frame
        }) {
            return;
        }
        let b = &mut solver.funkind_state_mut(self).bounds;
        let side = if lower { &mut b.lower } else { &mut b.upper };
        side.push(bound.clone());
        // The two kinds an edge relates are one kind: one pin class and one name class.
        let mine = self.class_node(solver);
        match &bound.other {
            FunKind::Var(other) if other.home().is_some() => {
                let theirs = other.class_node(solver);
                solver.kind_classes_mut().relate(mine, theirs);
                other.register_delivery(solver, self, !lower);
                crate::ccl::infer::solver::constrain::deliver_kind_bounds(
                    solver, self, other, !lower,
                );
            }
            // A kind no run owns, lowering's mark, is the point it was minted as.
            concrete => {
                let point = concrete.resolved_in(solver);
                let names: Vec<WitnessId> = concrete.witnesses().iter().map(|w| *w.id()).collect();
                let classes = solver.kind_classes_mut();
                let root = KindClasses::find(&classes.pin_parent, mine);
                classes.pin[root].pin = classes.pin[root].pin.clone().join(point);
                let root = KindClasses::find(&classes.name_parent, mine);
                for (i, w) in names.into_iter().enumerate() {
                    classes.names[root].record_position(w, i);
                }
            }
        }
        if bound.may_supply_range(lower) && self.range_free_pin(solver).is_none() {
            crate::ccl::infer::solver::constrain::push_kind_bounds(solver, self, lower);
        }
    }

    /// This kind's node in the solver's [`KindClasses`], made where it has none yet.
    fn class_node(&self, vars: &mut dyn Vars) -> usize {
        let names = self.named_binder_ids(vars);
        vars.solver_mut().kind_classes_mut().node(self, &names)
    }

    /// **What this kind is**, as far as everything recorded says: the join of every point
    /// that has reached it, from either side.
    ///
    /// Both sides, because the `FunKind` lattice is flat — a compute function, a plain collection
    /// and a sum of a given width are mutually incomparable — so an edge fixes a variable
    /// rather than bounding it, and which side the fact arrived on says nothing. So the answer
    /// is what the kind's pin class says ([`KindClasses`]), and what construction said of a kind
    /// the run has recorded nothing on.
    pub fn resolved_in(&self, vars: &dyn Vars) -> KindPin {
        if self.is_quantified() {
            return self.fixed.minted.clone();
        }
        let classes = vars.kind_classes();
        classes
            .pin_root(self)
            .map_or_else(|| self.stamped(vars), |root| classes.pin[root].pin.clone())
    }

    /// [`Self::resolved_in`] outside every typing run, through
    /// [`Closed`](crate::ccl::infer::solver::Closed).
    pub fn resolved(&self) -> KindPin {
        self.resolved_in(&Closed::default())
    }

    /// How many binders this kind's function is over, where anything has said.
    pub fn arity(&self, vars: &dyn Vars) -> Option<usize> {
        self.resolved_in(vars).arity()
    }

    /// **The names this kind's binders settle on**, minted once and answered from the kind
    /// thereafter — so every occurrence of one unsettled binder comes back as one name.
    ///
    /// Identity and nothing else. What a binder *ranges over* is the merge of what reached
    /// its position, which is `CompactTypeKind::merge`'s question and not the kind graph's
    /// (`var_binder_kind` in `crate::ccl::infer::solver::compact`). A second answer derived
    /// here is a second answer, and the two differ by whatever each walk did instead.
    pub fn binder_ids(&self, vars: &mut dyn Vars) -> Vec<WitnessId> {
        if self.is_quantified() {
            return self.named_binder_ids(vars);
        }
        let Some(arity) = self.arity(vars) else {
            return Vec::new();
        };
        let owner = self.names_owner();
        if owner.bounds(vars).settled.len() < arity {
            vars.solver_mut()
                .funkind_names_mut(owner)
                .resize_with(arity, crate::ccl::infer_var::fresh_witness_binder_id);
            owner.note_names(vars);
        }
        owner.bounds(vars).settled[..arity]
            .iter()
            .copied()
            .map(WitnessId)
            .collect()
    }

    /// Whether this is a placeholder rather than a solver-owned collection kind.
    pub fn is_hole(&self) -> bool {
        self.fixed.hole.is_some()
    }

    /// The name of this funkind's binder at `position`, minted now whatever its arity
    /// turns out to be. A position past the arity is never bound.
    pub fn binder_id_at(&self, vars: &mut dyn Vars, position: usize) -> WitnessId {
        assert!(
            !self.is_quantified(),
            "a quantified kind declares its binder names"
        );
        let owner = self.names_owner();
        if owner.bounds(vars).settled.len() <= position {
            vars.solver_mut()
                .funkind_names_mut(owner)
                .resize_with(position + 1, crate::ccl::infer_var::fresh_witness_binder_id);
            owner.note_names(vars);
        }
        WitnessId(owner.bounds(vars).settled[position])
    }

    /// Every binder name minted so far, arity known or not.
    pub fn named_binder_ids(&self, vars: &dyn Vars) -> Vec<WitnessId> {
        if let Some(names) = &self.fixed.quantified_binders {
            return names.to_vec();
        }
        let owner = self.names_owner();
        if let Some(names) = &owner.fixed.quantified_binders {
            return names.to_vec();
        }
        owner
            .bounds(vars)
            .settled
            .iter()
            .copied()
            .map(WitnessId)
            .collect()
    }

    /// Stamp this kind **data** — a collection whatever slot it turns out to have. The one
    /// fact that is not an edge, because no `FunKind` spells it.
    pub fn stamp_data(&self, solver: &mut Solver) {
        self.stamp_kind(solver, KindPin::Data);
    }

    pub(crate) fn stamp_kind(&self, solver: &mut Solver, pin: KindPin) {
        if pin == KindPin::Unpinned {
            return;
        }
        let stamp = &mut solver.funkind_state_mut(self).bounds.stamped;
        *stamp = stamp.clone().join(pin.clone());
        let node = self.class_node(solver);
        let classes = solver.kind_classes_mut();
        let root = KindClasses::find(&classes.pin_parent, node);
        classes.pin[root].pin = classes.pin[root].pin.clone().join(pin);
    }

    /// The recorded pin of a class whose points exclude witness ranges.
    pub(crate) fn range_free_pin(&self, solver: &Solver) -> Option<KindPin> {
        let classes = solver.kind_classes();
        match &classes.pin[classes.pin_root(self)?].pin {
            pin @ (KindPin::Plain | KindPin::Compute) => Some(pin.clone()),
            _ => None,
        }
    }

    /// A one-line rendering of everything recorded, for tracing.
    pub fn debug_dump(&self, solver: &Solver) -> String {
        let stamped = self.stamped(solver);
        let lower = self.lower(solver);
        let upper = self.upper(solver);
        let f = |ks: &Vec<FunKind>| {
            ks.iter()
                .map(|k| match k {
                    FunKind::Var(v) => format!("k{}", v.uid.0),
                    FunKind::Data(Some(ws)) => format!(
                        "Sum[{}]",
                        ws.iter()
                            .map(|w| format!("{:?}", w.id()))
                            .collect::<Vec<_>>()
                            .join(",")
                    ),
                    other => format!("{:?}", other.resolved_in(solver)),
                })
                .collect::<Vec<_>>()
                .join(",")
        };
        // The names this kind has picked, where it has picked any: a reader comparing a
        // dump against a rendered type needs to know which `σ@n` belongs to which kind.
        let names = self
            .named_binder_ids(solver)
            .iter()
            .map(|b| format!("\u{03c3}@{}", b.0))
            .collect::<Vec<_>>()
            .join(",");
        let from = String::new();
        format!(
            "k{} stamp={stamped:?} lower=[{}] upper=[{}] arity={:?} binds=[{names}]{from}",
            self.uid.0,
            f(&lower),
            f(&upper),
            self.arity(solver),
        )
    }

    /// The kinds recorded **below** this variable, for a reader deriving the correspondences
    /// between its binders and theirs.
    pub fn lower(&self, solver: &Solver) -> Vec<FunKind> {
        self.bounds(solver)
            .lower
            .iter()
            .map(|bound| bound.other.clone())
            .collect()
    }

    /// The kinds recorded **above** this one.
    pub fn upper(&self, solver: &Solver) -> Vec<FunKind> {
        self.bounds(solver)
            .upper
            .iter()
            .map(|bound| bound.other.clone())
            .collect()
    }

    /// [`Self::lower`] with each edge's substitution ([`Self::record_under`]), for a reader of
    /// what a kind below states — a sum's candidates — which is read under it.
    pub fn lower_edges(&self, solver: &Solver) -> Vec<(FunKind, Subst)> {
        self.recorded_bounds(solver, true)
            .iter()
            .map(|bound| (bound.other.clone(), bound.frame().into_owned()))
            .collect()
    }

    /// [`Self::upper`] with each edge's substitution.
    pub fn upper_edges(&self, solver: &Solver) -> Vec<(FunKind, Subst)> {
        self.recorded_bounds(solver, false)
            .iter()
            .map(|bound| (bound.other.clone(), bound.frame().into_owned()))
            .collect()
    }

    pub(crate) fn recorded_bounds<'s>(&self, solver: &'s Solver, lower: bool) -> &'s [KindBound] {
        let bounds = self.bounds(solver);
        if lower { &bounds.lower } else { &bounds.upper }
    }

    fn register_delivery(&self, solver: &mut Solver, source: &Rc<Self>, lower: bool) {
        if self
            .bounds(solver)
            .incoming
            .iter()
            .all(|edge| edge.source.uid != source.uid || edge.lower != lower)
        {
            solver
                .funkind_state_mut(self)
                .bounds
                .incoming
                .push(KindDelivery {
                    source: Rc::clone(source),
                    lower,
                    bounds_read: 0,
                });
        }
    }

    pub(crate) fn incoming_kind_deliveries(&self, solver: &Solver) -> Vec<(Rc<Self>, bool)> {
        self.bounds(solver)
            .incoming
            .iter()
            .map(|edge| (Rc::clone(&edge.source), edge.lower))
            .collect()
    }

    /// The undelivered range bounds of a recorded incidence, in insertion order.
    pub(crate) fn take_kind_range_bounds(
        &self,
        solver: &mut Solver,
        source: &Self,
        lower: bool,
    ) -> Vec<KindBound> {
        if source.range_free_pin(solver).is_some() {
            return Vec::new();
        }
        let (index, edge) = self
            .bounds(solver)
            .incoming
            .iter()
            .enumerate()
            .find(|(_, edge)| edge.source.uid == source.uid && edge.lower == lower)
            .expect("a kind delivery follows a recorded incidence");
        let bounds = source.recorded_bounds(solver, lower);
        let bounds_read = bounds.len();
        if edge.bounds_read == bounds_read {
            return Vec::new();
        }
        let new_bounds = bounds[edge.bounds_read..]
            .iter()
            .filter(|bound| bound.may_supply_range(lower))
            .cloned()
            .collect();
        let edge = &mut solver.funkind_state_mut(self).bounds.incoming[index];
        edge.bounds_read = bounds_read;
        new_bounds
    }

    /// Snapshot the bounds from which a witness range can be read.
    pub(crate) fn range_bounds(&self, solver: &Solver, lower: bool) -> Vec<KindBound> {
        let bounds = self.recorded_bounds(solver, lower);
        if lower {
            return bounds.to_vec();
        }
        bounds
            .iter()
            .filter(|bound| bound.may_supply_range(lower))
            .cloned()
            .collect()
    }

    /// Record that this kind is a copy of `original`: the two share which binder each position
    /// is, and so one name class ([`KindClasses`]), but not what the kind resolves to.
    pub fn copied_from(&self, solver: &mut Solver, original: &Rc<FunKindVar>) {
        let mine = self.class_node(solver);
        let theirs = original.class_node(solver);
        solver.kind_classes_mut().copied(mine, theirs);
    }

    /// Record this kind's minted names in its name class, each at its position.
    fn note_names(&self, vars: &mut dyn Vars) {
        let names = self.named_binder_ids(vars);
        let node = self.class_node(vars);
        let classes = vars.solver_mut().kind_classes_mut();
        let root = KindClasses::find(&classes.name_parent, node);
        for (i, w) in names.into_iter().enumerate() {
            classes.names[root].record_position(w, i);
        }
    }

    /// Whether a part of a function of this kind can name `w`: one of the kind's own binders,
    /// or of a sum related to it by a kind edge, whose occurrences arrive spelled in that sum's
    /// binder before the correspondence renames them.
    pub fn may_bind(&self, solver: &Solver, w: &WitnessId) -> bool {
        self.binder_position(solver, w).is_some()
    }

    /// Which of this kind's binders `w` is, where a part of a function of this kind can name
    /// it ([`Self::may_bind`]): its position in the sum binding it, since binders correspond
    /// by position across a kind edge.
    pub fn binder_position(&self, vars: &dyn Vars, w: &WitnessId) -> Option<usize> {
        let classes = vars.kind_classes();
        match classes.name_root(self) {
            Some(root) => classes.names[root].positions.get(w).copied(),
            None => self.named_binder_ids(vars).iter().position(|own| own == w),
        }
    }
    /// Whether `other` shares this kind's name class: a kind an edge or a copy relates it to,
    /// whose binders a reference here may name ([`KindClasses`]).
    pub fn same_component(self: &Rc<Self>, vars: &dyn Vars, other: &Rc<FunKindVar>) -> bool {
        if self.uid == other.uid {
            return true;
        }
        let classes = vars.kind_classes();
        matches!((classes.name_root(self), classes.name_root(other)), (Some(a), Some(b)) if a == b)
    }

    /// Every binder name minted so far by a kind in this one's name class.
    pub fn component_binder_ids(self: &Rc<Self>, solver: &Solver) -> Vec<WitnessId> {
        let classes = solver.kind_classes();
        match classes.name_root(self) {
            Some(root) => {
                let mut ids: Vec<WitnessId> =
                    classes.names[root].positions.keys().copied().collect();
                ids.sort();
                ids
            }
            None => self.named_binder_ids(solver),
        }
    }

    /// What this kind was stamped at construction or since — the one fact no edge spells
    /// ([`stamp_data`](Self::stamp_data)).
    pub fn stamped(&self, vars: &dyn Vars) -> KindPin {
        if self.is_quantified() {
            return self.fixed.minted.clone();
        }
        self.fixed
            .minted
            .clone()
            .join(self.bounds(vars).stamped.clone())
    }

    pub(crate) fn has_constraints(&self, solver: &Solver) -> bool {
        let bounds = self.bounds(solver);
        self.binders_of().is_some()
            || self.stamped(solver) != KindPin::Unpinned
            || self.resolved_in(solver) != KindPin::Unpinned
            || !bounds.lower.is_empty()
            || !bounds.upper.is_empty()
            || !self.named_binder_ids(solver).is_empty()
    }
}

/// Whether two kinds are the **same bound** — the test for recording one twice.
///
/// Not whether they denote the same point of the lattice. Two sums of one arity are one
/// point and two different bounds: they bind *different* binders, and collapsing them drops
/// an arm of every conditional, so a variable would answer with the first collection that
/// reached it and never learn about the second.
fn same_fun_kind(solver: &Solver, a: &FunKind, b: &FunKind) -> bool {
    match (a, b) {
        (FunKind::Var(x), FunKind::Var(y)) => x.uid == y.uid,
        (FunKind::Var(_), _) | (_, FunKind::Var(_)) => false,
        // A sum is the binders it is over.
        (FunKind::Data(Some(x)), FunKind::Data(Some(y))) => {
            x.len() == y.len() && x.iter().zip(y.iter()).all(|(p, q)| p.id() == q.id())
        }
        _ => a.resolved_in(solver) == b.resolved_in(solver),
    }
}

/// Reset the kind-variable counter to zero (test-only, for predictable output).
#[cfg(test)]
pub fn reset_fun_kind_var_counter() {
    FUN_KIND_VAR_COUNTER.store(0, Ordering::Relaxed);
}

/// The [`Type::SharedHole`] id mint: one counter, so two positions carrying the
/// same id are two positions one desugaring held to one type.
///
/// Shared by lowering and the comprehension phase rather than one per pass. Ids
/// are meaningless outside the tree they were minted for, and both write into
/// the same tree, so a second counter would spell one relation with an id the
/// other had already spent on a different one.
#[derive(Debug, Default, Clone)]
pub struct SharedHoleMint {
    next: u32,
}

impl SharedHoleMint {
    /// A fresh id, unique within this mint.
    ///
    /// Use one id per *relation* a desugaring wants to state, and stamp it on
    /// every position that relation covers: inference normalizes equal ids to
    /// one variable, so two positions carrying the same id are held to the same
    /// type.
    pub fn fresh(&mut self) -> Type {
        let id = self.next;
        self.next += 1;
        Type::SharedHole(id)
    }
}

/// The name of a registered source, which [`Type::DataSource`] is the key type of, and the
/// spelling a program reaches that type by.
///
/// The name alone is the identity: equality, ordering and hashing read it and ignore the
/// spelling. A `@Builtin type` gives its source's key type a spelling, `Reqs`, and each run
/// that reaches it prefixes the run's name, `server::Reqs` (`docs/chl-spec.md`, "9.16 The std
/// root"). A diagnostic prints the spelling where the type has one.
#[derive(Debug, Clone)]
pub struct SourceName {
    name: String,
    spelling: Option<SmolStr>,
}

impl SourceName {
    /// The source `name`, spelled `spelling` in the program.
    pub fn spelled(name: impl Into<String>, spelling: impl Into<SmolStr>) -> Self {
        Self {
            name: name.into(),
            spelling: Some(spelling.into()),
        }
    }

    pub fn as_str(&self) -> &str {
        &self.name
    }

    /// How the program writes the type, where a declaration names it.
    pub fn spelling(&self) -> Option<&str> {
        self.spelling.as_deref()
    }

    /// Preserve the written alias a type reference uses, independently of its source identity.
    pub fn set_spelling(&mut self, spelling: impl Into<SmolStr>) {
        self.spelling = Some(spelling.into());
    }

    /// The source renamed to `name`, reached through the run `run`, which qualifies the
    /// spelling; the root reaches it through none.
    pub fn renamed(&mut self, name: &str, run: Option<&str>) {
        self.name = name.to_string();
        if let (Some(spelling), Some(run)) = (&mut self.spelling, run) {
            *spelling = format!("{run}::{spelling}").into();
        }
    }
}

impl From<String> for SourceName {
    fn from(name: String) -> Self {
        Self {
            name,
            spelling: None,
        }
    }
}

impl From<&str> for SourceName {
    fn from(name: &str) -> Self {
        name.to_string().into()
    }
}

impl std::ops::Deref for SourceName {
    type Target = str;
    fn deref(&self) -> &str {
        &self.name
    }
}

impl PartialEq for SourceName {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name
    }
}

impl Eq for SourceName {}

impl PartialOrd for SourceName {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for SourceName {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.name.cmp(&other.name)
    }
}

impl std::hash::Hash for SourceName {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.name.hash(state);
    }
}

impl fmt::Display for SourceName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.name)
    }
}

/// What a function's codomain reads its input by ([`Type::Fun`]'s binder): nothing, its one
/// parameter by one name, or each parameter of a list by a name of its own.
///
/// The codomain reads the binder by index ([`Name::PiBound`](crate::ccl::Name::PiBound)): a whole
/// binder as `PiRef { component: None }`, and a projection of it, `𝑝.𝑗`, as
/// `PiRef { component: Some(𝑗) }`, as it reads a parameter list's parameter `𝑗`. The names are
/// opening addresses and display spellings, as a [`Type::Family`]'s binders' are.
/// See `src/ccl/design/type-inference.md`, "A lambda's parameters".
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FunBinder {
    /// The codomain reads nothing of the input.
    None,
    /// `(x: A) => B`: the codomain reads the input by one name.
    Whole(crate::ccl::Name),
    /// `(a: A, b: B) => C`: a function of a **parameter list** other than one parameter long,
    /// its domain the product of the parameters' types. The codomain reads each parameter by its
    /// name, as `PiRef { component: Some(𝑗) }` once closed, and an unnamed or unread parameter
    /// is read by none.
    ///
    /// A parameter list is not a product: a function of two parameters is never a function
    /// of one pair, so a call passes exactly as many arguments as the list is long
    /// (`docs/chl-spec.md`, "Parameter lists"). Every other binder takes one parameter.
    Parameters(Vec<Option<crate::ccl::Name>>),
}

impl FunBinder {
    /// The binder of a lambda with these parameters, in order: one parameter is
    /// [`Whole`](Self::Whole), any other count a [`Parameters`](Self::Parameters) list. Lowering
    /// stamps a `def`'s clauses with it and inference types the lambda under it, so the keys
    /// the clauses close resolve only while the two agree.
    pub fn of_parameters<'a>(names: impl IntoIterator<Item = &'a crate::ccl::Name>) -> Self {
        let mut names: Vec<&crate::ccl::Name> = names.into_iter().collect();
        match names.as_slice() {
            [name] => Self::Whole((*name).clone()),
            _ => Self::Parameters(names.drain(..).map(|n| Some(n.clone())).collect()),
        }
    }

    /// The name of the whole input, for a [`FunBinder::Whole`].
    pub fn whole(&self) -> Option<&crate::ccl::Name> {
        match self {
            FunBinder::Whole(n) => Some(n),
            _ => None,
        }
    }

    /// Whether the binder names nothing.
    pub fn is_none(&self) -> bool {
        matches!(self, FunBinder::None)
    }

    /// The length of the parameter list a [`FunBinder::Parameters`] binds, and `None` for a
    /// binder of one parameter: two function types relate only when these agree.
    pub fn parameter_count(&self) -> Option<usize> {
        match self {
            FunBinder::Parameters(ps) => Some(ps.len()),
            _ => None,
        }
    }

    /// The canonical reference to a named parameter of this binder.
    pub(crate) fn reference(
        &self,
        name: &crate::ccl::Name,
        depth: u32,
    ) -> Option<crate::ccl::Name> {
        use crate::ccl::Name;
        match self {
            FunBinder::Whole(n) if n == name => Some(Name::pi_bound(depth, n)),
            FunBinder::Parameters(names) => names
                .iter()
                .position(|n| n.as_ref() == Some(name))
                .map(|i| Name::pi_component(depth, i as u32, name)),
            _ => None,
        }
    }

    /// The parameters' canonical references paired with their names, if named.
    pub(crate) fn parameter_refs(&self) -> Vec<(Option<&crate::ccl::Name>, crate::ccl::Name)> {
        use crate::ccl::Name;
        match self {
            FunBinder::None => vec![(None, Name::pi_bound_bare(0))],
            FunBinder::Whole(n) => vec![(Some(n), Name::pi_bound(0, n))],
            FunBinder::Parameters(names) => names
                .iter()
                .enumerate()
                .map(|(i, n)| {
                    (
                        n.as_ref(),
                        Name::pi_component(0, i as u32, n.as_ref().unwrap_or(&Name::raw("_"))),
                    )
                })
                .collect(),
        }
    }

    /// The names a [`FunBinder::Parameters`] gives its parameters.
    pub fn parameters(&self) -> Option<&[Option<crate::ccl::Name>]> {
        match self {
            FunBinder::Parameters(ps) => Some(ps),
            _ => None,
        }
    }

    /// The binder of a function whose codomain reads none of its input: none at all, except
    /// that a parameter list keeps its length, which is part of the type.
    pub fn unread(&self) -> FunBinder {
        match self {
            FunBinder::Parameters(ps) => FunBinder::Parameters(vec![None; ps.len()]),
            _ => FunBinder::None,
        }
    }

    /// `self` with each name `rename` gives, the shape kept.
    pub fn map_names(&self, mut rename: impl FnMut(&crate::ccl::Name) -> crate::ccl::Name) -> Self {
        match self {
            FunBinder::None => FunBinder::None,
            FunBinder::Whole(n) => FunBinder::Whole(rename(n)),
            FunBinder::Parameters(cs) => {
                FunBinder::Parameters(cs.iter().map(|c| c.as_ref().map(&mut rename)).collect())
            }
        }
    }

    /// Every name the binder binds.
    pub fn names(&self) -> impl Iterator<Item = &crate::ccl::Name> + Clone {
        let (whole, components): (Option<&crate::ccl::Name>, &[Option<crate::ccl::Name>]) =
            match self {
                FunBinder::None => (None, &[]),
                FunBinder::Whole(n) => (Some(n), &[]),
                FunBinder::Parameters(ps) => (None, ps),
            };
        whole.into_iter().chain(components.iter().flatten())
    }

    /// The binder as a debug rendering writes it: `x` for a whole binder, `(a, _)` for a
    /// parameter list naming some parameter, nothing for none.
    pub fn spelled(&self) -> Option<String> {
        match self {
            FunBinder::None => None,
            FunBinder::Whole(n) => Some(n.to_string()),
            FunBinder::Parameters(names) => {
                let spelled: Vec<_> = names
                    .iter()
                    .map(|n| {
                        n.as_ref()
                            .map_or_else(|| "_".to_string(), ToString::to_string)
                    })
                    .collect();
                Some(format!("({})", spelled.join(", ")))
            }
        }
    }

    /// Whether the binder binds `name`.
    pub fn binds(&self, name: &crate::ccl::Name) -> bool {
        self.names().any(|n| n == name)
    }
}

impl From<Option<crate::ccl::Name>> for FunBinder {
    fn from(name: Option<crate::ccl::Name>) -> Self {
        name.map_or(FunBinder::None, FunBinder::Whole)
    }
}

/// A CCL type annotation.
///
/// Appears on [`TypedExpr`] nodes and as the output of type inference.
///
/// The transient variants divide ownership cleanly:
///
/// | Variant | Owner | Meaning | Must be eliminated by |
/// |---|---|---|---|
/// | `Hole` | Lowering | "This slot needs a type; not yet known" | End of inference (compiler bug if survives — flagged as `UnresolvedHole`) |
/// | `BoundedHole(𝑇)` | Lowering | "A bounded annotation `𝑥 <: 𝑇`: infer this, subject to `<: 𝑇`" — an obligation, not a shape | Pass 1's `normalize_annotation` (flagged as `UnresolvedBoundedHole` if it survives) |
/// | `Infer(id)` | Type checker only | "Inference variable N of a typing run" | The end of its run, which closes it to `Undetermined` |
/// | `Undetermined(id)` | A finished typing run | "A type the run determined nothing about" | Reachable from the program's root output, it is an error (`UnresolvedInfer`, `collect_type_errors`); an induction accumulator's *domain* is undetermined until the unified phase erases it (see `Strictness::PreChannelize`) |
/// | `History` (`history_kind: Overwrite`) | Type checker only | "Mutable variable: a `value` cell tracked over a `domain` (loop index or transaction time)" | the unified phase (`transact_phase` / `mut_elim`, which runs *before* `channelize`; a survivor downstream is a compiler bug) |
/// | `History` (`history_kind: Append`) | Type checker only | "Feed channel `domain ⤇ value`: the defer binding's post-channelize collection type" | `channelize` (which runs after inference; a survivor downstream is a compiler bug) |
/// | `ChanDom(d, _)` | Type checker only | "Rigid nominal domain of feed channel `d` — its domain resolves at channel assembly" | `channelize` (substituted to the concrete channel domain; a survivor downstream is a compiler bug) |
/// | `Poly(𝜋)` | Lowering | "A written polymorphic type `\𝑇 -> 𝑉`" — only as a `let` annotation | Inference, which opens it at the `let` and instantiates it at each use (flagged by `collect_type_errors` if it survives) |
/// | `Param(𝑇)` | Lowering (declared), type checker (opened) | "A type parameter, opaque inside the binding that declares it" | Normalization, which replaces a declared one with the opened one, and specialization, which substitutes each use's types for an opened one (flagged by `collect_type_errors` if it survives) |
///
/// A type is **concrete** when none of those variants occurs anywhere in it, nor
/// a [`FunKind::Var`]: it is what a checked program exhibits, and what every pass
/// after inference reads. The word is not "ground", which in logic means
/// variable-free — a concrete type may still carry a *free name*, since a
/// refinement predicate references an enclosing binder by name until landing
/// closes it to an index. [`crate::ccl::subst::type_contains_infer`] is the cheap
/// per-type check for the `Infer` case, and `check_fully_typed` the
/// whole-program one.
///
/// **A type `let` is sharing.** `==` and the hash read `let 𝑥 = 𝑒 in 𝑇` as `𝑇` with `𝑒`
/// discharged at each read of `𝑥` ([`type_eq_go`]), and are otherwise structural.
#[derive(Debug, Clone)]
pub enum Type {
    /// A primitive base type.
    Base(BaseType),
    /// The finite index range `0..n`, used as the domain of list types.
    ///
    /// [`OpConversionContext::extent_of`](crate::interpreter::operator_conversion::OpConversionContext::extent_of)
    /// maps it to the extent `0..n`.
    UIntRange(u64),
    /// A function type whose result may depend on its input. The `binder` names the
    /// whole input or its components within `codomain`; refinements there read it by index.
    /// Inference retains a lambda's binder while its result is unresolved.
    Fun {
        /// The Pi binder ([`FunBinder`]), bound in `codomain`. The derived [`PartialEq`]
        /// *does* compare it, but the α-aware comparisons that matter for dependent
        /// refinements strip it first (`without_pi_names`), so two function types equal up
        /// to renaming their Pi binder reconcile there (see the substitution machinery).
        binder: FunBinder,
        /// Whether this function is a compute function (`Compute`) or a data collection
        /// (`Data`). See [`FunKind`]. The derived [`PartialEq`] compares it: a
        /// data function and a compute function over the same domain/codomain
        /// are genuinely different types (one carries data, one computes).
        ///
        /// Nothing structural distinguishes the two — only the construction
        /// site knows — so downstream the kind is *carried, never re-derived*:
        /// a typing rule reads it off the node's own type and a rewrite copies
        /// it from the type it replaces ([`Type::fun_like`]).
        fun_kind: FunKind,
        /// The parameter (argument) type. Contravariant position.
        domain: Box<Type>,
        /// The result type. Covariant position; may reference `binder`.
        codomain: Box<Type>,
        /// What a call reads from its context and contributes besides its result
        /// (`docs/chl-spec.md`, "6.9 Capabilities"). A
        /// data function's are [`Capabilities::none`](crate::ccl::capabilities::Capabilities::none).
        /// A rebuild copies them from the type it replaces, as it copies `fun_kind`.
        capabilities: crate::ccl::capabilities::Capabilities,
    },
    /// An ordered product type with unnamed fields (tuple). Its width is part of the
    /// type: two tuples relate only at equal width (`docs/chl-spec.md`, "Tuple width").
    Tuple(Vec<Type>),
    /// An **open tuple** `{𝐴₀, …, 𝐴ₖ, ..}`: every tuple of at least these positions,
    /// each below the one listed.
    ///
    /// **No value has this type.** It is a bound: what a projection `.𝑘` requires of its
    /// input ([`proj_requirement`](crate::ccl::infer)), and what a program writes after
    /// `<:` to name a tuple without fixing its width (`T <: {A, ..}`). A value's tuple is
    /// a [`Tuple`](Self::Tuple), and its width is fixed when its position materializes;
    /// an open tuple reaching a node or a binder is an unresolved width
    /// ([`InferError::UnresolvedTupleWidth`](crate::ccl::infer::InferError::UnresolvedTupleWidth)).
    ///
    /// The listed positions are never empty: `{..}` says nothing a tuple's own bound
    /// would not, and lowering refuses it.
    OpenTuple(Vec<Type>),
    /// A **dependent tuple**: a telescope whose component `𝑘` may reference
    /// every earlier component, `(𝑖 : 𝐴) × (𝑗 : 𝐵(𝑖)) × 𝐶(𝑖, 𝑗)`. Each component
    /// is a binder in the shape of a `Fun`'s, scoping over the components after
    /// it; a reference is a [`Name::PiBound`](crate::ccl::Name::PiBound) whose
    /// index counts crossings into a binder's scope, so component `𝑘` reaches
    /// component `𝑗` at `𝑘 − 1 − 𝑗`. The name slot is an opening address and a
    /// display spelling, as `Fun::binder` is.
    ///
    /// Built only by [`Type::dep_tuple`], which returns the `Tuple` of the same
    /// components when none references an earlier one, so a tuple has one
    /// spelling. See `src/ccl/design/type-inference.md`, "4.8 Dependent tuples".
    DepTuple(Vec<(Option<crate::ccl::Name>, Type)>),
    /// A named product type (record).
    Record(Vec<(Label, Type)>),
    /// A tagged sum type — each tag has its own payload type.
    ///
    /// Tags are [`FieldKey`]s, the dual of `Record`/`Tuple` keys: `Name`
    /// for source-level `.Tag(...)` variants, `Index` for anonymous
    /// positional sums. This is the single sum representation — the
    /// formerly-separate untagged `Union` is just the all-`Index` case
    /// (`a ++ b` is `Variant([(Index(0), A), (Index(1), B)])`), so
    /// positional and named sums share one constructor, one coalesce
    /// path, and one width-subtyping rule. `Vec` order is preserved for
    /// display.
    ///
    /// The [`Openness`] says whether those arms are the *whole* arm set or only
    /// the part this type commits to — see that type for why a sum needs the
    /// distinction where a record does not.
    Variant(Vec<(FieldKey, Type)>, Openness),
    /// A base type narrowed by the conjunction of a [`RefinementSet`]'s refinements.
    ///
    /// **Invariants**, both established by [`Type::refined`] (which every
    /// construction site should go through rather than building this variant
    /// directly): the set is non-empty, and the base is not itself a
    /// `Refinement` — nested layers flatten into one set, so `{{𝑇 | 𝑝} | 𝑞}` is
    /// unrepresentable and the question "which layer is outermost" cannot be
    /// asked. See [`RefinementSet`] for why that question had no good answer.
    Refinement(Box<Type>, RefinementSet),
    /// Pre-inference placeholder stamped by lowering on every new node.
    ///
    /// Invariant: every `Hole` must be eliminated by the end of inference.
    /// `Hole` carries no identity — it's a structural "fill this in later"
    /// marker. The inference pass replaces it either with a concrete type
    /// or with a `Type::Infer` variable. A surviving `Hole` means inference
    /// never visited the node, and is reported by `collect_type_errors` as
    /// `UnresolvedHole` (treat as a compiler bug, not a user-facing error).
    /// Created exclusively by [`TypedExpr::new`] and [`crate::ccl::TypedBinding::new_unannotated`].
    Hole,
    /// A [`Hole`](Type::Hole) with an **identity**: every occurrence carrying the
    /// same id normalizes to the *same* inference variable.
    ///
    /// This is how lowering states a relation between two type positions it cannot
    /// name. A plain `Hole` says "infer this", and each occurrence gets its own
    /// fresh variable; `SharedHole(id)` says "infer this, and it is the same one as
    /// that" — the weakest thing that lets a desugaring connect two positions whose
    /// common type only inference will learn.
    ///
    /// **Transient, like `Hole`**: `normalize_annotation` resolves it, and a
    /// survivor is a compiler bug (`UnresolvedHole`). Ids are minted per
    /// [`LoweringContext`](crate::ccl::lower::LoweringContext) and are meaningless
    /// outside the tree they were minted for.
    SharedHole(u32),
    /// Pre-inference placeholder for a **bounded** annotation `𝑥 <: 𝑇`: "some
    /// type that is a subtype of `𝑇`", to be inferred.
    ///
    /// [`Hole`](Self::Hole) with a ceiling — `Hole` is the unbounded case, and
    /// the two compose wherever a compound annotation is only partly specified
    /// (the per-position modes of a multi-parameter `def`'s single tuple
    /// annotation are exactly this). `normalize_annotation` erases it into a
    /// fresh [`Infer`](Self::Infer) carrying `𝑇` as an upper bound.
    ///
    /// **This is not a type.** Like [`Hole`](Self::Hole) and [`Infer`](Self::Infer)
    /// it denotes no set of values — it is a *slot* inhabiting the `Type` enum
    /// because annotations are typed positions, and it states an obligation for
    /// inference rather than a shape. `BoundedHole(𝑇)` is not "the type of values below
    /// `𝑇`": there is no such type, which is why nothing may subtype against one,
    /// narrow against one, or compact one. The solver has no rule for it and asserts
    /// so (`constrain::extrude`, `compact`); only the
    /// *structural* walks that rewrite every slot uniformly — substitution,
    /// free-variable collection, refinement stripping — pass through it.
    ///
    /// **Annotation position only, and transient**: lowering writes it, inference
    /// erases it, and no pass downstream may observe one. The annotation slots it
    /// occupies do not survive inference at all
    /// (`infer::api::debug_assert_annotations_cleared`), so a binder `ty` is the
    /// only place a survivor could hide — flagged there by `collect_type_errors`
    /// as [`InferError::UnresolvedBoundedHole`](crate::ccl::infer::InferError::UnresolvedBoundedHole).
    ///
    /// See `src/ccl/design/type-inference.md`, "Annotation kinds: exact and bounded".
    BoundedHole(Box<Type>),
    /// A lambda body's output annotation, which hides the opaque binders `opaque_output` found
    /// the body binding: what the body produces with the refinements naming them dropped
    /// (`src/ccl/design/type-inference.md`, "A lambda's codomain drops the body's opaque
    /// binders"). A pre-inference marker, as [`Type::Hole`] is: normalization replaces it
    /// with a barrier variable ([`InferVar::barrier`]), so the solver never meets one.
    BarrierHole(Rc<[crate::ccl::Name]>),
    /// An inference variable of a typing run, identified by a unique
    /// [`crate::ccl::InferVarId`]. What is recorded on it lives in its run's
    /// [`Solver`]. No `Infer` outlives its run: the run closes each one it hands back to
    /// the [`Type::Undetermined`] it stands for (`src/ccl/design/type-inference.md`, "A run
    /// closes what it hands back").
    Infer(Rc<InferVar>),
    /// A type a finished typing run determined nothing about: the inference variable `id`,
    /// closed as its run ended. A leaf nothing is recorded on. A run leaves one where nothing
    /// in the program fixes a type: an induction accumulator's domain, which the unified phase
    /// erases unread; a definition nothing applies (`f = \x -> x`); a feed nothing feeds; a
    /// failed statement's poisoned binding. One reachable from the program's root output type
    /// is an ambiguous-type error, which `collect_type_errors` reports as `UnresolvedInfer`.
    Undetermined(crate::ccl::InferVarId),
    /// The opaque domain type of an externally-registered data source.
    ///
    /// Used as the domain in `Fun(DataSource(name), output_type)` types emitted
    /// by the source registry.  [`crate::interpreter::operator_conversion::OpConversionContext`]
    /// resolves this to a concrete `Extent::DataSourceDomain(rc)` at compilation time
    /// by looking the name up in its source-domain-extent registry.
    DataSource(SourceName),
    /// the nominal, rigid domain of a feed channel, named by
    /// its defer binder. Minted by inference when it types a `let d = Defer`
    /// binding (instead of a fresh `Infer` domain), so every consumer of a
    /// read of `d` types *concretely* against `ChanDom(d)` and no `Infer`
    /// channel-domain residue forms. `channelize` erases it with a whole-tree
    /// substitution `ChanDom(d) ↦ <concrete channel domain>` once the channel
    /// is assembled. Like [`Type::DataSource`], it is a nominal leaf whose
    /// domain resolves later; unlike it, it is *transient* — no pass after
    /// `channelize` may observe one.
    ///
    /// The second field is the domain's **introduction level** (the inference
    /// level of the `let d = Defer` RHS that minted it). It makes channel
    /// identity *per-instantiation*: `freshen_above` renames a `ChanDom`
    /// above its cutoff exactly as it freshens a quantified variable, so a
    /// defer inside a generalized definition names a distinct channel per
    /// specialization, while a captured outer channel (level ≤ cutoff) stays
    /// shared. Identity-transparent (see [`ChanLevel`]) and inference-only —
    /// dead weight after `channelize` erases the type.
    ChanDom(crate::ccl::Name, ChanLevel),
    /// The commit domain of the realm `R`, a concrete nominal type: an anonymous total order of
    /// commit times issued by the runtime. It is the domain of the histories of `R`'s cells
    /// (`Txn(R) ⤇ V`) and of the blocks `begin(R)` opens. Like `DataSource`, it has no
    /// enumerable static domain: its positions exist only in the tile. The default realm's
    /// renders `Txn`. See `src/ccl/design/mutability.md`, "Named realms".
    Txn(Box<Type>),
    /// The **place type** of a history: a function `domain ⤇ value` that a
    /// `:=` mutable variable or a `defer`/`<<` channel writes incrementally. One variant
    /// for both — a mutable variable and a feed channel are the same object (an
    /// invariant, deref-transparent `domain ⤇ value`); they differ only in the
    /// [`HistoryKind`]:
    ///
    /// - [`HistoryKind::Overwrite`] — a **mutable variable** (`:=` / `+=`). A reference
    ///   reads through to its `value` (the scalar behind `Mut(Int, D)`; `cnt + 1`
    ///   reads the `Int`), its writes may read the previous position
    ///   (`get_prev_seq` recurrence), and its trailing read is `final_or_default`
    ///   (a scalar). The unified phase materializes it with a carry-forward arm.
    /// - [`HistoryKind::Append`] — a **feed channel** (`defer` / `<<` / `<<=`). A
    ///   reference reads the whole read view `domain ⤇ value`, off-path positions
    ///   are absent (no carry-forward), and `channelize` resolves it to the
    ///   collected channel.
    ///
    /// Either way it is **invariant** in both children, and the reason is
    /// narrower than "a reference is both read and written". A mutable variable's writes
    /// contribute *lower* bounds to its value type — the value type is the join
    /// over the seed and every write, and the lattice already is that join (see
    /// the `MutWrite` arm of `infer::emit::emit_node`) — so where that type is
    /// *inferred*, nothing uses it contravariantly and covariance would be sound.
    /// Invariance is what protects a **declared** value type, where the same
    /// write edge reads as a demand *on* the writes rather than a contribution
    /// *to* them: without it, passing a `Mut({a: Int, b: Int})` mutable variable to a
    /// parameter declared `Mut({a: Int})` would let the callee's `r := (a=5)`
    /// drop a field the caller's declaration requires. That cannot be narrowed to
    /// "invariant only where the value type is declared", because *declaredness is
    /// provenance, not a property of a type*: a variance rule sees two types and
    /// cannot ask where either came from.
    ///
    /// **The rule is what enforces that across a function boundary**, and it can be
    /// because the place reaches the parameter: a call lends it with `&`, which keeps the
    /// argument's place type intact (`emit::emit_borrow`), so the `(History, History)` arm
    /// relates the two value types directly. Both directions come from the one rule rather than being
    /// assembled from an application edge plus a compensating write contribution — the
    /// shape this needed while a deref coercion erased the place type before invariance
    /// could see it. The property is still pinned by test
    /// (`a_mut_vars_value_type_is_invariant_across_a_mut_parameter`), which is what
    /// would catch a future consolidation quietly dropping one direction.
    ///
    /// It is also a **transient** variant like `Hole` / `Infer`: it exists only between type
    /// inference (which stamps it on `:=` / `defer` introductions and every
    /// reference) and the passes that erase it — the unified phase
    /// (`transact_phase` / `mut_elim`) for `Overwrite` histories, `channelize`
    /// for `Feed` ones. Both erase it to a bare `Type::Fun`; no pass downstream
    /// may observe a `History` (a survivor at the strict `typecheck` is a compiler bug —
    /// see `collect_type_errors`). See src/ccl/design/mutability.md.
    /// Built by [`Type::feed`], [`Type::mutable`], [`Type::history`] and
    /// [`Type::history_keyed`] rather than written directly (see [`Type::history_over`]).
    History {
        /// The data function `domain ⤇ value` the history denotes, always an unrefined
        /// [`Type::Fun`]. Its domain is the index the history's positions are tracked over
        /// (loop index, transaction time, or a feed channel's collection domain), and its
        /// codomain the type of one position's value, which the deref coercion reads
        /// through for a [`HistoryKind::Overwrite`] reference. A function's binder is named
        /// only where the value depends on the position: a feed in a loop holds a row per
        /// position, and the row at `𝑘` may read `𝑘` (`src/ccl/design/type-inference.md`,
        /// "A history's value may depend on its position").
        function: Box<Type>,
        /// Whether this is a mutable variable or a feed channel — selects the read
        /// mode (scalar-final vs whole-collection) and, in the unified phase, whether
        /// off-path positions carry forward.
        history_kind: HistoryKind,
    },
    /// A **type-level reference to a Sigma's type-witness** — the witness in *domain*
    /// position, e.g. the body `WitnessRef ⤇ V` of a conditional collection.
    ///
    /// It carries **identity alone**: the binder it names. The
    /// range lives on the binder, and whether an occurrence is bound or free is a question
    /// about scope, asked where the answer is available
    /// (`src/ccl/design/type-inference.md`, "Consuming a sum: pinning the consumer's kind").
    ///
    /// One named leaf rather than two, or de Bruijn indices: a term can be decomposed and
    /// its pieces re-typed in a different order, so a positional encoding would have to be
    /// re-indexed by every pass that moves a type, while an identity survives the move. Two
    /// leaves — one for bound, one for free — would make every reader answer a scope
    /// question the scope walk already answers.
    ///
    /// **Not transient.** It is bound by its Σ and exactly as durable — `box(xs)`'s type
    /// carries one through inference and `lambda_elim` into planning. Two things remove it,
    /// neither a discharge to a concrete domain by the type system: **elimination**, when a
    /// consumer opens the sum, and **realization** (`planning::conditionals`), which erases
    /// the Σ and the `box` together after the type system is done. So none reaches
    /// op-conversion — by realization, not by being short-lived. One that does reach it (a
    /// witness over a kind that names no candidates, which cannot be realized) is rejected
    /// there by name.
    ///
    /// Named for the *reference*: the witness itself is the [`Witness`] in the function's
    /// slot ([`FunKind::Data`]), classified by a [`TypeKind`].
    WitnessRef(WitnessId),
    /// The keys or a witness of a collection value.
    CollectionProjection(CollectionProjection),
    /// A **type parameter**, `T` in `def f(T, x: T)`: opaque inside the binding that
    /// declares it, a subtype only of itself and of its bound, and instantiated as a
    /// fresh inference variable at each use.
    ///
    /// Lowering writes the parameter a [`Type::Poly`] **declares**: a name, with no
    /// level and no bound. Emission **opens** the `Poly` for each binding it annotates,
    /// minting a parameter of its own that carries what the solver reads of it, as
    /// [`Type::Infer`]'s variable does, and normalization replaces each declared
    /// occurrence with it ([`TypeParam::level`]).
    ///
    /// See `src/ccl/design/type-parameters.md`.
    Param(Rc<TypeParam>),
    /// A **family** parameter applied to the terms it is indexed by, `𝑉(𝑘)`: the type the
    /// parameter stands for at those values. A generalized one, `𝐷₁(𝑘₀)`, reads binders of the
    /// type around it (`src/ccl/design/type-parameters.md`, "Generalized types"). A declared
    /// one, `V(k)` under `V: K => Type`, is written in a nominal type's declaration and in the
    /// constructor functions bound over it (`src/ccl/design/nominal-types.md`, "Family
    /// parameters").
    FamilyApp(FamilyApp),
    /// A **family**, `\𝑘: 𝐾 -> 𝑇`: a type for each value of its binders. It is the
    /// argument a nominal type's family parameter takes (`src/ccl/design/nominal-types.md`,
    /// "Family parameters"), and applying the parameter discharges its binders to the
    /// application's terms.
    ///
    /// Each binder ranges over its domain and scopes over later domains by name and over
    /// the body through [`Name::PiBound`](crate::ccl::Name::PiBound). The body reaches
    /// binder `𝑗` of `𝑛` at `𝑛 − 1 − 𝑗`. The domains of a nominal type's family
    /// argument are supplied by the declaration's index types at its other arguments
    /// ([`NominalDecl::family_domains_at`](crate::ccl::nominal::NominalDecl::family_domains_at)),
    /// so subtyping does not relate them. The name slots are opening addresses and display
    /// spellings, as `Fun::binder` is.
    ///
    /// Built by [`Type::family`], which closes the body.
    Family {
        binders: Vec<(Option<crate::ccl::Name>, Type)>,
        body: Box<Type>,
    },
    /// A **written polymorphic type**, `forall (T, U <: B) V`: type parameters with their
    /// bounds over a body type. Lowering produces one only as a whole `let`
    /// annotation; a `def` with type parameters is a `let` annotated with one whose
    /// body is [`Type::Hole`], since the lambda's own annotations already state its
    /// signature.
    ///
    /// See `src/ccl/design/type-parameters.md`.
    Poly(Rc<PolyType>),
    /// A **nominal type** applied to its type arguments: `Shape`, `Option(Int)`
    /// (`docs/chl-spec.md`, "6.8 Nominal types and methods").
    ///
    /// Related only to another application of the same declaration, argument by argument
    /// as each parameter's [`Variance`](crate::ccl::nominal::Variance) requires. The
    /// arguments are its children; the declaration is an identity, so a walk does not
    /// enter its constructors.
    ///
    /// **Concrete**, and kept to operator conversion: a pass that reads a value's shape reads
    /// it through [`Type::structure`], which answers the representation.
    Nominal(Rc<crate::ccl::nominal::NominalDecl>, Vec<Type>),
    /// The argument of a [`Bipolar`](crate::ccl::nominal::Variance::Bipolar) parameter of a
    /// [`Type::Nominal`] whose two sides differ: the **input**, which the parameter's
    /// negative occurrences read, and the **output**, which its positive ones read
    /// (`src/ccl/design/nominal-types.md`, "Variance").
    ///
    /// Stands only there. An argument that is any other type is both sides at once, which
    /// is every argument a program writes and every value a constructor builds; a join of
    /// two values is what makes the sides differ, `Transform(Int@1)` and `Transform(Int@2)` joining
    /// to the input both accept and the output `Int`.
    Split { input: Box<Type>, output: Box<Type> },
    /// **A type `let`**, `let 𝑥 = 𝑒 in 𝑇`: exactly the values of `𝑇[𝑥 ↦ 𝑒]`, with the
    /// definition held once rather than written at every occurrence of `𝑥`
    /// (`src/ccl/design/type-inference.md`, "A type `let`"). A transparent `let`'s
    /// scope exit makes one; a program never writes one.
    ///
    /// `𝑥` is bound in `𝑇` only, including the terms `𝑇` holds. The definition is a held term
    /// ([`HeldTerm`]) standing where the `let` stands, so it reads the binders in scope there
    /// and not `𝑥`.
    Let(Rc<TypeLet>),
    // Planned:
    // Pi { param: String, param_ty: Box<Type>, body_ty: Box<Type> }
}

/// A type parameter: [`Type::Param`]. Equality, ordering and hashing are by `id`.
///
/// One is either **declared** or **opened**. Lowering declares one per parameter a
/// [`Type::Poly`] binds, and the `Poly`'s body and the annotations of the definition it
/// annotates name it. Opening the `Poly` for a binding mints an opened parameter per
/// declared one, at the right-hand side's level and under its normalized bound, and
/// normalization maps each declared occurrence to it. A `Poly` an alias names is opened
/// once per binding it annotates, so each binding has parameters of its own. Only an
/// opened parameter reaches the solver ([`level`](Self::level)).
#[derive(Debug, Clone)]
pub struct TypeParam {
    pub id: TypeParamId,
    /// The name the user wrote, for display.
    pub spelling: SmolStr,
    /// For an opened parameter, the level of the right-hand side the `Poly` annotates,
    /// which is where that right-hand side's own inference variables sit. `None` for a
    /// declared one.
    pub opened_at: Option<crate::ccl::Level>,
    /// For an opened parameter, the upper bound its kind gives it
    /// ([`PolyParam::bound`]), normalized at its level. A declared parameter's kind is
    /// its [`PolyParam::kind`], where the passes before inference rewrite it.
    pub bound: Option<Type>,
    /// For an opened parameter, where its bound was written: the secondary label of a
    /// use that fails it.
    pub bound_at: Option<chl_parser::ast::Span>,
    /// Whether the compiler made the parameter, generalizing a type a pass moved out of the
    /// scope of a binder its instance named ([`TypeParam::generalized`]). Its `Poly` stays in the
    /// tree after inference.
    pub generalized: bool,
    /// How many terms the parameter is applied to. A **family** stands for a type per value of
    /// those terms, and each occurrence is a [`Type::FamilyApp`] of that many: a generalized
    /// one is applied to the type's binders it reads, and a declared one, `V: K => Type`, to
    /// the terms its declaration writes. Zero for every other parameter, each occurrence a
    /// [`Type::Param`].
    pub arity: usize,
    /// An opened family's normalized index domains, one per index.
    index_domains: Vec<Type>,
    /// The formals those domains and the family's inferred constraints read.
    index_names: Option<Rc<[crate::ccl::Name]>>,
    /// For a parameter standing for a clause, what its bound's `except` takes away:
    /// `E <: Effect except RunTransaction` (`docs/chl-spec.md`, "Kinds and bounds").
    pub clause_except: std::collections::BTreeSet<crate::ccl::capabilities::Capability>,
    /// Whether lowering made the parameter for a `_` in a written bound, so no source spells it
    /// ([`TypeParam::bound_hole`]).
    pub bound_hole: bool,
    /// Whether the parameter is an anonymous parameter of a nominal declaration, whose argument
    /// an application outside the declaring module omits ([`TypeParam::anonymous`]).
    pub anonymous: bool,
    /// For an opened parameter, each type its `requires` clause states below it, `L <: P`,
    /// normalized at its level, with where it was written ([`PolyParam::lower`]).
    pub lower: Vec<(Type, Option<chl_parser::ast::Span>)>,
    /// For an opened parameter, each type its `requires` clause states above it beside its
    /// bound, `P <: U`, normalized at its level, with where it was written
    /// ([`PolyParam::upper`]).
    pub upper: Vec<(Type, Option<chl_parser::ast::Span>)>,
}

impl TypeParam {
    /// A declared parameter: what lowering writes for `T` in `forall (T) V`.
    pub fn declared(spelling: impl Into<SmolStr>) -> Rc<TypeParam> {
        TypeParam::declared_except(spelling, Default::default(), None)
    }

    /// A declared parameter lowering makes for a `_` in a written bound: `spelling` names it in
    /// diagnostics, and no source writes it.
    pub fn bound_hole(spelling: impl Into<SmolStr>) -> Rc<TypeParam> {
        let mut param = TypeParam::declared(spelling);
        Rc::get_mut(&mut param)
            .expect("a parameter just made has one owner")
            .bound_hole = true;
        param
    }

    /// An anonymous parameter, which lowering introduces for an omitted nominal argument
    /// (`src/ccl/design/nominal-types.md`, "Anonymous parameters"). `spelling` names it in
    /// diagnostics.
    pub fn anonymous(spelling: impl Into<SmolStr>) -> Rc<TypeParam> {
        let mut param = TypeParam::declared(spelling);
        Rc::get_mut(&mut param)
            .expect("a parameter just made has one owner")
            .anonymous = true;
        param
    }

    /// A declared parameter standing for a clause, whose bound, written at `bound_at`, takes
    /// `except` away.
    #[expect(
        clippy::mutable_key_type,
        reason = "a `Capability` reaches a `Type` only through its requirement's trait declaration, \
                  and a trait hashes and orders by its module path and name"
    )]
    pub fn declared_except(
        spelling: impl Into<SmolStr>,
        except: std::collections::BTreeSet<crate::ccl::capabilities::Capability>,
        bound_at: Option<chl_parser::ast::Span>,
    ) -> Rc<TypeParam> {
        Rc::new(TypeParam {
            id: TypeParamId(TYPE_PARAM_COUNTER.fetch_add(1, Ordering::Relaxed)),
            spelling: spelling.into(),
            opened_at: None,
            bound: None,
            bound_at,
            generalized: false,
            arity: 0,
            index_domains: Vec::new(),
            index_names: None,
            clause_except: except,
            bound_hole: false,
            anonymous: false,
            lower: Vec::new(),
            upper: Vec::new(),
        })
    }

    /// A parameter a pass generalizes a type over: a type the instance stated and its
    /// new position cannot, below `bound` (`src/ccl/design/type-parameters.md`, "Generalized
    /// types").
    pub fn generalized(spelling: impl Into<SmolStr>, bound: Option<Type>) -> Rc<TypeParam> {
        Self::generalized_family(spelling, bound, 0)
    }

    /// A generalized parameter applied to `arity` terms, a type per value of the type's binders
    /// they read, each below `bound` (`src/ccl/design/type-parameters.md`, "Generalized types").
    pub fn generalized_family(
        spelling: impl Into<SmolStr>,
        bound: Option<Type>,
        arity: usize,
    ) -> Rc<TypeParam> {
        Rc::new(TypeParam {
            id: TypeParamId(TYPE_PARAM_COUNTER.fetch_add(1, Ordering::Relaxed)),
            spelling: spelling.into(),
            opened_at: None,
            bound,
            bound_at: None,
            generalized: true,
            arity,
            index_domains: Vec::new(),
            index_names: None,
            clause_except: Default::default(),
            bound_hole: false,
            anonymous: false,
            lower: Vec::new(),
            upper: Vec::new(),
        })
    }

    /// A declared family parameter, `V` in `V: K => Type`, applied to `arity` terms
    /// (`src/ccl/design/nominal-types.md`, "Family parameters").
    pub fn declared_family(spelling: impl Into<SmolStr>, arity: usize) -> Rc<TypeParam> {
        Rc::new(TypeParam {
            id: TypeParamId(TYPE_PARAM_COUNTER.fetch_add(1, Ordering::Relaxed)),
            spelling: spelling.into(),
            opened_at: None,
            bound: None,
            bound_at: None,
            generalized: false,
            arity,
            index_domains: Vec::new(),
            index_names: None,
            clause_except: Default::default(),
            bound_hole: false,
            anonymous: false,
            lower: Vec::new(),
            upper: Vec::new(),
        })
    }

    /// An opened parameter at `level`, no other equal to it.
    pub fn opened(
        spelling: impl Into<SmolStr>,
        level: crate::ccl::Level,
        bound: Option<Type>,
        bound_at: Option<chl_parser::ast::Span>,
    ) -> Rc<TypeParam> {
        Self::opened_family(spelling, level, bound, bound_at, Vec::new())
    }

    /// An opened parameter at `level` over its normalized index domains.
    pub fn opened_family(
        spelling: impl Into<SmolStr>,
        level: crate::ccl::Level,
        bound: Option<Type>,
        bound_at: Option<chl_parser::ast::Span>,
        index_domains: Vec<Type>,
    ) -> Rc<TypeParam> {
        Rc::new(TypeParam {
            id: TypeParamId(TYPE_PARAM_COUNTER.fetch_add(1, Ordering::Relaxed)),
            spelling: spelling.into(),
            opened_at: Some(level),
            bound,
            bound_at,
            generalized: false,
            arity: index_domains.len(),
            index_domains,
            index_names: None,
            clause_except: Default::default(),
            bound_hole: false,
            anonymous: false,
            lower: Vec::new(),
            upper: Vec::new(),
        })
    }

    /// The index types of an opened parameter.
    pub(crate) fn index_domains(&self) -> &[Type] {
        assert_eq!(
            self.arity,
            self.index_domains.len(),
            "opened families have typed indices"
        );
        &self.index_domains
    }

    pub(crate) fn typed_index_domains(&self) -> Option<&[Type]> {
        (self.arity == self.index_domains.len()).then_some(&self.index_domains)
    }

    pub(crate) fn index_names(&self) -> &[crate::ccl::Name] {
        self.index_names.as_deref().unwrap_or_default()
    }

    pub(crate) fn with_index_domains(mut self: Rc<Self>, domains: Vec<Type>) -> Rc<Self> {
        debug_assert_eq!(self.arity, domains.len());
        Rc::get_mut(&mut self)
            .expect("the family has no references until its indices have domains")
            .index_domains = domains;
        self
    }

    pub(crate) fn with_index_names(
        mut self: Rc<Self>,
        names: impl IntoIterator<Item = crate::ccl::Name>,
    ) -> Rc<Self> {
        let names: Vec<_> = names.into_iter().collect();
        if !names.is_empty() {
            assert_eq!(self.arity, names.len(), "a named family names every index");
            Rc::get_mut(&mut self)
                .expect("the family has no references until its indices are named")
                .index_names = Some(names.into());
        }
        self
    }

    /// Rewrite the types held by this parameter without changing its identity.
    pub(crate) fn rewrite_type_payloads(
        &mut self,
        rewrite: &mut dyn crate::ccl::infer::solver::held::HeldRewriter,
    ) -> bool {
        use crate::ccl::infer::solver::held::HoldsSolverState;
        let mut changed = self.clause_except.rewrite_held(rewrite);
        for ty in self.index_domains.iter_mut().chain(&mut self.bound).chain(
            self.lower
                .iter_mut()
                .chain(&mut self.upper)
                .map(|(ty, _)| ty),
        ) {
            changed |= ty.rewrite_held(rewrite);
        }
        changed
    }

    /// This parameter with `except` as what its clause bound takes away.
    #[expect(
        clippy::mutable_key_type,
        reason = "a `Capability` reaches a `Type` only through its requirement's trait declaration, \
                  and a trait hashes and orders by its module path and name"
    )]
    pub fn with_clause_except(
        self: &Rc<TypeParam>,
        except: std::collections::BTreeSet<crate::ccl::capabilities::Capability>,
    ) -> Rc<TypeParam> {
        Rc::new(TypeParam {
            id: self.id,
            spelling: self.spelling.clone(),
            opened_at: self.opened_at,
            bound: self.bound.clone(),
            bound_at: self.bound_at,
            generalized: self.generalized,
            arity: self.arity,
            index_domains: self.index_domains.clone(),
            index_names: self.index_names.clone(),
            clause_except: except,
            bound_hole: self.bound_hole,
            anonymous: self.anonymous,
            lower: self.lower.clone(),
            upper: self.upper.clone(),
        })
    }

    /// `param`, an opened parameter no type holds yet, with `lower` and `upper` as the types its
    /// `requires` clause states below and above it.
    pub fn set_stated(
        param: &mut Rc<TypeParam>,
        lower: Vec<(Type, Option<chl_parser::ast::Span>)>,
        upper: Vec<(Type, Option<chl_parser::ast::Span>)>,
    ) {
        let param = Rc::get_mut(param)
            .expect("a parameter's stated bounds are set before any type holds it");
        param.lower = lower;
        param.upper = upper;
    }

    /// The level an opened parameter sits at.
    ///
    /// # Panics
    ///
    /// On a declared parameter: normalization replaces every declared occurrence inside
    /// the right-hand side that opens its `Poly`, so one reaching the solver was never
    /// opened.
    pub fn level(&self) -> crate::ccl::Level {
        // A generalized parameter is rigid and born after inference: no variable's level is below
        // it, so it sits at the outermost one.
        if self.generalized {
            return 0;
        }
        self.opened_at.unwrap_or_else(|| {
            panic!(
                "type parameter `{}` reached the solver as declared: no binding opened the \
                 `Poly` that declares it",
                self.spelling
            )
        })
    }
}

impl PartialEq for TypeParam {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}
impl Eq for TypeParam {}
impl PartialOrd for TypeParam {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for TypeParam {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.id.cmp(&other.id)
    }
}
impl std::hash::Hash for TypeParam {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.id.hash(state);
    }
}

/// Globally unique identity of a [`TypeParam`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TypeParamId(pub u32);

static TYPE_PARAM_COUNTER: AtomicU32 = AtomicU32::new(0);

/// The content of a [`Type::Poly`].
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct PolyType {
    /// The type parameters, in declaration order, each with its kind.
    pub params: Vec<PolyParam>,
    /// The `requires` clause.
    pub requires: Vec<Rc<TraitRequirement>>,
    /// Subtyping premises between types. A scoped premise uses family endpoints over
    /// the same index domains and holds pointwise.
    pub subtypes: Vec<SubtypeRequirement>,
    /// Scope of each pending check on a function result.
    pub result_barriers: Vec<ResultBarrier>,
    /// Kinding premises on types, including a family's values at every index.
    pub memberships: Vec<MembershipRequirement>,
    pub function_kinds: FunctionKindScheme,
    pub capability_scheme: crate::ccl::capabilities::CapabilityScheme,
    /// The type the parameters are quantified over.
    pub body: Type,
}

/// Quantified function kinds and their premises. A declaration has no solver
/// home; the bound and construction relations are checked at each use.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub struct FunctionKindScheme {
    pub parameters: Vec<Rc<FunKindVar>>,
    /// The types of local value binders read by the kinds' substitution frames.
    pub(crate) term_binders: Vec<(crate::ccl::Name, Type)>,
    pub bindings: Vec<TypeParameterBinding>,
    pub bounds: Vec<FunctionKindBound>,
    pub(crate) subtype_bounds: Vec<KindBoundFromSubtype>,
}

/// A kind incidence whose endpoints and frame come from a subtype premise.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct KindBoundFromSubtype {
    position: u32,
    premise: u32,
    lower: bool,
}

/// Function kind and witness placement of an inferred type parameter.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TypeParameterBinding {
    pub parameter: TypeParamId,
    pub kind: Rc<FunKindVar>,
    pub witness_scopes: Vec<crate::ccl::infer_var::WitnessScope>,
}

/// The private scope of the bounds on a result. The parameter names the result
/// of the check and has no private indices of its own.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ResultBarrier {
    pub parameter: TypeParamId,
    pub private: Rc<[crate::ccl::Name]>,
}

/// The kind at the far end of a polar relation, under the correspondence
/// into the kind at its near end.
#[derive(Debug, Clone)]
pub struct FunctionKindBound {
    pub owner: Rc<FunKindVar>,
    pub other: FunKind,
    pub lower: bool,
    pub frame: Subst,
    /// One-based position of the reciprocal upper incidence in replay order.
    pub(crate) reciprocal_at: Option<NonZeroU32>,
}
impl PartialEq for FunctionKindBound {
    fn eq(&self, other: &Self) -> bool {
        self.cmp_for_term(other).is_eq()
    }
}
impl Eq for FunctionKindBound {}
impl FunctionKindBound {
    pub(crate) fn identity_endpoints(&self) -> Option<(FunKindVarId, FunKindVarId)> {
        let FunKind::Var(other) = &self.other else {
            return None;
        };
        if !self.frame.is_id() {
            return None;
        }
        Some(if self.lower {
            (other.uid, self.owner.uid)
        } else {
            (self.owner.uid, other.uid)
        })
    }

    fn cmp_for_term(&self, other: &Self) -> std::cmp::Ordering {
        self.owner
            .uid
            .cmp(&other.owner.uid)
            .then_with(|| self.lower.cmp(&other.lower))
            .then_with(|| cmp_kind_premise_endpoint(&self.other, &other.other))
            .then_with(|| self.frame.cmp_for_scheme(&other.frame))
            .then_with(|| self.reciprocal_at.cmp(&other.reciprocal_at))
    }
}
impl std::hash::Hash for FunctionKindBound {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        // Frames distinguish equality; the endpoint identities are a hash key.
        self.owner.hash(state);
        self.other.hash(state);
        self.lower.hash(state);
        self.reciprocal_at.hash(state);
    }
}

/// A concrete native premise states a witness's range, not merely its identity.
fn cmp_kind_premise_endpoint(a: &FunKind, b: &FunKind) -> std::cmp::Ordering {
    cmp_fun_kind_for_term(a, b).then_with(|| {
        first_unequal(
            a.witnesses()
                .iter()
                .zip(b.witnesses())
                .map(|(a, b)| cmp_kind_for_term(&a.type_kind(), &b.type_kind())),
        )
    })
}

impl FunctionKindScheme {
    /// Store both incidences of an identity relation between local kinds once. Each
    /// incidence keeps its position among the other premises.
    pub(crate) fn compact_reciprocal_bounds(&mut self) {
        use std::collections::{HashMap, HashSet};

        debug_assert!(self.bounds.iter().all(|b| b.reciprocal_at.is_none()));
        if self.bounds.len() < 2 {
            return;
        }
        let identity = Subst::id();
        let declared: HashSet<_> = self.parameters.iter().map(|k| k.uid).collect();
        let mut lowers = HashMap::new();
        for (index, bound) in self.bounds.iter().enumerate() {
            if bound.lower
                && bound.frame == identity
                && let FunKind::Var(other) = &bound.other
                && declared.contains(&bound.owner.uid)
                && declared.contains(&other.uid)
            {
                lowers.insert((other.uid, bound.owner.uid), index);
            }
        }
        let mut reciprocals = Vec::new();
        for (index, bound) in self.bounds.iter().enumerate() {
            if !bound.lower
                && bound.frame == identity
                && let FunKind::Var(other) = &bound.other
                && let Some(position) = u32::try_from(index + 1).ok().and_then(NonZeroU32::new)
                && let Some(lower) = lowers.remove(&(bound.owner.uid, other.uid))
            {
                reciprocals.push((index, lower, position));
            }
        }
        for &(_, lower, position) in &reciprocals {
            self.bounds[lower].reciprocal_at = Some(position);
        }
        let mut removed = reciprocals
            .into_iter()
            .map(|(upper, _, _)| upper)
            .peekable();
        let mut index = 0;
        self.bounds.retain(|_| {
            let keep = removed.next_if_eq(&index).is_none();
            index += 1;
            keep
        });
    }

    pub(crate) fn expand_reciprocal_bounds(&mut self) {
        if self.bounds.iter().any(|b| b.reciprocal_at.is_some()) {
            self.bounds = Self::bound_incidences(std::mem::take(&mut self.bounds)).collect();
        }
    }

    fn bound_incidences(bounds: Vec<FunctionKindBound>) -> impl Iterator<Item = FunctionKindBound> {
        let reciprocal = Self::reciprocal_incidences(&bounds, true);
        kind_bounds_in_order(
            bounds.into_iter().map(|mut bound| {
                bound.reciprocal_at = None;
                bound
            }),
            reciprocal,
        )
    }

    fn reciprocal_incidences(
        bounds: &[FunctionKindBound],
        expand: bool,
    ) -> impl Iterator<Item = (usize, FunctionKindBound)> + use<> {
        let mut reciprocal = Vec::new();
        if expand {
            for bound in bounds {
                if let Some(position) = bound.reciprocal_at {
                    let FunKind::Var(other) = &bound.other else {
                        unreachable!("a reciprocal kind bound relates two variables");
                    };
                    reciprocal.push((position, Rc::clone(other), Rc::clone(&bound.owner)));
                }
            }
            reciprocal.sort_unstable_by_key(|(position, _, _)| *position);
        }
        reciprocal.into_iter().map(|(position, owner, other)| {
            (
                position.get() as usize,
                FunctionKindBound {
                    owner,
                    other: FunKind::Var(other),
                    lower: false,
                    frame: Subst::id(),
                    reciprocal_at: None,
                },
            )
        })
    }

    fn cmp_for_term(&self, other: &Self) -> std::cmp::Ordering {
        use crate::ccl::infer_var::WitnessScope;
        fn scope(a: &WitnessScope, b: &WitnessScope) -> std::cmp::Ordering {
            use std::cmp::Ordering;
            match (a, b) {
                (WitnessScope::Kind(a), WitnessScope::Kind(b)) => a.uid.cmp(&b.uid),
                (WitnessScope::Binders(a), WitnessScope::Binders(b)) => a.cmp(b),
                (WitnessScope::Kind(_), WitnessScope::Binders(_)) => Ordering::Less,
                (WitnessScope::Binders(_), WitnessScope::Kind(_)) => Ordering::Greater,
            }
        }
        self.parameters
            .iter()
            .map(|k| k.uid)
            .cmp(other.parameters.iter().map(|k| k.uid))
            .then_with(|| self.term_binders.len().cmp(&other.term_binders.len()))
            .then_with(|| {
                first_unequal(
                    self.term_binders.iter().zip(&other.term_binders).map(
                        |((an, at), (bn, bt))| an.cmp(bn).then_with(|| cmp_type_for_term(at, bt)),
                    ),
                )
            })
            .then_with(|| self.bindings.len().cmp(&other.bindings.len()))
            .then_with(|| {
                first_unequal(self.bindings.iter().zip(&other.bindings).map(|(a, b)| {
                    a.parameter
                        .cmp(&b.parameter)
                        .then_with(|| a.kind.uid.cmp(&b.kind.uid))
                        .then_with(|| a.witness_scopes.len().cmp(&b.witness_scopes.len()))
                        .then_with(|| {
                            first_unequal(
                                a.witness_scopes
                                    .iter()
                                    .zip(&b.witness_scopes)
                                    .map(|(a, b)| scope(a, b)),
                            )
                        })
                }))
            })
            .then_with(|| self.bounds.len().cmp(&other.bounds.len()))
            .then_with(|| {
                first_unequal(
                    self.bounds
                        .iter()
                        .zip(&other.bounds)
                        .map(|(a, b)| a.cmp_for_term(b)),
                )
            })
            .then_with(|| self.subtype_bounds.cmp(&other.subtype_bounds))
    }

    /// Install the relations of one already instantiated scheme.
    pub(crate) fn emit(self, solver: &mut Solver) {
        assert!(
            self.parameters.is_empty()
                && self.term_binders.is_empty()
                && self.bindings.is_empty()
                && self.subtype_bounds.is_empty()
        );
        for bound in Self::bound_incidences(self.bounds) {
            bound
                .owner
                .record_under(solver, bound.other, bound.lower, bound.frame);
        }
    }

    pub fn is_empty(&self) -> bool {
        self.parameters.is_empty()
            && self.term_binders.is_empty()
            && self.bindings.is_empty()
            && self.bounds.is_empty()
            && self.subtype_bounds.is_empty()
    }
    pub fn types(&self) -> impl Iterator<Item = &Type> {
        self.term_binders
            .iter()
            .map(|(_, ty)| ty)
            .chain(self.bound_types())
    }

    pub(crate) fn bound_types(&self) -> impl Iterator<Item = &Type> {
        self.bounds.iter().flat_map(|b| {
            b.other
                .witnesses()
                .iter()
                .flat_map(Witness::types)
                .chain(b.frame.witness_types())
        })
    }
    pub fn types_mut(&mut self) -> impl Iterator<Item = &mut Type> {
        self.term_binders
            .iter_mut()
            .map(|(_, ty)| ty)
            .chain(self.bounds.iter_mut().flat_map(|b| {
                b.other
                    .witnesses_mut()
                    .iter_mut()
                    .flat_map(Witness::types_mut)
                    .chain(b.frame.witness_types_mut())
            }))
    }
    fn map_types_in_place(&mut self, mut f: impl FnMut(&Type) -> Type) {
        for ty in self.types_mut() {
            *ty = f(ty);
        }
        for bound in &mut self.bounds {
            bound.frame.for_each_term_type_mut(&mut |ty| *ty = f(ty));
        }
    }
}

fn kind_bounds_in_order<T>(
    mut stored: impl Iterator<Item = T>,
    positioned: impl Iterator<Item = (usize, T)>,
) -> impl Iterator<Item = T> {
    let mut positioned = positioned.peekable();
    (1..).map_while(move |position| {
        if let Some((_, bound)) = positioned.next_if(|(at, _)| *at == position) {
            return Some(bound);
        }
        let bound = stored.next();
        debug_assert!(bound.is_some() || positioned.peek().is_none());
        bound
    })
}

/// A type's membership in a kind, under typed value binders.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct MembershipRequirement {
    pub ty: Type,
    pub kind: TypeKind,
    pub binders: Vec<(crate::ccl::Name, Type)>,
}

impl MembershipRequirement {
    pub fn map_types(&self, mut f: impl FnMut(&Type) -> Type) -> Self {
        Self {
            ty: f(&self.ty),
            kind: self.kind.map_children(&mut f),
            binders: self
                .binders
                .iter()
                .map(|(n, t)| (n.clone(), f(t)))
                .collect(),
        }
    }

    pub fn types(&self) -> impl Iterator<Item = &Type> {
        std::iter::once(&self.ty)
            .chain(self.kind.children())
            .chain(self.binders.iter().map(|(_, t)| t))
    }

    pub fn types_mut(&mut self) -> impl Iterator<Item = &mut Type> {
        std::iter::once(&mut self.ty)
            .chain(self.kind.children_mut())
            .chain(self.binders.iter_mut().map(|(_, t)| t))
    }

    pub(crate) fn with_binders_named(
        &self,
        vars: &mut dyn Vars,
        names: &[crate::ccl::Name],
    ) -> Self {
        let (binders, terms) = rename_index_binders(vars, &self.binders, names);
        let source: Vec<_> = self.binders.iter().map(|(n, _)| n.clone()).collect();
        let mut r =
            self.map_types(|ty| crate::ccl::subst::discharge_binders(vars, &source, ty, &terms));
        r.binders = binders;
        r
    }
}

fn rename_index_binders(
    vars: &mut dyn Vars,
    binders: &[(crate::ccl::Name, Type)],
    names: &[crate::ccl::Name],
) -> (Vec<(crate::ccl::Name, Type)>, Vec<Rc<HeldTerm>>) {
    assert_eq!(names.len(), binders.len(), "one name per binder");
    let mut source = Vec::with_capacity(names.len());
    let mut terms = Vec::with_capacity(names.len());
    let binders = binders
        .iter()
        .zip(names)
        .map(|((old, ty), name)| {
            let domain = crate::ccl::subst::discharge_binders(vars, &source, ty, &terms);
            source.push(old.clone());
            terms.push(HeldTerm::new(
                crate::ccl::Expr::var(name.clone()).with_ty(domain.clone()),
            ));
            (name.clone(), domain)
        })
        .collect();
    (binders, terms)
}

/// A scoped relation of a polymorphic type. A defining equality gives the
/// exact value of a generated family at its declared indices.
#[derive(Debug, Clone)]
pub struct SubtypeRequirement {
    pub lower: Type,
    pub upper: Type,
    pub(crate) context: Option<Box<SubtypeContext>>,
    pub(crate) defines_family: bool,
    pub origins: (
        Option<crate::ccl::infer_var::Origin>,
        Option<crate::ccl::infer_var::Origin>,
    ),
}

/// The ambient scope of a comparison and the maps from its two endpoints.
#[derive(Debug, Clone)]
pub(crate) struct SubtypeContext {
    pub lexical: Vec<TypeLetExit>,
    pub binders: Vec<(crate::ccl::Name, Type)>,
    pub lower: Subst,
    pub upper: Subst,
    pub guard: Option<Type>,
}

impl SubtypeContext {
    fn types(&self) -> impl Iterator<Item = &Type> {
        self.binders
            .iter()
            .map(|(_, ty)| ty)
            .chain(&self.guard)
            .chain(self.lower.witness_types())
            .chain(self.upper.witness_types())
    }

    fn types_mut(&mut self) -> impl Iterator<Item = &mut Type> {
        self.binders
            .iter_mut()
            .map(|(_, ty)| ty)
            .chain(&mut self.guard)
            .chain(self.lower.witness_types_mut())
            .chain(self.upper.witness_types_mut())
    }

    fn cmp_for_term(&self, other: &Self) -> std::cmp::Ordering {
        self.binders
            .len()
            .cmp(&other.binders.len())
            .then_with(|| {
                first_unequal(
                    self.binders
                        .iter()
                        .zip(&other.binders)
                        .map(|((an, at), (bn, bt))| {
                            an.cmp(bn).then_with(|| cmp_type_for_term(at, bt))
                        }),
                )
            })
            .then_with(|| self.lexical.len().cmp(&other.lexical.len()))
            .then_with(|| {
                first_unequal(
                    self.lexical
                        .iter()
                        .zip(&other.lexical)
                        .map(|((an, a), (bn, b))| {
                            an.cmp(bn).then_with(|| cmp_term_modulo_ty_slots(a, b))
                        }),
                )
            })
            .then_with(|| cmp_type_lists_for_term(self.guard.as_slice(), other.guard.as_slice()))
            .then_with(|| self.lower.cmp_for_scheme(&other.lower))
            .then_with(|| self.upper.cmp_for_scheme(&other.upper))
    }
}

impl SubtypeRequirement {
    /// An element of this collection requires its declared key type to
    /// satisfy the same domain comparison.
    pub(crate) fn key_type_for<'a>(&self, app: &'a FamilyApp) -> Option<&'a Type> {
        let (collection, key) = app.lookup_arguments()?;
        matches!(&self.upper, Type::CollectionProjection(keys)
            if keys.part == CollectionPart::Keys
            && cmp_typed_scheme_terms(&keys.term, collection).is_eq()
            && self.pointwise_binders().is_some())
        .then_some(&key.ty)
    }

    pub(crate) fn is_key_of(&self, app: &FamilyApp) -> bool {
        self.key_type_for(app)
            .is_some_and(|ty| cmp_type_for_term(&self.lower, ty).is_eq())
    }

    pub(crate) fn reads_function_argument(&self) -> bool {
        self.context.is_none()
            && matches!(&self.lower, Type::FamilyApp(app) if app.lookup_arguments().is_some())
            && crate::ccl::subst::references_enclosing_function(&self.lower)
    }

    pub fn new(lower: Type, upper: Type) -> Self {
        Self {
            lower,
            upper,
            context: None,
            defines_family: false,
            origins: (None, None),
        }
    }

    /// The unguarded, unframed comparisons that can hold pointwise.
    pub(crate) fn pointwise_binders(&self) -> Option<&[(crate::ccl::Name, Type)]> {
        if self.defines_family {
            return None;
        }
        match self.context.as_deref() {
            None => Some(&[]),
            Some(context)
                if context.guard.is_none()
                    && context.lexical.is_empty()
                    && context.lower.is_id()
                    && context.upper.is_id() =>
            {
                Some(&context.binders)
            }
            Some(_) => None,
        }
    }

    pub(crate) fn under_binders(mut self, binders: Vec<(crate::ccl::Name, Type)>) -> Self {
        self.context = Some(Box::new(SubtypeContext {
            binders,
            lexical: Vec::new(),
            guard: None,
            lower: Subst::id(),
            upper: Subst::id(),
        }));
        self
    }

    /// The source form `forall (k: K) V(k) <: U` names distinct indices
    /// and leaves the upper bound independent of them.
    pub(crate) fn family_bound_binders(&self) -> Option<&[(crate::ccl::Name, Type)]> {
        let binders = self.pointwise_binders()?;
        let Type::FamilyApp(app) = &self.lower else {
            return None;
        };
        if app.lookup_arguments().is_some()
            || app.param.spelling.contains("::")
            || binders
                .iter()
                .any(|(n, _)| ccl_utils::is_free_in_type(n, &self.upper))
        {
            return None;
        }
        let mut seen = std::collections::HashSet::new();
        for arg in &app.args {
            let TypedExprNode::Var(name) = &arg.term.node else {
                return None;
            };
            if !seen.insert(name) || !binders.iter().any(|(n, _)| n == name) {
                return None;
            }
        }
        Some(binders)
    }

    /// Rename the existing occurrences together, retaining the source of each argument.
    pub(crate) fn with_binders_named(&self, names: &[crate::ccl::Name]) -> Self {
        let scope = self.pointwise_binders().expect("a pointwise comparison");
        assert_eq!(scope.len(), names.len());
        let renames = scope
            .iter()
            .zip(names)
            .map(|((old, _), name)| (old.clone(), name.clone()))
            .collect();
        let mut out = self.clone();
        for ty in out.types_mut() {
            crate::ccl::scope::rename_names_in_type(ty, &renames, crate::ccl::Ids::Kept);
        }
        for ((name, _), to) in out.context.as_mut().unwrap().binders.iter_mut().zip(names) {
            *name = to.clone();
        }
        out
    }

    pub(crate) fn defined_parameter(&self) -> Option<(&TypeParam, &[FamilyArg])> {
        self.defines_family.then(|| {
            self.lower
                .applied_parameter()
                .expect("a defining equality names a parameter at its indices")
        })
    }

    pub fn at(
        mut self,
        origins: (
            Option<crate::ccl::infer_var::Origin>,
            Option<crate::ccl::infer_var::Origin>,
        ),
    ) -> Self {
        self.origins = origins;
        self
    }

    pub(crate) fn types(&self) -> impl Iterator<Item = &Type> {
        [&self.lower, &self.upper]
            .into_iter()
            .chain(self.context.iter().flat_map(|c| c.types()))
    }

    pub(crate) fn types_mut(&mut self) -> impl Iterator<Item = &mut Type> {
        [&mut self.lower, &mut self.upper]
            .into_iter()
            .chain(self.context.iter_mut().flat_map(|c| c.types_mut()))
    }

    pub fn map_types(&self, mut f: impl FnMut(&Type) -> Type) -> Self {
        let mut out = self.clone();
        out.map_types_in_place(|ty| *ty = f(ty));
        out
    }

    pub(crate) fn map_types_in_place(&mut self, mut f: impl FnMut(&mut Type)) {
        for ty in self.types_mut() {
            f(ty);
        }
        if let Some(context) = &mut self.context {
            context.lower.for_each_term_type_mut(&mut f);
            context.upper.for_each_term_type_mut(&mut f);
            use crate::ccl::Duplicate;
            for (_, definition) in &mut context.lexical {
                fn map(term: &mut TypedExpr, f: &mut impl FnMut(&mut Type)) {
                    term.walk_type_slots_mut(&mut *f);
                    term.walk_children_mut(|child| map(child, f));
                }
                let mut term = definition.term().clone_preserving_ids();
                map(&mut term, &mut f);
                *definition = HeldTerm::derived(term, definition);
            }
        }
    }

    fn cmp_context(&self, other: &Self) -> std::cmp::Ordering {
        match (&self.context, &other.context) {
            (Some(a), Some(b)) => a.cmp_for_term(b),
            (None, None) => std::cmp::Ordering::Equal,
            (None, Some(_)) => std::cmp::Ordering::Less,
            (Some(_), None) => std::cmp::Ordering::Greater,
        }
    }
}

impl PartialEq for SubtypeRequirement {
    fn eq(&self, other: &Self) -> bool {
        self.lower == other.lower
            && self.upper == other.upper
            && self.defines_family == other.defines_family
            && self.cmp_context(other).is_eq()
    }
}
impl Eq for SubtypeRequirement {}
impl std::hash::Hash for SubtypeRequirement {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.lower.hash(state);
        self.upper.hash(state);
        self.defines_family.hash(state);
        self.context.is_some().hash(state);
    }
}

/// A primitive operator's refinement of a trait's associated result.
#[derive(Debug, Clone)]
pub struct OutputRefinement {
    pub assoc: crate::ccl::infer::solver::traits::Assoc,
    pub template: RefinementTemplate,
    pub operands: Vec<Rc<HeldTerm>>,
}

impl OutputRefinement {
    /// Apply the primitive result predicate to the instance's associated type.
    pub(crate) fn refine(&self, solver: &mut Solver, result: Type) -> Type {
        let operands: Vec<_> = self.operands.iter().map(|term| term.term()).collect();
        self.template.refine(solver, result, &operands)
    }

    pub(crate) fn under(&self, vars: &mut dyn Vars, subst: &Subst) -> Self {
        if subst.is_id() {
            return self.clone();
        }
        let operands = self
            .operands
            .iter()
            .map(|term| HeldTerm::derived(subst.apply_expr_in(vars, term), term))
            .collect();
        Self {
            operands,
            ..self.clone()
        }
    }
}

impl PartialEq for OutputRefinement {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}
impl Eq for OutputRefinement {}
impl PartialOrd for OutputRefinement {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(Ord::cmp(self, other))
    }
}
impl Ord for OutputRefinement {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.assoc
            .cmp(&other.assoc)
            .then_with(|| self.template.cmp(&other.template))
            .then_with(|| self.operands.len().cmp(&other.operands.len()))
            .then_with(|| {
                first_unequal(
                    self.operands
                        .iter()
                        .zip(&other.operands)
                        .map(|(a, b)| cmp_term_modulo_ty_slots(a, b)),
                )
            })
    }
}
impl std::hash::Hash for OutputRefinement {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.assoc.hash(state);
        self.template.hash(state);
        self.operands.len().hash(state);
        for term in &self.operands {
            hash_term_modulo_ty_slots(term, state);
        }
    }
}

/// A trait requirement: `Addable(A, B)` in a `requires` clause, with the types its
/// associated types stand for (`docs/chl-spec.md`, "Trait requirements").
///
/// One type serves every reading of a requirement. In a lowered [`PolyType`] its
/// operands are base types, declared type parameters, and products against a type
/// parameter, a requirement between products of one shape already read componentwise
/// (`src/ccl/design/type-parameters.md`, "Lowering requirements"). Opened and normalized,
/// it is an **assumption**: a row of
/// the candidate set of each obligation minted while the definition it annotates is
/// emitted (`src/ccl/design/type-parameters.md`, "Obligations under assumptions"), and
/// freshened at a use, an obligation that use must satisfy.
///
/// Equality and hashing leave out [`at`](Self::at): where a requirement was written
/// does not make it a different requirement.
#[derive(Debug, Clone)]
pub struct TraitRequirement {
    pub trait_: crate::ccl::infer::solver::traits::Trait,
    /// One per operand position.
    pub args: Vec<Type>,
    /// The values supplied to a term-parameterized trait, such as `x` in `Read(x)`.
    pub terms: Vec<crate::ccl::Name>,
    /// Each of the trait's associated effect types, by the trait's parameter for it, with the
    /// parameter standing for it at this requirement, `s::Writes` under `requires s:
    /// Sink(T)` (`docs/chl-spec.md`, "Effects in traits"). Equality and hashing leave it
    /// out: it follows from where the requirement is written.
    pub effect_assoc: Vec<(TypeParamId, crate::ccl::capabilities::ClauseParam)>,
    /// The associated types the clause names. One it leaves unnamed is absent, and
    /// leaves that position open.
    pub assoc: Vec<(crate::ccl::infer::solver::traits::Assoc, Type)>,
    /// The result refinement installed when the selected instance supplies the primitive.
    pub output_refinement: Option<OutputRefinement>,
    /// The values a `forall` around the requirement binds, each with the type it ranges over:
    /// `k: K` in `forall (k: K) Iterable(V(k))`. The operands and associated types read them,
    /// and the requirement holds at every value of them (`docs/chl-spec.md`, "Family
    /// parameters"). Empty for a requirement no `forall` quantifies.
    pub binders: Vec<(crate::ccl::Name, Type)>,
    /// The declaration or expression that required the trait, for a diagnostic at a use.
    pub at: Option<crate::ccl::infer_var::Origin>,
    /// The original inferred trait obligation, for matching diagnostics after replay.
    /// A written requirement receives its own identity when it becomes an obligation.
    pub(crate) obligation_source: Option<crate::ccl::infer::solver::traits::TraitObligationId>,
}

impl PartialEq for TraitRequirement {
    fn eq(&self, other: &Self) -> bool {
        self.binders == other.binders && self.judgment() == other.judgment()
    }
}
impl Eq for TraitRequirement {}
impl std::hash::Hash for TraitRequirement {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.judgment().hash(state);
        self.binders.hash(state);
    }
}

type TraitJudgment<'a> = (
    &'a crate::ccl::infer::solver::traits::Trait,
    &'a [Type],
    &'a [crate::ccl::Name],
    &'a [(crate::ccl::infer::solver::traits::Assoc, Type)],
    Option<&'a OutputRefinement>,
);

impl TraitRequirement {
    /// The trait judgment made under the requirement's value binders.
    pub(crate) fn judgment(&self) -> TraitJudgment<'_> {
        (
            &self.trait_,
            &self.args,
            &self.terms,
            &self.assoc,
            self.output_refinement.as_ref(),
        )
    }

    pub(crate) fn types(&self) -> impl Iterator<Item = &Type> {
        self.args
            .iter()
            .chain(self.assoc.iter().map(|(_, ty)| ty))
            .chain(self.binders.iter().map(|(_, ty)| ty))
    }

    fn types_mut(&mut self) -> impl Iterator<Item = &mut Type> {
        self.args
            .iter_mut()
            .chain(self.assoc.iter_mut().map(|(_, ty)| ty))
            .chain(self.binders.iter_mut().map(|(_, ty)| ty))
    }

    pub(crate) fn reads_function_argument(&self) -> bool {
        self.types()
            .any(crate::ccl::subst::references_enclosing_function)
    }

    /// The span of a source-level requirement during lowering.
    pub(crate) fn written_at(&self) -> Option<chl_parser::ast::Span> {
        match self.at {
            Some(crate::ccl::infer_var::Origin::Written(span)) => Some(span),
            _ => None,
        }
    }

    /// This requirement with `f` applied to each operand, associated type and binder's type.
    pub fn map_types(&self, mut f: impl FnMut(&Type) -> Type) -> TraitRequirement {
        TraitRequirement {
            trait_: self.trait_.clone(),
            args: self.args.iter().map(&mut f).collect(),
            terms: self.terms.clone(),
            effect_assoc: self
                .effect_assoc
                .iter()
                .map(|(id, member)| {
                    (
                        *id,
                        crate::ccl::infer::solver::held::map_type_payloads(member, &mut f),
                    )
                })
                .collect(),
            assoc: self.assoc.iter().map(|(n, t)| (n.clone(), f(t))).collect(),
            binders: self
                .binders
                .iter()
                .map(|(n, t)| (n.clone(), f(t)))
                .collect(),
            output_refinement: self
                .output_refinement
                .as_ref()
                .map(|r| crate::ccl::infer::solver::held::map_type_payloads(r, &mut f)),
            at: self.at,
            obligation_source: self.obligation_source,
        }
    }

    /// This requirement with each inference variable read through `read`. Variables
    /// without a reading stay in the requirement.
    pub(crate) fn read_inferred_types(
        &self,
        mut read: impl FnMut(&Rc<InferVar>) -> Option<Type>,
    ) -> TraitRequirement {
        self.map_types(|ty| ty.read_inferred_types(&mut read))
    }

    /// This requirement with each term argument and each binder through `name`: the names it
    /// reads and the ones it binds.
    pub fn map_names(&self, mut name: impl FnMut(&crate::ccl::Name) -> crate::ccl::Name) -> Self {
        TraitRequirement {
            terms: self.terms.iter().map(&mut name).collect(),
            binders: self
                .binders
                .iter()
                .map(|(n, t)| (name(n), t.clone()))
                .collect(),
            ..self.clone()
        }
    }

    /// This requirement with its binders renamed to `names`, one each: a use proves a
    /// quantified requirement at binders of its own, which nothing else reads.
    pub fn with_binders_named(
        &self,
        vars: &mut dyn Vars,
        names: &[crate::ccl::Name],
    ) -> TraitRequirement {
        let (binders, terms) = rename_index_binders(vars, &self.binders, names);
        let renamed = self
            .terms
            .iter()
            .map(|n| {
                self.binders
                    .iter()
                    .position(|(bound, _)| bound == n)
                    .map_or_else(|| n.clone(), |i| names[i].clone())
            })
            .collect();
        TraitRequirement {
            binders,
            terms: renamed,
            ..self.discharged(vars, &terms)
        }
    }

    /// This requirement at the terms `terms`, one per binder, which it no longer binds: an
    /// application `V(t)` reaching an obligation reads the assumption
    /// `forall (k: K) Iterable(V(k))` at `t` ([`crate::ccl::subst::discharge_binders`]).
    pub fn discharged(&self, vars: &mut dyn Vars, terms: &[Rc<HeldTerm>]) -> TraitRequirement {
        debug_assert_eq!(self.binders.len(), terms.len(), "one term per binder");
        let names: Vec<crate::ccl::Name> = self.binders.iter().map(|(n, _)| n.clone()).collect();
        let mut at = |t: &Type| crate::ccl::subst::discharge_binders(vars, &names, t, terms);
        TraitRequirement {
            trait_: self.trait_.clone(),
            args: self.args.iter().map(&mut at).collect(),
            terms: self.terms.clone(),
            effect_assoc: self.effect_assoc.clone(),
            assoc: self.assoc.iter().map(|(n, t)| (n.clone(), at(t))).collect(),
            binders: Vec::new(),
            output_refinement: self.output_refinement.as_ref().map(|r| {
                r.under(
                    vars,
                    &crate::ccl::subst::binder_arguments(names.iter().zip(terms))
                        .copying(crate::ccl::Ids::Fresh),
                )
            }),
            at: self.at,
            obligation_source: self.obligation_source,
        }
    }

    /// Read the binders determined by the family application at operand `pos`, retaining
    /// those another operand must determine. Repeated arguments must agree, including terms
    /// fixed by an earlier operand. Associated types are deposited only after no binder remains.
    pub fn at_application(
        &self,
        solver: &mut Solver,
        path: &[u8],
        contribution: &FamilyApp,
    ) -> Option<TraitRequirement> {
        let (pos, args) = path.split_first()?;
        let mut operand = self.args.get(*pos as usize)?;
        for index in args {
            let Type::Nominal(_, components) = operand.peel_refinements() else {
                return None;
            };
            operand = components.get(*index as usize)?;
        }
        let Type::FamilyApp(stated) = operand.peel_refinements() else {
            return None;
        };
        let mut terms = vec![None; self.binders.len()];
        match_family_indices(&self.binders, &mut terms, stated, contribution)?;
        if stated.lookup_arguments().is_none() {
            for (arg, declared) in stated.args.iter().zip(stated.param.index_domains()) {
                let TypedExprNode::Var(n) = &arg.term.node else {
                    continue;
                };
                let Some(i) = self.binders.iter().position(|(b, _)| b == n) else {
                    continue;
                };
                let domain = &self.binders[i].1;
                if cmp_type_for_term(domain, declared).is_ne() {
                    crate::ccl::infer::solver::constrain::check_index_domain(
                        solver,
                        terms[i].as_deref()?,
                        domain,
                        &crate::ccl::infer::solver::smt::NoScope,
                    )?;
                }
            }
        }
        let (names, args): (Vec<_>, Vec<_>) = self
            .binders
            .iter()
            .zip(&terms)
            .filter_map(|((n, _), t)| t.as_ref().map(|t| (n.clone(), Rc::clone(t))))
            .unzip();
        let mut at = |t: &Type| crate::ccl::subst::discharge_binders(solver, &names, t, &args);
        Some(TraitRequirement {
            binders: self
                .binders
                .iter()
                .zip(&terms)
                .filter(|(_, t)| t.is_none())
                .map(|((n, t), _)| (n.clone(), at(t)))
                .collect(),
            args: self.args.iter().map(&mut at).collect(),
            terms: self.terms.clone(),
            effect_assoc: self.effect_assoc.clone(),
            assoc: self.assoc.iter().map(|(n, t)| (n.clone(), at(t))).collect(),
            trait_: self.trait_.clone(),
            output_refinement: self.output_refinement.as_ref().map(|r| {
                r.under(
                    solver,
                    &crate::ccl::subst::binder_arguments(names.iter().zip(&args))
                        .copying(crate::ccl::Ids::Fresh),
                )
            }),
            at: self.at,
            obligation_source: self.obligation_source,
        })
    }

    /// The type this requirement associates with `name`, if it names one.
    pub fn assoc_ty(&self, name: &crate::ccl::infer::solver::traits::Assoc) -> Option<&Type> {
        self.assoc.iter().find(|(n, _)| n == name).map(|(_, t)| t)
    }

    /// Whether an operand names one of the type parameters `params`, at its root or inside a
    /// nominal type, as `Describe(Two(T))` names `T`.
    pub fn mentions_any(&self, params: &[TypeParamId]) -> bool {
        self.args
            .iter()
            .any(|t| params_at_or_below(t).any(|p| params.contains(&p)))
    }

    /// Whether an operand names a type parameter other than `params`, at its root or inside a
    /// nominal type.
    pub fn mentions_other_than(&self, params: &[TypeParamId]) -> bool {
        self.args
            .iter()
            .any(|t| params_at_or_below(t).any(|p| !params.contains(&p)))
    }
}

/// The member parameter a requirement's associated type `ty` stands for: a type parameter, or a
/// member family applied to a quantified requirement's binders.
fn member_param(ty: &Type) -> Option<&Rc<TypeParam>> {
    match ty {
        Type::Param(p) => Some(p),
        Type::FamilyApp(app) => Some(&app.param),
        _ => None,
    }
}

/// The type parameters `ty` is, or a nominal type in it is applied to, through any depth of
/// nominal types. A family parameter's application is an occurrence of it.
fn params_at_or_below(ty: &Type) -> impl Iterator<Item = TypeParamId> {
    fn go(ty: &Type, out: &mut Vec<TypeParamId>) {
        match ty {
            Type::Param(p) => out.push(p.id),
            Type::FamilyApp(app) => out.push(app.param.id),
            Type::Nominal(_, args) => args.iter().for_each(|a| go(a, out)),
            _ => {}
        }
    }
    let mut out = Vec::new();
    go(ty, &mut out);
    out.into_iter()
}

impl PolyType {
    fn body_orderings(&self) -> impl Iterator<Item = &crate::ccl::capabilities::Requirement> {
        let set = match &self.body {
            Type::Fun { capabilities, .. } => capabilities.stated_set(),
            _ => None,
        };
        set.into_iter()
            .flat_map(|set| &set.requires)
            .filter(|requirement| requirement.ordering().is_some_and(|order| order.quantified))
    }

    /// A canonical ordering proof can be declared in the function clause itself.
    pub(crate) fn ordering_declarations(&self) -> Vec<&crate::ccl::capabilities::Requirement> {
        let id = |r: &crate::ccl::capabilities::Requirement| {
            r.ordering().expect("an ordering declaration").id
        };
        let mut declarations = std::collections::BTreeMap::new();
        for r in self
            .capability_scheme
            .orderings
            .iter()
            .chain(self.body_orderings())
        {
            declarations.entry(id(r)).or_insert(r);
        }
        declarations.into_values().collect()
    }

    pub(crate) fn inline_ordering_declarations(&mut self) {
        let inline: std::collections::HashSet<_> = self
            .capability_scheme
            .orderings
            .iter()
            .filter_map(|declaration| {
                let order = declaration.ordering()?;
                if order.iter.is_some()
                    || !order.assumptions.is_empty()
                    || !order
                        .capabilities
                        .known_set()
                        .is_some_and(|set| set.vars.is_empty())
                {
                    return None;
                }
                let mut views = self
                    .body_orderings()
                    .filter_map(|view| view.ordering().filter(|view| view.id == order.id));
                let view = views.next()?;
                (views.next().is_none()
                    && view.iter.is_none()
                    && view.assumptions.is_empty()
                    && alpha_eq(&view.positions, &order.positions)
                    && cmp_capabilities_for_term(&view.capabilities, &order.capabilities).is_eq())
                .then_some(order.id)
            })
            .collect();
        self.capability_scheme
            .orderings
            .retain(|r| !inline.contains(&r.ordering().expect("an ordering declaration").id));
    }

    pub(crate) fn subtype_kinds(
        &self,
        premise: usize,
    ) -> Option<(&Rc<FunKindVar>, &Rc<FunKindVar>)> {
        if self.subtypes[premise]
            .context
            .as_ref()
            .is_some_and(|context| !context.lower.is_id() || !context.upper.is_id())
        {
            return None;
        }
        self.subtype_endpoint_kinds(premise)
    }

    pub(crate) fn subtype_endpoint_kinds(
        &self,
        premise: usize,
    ) -> Option<(&Rc<FunKindVar>, &Rc<FunKindVar>)> {
        let relation = &self.subtypes[premise];
        if relation.defines_family || relation.context.as_ref().is_some_and(|c| c.guard.is_some()) {
            return None;
        }
        let lower = self.declared_endpoint_kind(&relation.lower)?;
        let upper = self.declared_endpoint_kind(&relation.upper)?;
        (lower.is_quantified() && upper.is_quantified()).then_some((lower, upper))
    }

    /// When the owner is in its own frame, the other endpoint can supply the
    /// entire kind incidence. Compaction checks this spelling against the
    /// recorded frame before using it at replay.
    fn subtype_kind_frame(&self, premise: usize, lower: bool) -> Option<Cow<'_, Subst>> {
        let Some(context) = &self.subtypes[premise].context else {
            return Some(Cow::Owned(Subst::id()));
        };
        let (owner, other) = if lower {
            (&context.upper, &context.lower)
        } else {
            (&context.lower, &context.upper)
        };
        owner.is_id().then_some(Cow::Borrowed(other))
    }

    fn declared_endpoint_kind<'a>(&'a self, ty: &'a Type) -> Option<&'a Rc<FunKindVar>> {
        let parameter = match ty {
            Type::Param(parameter) => parameter,
            Type::FamilyApp(app) => &app.param,
            Type::Fun {
                fun_kind: FunKind::Var(kind),
                ..
            } => return Some(kind),
            _ => return None,
        };
        self.function_kinds
            .bindings
            .iter()
            .find(|binding| binding.parameter == parameter.id)
            .map(|binding| &binding.kind)
    }

    /// Store the position of a kind incidence expressed by a retained subtype premise.
    fn compact_subtype_kind_bounds(&mut self) {
        use std::collections::HashMap;

        let kinds = &self.function_kinds;
        debug_assert!(kinds.subtype_bounds.is_empty());
        debug_assert!(kinds.bounds.iter().all(|b| b.reciprocal_at.is_none()));
        if kinds.bounds.is_empty() || self.subtypes.is_empty() {
            return;
        }
        let mut premises = HashMap::<_, Vec<_>>::new();
        for (index, _) in self.subtypes.iter().enumerate() {
            if let Some((lower, upper)) = self.subtype_endpoint_kinds(index)
                && let Ok(index) = u32::try_from(index)
            {
                premises
                    .entry((lower.uid, upper.uid))
                    .or_default()
                    .push(index);
            }
        }
        let supplied: Vec<_> = kinds
            .bounds
            .iter()
            .enumerate()
            .filter_map(|(index, bound)| {
                let FunKind::Var(other) = &bound.other else {
                    return None;
                };
                let endpoints = if bound.lower {
                    (other.uid, bound.owner.uid)
                } else {
                    (bound.owner.uid, other.uid)
                };
                let &premise = premises.get(&endpoints)?.iter().find(|&&premise| {
                    self.subtype_kind_frame(premise as usize, bound.lower)
                        .is_some_and(|frame| frame.cmp_for_scheme(&bound.frame).is_eq())
                })?;
                let position = u32::try_from(index + 1).ok()?;
                Some(KindBoundFromSubtype {
                    position,
                    premise,
                    lower: bound.lower,
                })
            })
            .collect();
        let kinds = &mut self.function_kinds;
        let mut position = 0;
        let mut supplied = supplied.into_iter().peekable();
        kinds.bounds.retain(|bound| {
            position += 1;
            if let Some(entry) = supplied.next_if(|entry| entry.position == position) {
                debug_assert_eq!(bound.lower, entry.lower);
                kinds.subtype_bounds.push(entry);
                return false;
            }
            true
        });
    }

    pub(crate) fn compact_kind_bounds(&mut self) {
        self.compact_subtype_kind_bounds();
        let kinds = &mut self.function_kinds;
        kinds.compact_reciprocal_bounds();
        if !kinds.subtype_bounds.is_empty() {
            kinds.bounds.shrink_to_fit();
            kinds.subtype_bounds.shrink_to_fit();
        } else if kinds.parameters.is_empty()
            && kinds.bindings.is_empty()
            && kinds.bounds.is_empty()
        {
            kinds.term_binders.clear();
        }
    }

    /// Read the kind bounds in replay order, restoring the incidences supplied by subtypes.
    pub(crate) fn kind_bounds(&self) -> impl Iterator<Item = Cow<'_, FunctionKindBound>> {
        let kinds = &self.function_kinds;
        let projected = !kinds.subtype_bounds.is_empty();
        let stored = kinds.bounds.iter().map(move |bound| {
            if projected && bound.reciprocal_at.is_some() {
                let mut bound = bound.clone();
                bound.reciprocal_at = None;
                Cow::Owned(bound)
            } else {
                Cow::Borrowed(bound)
            }
        });
        let reciprocal = FunctionKindScheme::reciprocal_incidences(&kinds.bounds, projected)
            .map(|(position, bound)| (position, Cow::Owned(bound)));
        let from_subtypes = kinds.subtype_bounds.iter().map(|entry| {
            let (lower, upper) = self
                .subtype_endpoint_kinds(entry.premise as usize)
                .expect("a kind projection has two declared endpoints");
            let (owner, other) = if entry.lower {
                (upper, lower)
            } else {
                (lower, upper)
            };
            (
                entry.position as usize,
                Cow::Owned(FunctionKindBound {
                    owner: Rc::clone(owner),
                    other: FunKind::Var(Rc::clone(other)),
                    lower: entry.lower,
                    frame: self
                        .subtype_kind_frame(entry.premise as usize, entry.lower)
                        .expect("a kind projection has a recorded frame")
                        .into_owned(),
                    reciprocal_at: None,
                }),
            )
        });
        kind_bounds_in_order(kind_bounds_in_order(stored, reciprocal), from_subtypes)
    }

    /// Materialize the projections before changing the subtype premises that supply them.
    pub(crate) fn expand_subtype_kind_bounds(&mut self) -> bool {
        if self.function_kinds.subtype_bounds.is_empty() {
            return false;
        }
        self.function_kinds.bounds = self.kind_bounds().map(Cow::into_owned).collect();
        self.function_kinds.subtype_bounds.clear();
        true
    }

    /// Whether this type quantifies nothing and states no premises.
    pub(crate) fn is_trivial(&self) -> bool {
        self.params.is_empty()
            && self.requires.is_empty()
            && self.subtypes.is_empty()
            && self.result_barriers.is_empty()
            && self.memberships.is_empty()
            && self.function_kinds.is_empty()
            && self.capability_scheme.is_empty()
    }

    /// Whether a premise reads the function input at this call.
    pub(crate) fn requirements_read_argument(&self) -> bool {
        self.requires.iter().any(|r| r.reads_function_argument())
            || self
                .subtypes
                .iter()
                .any(SubtypeRequirement::reads_function_argument)
            || matches!(self.body.former(), Type::Fun { codomain, .. }
                if !codomain.lookups().is_empty())
            || self.capability_scheme.reads_function_argument()
    }

    /// Whether the scheme needs the notation for native kind or capability relations.
    pub(crate) fn has_native_premises(&self) -> bool {
        !self.function_kinds.is_empty()
            || !self.result_barriers.is_empty()
            || self.capability_scheme.has_native_premises()
            || self
                .subtypes
                .iter()
                .any(|r| r.context.is_some() && r.family_bound_binders().is_none())
            || self.requires.iter().any(|r| r.output_refinement.is_some())
    }

    /// Whether the compiler made this `Poly`, generalizing a type over parts a pass moved out
    /// of scope ([`TypeParam::generalized`]): it has parameters, all of them generalized.
    pub fn is_generalized(&self) -> bool {
        debug_assert!(
            self.params
                .iter()
                .all(|p| p.param.generalized == self.params[0].param.generalized),
            "a `Poly` mixes generalized and declared parameters: generalizing quantifies only \
             over parameters it makes, and specialization removes declared ones"
        );
        self.params.first().is_some_and(|p| p.param.generalized)
            || !self.function_kinds.parameters.is_empty()
            || !self.capability_scheme.parameters.is_empty()
            || !self.result_barriers.is_empty()
    }

    /// Whether `param` stands for an associated type of a requirement the clause names,
    /// `a::Output` under `requires a: Addable(T, T)`, or for an associated effect type,
    /// `s::Writes` under `requires s: Sink(T)`: a parameter of this `Poly` that some
    /// requirement associates, spelled through the requirement's name. A `requires` clause
    /// writes its bound, and the parameter list leaves it out.
    pub fn is_member(&self, param: &TypeParam) -> bool {
        param.spelling.contains("::")
            && self.requires.iter().any(|r| {
                r.assoc
                    .iter()
                    .any(|(_, t)| member_param(t).is_some_and(|p| p.id == param.id))
                    || r.effect_assoc.iter().any(|(_, c)| c.param.id == param.id)
            })
    }

    /// Whether an associated result is the member this scheme binds for its proof.
    pub(crate) fn declares_member_at(&self, ty: &Type) -> bool {
        member_param(ty).is_some_and(|p| {
            p.spelling.contains("::") && self.params.iter().any(|decl| decl.param.id == p.id)
        })
    }

    /// Give each requirement with members a single name for the declaration,
    /// the associated types and the method calls held by the scheme.
    pub(crate) fn requirement_names(&self) -> Vec<Option<String>> {
        let mut names: Vec<_> = self
            .requires
            .iter()
            .map(|r| {
                r.assoc
                    .iter()
                    .filter_map(|(_, t)| member_param(t))
                    .chain(r.effect_assoc.iter().map(|(_, c)| &c.param))
                    .filter_map(|p| p.spelling.split_once("::"))
                    .map(|(binder, _)| binder)
                    .find(|binder| *binder != "_")
                    .map(str::to_owned)
            })
            .collect();
        let taken: std::collections::HashSet<_> = names.iter().flatten().cloned().collect();
        let mut fresh = std::iter::once("r".to_owned())
            .chain((1..).map(|i| format!("r{i}")))
            .filter(|name| !taken.contains(name));
        for (name, r) in names.iter_mut().zip(&self.requires) {
            if name.is_none() && (!r.assoc.is_empty() || !r.effect_assoc.is_empty()) {
                *name = fresh.next();
            }
        }
        names
    }

    /// Spell each unnamed member `_::Name` through its requirement's binder.
    pub fn with_member_names(&self) -> PolyType {
        use crate::ccl::infer::solver::held::{HeldRewriter, HoldsSolverState, rewrite_held_term};

        let mut renamed = std::collections::HashMap::new();
        for (r, binder) in self.requires.iter().zip(self.requirement_names()) {
            let Some(binder) = binder else { continue };
            let unnamed = r
                .assoc
                .iter()
                .filter_map(|(_, t)| member_param(t))
                .chain(r.effect_assoc.iter().map(|(_, c)| &c.param))
                .filter(|p| p.spelling.starts_with("_::"));
            for p in unnamed {
                let member = &p.spelling["_::".len()..];
                let spelling = format!("{binder}::{member}");
                renamed.insert(
                    p.id,
                    Rc::new(TypeParam {
                        spelling: spelling.into(),
                        ..(**p).clone()
                    }),
                );
            }
        }
        struct Respelling {
            names: std::collections::HashMap<TypeParamId, Rc<TypeParam>>,
            terms: ccl_utils::PredMemo,
        }
        impl HeldRewriter for Respelling {
            fn type_parameter(&mut self, parameter: &mut Rc<TypeParam>) -> bool {
                let Some(replacement) = self.names.get(&parameter.id) else {
                    return false;
                };
                *parameter = Rc::clone(replacement);
                true
            }

            fn held_term(&mut self, held: &mut dyn TermHolder) -> bool {
                let terms = self.terms.clone();
                rewrite_held_term(&terms, held, |term| term.rewrite_held(self))
            }
        }

        let mut poly = self.clone();
        if !renamed.is_empty() {
            poly.rewrite_held(&mut Respelling {
                names: renamed,
                terms: ccl_utils::PredMemo::default(),
            });
        }
        poly
    }

    /// The `requires` clause as CHL writes it, each type written by `write`: each requirement
    /// at its operands, named where it has associated types, then a bound on each associated
    /// type, `a: Addable(T, T), a::Output <: T`. One standing for a member parameter is
    /// bounded as that parameter is, and unbounded writes nothing; any other is bounded by
    /// the type it is. A requirement with associated types and no member parameter, as an
    /// inferred one, is named `r`, numbered apart from the clause's other names. Each
    /// parameter's stated bounds follow, `P <: U` and `L <: P`.
    pub fn requires_text(&self, mut write: impl FnMut(&Type) -> String) -> Vec<String> {
        self.requires_text_in(
            &[],
            &mut Vec::new(),
            |_, _| unreachable!(),
            |ty, _, _| write(ty),
        )
    }

    pub(crate) fn requires_text_in(
        &self,
        argument_names: &[String],
        orderings: &mut Vec<crate::ccl::capabilities::Requirement>,
        mut write_ordering: impl FnMut(&crate::ccl::capabilities::Requirement, &TypeParam) -> String,
        mut write: impl FnMut(&Type, bool, &[FamilyApp]) -> String,
    ) -> Vec<String> {
        let binder_names = |count| -> Vec<crate::ccl::Name> {
            (0..)
                .map(|i| match i {
                    0 => "k".to_string(),
                    i => format!("k{i}"),
                })
                .filter(|name| !argument_names.contains(name))
                .take(count)
                .map(crate::ccl::Name::raw)
                .collect()
        };
        let requirement_names = self.requirement_names();
        struct Group {
            parent: Option<usize>,
            binders: Vec<String>,
            body: Vec<String>,
            children: Vec<String>,
            members: Vec<FamilyApp>,
        }
        let mut groups: Vec<Group> = Vec::new();
        let mut scopes = std::collections::HashMap::<Vec<&crate::ccl::Name>, Vec<usize>>::new();
        let mut ranges = std::iter::once("G".to_owned()).chain((1..).map(|i| format!("G{i}")));
        for (index, r) in self.requires.iter().enumerate() {
            // Associated members are available inside the group binding their typed indices.
            let scope: Vec<_> = r.binders.iter().map(|(name, _)| name).collect();
            let parent = (1..scope.len()).rev().find_map(|depth| {
                scopes
                    .get(&scope[..depth])?
                    .iter()
                    .rev()
                    .copied()
                    .find(|&position| {
                        self.requires[position].binders.iter().zip(&r.binders).all(
                            |((_, domain), (_, actual))| cmp_type_for_term(domain, actual).is_eq(),
                        )
                    })
            });
            if !scope.is_empty() {
                scopes.entry(scope).or_default().push(index);
            }
            let inherited = parent.map_or(0, |position| self.requires[position].binders.len());
            let mut members =
                parent.map_or_else(Vec::new, |position| groups[position].members.clone());
            let mut nested_ordering = Vec::new();
            if !r.binders.is_empty() {
                orderings.retain(|order| {
                    let Some(member) = self.ordering_at_member(order, r) else {
                        return true;
                    };
                    nested_ordering.push(write_ordering(order, member));
                    false
                });
            }
            // A quantified requirement is written under its `forall`, its binders spelled `k`,
            // `k1`, …, and the bounds on its associated types in the same group.
            let names = binder_names(r.binders.len());
            let mut r = if r.binders.is_empty() {
                (**r).clone()
            } else {
                r.with_binders_named(&mut Closed::default(), &names)
            };
            let binder = &requirement_names[index];
            let mut bounds: Vec<_> = r
                .assoc
                .iter()
                .filter_map(|(n, t)| {
                    let bound = match (t, member_param(t)) {
                        (Type::Param(_), Some(p)) if self.is_member(p) => self
                            .params
                            .iter()
                            .find(|d| d.param.id == p.id)
                            .and_then(|d| d.bound().cloned()),
                        (Type::FamilyApp(app), Some(p)) if self.is_member(p) => self
                            .params
                            .iter()
                            .find(|d| d.param.id == p.id)
                            .and_then(|d| d.kind.family_bound())
                            .map(|family| {
                                crate::ccl::subst::family_at_terms(
                                    &mut Closed::default(),
                                    family,
                                    &app.args,
                                )
                            }),
                        (other, _) => Some(other.clone()),
                    };
                    bound.map(|bound| (n, bound))
                })
                .collect();
            let mut write = |ty: &Type, under_arguments| write(ty, under_arguments, &members);
            let binders = self.requirement_binders_text(
                &r.binders[inherited..],
                &r.terms,
                &mut r.args,
                &mut bounds,
                &mut ranges,
                &mut write,
            );
            let args: Vec<String> = r.args.iter().map(|ty| write(ty, true)).collect();
            let mut group = vec![match binder {
                Some(b) => format!("{b}: {}({})", r.trait_, args.join(", ")),
                None => format!("{}({})", r.trait_, args.join(", ")),
            }];
            if let Some(binder) = binder {
                group.extend(
                    bounds
                        .iter()
                        .map(|(n, bound)| format!("{binder}::{n} <: {}", write(bound, true))),
                );
            }
            group.extend(nested_ordering);
            members.extend(r.assoc.iter().filter_map(|(_, ty)| match ty {
                Type::FamilyApp(app) if self.is_member(&app.param) => Some(app.clone()),
                _ => None,
            }));
            groups.push(Group {
                parent,
                binders,
                body: group,
                children: Vec::new(),
                members,
            });
        }
        let mut roots = Vec::new();
        while let Some(Group {
            parent,
            binders,
            mut body,
            children,
            ..
        }) = groups.pop()
        {
            body.extend(children.into_iter().rev());
            if binders.is_empty() {
                body.reverse();
                roots.extend(body);
            } else {
                let body = match body.as_slice() {
                    [one] => one.clone(),
                    many => format!("({})", many.join(", ")),
                };
                let scope = format!("forall ({}) {body}", binders.join(", "));
                if let Some(parent) = parent {
                    groups[parent].children.push(scope);
                } else {
                    roots.push(scope);
                }
            }
        }
        // Named proofs introduce the requirements of the enclosing forall.
        // An arrow can consume a leading subtype bound as its own clause.
        let mut items: Vec<_> = roots.into_iter().rev().collect();
        for premise in &self.capability_scheme.premises {
            if let crate::ccl::capabilities::CapabilityPremise::Catchable { input, catch } = premise
                && let Some(p) =
                    crate::ccl::capabilities::CapabilityPremise::catchable_parameter(input)
            {
                let types: Vec<_> = catch
                    .clauses()
                    .iter()
                    .map(|ty| write(ty, false, &[]))
                    .collect();
                items.push(format!(
                    "{} <: CatchableBy({})",
                    p.name_with_arguments(),
                    types.join(", ")
                ));
            }
        }
        for relation in &self.subtypes {
            if let Some(scope) = relation.family_bound_binders() {
                let r = relation.with_binders_named(&binder_names(scope.len()));
                let declarations = r
                    .pointwise_binders()
                    .unwrap()
                    .iter()
                    .map(|(n, ty)| format!("{}: {}", n.base(), write(ty, false, &[])))
                    .collect::<Vec<_>>()
                    .join(", ");
                items.push(format!(
                    "forall ({declarations}) {} <: {}",
                    write(&r.lower, false, &[]),
                    write(&r.upper, false, &[])
                ));
                continue;
            }
            items.push(format!(
                "{} <: {}",
                write(&relation.lower, relation.reads_function_argument(), &[]),
                write(&relation.upper, relation.reads_function_argument(), &[])
            ));
        }
        // Then each type a parameter's clause states above it, `P <: U`, and below it, `L <: P`.
        for p in &self.params {
            let param = Type::Param(Rc::clone(&p.param));
            for (upper, _) in &p.upper {
                items.push(format!(
                    "{} <: {}",
                    write(&param, false, &[]),
                    write(upper, false, &[])
                ));
            }
            for (lower, _) in &p.lower {
                items.push(format!(
                    "{} <: {}",
                    write(lower, false, &[]),
                    write(&param, false, &[])
                ));
            }
        }
        for relation in &self.memberships {
            items.push(format!(
                "{} : {}",
                write(&relation.ty, false, &[]),
                relation.kind
            ));
        }
        items
    }

    /// In the member's `forall`, its application at those binders is written as `r::Elements`.
    fn ordering_at_member<'a>(
        &self,
        requirement: &'a crate::ccl::capabilities::Requirement,
        proof: &TraitRequirement,
    ) -> Option<&'a TypeParam> {
        let order = requirement.ordering()?;
        if order.iter.is_some() || !order.assumptions.is_empty() {
            return None;
        }
        let binders = order.quantified_key_binders()?;
        let (local, prefix) = binders.split_last()?;
        let Type::FamilyApp(member) = &local.1 else {
            return None;
        };
        if !self.is_member(&member.param) || prefix.len() != proof.binders.len() {
            return None;
        }
        let names: Vec<_> = prefix
            .iter()
            .map(|(n, _)| n.clone())
            .collect::<Option<_>>()?;
        let aligned = proof.with_binders_named(&mut Closed::default(), &names);
        if !prefix
            .iter()
            .zip(&aligned.binders)
            .all(|((_, domain), (_, ty))| cmp_type_for_term(domain, ty).is_eq())
            || !aligned
                .assoc
                .iter()
                .any(|(_, ty)| cmp_type_for_term(ty, &local.1).is_eq())
        {
            return None;
        }
        if crate::ccl::subst::clause_references_binder_beyond(&order.capabilities, 1) {
            return None;
        }
        let mut names = crate::ccl::free_names::HeldNames::default();
        if order.capabilities.stated_set()?.item_refs().any(|item| {
            let reads = names.in_capability(item);
            aligned.binders.iter().any(|(name, _)| reads.contains(name))
        }) {
            return None;
        }
        Some(&member.param)
    }

    /// Use the `Codomain` range spelling where the clause observes a collection
    /// and its key only through their exact lookup. The alias is local to printing.
    fn requirement_binders_text(
        &self,
        mut binders: &[(crate::ccl::Name, Type)],
        terms: &[crate::ccl::Name],
        args: &mut [Type],
        bounds: &mut [(&crate::ccl::infer::solver::traits::Assoc, Type)],
        names: &mut impl Iterator<Item = String>,
        write: &mut impl FnMut(&Type, bool) -> String,
    ) -> Vec<String> {
        fn reads(term: &HeldTerm, name: &crate::ccl::Name) -> bool {
            matches!(&term.node, TypedExprNode::Var(n) if n == name)
        }

        fn replace(ty: &mut Type, alias: &Type, matches: &mut impl FnMut(&FamilyApp) -> bool) {
            if let Type::FamilyApp(app) = ty
                && matches(app)
            {
                *ty = alias.clone();
            } else {
                ty.walk_children_mut(|child| replace(child, alias, matches));
            }
        }

        let mut result = Vec::new();
        while let Some(((collection, source), rest)) = binders.split_first() {
            binders = rest;
            if let [(key, keys @ Type::CollectionProjection(p)), after @ ..] = rest
                && source
                    .applied_parameter()
                    .is_some_and(|(param, _)| self.is_member(param) || param.arity == 0)
                && p.part == CollectionPart::Keys
                && p.term.ty == *source
                && reads(&p.term, collection)
                && !terms.iter().any(|n| n == collection || n == key)
            {
                let reads_binders = |ty: &Type| {
                    let free = crate::ccl::subst::type_free_vars(ty);
                    free.contains(collection) || free.contains(key)
                };
                let mut types: Vec<_> = args
                    .iter()
                    .chain(bounds.iter().map(|(_, ty)| ty))
                    .cloned()
                    .collect();
                let name = names
                    .find(|name| {
                        !self
                            .params
                            .iter()
                            .any(|p| p.param.spelling == name.as_str())
                            && !types
                                .iter()
                                .chain(after.iter().map(|(_, ty)| ty))
                                .any(|ty| {
                                    ty.holds_type(&|ty| match ty {
                                        Type::Param(p) => p.spelling == name.as_str(),
                                        Type::FamilyApp(app) => app.param.spelling == name.as_str(),
                                        Type::Nominal(decl, _) => decl.name == name.as_str(),
                                        _ => false,
                                    })
                                })
                    })
                    .expect("a fresh range binder");
                let alias = Type::Param(TypeParam::declared(name.as_str()));
                let mut found = false;
                for ty in &mut types {
                    replace(ty, &alias, &mut |app| {
                        let matches = app.lookup_arguments().is_some_and(|(c, k)| {
                            c.ty == *source
                                && k.ty == *keys
                                && reads(c, collection)
                                && reads(k, key)
                        });
                        found |= matches;
                        matches
                    });
                }
                if found
                    && !types.iter().any(reads_binders)
                    && !after.iter().any(|(_, ty)| reads_binders(ty))
                {
                    let (operands, associated) = types.split_at(args.len());
                    args.clone_from_slice(operands);
                    for ((_, bound), ty) in bounds.iter_mut().zip(associated) {
                        *bound = ty.clone();
                    }
                    result.push(format!("{name}: Codomain({})", write(source, true)));
                    binders = after;
                    continue;
                }
            }
            result.push(format!("{collection}: {}", write(source, true)));
        }
        result
    }

    /// Every type this `Poly` holds: its parameter declarations and premises, then the body.
    pub fn types(&self) -> impl Iterator<Item = &Type> {
        self.premise_types().chain(std::iter::once(&self.body))
    }

    /// Types paired with the function-argument scope in which they are stored.
    pub(crate) fn types_with_argument_scope(&self) -> impl Iterator<Item = (&Type, bool)> {
        self.other_premises_with_argument_scope().chain(
            self.subtypes
                .iter()
                .flat_map(|r| {
                    let reads = r.reads_function_argument();
                    r.types().map(move |ty| (ty, reads))
                })
                .chain(std::iter::once((&self.body, false))),
        )
    }

    /// The types in the parameter declarations and requirements of this scheme.
    pub(crate) fn premise_types(&self) -> impl Iterator<Item = &Type> {
        self.other_premise_types()
            .chain(self.subtypes.iter().flat_map(SubtypeRequirement::types))
    }

    pub(crate) fn other_premise_types(&self) -> impl Iterator<Item = &Type> {
        self.other_premises_with_argument_scope().map(|(ty, _)| ty)
    }

    fn other_premises_with_argument_scope(&self) -> impl Iterator<Item = (&Type, bool)> {
        self.parameter_types()
            .map(|ty| (ty, false))
            .chain(
                self.requires
                    .iter()
                    .flat_map(|r| r.types().map(|ty| (ty, true))),
            )
            .chain(self.unscoped_premise_types().map(|ty| (ty, false)))
    }

    pub(crate) fn unscoped_premise_types(&self) -> impl Iterator<Item = &Type> {
        self.memberships
            .iter()
            .flat_map(MembershipRequirement::types)
            .chain(self.function_kinds.types())
            .chain(self.capability_scheme.catch_types())
    }

    pub(crate) fn parameter_types(&self) -> impl Iterator<Item = &Type> {
        self.params.iter().flat_map(PolyParam::types)
    }

    /// [`types`](Self::types), mutably.
    pub fn types_mut(&mut self) -> impl Iterator<Item = &mut Type> {
        self.types_with_argument_scope_mut().map(|(ty, _)| ty)
    }

    pub(crate) fn types_with_argument_scope_mut(
        &mut self,
    ) -> impl Iterator<Item = (&mut Type, bool)> {
        self.expand_subtype_kind_bounds();
        self.params
            .iter_mut()
            .flat_map(|p| {
                p.kind
                    .children_mut()
                    .iter_mut()
                    .chain(p.lower.iter_mut().chain(p.upper.iter_mut()).map(|(t, _)| t))
            })
            .map(|ty| (ty, false))
            .chain(
                self.requires
                    .iter_mut()
                    .flat_map(|r| Rc::make_mut(r).types_mut().map(|ty| (ty, true))),
            )
            .chain(self.subtypes.iter_mut().flat_map(|r| {
                let reads = r.reads_function_argument();
                r.types_mut().map(move |ty| (ty, reads))
            }))
            .chain(
                self.memberships
                    .iter_mut()
                    .flat_map(MembershipRequirement::types_mut)
                    .chain(self.function_kinds.types_mut())
                    .chain(self.capability_scheme.catch_types_mut())
                    .chain(std::iter::once(&mut self.body))
                    .map(|ty| (ty, false)),
            )
    }

    pub(crate) fn map_function_kind_types(
        &self,
        f: impl FnMut(&Type) -> Type,
    ) -> FunctionKindScheme {
        let kinds = &self.function_kinds;
        let mut mapped = FunctionKindScheme {
            parameters: kinds.parameters.clone(),
            term_binders: kinds.term_binders.clone(),
            bindings: kinds.bindings.clone(),
            bounds: self.kind_bounds().map(Cow::into_owned).collect(),
            subtype_bounds: Vec::new(),
        };
        mapped.map_types_in_place(f);
        mapped
    }

    /// This `Poly` with `f` applied to each kind's types, each requirement's types and
    /// the body; the parameters keep their identities.
    pub fn map_types(&self, mut f: impl FnMut(&Type) -> Type) -> PolyType {
        let mut result = PolyType {
            params: self
                .params
                .iter()
                .map(|p| PolyParam {
                    param: Rc::clone(&p.param),
                    kind: p.kind.map_children(&mut f),
                    bound_at: p.bound_at,
                    lower: p.lower.iter().map(|(t, at)| (f(t), *at)).collect(),
                    upper: p.upper.iter().map(|(t, at)| (f(t), *at)).collect(),
                })
                .collect(),
            requires: self
                .requires
                .iter()
                .map(|r| Rc::new(r.map_types(&mut f)))
                .collect(),
            subtypes: self.subtypes.iter().map(|r| r.map_types(&mut f)).collect(),
            result_barriers: self.result_barriers.clone(),
            memberships: self
                .memberships
                .iter()
                .map(|r| r.map_types(&mut f))
                .collect(),
            function_kinds: self.map_function_kind_types(&mut f),
            capability_scheme: self.capability_scheme.map_types(&mut f),
            body: f(&self.body),
        };
        if !self.function_kinds.subtype_bounds.is_empty() {
            result.compact_kind_bounds();
        }
        result
    }
}

/// One type parameter a [`PolyType`] declares, with the kind it ranges over. A kind
/// names only the parameters before it.
///
/// Equality and hashing leave out [`bound_at`](Self::bound_at): where a bound was
/// written does not make it a different type.
#[derive(Debug, Clone)]
pub struct PolyParam {
    /// The declared parameter, which the kinds after it, the body, and the
    /// annotations of the definition the `Poly` annotates name.
    pub param: Rc<TypeParam>,
    /// [`TypeKind::Type`], [`TypeKind::SubtypesOf`] for a bounded parameter, or
    /// [`TypeKind::Family`] for a family parameter; lowering writes no other
    /// (`docs/chl-spec.md`, "Kinds and bounds").
    pub kind: TypeKind,
    /// Where the bound was written.
    pub bound_at: Option<chl_parser::ast::Span>,
    /// Each type the `requires` clause states below the parameter, `L <: P`, with where it was
    /// written: a value of `L` stands where a `P` is expected, and each use's type for `P` is
    /// above it (`docs/chl-spec.md`, "Trait requirements"). Each names only the parameters
    /// before this one.
    pub lower: Vec<(Type, Option<chl_parser::ast::Span>)>,
    /// Each type the `requires` clause states above the parameter beside the bound its kind
    /// gives it, `P <: U`, with where it was written: the parameter is below each, as below its
    /// bound. Each names only the parameters before this one.
    pub upper: Vec<(Type, Option<chl_parser::ast::Span>)>,
}

impl PartialEq for PolyParam {
    fn eq(&self, other: &Self) -> bool {
        self.param == other.param
            && self.param.index_names() == other.param.index_names()
            && self.kind == other.kind
            && self.lower.len() == other.lower.len()
            && self.lower.iter().zip(&other.lower).all(|(a, b)| a.0 == b.0)
            && self.upper.len() == other.upper.len()
            && self.upper.iter().zip(&other.upper).all(|(a, b)| a.0 == b.0)
    }
}
impl Eq for PolyParam {}
impl std::hash::Hash for PolyParam {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.param.hash(state);
        self.param.index_names().hash(state);
        self.kind.hash(state);
        for (t, _) in self.lower.iter().chain(&self.upper) {
            t.hash(state);
        }
    }
}

impl PolyParam {
    pub(crate) fn types(&self) -> impl Iterator<Item = &Type> {
        self.kind
            .children()
            .iter()
            .chain(self.lower.iter().chain(&self.upper).map(|(ty, _)| ty))
    }

    /// `param` with kind `SubtypesOf(bound)`, or `Type` with no bound.
    pub fn with_bound(
        param: Rc<TypeParam>,
        bound: Option<Type>,
        bound_at: Option<chl_parser::ast::Span>,
    ) -> PolyParam {
        PolyParam {
            param,
            kind: bound.map_or(TypeKind::Type, |b| TypeKind::SubtypesOf(Box::new(b))),
            bound_at,
            lower: Vec::new(),
            upper: Vec::new(),
        }
    }

    /// The upper bound the parameter's kind gives it: `𝐵` for `SubtypesOf(𝐵)`, and
    /// none for `Type`.
    ///
    /// # Panics
    ///
    /// On any other kind, which lowering refuses.
    pub fn bound(&self) -> Option<&Type> {
        match &self.kind {
            TypeKind::Type | TypeKind::Family { .. } => None,
            TypeKind::SubtypesOf(bound) => Some(bound),
            other => panic!(
                "type parameter `{}` has kind {other}, which lowering refuses: a type \
                 parameter's kind is `Type`, `SubtypesOf` or a family's",
                self.param.spelling
            ),
        }
    }
}

/// **Which binder a witness is** — its name, and the whole of its identity.
///
/// A newtype over the name rather than the name itself: what a *binder* is called and what a
/// *position on a fun kind* is called are two questions, and only this one identifies a
/// witness.
/// Ordering is by the name, so a set of witnesses is stable across constraint arrival order.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct WitnessId(pub crate::ccl::infer_var::WitnessBinderId);

impl WitnessId {
    /// The name this answers to.
    pub fn bound(&self) -> crate::ccl::infer_var::WitnessBinderId {
        self.0
    }
}

impl fmt::Display for WitnessId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl fmt::Debug for WitnessId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "\u{03c3}@{}", self.0)
    }
}

/// **Γ — the kinds the witnesses in scope range over.**
///
/// A witness is a name, so a judgment made under binders carries what those binders range
/// over: `Γ ⊢ 𝐴 <: 𝐵` (`src/ccl/design/type-inference.md`, "The witness context"). A Σ's slot
/// is the extension it introduces, and this is the concatenation of the slots a walk has
/// entered.
///
/// Lookup by name, not membership: what a caller needs from a reference is the kind, and
/// asking the reference instead is what lets a second copy of it exist.
#[derive(Clone, Default, Debug)]
pub struct WitnessContext(Vec<Witness>);

impl WitnessContext {
    /// `Γ, σ₀ : 𝐾₀, …` — this context under one more Σ's binders.
    ///
    /// Innermost last, so a shadowing binder is found first. Nothing rebinds a witness name
    /// today (every binder is minted distinct), and the order costs nothing if one ever does.
    pub fn extended(&self, binders: &[Witness]) -> WitnessContext {
        if binders.is_empty() {
            return self.clone();
        }
        let mut out = self.0.clone();
        out.extend(binders.iter().cloned());
        WitnessContext(out)
    }

    /// The binders in scope, outermost first.
    pub fn witnesses(&self) -> &[Witness] {
        &self.0
    }

    /// This context with each binder's kind's types mapped through `f`.
    pub fn map_types(&self, mut f: impl FnMut(&Type) -> Type) -> WitnessContext {
        WitnessContext(self.0.iter().map(|w| w.map_types(&mut f)).collect())
    }

    /// What `id` ranges over, or `None` where Γ does not classify it — a reference outside
    /// every binder, which is what the escape check reports.
    pub fn type_kind_of(&self, id: &WitnessId) -> Option<TypeKind> {
        self.0
            .iter()
            .rev()
            .find(|w| w.id() == id)
            .map(Witness::type_kind)
    }
}

/// A **witness**: a type (a domain) that a dependent sum is summed over, and the binder its
/// [`Type::WitnessRef`] occurrences name.
///
/// Both halves in one value. The **[`TypeKind`]** classifies the types this binder ranges
/// over — named candidates ([`TypeKind::Enumerated`]), every index range
/// ([`TypeKind::UIntRanges`]), or the whole universe ([`TypeKind::Type`]) — which is what
/// keeps Σ subtyping to a single rule (kind containment plus body subtyping) with no case
/// per kind. The **binder**
/// is its identity, and it lives here rather than on the sum because a kind travelling
/// without one is how a witness acquires a second name: a site holding only a kind must
/// invent a binder to build a sum, and inventing is right only when the witness is new.
///
/// So the operations are named for the question a caller has to answer. Deriving —
/// [`map_types`](Self::map_types) — carries the binder; [`mint`](Self::mint) makes one and is
/// the visible act of saying "this is a different witness"; [`renamed`](Self::renamed) is the
/// same witness under another name, which a scheme instantiation owes each use.
///
/// It stays distinct from [`TypeKind`] itself: folding it in would make a Σ's witness field
/// *be* a kind, re-conflating "what the Σ is summed over" with the classifier filling it —
/// the collision the `WitnessRef` name exists to avoid. Identity is the [`WitnessId`] and
/// nothing else, so two references to one binder are equal by name and there is nothing to
/// reconcile after the fact.
#[derive(Clone)]
pub struct Witness {
    id: WitnessId,
    /// What a **settled** binder ranges over. An unsettled one answers from the bounds
    /// recorded at its position, which compaction reduces (`var_binder_kind`), so there is no
    /// second copy to go stale.
    range: Rc<TypeKind>,
}

// Identity-based, borrow-free: two witnesses are equal iff they share a `uid`. A derived
// comparison would make the same witness under a widened range compare unequal to itself.
impl PartialEq for Witness {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}
impl Eq for Witness {}
impl std::hash::Hash for Witness {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.id.hash(state);
    }
}
impl PartialOrd for Witness {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for Witness {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.id.cmp(&other.id)
    }
}
impl fmt::Debug for Witness {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", self.id)
    }
}

/// A **classifier of types** — which types it admits.
///
/// It classifies a Σ's type-witness ([`Witness`]) and a declared type parameter
/// ([`PolyParam::kind`]). Since a Σ's witness is a data function's domain, every type a
/// witness's kind classifies happens to be a domain. That is a fact about current usage, not
/// part of the notion: nothing in the membership judgment (`constrain::admits`) is
/// domain-specific. A family parameter's kind, [`Family`](TypeKind::Family), classifies
/// families rather than types, and no witness ranges over it.
///
/// Note the direction: a kind admits many types and a type is admitted by many kinds, so
/// there is no "kind of a type" to read off. What a type determines is the *minimal* kind
/// containing it, the singleton [`Enumerated`](TypeKind::Enumerated).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum TypeKind {
    /// Finitely many types, named one by one.
    Enumerated(Vec<Type>),
    /// Every **`UIntRange`**, which is the kind a `List`'s domain has. Not a finite
    /// candidate set (there is one range per length), and not a down-set of any
    /// single range either: the down-set of a large range would admit *sparse*
    /// subsets, whereas membership here is exactly "is a `Type::UIntRange`", i.e. a
    /// dense prefix. That distinction is load-bearing — it is what stops a
    /// *filtered* range `{0..k | p}` (a `Refinement`, not a `UIntRange`) passing
    /// as a `List`, which would supply a length witness for a domain that has holes.
    UIntRanges,
    /// Every type **below** a given one — the kind a `Map(K, V)`'s witness is summed
    /// over, written `SubtypesOf(K)`.
    SubtypesOf(Box<Type>),
    /// **Every** type — the kind a `Collection(T)`'s witness is summed over. It names no
    /// candidates, so nothing reads an extent off it. Named for the standard
    /// dependent-type-theory reading (the type of types) rather than for a subtyping ⊤:
    /// it is the top of the *kind* order, and says nothing about values.
    Type,
    /// A family's kind, `K => Type`: a type for each value of the index types, which a family
    /// parameter's [`PolyParam::kind`] states (`docs/chl-spec.md`, "Family parameters"). Its
    /// `types` are the `indices` index types, then the bound on the family's values where it
    /// states one, `requires forall (k: K) V(k) <: U` ([`TypeKind::family_bound`]). All are children, as
    /// `SubtypesOf`'s key is.
    Family { types: Vec<Type>, indices: usize },
}

/// The name of `Option`'s constructor of a present value, `Option::some`.
///
/// Named here because the runtime builds the same tag when it answers a checked lookup
/// (`some_of` in `src/interpreter/tile_operators/lookup.rs`), and `std`'s declaration
/// declares it, which lowering checks when that module lowers. One spelling, two builders.
pub const V_SOME: Label = Label::fixed("some");
/// The name of `Option`'s constructor of an absent value, `Option::none`. See [`V_SOME`].
pub const V_NONE: Label = Label::fixed("none");

/// The kind part of a `Σ… ⤇ V` rendering — candidates in brackets, every other kind by
/// name. Brackets rather than braces because braces are the record type's, and candidates
/// are a sequence rather than a record.
impl fmt::Display for TypeKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TypeKind::Enumerated(candidates) => {
                let cs: Vec<_> = candidates.iter().map(|t| t.to_string()).collect();
                write!(f, "[{}]", cs.join(", "))
            }
            TypeKind::SubtypesOf(k) => write!(f, "SubtypesOf({k})"),
            TypeKind::UIntRanges => write!(f, "UIntRanges"),
            TypeKind::Type => write!(f, "Type"),
            TypeKind::Family { .. } => {
                let domains = self.family_domains().unwrap_or_default();
                let values = self
                    .family_bound()
                    .map_or_else(|| "Type".to_string(), |b| format!("SubtypesOf({b})"));
                match domains {
                    [one] => write!(f, "{one} => {values}"),
                    many => {
                        let ds: Vec<_> = many.iter().map(|t| t.to_string()).collect();
                        write!(f, "{{{}}} => {values}", ds.join(", "))
                    }
                }
            }
        }
    }
}

impl TypeKind {}

impl TypeKind {
    /// The types this kind carries as **children** — every `Type` inside it, which
    /// substitution, freshening, extrusion and structural comparison must reach.
    ///
    /// A *superset* of an [`Enumerated`](Self::Enumerated) kind's candidates, and the
    /// distinction is not cosmetic. Candidates are the kind's *members*, compared by value
    /// and placed in the type lattice. A kind that names no members may still be
    /// **parameterized** by a type that is not one of them: a parameter is a child to be
    /// traversed and never a member to be matched, and conflating the two silently drops
    /// such a type from every traversal. [`SubtypesOf`](Self::SubtypesOf) is
    /// the standing example: its members are the types below its key type, not the key
    /// type itself, so the key is a child to be traversed and never a member to be matched.
    /// Reading it as a member would put it in the lattice; skipping it as a child would
    /// drop it from substitution, freshening, extrusion and structural comparison.
    pub fn children(&self) -> &[Type] {
        match self {
            // A variable carries kinds, never types, so a type traversal finds nothing.
            TypeKind::Enumerated(domains) => domains,
            // The **parameter**, not a domain: traversals must reach it, and the domain
            // lattice must never match against it.
            TypeKind::SubtypesOf(k) => std::slice::from_ref(k),
            TypeKind::Family { types, .. } => types,
            TypeKind::UIntRanges | TypeKind::Type => &[],
        }
    }

    /// Mutable analog of [`children`](Self::children).
    pub fn children_mut(&mut self) -> &mut [Type] {
        match self {
            TypeKind::Enumerated(domains) => domains,
            TypeKind::SubtypesOf(k) => std::slice::from_mut(k),
            TypeKind::Family { types, .. } => types,
            TypeKind::UIntRanges | TypeKind::Type => &mut [],
        }
    }

    /// Rebuild with `f` applied to each child (see [`children`](Self::children)),
    /// preserving which kind this is. A kind with no children is returned unchanged,
    /// which is why traversals need no per-kind arm of their own.
    pub fn map_children(&self, mut f: impl FnMut(&Type) -> Type) -> TypeKind {
        match self {
            TypeKind::Enumerated(domains) => {
                TypeKind::Enumerated(domains.iter().map(&mut f).collect())
            }
            TypeKind::SubtypesOf(k) => TypeKind::SubtypesOf(Box::new(f(k))),
            TypeKind::Family { types, indices } => TypeKind::Family {
                types: types.iter().map(&mut f).collect(),
                indices: *indices,
            },
            TypeKind::UIntRanges | TypeKind::Type => self.clone(),
        }
    }

    /// A family's kind, over `domains`, with `bound` on its values where it states one.
    pub fn family(domains: Vec<Type>, bound: Option<Type>) -> TypeKind {
        let indices = domains.len();
        let mut types = domains;
        types.extend(bound);
        TypeKind::Family { types, indices }
    }

    /// A family's index types, or `None` for any other kind.
    pub fn family_domains(&self) -> Option<&[Type]> {
        match self {
            TypeKind::Family { types, indices } => Some(&types[..*indices]),
            _ => None,
        }
    }

    /// The bound a family's kind states on its values, `U` in `forall (k: K) V(k) <: U`.
    pub fn family_bound(&self) -> Option<&Type> {
        match self {
            TypeKind::Family { types, indices } => types.get(*indices),
            _ => None,
        }
    }
}

/// A direct type position's variance relative to its parent. A function domain and a nominal
/// argument need the parent's context to decide their side.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum TypePosition {
    Covariant,
    Contravariant,
    Invariant,
    FunctionDomain,
    NominalArgument(usize),
}

/// Rebuild an ordinary structural constructor from its original positions, including dependent
/// tuple labels. Binding constructors such as functions and type lets have their own operations.
pub(crate) trait TypeChildMapper {
    fn child(&mut self, position: TypePosition, child: &Type) -> Type;
    fn label(&mut self, label: &crate::ccl::Name) -> crate::ccl::Name;
}

// The fields and roles of ordinary structural constructors. Both borrowed walks, and a mapping
// that rebuilds directly rather than cloning the original children's trees, use this match.
macro_rules! structural_type_children {
    ($ty:expr, $op:ident, $f:ident) => {
        match $ty {
            Type::Tuple(ts) => $op!(list, $f, Tuple, ts, TypePosition::Covariant),
            Type::OpenTuple(ts) => $op!(list, $f, OpenTuple, ts, TypePosition::Covariant),
            Type::DepTuple(cs) => $op!(labelled, $f, cs, TypePosition::Covariant),
            Type::Nominal(_decl, args) => $op!(nominal, $f, _decl, args),
            Type::Split { input, output } => $op!(
                split,
                $f,
                input,
                output,
                TypePosition::Contravariant,
                TypePosition::Covariant
            ),
            Type::Record(fields) => $op!(record, $f, fields, TypePosition::Covariant),
            Type::Variant(tags, _openness) => {
                $op!(variant, $f, tags, _openness, TypePosition::Covariant)
            }
            Type::History {
                function,
                history_kind: _history_kind,
            } => $op!(
                history,
                $f,
                function,
                _history_kind,
                TypePosition::Invariant
            ),
            _ => $op!(other),
        }
    };
}

macro_rules! walk_structural_type_children {
    (list, $f:ident, $constructor:ident, $items:ident, $role:expr) => {{
        for child in $items {
            $f($role, child);
        }
        true
    }};
    (labelled, $f:ident, $items:ident, $role:expr) => {{
        for (_, child) in $items {
            $f($role, child);
        }
        true
    }};
    (nominal, $f:ident, $decl:ident, $items:ident) => {{
        for (i, child) in $items.into_iter().enumerate() {
            $f(TypePosition::NominalArgument(i), child);
        }
        true
    }};
    (split, $f:ident, $input:ident, $output:ident, $in_role:expr, $out_role:expr) => {{
        $f($in_role, $input);
        $f($out_role, $output);
        true
    }};
    (record, $f:ident, $items:ident, $role:expr) => {{
        for (_, child) in $items {
            $f($role, child);
        }
        true
    }};
    (variant, $f:ident, $items:ident, $openness:ident, $role:expr) => {{
        for (_, child) in $items {
            $f($role, child);
        }
        true
    }};
    (history, $f:ident, $function:ident, $history_kind:ident, $role:expr) => {{
        $f($role, $function);
        true
    }};
    (other) => {
        false
    };
}

macro_rules! map_structural_type_children {
    (list, $f:ident, $constructor:ident, $items:ident, $role:expr) => {
        Some(Type::$constructor(
            $items.iter().map(|t| $f.child($role, t)).collect(),
        ))
    };
    (labelled, $f:ident, $items:ident, $role:expr) => {
        Some(Type::DepTuple(
            $items
                .iter()
                .map(|(name, child)| {
                    let name = name.as_ref().map(|n| $f.label(n));
                    (name, $f.child($role, child))
                })
                .collect(),
        ))
    };
    (nominal, $f:ident, $decl:ident, $items:ident) => {
        Some(Type::Nominal(
            $decl.clone(),
            $items
                .iter()
                .enumerate()
                .map(|(i, t)| $f.child(TypePosition::NominalArgument(i), t))
                .collect(),
        ))
    };
    (split, $f:ident, $input:ident, $output:ident, $in_role:expr, $out_role:expr) => {
        Some(Type::Split {
            input: Box::new($f.child($in_role, $input)),
            output: Box::new($f.child($out_role, $output)),
        })
    };
    (record, $f:ident, $items:ident, $role:expr) => {
        Some(Type::Record(
            $items
                .iter()
                .map(|(field, t)| (field.clone(), $f.child($role, t)))
                .collect(),
        ))
    };
    (variant, $f:ident, $items:ident, $openness:ident, $role:expr) => {
        Some(Type::Variant(
            $items
                .iter()
                .map(|(tag, t)| (tag.clone(), $f.child($role, t)))
                .collect(),
            *$openness,
        ))
    };
    (history, $f:ident, $function:ident, $history_kind:ident, $role:expr) => {
        Some(Type::history_over(
            $f.child($role, $function),
            *$history_kind,
        ))
    };
    (other) => {
        None
    };
}

// Access the same positions through a shared or mutable reference.
macro_rules! type_position_access {
    (shared, poly, $p:ident) => {
        $p.types()
    };
    (mutable, poly, $p:ident) => {
        Rc::make_mut($p).types_mut()
    };
    (shared, witnesses, $k:ident) => {
        $k.witnesses()
    };
    (mutable, witnesses, $k:ident) => {
        $k.witnesses_mut()
    };
    (shared, candidates, $w:ident) => {
        $w.types()
    };
    (mutable, candidates, $w:ident) => {
        $w.types_mut()
    };
    (shared, body, $l:ident) => {
        &$l.body
    };
    (mutable, body, $l:ident) => {
        &mut Rc::make_mut($l).body
    };
}

macro_rules! walk_special_type_children {
    ($ty:expr, $f:ident, $mode:ident) => {
        match $ty {
            Type::Base(_)
            | Type::UIntRange(_)
            | Type::Hole
            | Type::SharedHole(_)
            | Type::BarrierHole(_)
            | Type::Infer(_)
            | Type::DataSource(_)
            | Type::Undetermined(_)
            | Type::ChanDom(..)
            | Type::WitnessRef(_)
            | Type::CollectionProjection(_)
            | Type::Param(_)
            | Type::FamilyApp(_)
            | Type::Txn(_) => {}
            // An annotation's bound and its body are ordinary type positions.
            Type::Poly(poly) => {
                for t in type_position_access!($mode, poly, poly) {
                    $f(TypePosition::Invariant, t);
                }
            }
            Type::BoundedHole(t) => $f(TypePosition::Invariant, t),
            Type::Fun {
                fun_kind,
                domain,
                codomain,
                ..
            } => {
                for w in type_position_access!($mode, witnesses, fun_kind) {
                    for t in type_position_access!($mode, candidates, w) {
                        $f(TypePosition::Invariant, t);
                    }
                }
                $f(TypePosition::FunctionDomain, domain);
                $f(TypePosition::Covariant, codomain);
            }
            Type::Family { binders, body } => {
                for (_, t) in binders {
                    $f(TypePosition::Invariant, t);
                }
                $f(TypePosition::Covariant, body);
            }
            Type::Refinement(base, _) => $f(TypePosition::Covariant, base),
            Type::Let(l) => $f(
                TypePosition::Covariant,
                type_position_access!($mode, body, l),
            ),
            Type::Tuple(_)
            | Type::OpenTuple(_)
            | Type::DepTuple(_)
            | Type::Nominal(..)
            | Type::Split { .. }
            | Type::Record(_)
            | Type::Variant(..)
            | Type::History { .. } => {
                unreachable!("ordinary structural positions were visited")
            }
        }
    };
}

impl Type {
    /// A leaf whose type is unchanged by every term and witness substitution.
    pub(crate) fn is_closed_atom(&self) -> bool {
        match self {
            Type::Base(_) | Type::UIntRange(_) | Type::Txn(_) | Type::DataSource(_) => true,
            Type::Nominal(_, arguments) => arguments.is_empty(),
            _ => false,
        }
    }

    /// A curried computation whose final codomain is a closed atom returns that
    /// atom for every argument admitted by its domains.
    pub(crate) fn closed_call_result(&self, arity: usize) -> Option<&Type> {
        let mut result = self;
        for _ in 0..arity {
            let Type::Fun {
                fun_kind: FunKind::Compute,
                codomain,
                ..
            } = result
            else {
                return None;
            };
            result = codomain;
        }
        result.is_closed_atom().then_some(result)
    }

    /// `Σ (𝑤: kind). 𝑤 ⤇ codomain` — the shape every data-function sum has: a **new**
    /// witness, riding the function that binds it ([`FunKind::Data`]'s slot), and a domain
    /// that is the reference to it.
    ///
    /// The single place a kind classifies a Σ's witness, so it is where a candidate-naming
    /// kind is checked for having any.
    pub fn sum_over(type_kind: TypeKind, binder: impl Into<FunBinder>, codomain: Type) -> Type {
        let binder = binder.into();
        // **No candidates** leaves the witness no domain it could be, so `Σ (𝐷 : []). 𝐷 ⤇ 𝑉`
        // is a collection type nothing inhabits — and it is not caught downstream: it is
        // vacuously contained in every kind (a `∀` over no candidates), so it propagates as
        // a plausible ⊥ instead of failing. Callers that compute candidates must decide what
        // an empty result means before building a sum from it.
        assert!(
            !matches!(&type_kind, TypeKind::Enumerated(domains) if domains.is_empty()),
            "a Σ's witness type_kind names no domain at all"
        );
        // **The witness ranges over an index, and the candidates are what is recorded below
        // it.** A witness whose range is written directly carries no index to be identified
        // by, so two occurrences of it can be compared only by name — and a name is minted
        // per derivation. Behind a variable, an occurrence denotes the index whatever name
        // it was written with, and instantiating the sum freshens the variable's bounds the
        // way instantiating any scheme freshens a type variable's.
        let witness = Witness::mint(type_kind);
        let domain = Type::WitnessRef(*witness.id());
        Type::Fun {
            binder,
            fun_kind: FunKind::Data(Some(Rc::new(vec![witness]))),
            domain: Box::new(domain),
            codomain: Box::new(codomain),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        }
    }

    /// `body` bound over `witness` — the function's slot gains the binder, outermost first.
    ///
    /// The only way to put an existing witness onto a function, because with the binder
    /// inside the [`Witness`] there is no second question to answer: minting, deriving and
    /// renaming are all choices about *which witness*, made before you get here
    /// ([`Witness::mint`], [`Witness::map_types`], or simply reusing one).
    ///
    /// **The body must mention its witness.** A sum whose body does not records a choice
    /// nothing can observe. Asserting it here rather than at the boundaries a sum crosses is
    /// what makes the shape unconstructible: the one substitution that could otherwise
    /// produce it **opens** the function binding the witness it instantiates
    /// ([`WitnessMapping::Discharge`](crate::ccl::subst::WitnessMapping::Discharge))
    /// instead of walking through it.
    pub fn sum_binding(witness: Witness, body: Type) -> Type {
        debug_assert!(
            mentions_witness(&body, witness.id()),
            "a sum's body must mention its own witness, but {body} does not mention {:?}",
            witness.id().clone()
        );
        let Type::Fun {
            binder,
            fun_kind: FunKind::Data(slot),
            domain,
            codomain,
            capabilities,
        } = body
        else {
            unreachable!("a sum's body is a data function, got a non-data shape")
        };
        // One binder per unification class: two nesting levels can materialize the same
        // root — a chooser reached through two identities — and a binder listed twice
        // binds nothing the first occurrence does not.
        let root = *witness.id();
        if let Some(rest) = &slot
            && rest.iter().any(|w| *w.id() == root)
        {
            return Type::Fun {
                binder,
                fun_kind: FunKind::Data(slot),
                domain,
                codomain,
                capabilities: capabilities.clone(),
            };
        }
        // The new binder goes outermost; the body's occurrences already name it.
        let mut ws = vec![witness.clone()];
        if let Some(rest) = slot {
            ws.extend(rest.iter().cloned());
        }
        Type::Fun {
            binder,
            fun_kind: FunKind::Data(Some(Rc::new(ws))),
            domain,
            codomain,
            capabilities: capabilities.clone(),
        }
    }

    /// The Σ binders this type carries — `Some` exactly when it is a sum. Outermost
    /// first; every binder scopes over the domain (and its refinements), never the
    /// codomain, which is the witness-independent residue.
    /// The binders of the sum this type denotes under its refinements and type `let`s, each
    /// candidate holding the `let`s it reads ([`Type::lets_distributed`]); none for any other
    /// type.
    pub fn sum_binders(&self) -> Vec<Witness> {
        match self {
            Type::Let(_) => self
                .lets_distributed()
                .peel_refinements()
                .sum()
                .map(<[Witness]>::to_vec)
                .unwrap_or_default(),
            _ => self.peel_refinements().sum().unwrap_or(&[]).to_vec(),
        }
    }

    pub fn sum(&self) -> Option<&[Witness]> {
        match self {
            Type::Fun {
                fun_kind: FunKind::Data(Some(ws)),
                ..
            } if !ws.is_empty() => Some(ws),
            _ => None,
        }
    }

    /// The body at a given candidate — `𝐵[𝑑]`: the **outermost** binder dropped from the
    /// slot and its occurrences replaced throughout.
    ///
    /// Every Σ rule is stated in terms of this: subtyping is
    /// `∀ 𝑑 ∈ 𝐾₀. ∃ 𝑒 ∈ 𝐾₁. 𝐵₀[𝑑] <: 𝐵₁[𝑒]` and elimination is `∀ 𝑑 ∈ 𝐾. 𝐵[𝑑] <: 𝑈`
    /// (`src/ccl/design/type-inference.md`, "How a sum flows through the solver").
    pub fn instantiate_sum_in(&self, vars: &mut dyn Vars, candidate: &Type) -> Type {
        let Some([first, ..]) = self.sum() else {
            unreachable!("instantiate_sum on a type that is not a sum: {self}")
        };
        let binder = *first.id();
        let out = Subst::discharge_witness(&binder, candidate).apply_type_in(vars, self);
        // **The body really is instantiated.** Every Σ rule compares instantiated bodies,
        // and an occurrence surviving here would be a rule comparing `𝐵` where it states
        // `𝐵[𝑑]`. Bound and free are spelled the same, so no downstream site can tell them
        // apart; the invariant is asserted where it is established, which is also the only
        // place it is provable.
        debug_assert!(
            !mentions_witness(&out, &binder),
            "instantiating `𝐵[𝑑]` left an occurrence of the witness behind: {out}"
        );
        out
    }

    /// [`Self::instantiate_sum_in`] outside every typing run, through
    /// [`Closed`](crate::ccl::infer::solver::Closed).
    pub fn instantiate_sum(&self, candidate: &Type) -> Type {
        self.instantiate_sum_in(&mut Closed::default(), candidate)
    }

    /// This sum **under fresh binders**, its occurrences renamed with them.
    ///
    /// What instantiating a scheme owes a sum: a scheme binds its witnesses, so each
    /// instantiation needs its own or every use names the ones the scheme wrote — and
    /// `box`'s scheme is a single sum, so sharing it would make every `box` in a program
    /// name one witness.
    pub fn alpha_convert_sum(&self, solver: &mut Solver) -> Type {
        self.renaming_sum(solver, |w| Witness::mint(w.type_kind()))
    }

    /// This sum under the binders `rename` assigns, its occurrences renamed with them.
    pub(crate) fn renaming_sum(
        &self,
        solver: &mut Solver,
        rename: impl FnMut(&Witness) -> Witness,
    ) -> Type {
        let Some(ws) = self.sum() else {
            return self.clone();
        };
        let fresh: Vec<Witness> = ws.iter().map(rename).collect();
        let renames = ws.iter().zip(&fresh).fold(Subst::id(), |acc, (old, new)| {
            acc.extended_witness_rename(old.id(), new.id())
        });
        let mut out = renames.apply_type_in(solver, self);
        let Type::Fun { fun_kind, .. } = &mut out else {
            unreachable!("a sum is a function")
        };
        *fun_kind = FunKind::Data(Some(Rc::new(fresh)));
        out
    }
}

impl Witness {
    /// The one candidate a **determined** witness ranges over, which it is wherever it is read.
    pub fn sole_candidate(&self) -> Option<Type> {
        match self.type_kind() {
            TypeKind::Enumerated(ds) if ds.len() == 1 => Some(ds[0].clone()),
            _ => None,
        }
    }

    /// A binder and what it ranges over — the one place a [`Witness`] is formed, so the
    /// invariant a candidate list rests on is stated once rather than at each constructor.
    fn formed(id: WitnessId, range: Rc<TypeKind>) -> Witness {
        // **A candidate is a domain, never itself a Σ.** Nested conditionals flatten into
        // one candidate list at the slot the outer sum binds
        // (`src/ccl/design/type-inference.md`, "Materialization"), which is what lets
        // realization enumerate the list and lets kind containment compare two lists
        // memberwise. A sum among the candidates binds a second witness one level down,
        // where neither of those reads it.
        if let TypeKind::Enumerated(domains) = &*range {
            for d in domains {
                assert!(
                    d.witness_kind().is_none(),
                    "a candidate domain is never itself a Σ: {d}"
                );
            }
        }
        Witness { id, range }
    }

    /// The binder a written sum introduces — the only origination, and it happens where a
    /// sum is *built* ([`Type::sum_over`]) or where a kind variable picks its names
    /// ([`FunKindVar::binder_ids`]). A binder minted anywhere else is a second name for
    /// something that already had one.
    pub(crate) fn mint(type_kind: TypeKind) -> Witness {
        Witness::formed(
            WitnessId(crate::ccl::infer_var::fresh_witness_binder_id()),
            Rc::new(type_kind),
        )
    }

    /// A settled binder re-formed from a name already in circulation and what it ranges
    /// over — the representation boundary. Materialization crosses it, converting a
    /// [`CompactTypeKind`](crate::ccl::infer::solver::compact::CompactTypeKind) back to a
    /// [`TypeKind`], and `Type::without_witness_binders` re-binds on purpose to assign de
    /// Bruijn depth.
    pub fn bound_to(
        binder: crate::ccl::infer_var::WitnessBinderId,
        type_kind: TypeKind,
    ) -> Witness {
        Witness::formed(WitnessId(binder), Rc::new(type_kind))
    }

    /// A binder re-formed from an id already in circulation and what it ranges over — for a
    /// rename, which carries the binder to another id without changing what it stands for.
    pub fn with_id(id: WitnessId, type_kind: TypeKind) -> Witness {
        Witness::formed(id, Rc::new(type_kind))
    }

    /// **Which binder this is.** The whole of identity; a caller that needs a name matches
    /// on it rather than being handed one that may not exist.
    pub fn id(&self) -> &WitnessId {
        &self.id
    }

    /// What this binder ranges over — written for a settled one, read from the bounds at its
    /// position for an unsettled one. One question, so one method.
    pub fn type_kind(&self) -> TypeKind {
        (*self.range).clone()
    }

    /// The type children this binder carries, **borrowed** — for a walk whose lifetime ties
    /// what it collects to the type it is walking. A settled binder's kind is written, so
    /// there is something to borrow; an unsettled one's lives on its kind variable.
    pub fn children(&self) -> &[Type] {
        self.range.children()
    }

    /// The type children this binder carries — its kind's candidates and bounds.
    pub fn types(&self) -> &[Type] {
        self.range.children()
    }

    /// Mutable analog of [`types`](Self::types). Copy-on-write through the `Rc`, which keeps
    /// the identity: a binder whose candidates were rewritten is the same binder.
    pub fn types_mut(&mut self) -> &mut [Type] {
        Rc::make_mut(&mut self.range).children_mut()
    }

    /// This binder under another name, ranging over the same thing — an α-conversion.
    pub fn renamed(&self, id: WitnessId) -> Witness {
        Witness::formed(id, Rc::clone(&self.range))
    }

    /// This binder with `f` applied to each of its kind's children.
    pub fn map_types(&self, f: impl FnMut(&Type) -> Type) -> Witness {
        Witness::formed(self.id, Rc::new(self.range.map_children(f)))
    }
}

/// Which flavour of [`Type::History`] a place is — a mutable variable (`:=`) or a
/// feed channel (`defer` / `<<`). The two are the same object (a `domain ⤇
/// value` history) but read and materialize differently; see [`Type::History`].
///
/// `Ord` carries no semantics — the two kinds are unordered alternatives. It
/// exists so a kind can key a `BTreeMap`, which is how the monomorphization
/// specialization key holds a position's history contributions without having to
/// pick a winner between two kinds (see `src/ccl/infer/solver/spec_key.rs`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum HistoryKind {
    /// A mutable variable introduced by `:=` — deref-on-read to the scalar `value`,
    /// a `get_prev_seq` / `get_prev_txn` recurrence, a `final_or_default` trailing
    /// read, and a carry-forward arm for off-path positions.
    Overwrite,
    /// A feed channel introduced by `defer` and written with `<<` / `<<=` — read
    /// as the whole read view `domain ⤇ value`, with off-path positions absent.
    Append,
}

/// If every tag in `tags` is an anonymous positional [`FieldKey::Index`]
/// tag (as produced by `++`/`Copair` and other unnamed sums),
/// return the payloads in order — recursively flattening nested
/// all-positional variants so chained `a ++ b ++ c` renders flat as
/// `A | B | C` rather than as nested `[._0: … | ._1: …]`. Returns `None`
/// for any variant containing a `Name` tag (a source-level `.Tag(...)`),
/// which is rendered with its tags shown.
///
/// Because positional (`Index`) and named (`Name`) tags are distinct
/// `FieldKey` cases, there is no ambiguity here: a user-written named tag
/// can never be mistaken for a synthetic positional one.
fn synthetic_payloads(tags: &[(FieldKey, Type)]) -> Option<Vec<Type>> {
    if tags.iter().any(|(k, _)| !matches!(k, FieldKey::Index(_))) {
        return None;
    }
    let mut out = Vec::with_capacity(tags.len());
    for (_, t) in tags {
        match t {
            Type::Variant(inner, _) => match synthetic_payloads(inner) {
                Some(mut flat) => out.append(&mut flat),
                None => out.push(t.clone()),
            },
            _ => out.push(t.clone()),
        }
    }
    Some(out)
}

// Wire shape (inspector): a `Type` serializes as its rendered
// `Display` string (`"Int"`, `"Int -> Int"`), not structurally — the inspector
// schema wants the human type rendering, and structural serialization of the
// type AST would leak internals (`Infer` ids, holes) the client never wants.
impl serde::Serialize for Type {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_str(self)
    }
}

/// Whether [`Display`](std::fmt::Display) writes witness binder ids (`CCL_SHOW_BINDERS`).
///
/// Read once. A `Display` impl runs on every rendered type, and this is a debugging
/// affordance rather than a behavioural switch.
fn show_binders() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("CCL_SHOW_BINDERS").is_some())
}

// This rendering is the inspector wire format for types: the serde impl above
// `collect_str`s it into every `type` field, where the frontend shows it and its
// tests read it.
/// Renders through [`fmt_type`] with no enclosing function: a self-contained
/// type carries every function its references name, so the spelling is
/// complete. A type shown detached from a function that binds one of its references renders that
/// reference as its bare index — see [`symbolic::PiBinderEnv`].
impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt_type(&RenderCtx::detached(), f, self, None)
    }
}

/// What a rendering reads a variable through: a run renders with its own solver, so a type
/// shows what the run has recorded on its variables, and a type outside every run renders with
/// a detached one ([`Display`](fmt::Display), [`RenderCtx::detached`]). Renderings nest, a
/// predicate in a type rendering its own types, so each read borrows the solver for that read
/// alone.
///
/// The solver stays inside: code outside this module asks a context only the rendering
/// questions below, so no code reaches a detached solver except through rendering.
pub struct RenderCtx<'s> {
    solver: RefCell<RenderSolver<'s>>,
}

/// The solver a [`RenderCtx`] reads through.
enum RenderSolver<'s> {
    /// A run's, while it types.
    Run(&'s mut Solver),
    /// A detached one the context owns ([`RenderCtx::detached`]).
    Owned(Box<Solver>),
}

impl<'s> RenderCtx<'s> {
    pub fn new(solver: &'s mut Solver) -> Self {
        RenderCtx {
            solver: RefCell::new(RenderSolver::Run(solver)),
        }
    }

    /// A context reading through `solver`, which it owns.
    pub(crate) fn owning(solver: Solver) -> RenderCtx<'static> {
        RenderCtx {
            solver: RefCell::new(RenderSolver::Owned(Box::new(solver))),
        }
    }

    /// Read through the solver. `f` renders nothing through this context.
    fn read<R>(&self, f: impl FnOnce(&mut Solver) -> R) -> R {
        match &mut *self.solver.borrow_mut() {
            RenderSolver::Run(solver) => f(solver),
            RenderSolver::Owned(solver) => f(solver),
        }
    }

    /// Whether `fun_kind` resolves to a data function.
    pub(crate) fn is_data(&self, fun_kind: &FunKind) -> bool {
        self.read(|solver| fun_kind.resolved_in(solver).is_data())
    }

    /// The clauses `capabilities` writes after `traits` ([`crate::ccl::capabilities::clauses`]).
    pub(crate) fn clauses(
        &self,
        traits: Vec<String>,
        capabilities: &crate::ccl::capabilities::Capabilities,
    ) -> String {
        self.read(|solver| crate::ccl::capabilities::clauses(solver, traits, capabilities))
    }

    /// What `except` takes away, as a clause writes it
    /// ([`crate::ccl::capabilities::except_text`]).
    #[expect(
        clippy::mutable_key_type,
        reason = "a `Capability` reaches a `Type` only through its requirement's trait \
                  declaration, and a trait hashes and orders by its module path and name"
    )]
    pub(crate) fn except_text(
        &self,
        except: &std::collections::BTreeSet<crate::ccl::capabilities::Capability>,
    ) -> String {
        self.read(|solver| crate::ccl::capabilities::except_text(solver, except))
    }

    /// A capability item as a clause writes it.
    pub(crate) fn capability(&self, capability: &crate::ccl::capabilities::Capability) -> String {
        self.read(|solver| capability.rendered(solver))
    }

    /// A requirement as a clause writes it.
    pub(crate) fn requirement(
        &self,
        requirement: &crate::ccl::capabilities::Requirement,
    ) -> String {
        self.read(|solver| requirement.rendered(solver))
    }

    /// An effect as a clause writes it.
    pub(crate) fn effect(&self, effect: &crate::ccl::capabilities::Effect) -> String {
        self.read(|solver| effect.rendered(solver))
    }

    /// `ty` with `binder` replaced by `candidate` ([`instantiate_witness`]), for a rendering
    /// that writes each candidate's alternative.
    pub(crate) fn instantiate_witness(
        &self,
        ty: &Type,
        binder: &WitnessId,
        candidate: &Type,
    ) -> Type {
        self.read(|solver| instantiate_witness(solver, ty, binder, candidate))
    }
}

impl Type {
    /// This type rendered with `ctx`'s solver.
    pub fn rendered_in<'a, 'r>(&'a self, ctx: &'a RenderCtx<'r>) -> TypeUnder<'a, 'a, 'r> {
        TypeUnder(self, None, ctx)
    }
}

/// `ty` rendered inside `binders` — the [`Display`](fmt::Display) form of
/// [`fmt_type`], for a caller that holds an environment and needs a type
/// string. The symbolic printer takes this for the type slots it renders
/// inside a refinement predicate, so a reference to an enclosing function
/// prints as that function's binder name there too.
pub struct TypeUnder<'a, 'b, 'r>(
    pub(crate) &'a Type,
    pub(crate) Option<&'a symbolic::PiBinderEnv<'b>>,
    pub(crate) &'a RenderCtx<'r>,
);

impl fmt::Display for TypeUnder<'_, '_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt_type(self.2, f, self.0, self.1)
    }
}

/// Render `ty` inside `binders`, the functions the rendering has descended
/// through. Threading them is what lets a refinement predicate print a
/// reference to one of them by that function's own binder name rather than
/// as a de Bruijn index (`src/ccl/design/type-inference.md`, "Display opens
/// what it descended through").
fn fmt_type(
    ctx: &RenderCtx<'_>,
    f: &mut fmt::Formatter<'_>,
    ty: &Type,
    binders: Option<&symbolic::PiBinderEnv<'_>>,
) -> fmt::Result {
    /// `ty` in the same environment, as something `write!` can take directly, so
    /// a single-child arm formats straight into `f`. The `Tuple`/`Record`/`Variant`
    /// arms still materialize a `String` per child, because they `join` them.
    fn at<'a, 'b, 'r>(
        ctx: &'a RenderCtx<'r>,
        ty: &'a Type,
        binders: Option<&'a symbolic::PiBinderEnv<'b>>,
    ) -> TypeUnder<'a, 'b, 'r> {
        TypeUnder(ty, binders, ctx)
    }
    match ty {
        Type::Base(b) => write!(f, "{}", b.keyword()),
        Type::BoundedHole(t) => write!(f, "<:{}", at(ctx, t, binders)),
        // The mirror of `BoundedHole`'s `<:𝑇`. Rendered by identity like
        // `Infer`'s `?N`, never by reading `lowers`, which may be cyclic or
        // mutably borrowed.
        Type::BarrierHole(_) => write!(f, "_"),
        Type::UIntRange(n) => write!(f, "0..{n}"),
        // The rendered symbol reflects the resolved `kind`: `⇒` for a compute
        // function (and an unresolved kind var), `⤇` for a data collection
        // (see `FunKind::function`), making the collection/compute distinction
        // legible in every type string.
        //
        // The codomain renders one function deeper, named or not: the index
        // counts crossings, so an unnamed one occupies an entry too.
        Type::Fun {
            binder,
            fun_kind,
            domain,
            codomain,
            capabilities,
        } => {
            // A sum renders as its binder prefixes then the function they bind over. The
            // binder is written, and its **id is not**: rendering the id would make
            // every golden depend on minting order for a distinction no reader of a
            // single type needs; two sums that differ only in binder identity are
            // α-equivalent, and `without_witness_binders` is how code compares them.
            for w in fun_kind.witnesses() {
                if show_binders() {
                    write!(f, "Σ ({} : {}). ", w.id(), w.type_kind())?;
                } else {
                    write!(f, "Σ (σ : {}). ", w.type_kind())?;
                }
            }
            let inner = symbolic::PiBinderEnv::crossing_fun(binders, binder);
            let cod = at(ctx, codomain, Some(&inner));
            let dom = at(ctx, domain, binders);
            let arrow = ctx.read(|solver| fun_kind.arrow(solver));
            let capabilities = ctx.clauses(Vec::new(), capabilities);
            match binder.spelled() {
                Some(x) => write!(f, "(({x}: {dom}) {arrow} {cod}{capabilities})"),
                None => write!(f, "({dom} {arrow} {cod}{capabilities})"),
            }
        }
        Type::Tuple(ts) => {
            let parts: Vec<_> = ts.iter().map(|t| at(ctx, t, binders).to_string()).collect();
            write!(f, "({})", parts.join(", "))
        }
        Type::OpenTuple(ts) => {
            let parts: Vec<_> = ts.iter().map(|t| at(ctx, t, binders).to_string()).collect();
            write!(f, "({}, ..)", parts.join(", "))
        }
        // `(𝑖 : 𝐴) × (𝑗 : 𝐵(𝑖)) × 𝐶(𝑖, 𝑗)`: each component renders inside the
        // binders of the components before it. A component that is itself a
        // dependent tuple renders in parentheses, since it is a different type
        // from the flat telescope.
        Type::DepTuple(components) => {
            fn rest(
                ctx: &RenderCtx<'_>,
                f: &mut fmt::Formatter<'_>,
                components: &[(Option<crate::ccl::Name>, Type)],
                binders: Option<&symbolic::PiBinderEnv<'_>>,
            ) -> fmt::Result {
                let Some(((name, ty), later)) = components.split_first() else {
                    return Ok(());
                };
                let shown = at(ctx, ty, binders);
                match (name, ty) {
                    (Some(x), _) => write!(f, "({x} : {shown})")?,
                    (None, Type::DepTuple(_)) => write!(f, "({shown})")?,
                    (None, _) => write!(f, "{shown}")?,
                }
                if later.is_empty() {
                    return Ok(());
                }
                write!(f, " × ")?;
                let inner = symbolic::PiBinderEnv::crossing(binders, name.as_ref());
                rest(ctx, f, later, Some(&inner))
            }
            rest(ctx, f, components, binders)
        }
        Type::Record(fields) => {
            let parts: Vec<_> = fields
                .iter()
                .map(|(n, t)| format!("{n}: {}", at(ctx, t, binders)))
                .collect();
            write!(f, "{{{}}}", parts.join(", "))
        }
        Type::Variant(tags, openness) => {
            // An **open** arm set renders with a trailing `| …`, so a demand that
            // admits further tags never reads as an exact sum in a diagnostic or a
            // symbolic dump. (Only a demand is ever open — see `Openness`.)
            let ellipsis = if openness.permits_extra_tags() {
                " | …"
            } else {
                ""
            };
            // Anonymous positional variants (all tags are
            // `FieldKey::Index`, as `++`/`Copair` produces) are
            // rendered as a flat `A | B` join — the positional tags
            // carry no user-meaningful information. Nested
            // all-positional variants flatten recursively so
            // `a ++ b ++ c` prints as `A | B | C` rather than
            // `[._0: [._0: A | ._1: B] | ._1: C]`.
            if let Some(payloads) = synthetic_payloads(tags) {
                let parts: Vec<_> = payloads
                    .iter()
                    .map(|t| at(ctx, t, binders).to_string())
                    .collect();
                write!(f, "{}{ellipsis}", parts.join(" | "))
            } else {
                // CHL's surface spelling — see `fmt_variant_arms`. A `Unit`
                // payload is the nullary constructor and renders bare.
                crate::util::fmt_variant_arms(
                    f,
                    tags.iter().map(|(n, t)| {
                        let payload = match t {
                            Type::Base(BaseType::Unit) => None,
                            _ => Some(at(ctx, t, binders).to_string()),
                        };
                        (n.to_string(), payload)
                    }),
                    openness.permits_extra_tags(),
                )
            }
        }
        // A **singleton** prints as its base pinned to the literal: `{Int |
        // __elem == 5}` is `Int@5`. The predicate is the type's whole content,
        // and spelling it out puts one in front of the reader at every literal.
        // Every other refinement prints in the general form.
        //
        // Refinements render comma-separated (`{Int | p, q}`) — a conjunction.
        // Sorted, because the set is unordered: a rendering must not depend
        // on which order refinements happened to be inserted in, or a diagnostic
        // (or a test comparing rendered types) would see a difference that
        // the type system says is not there.
        //
        // Each refinement renders inside `binders`, so a reference to an enclosing
        // function prints as that function's binder name.
        Type::Refinement(t, refinements) => match singleton_value(ty) {
            Some(lit) => write!(
                f,
                "{}@{}",
                at(ctx, t, binders),
                symbolic::symbolic_in(ctx, lit)
            ),
            None => {
                let mut rendered: Vec<String> = refinements
                    .iter()
                    .map(|r| symbolic::symbolic_under(&r.predicate, binders, ctx))
                    .collect();
                rendered.sort();
                write!(f, "{{{} | {}}}", at(ctx, t, binders), rendered.join(", "))
            }
        },
        Type::Hole => write!(f, "_"),
        // A hole with an identity renders as one: `_#0` and `_#1` are distinct
        // requests, two `_#0`s are the same one.
        Type::SharedHole(id) => write!(f, "_#{id}"),
        Type::Infer(var) => write!(f, "?{}", var.uid),
        Type::Undetermined(id) => write!(f, "?{}", id.0),
        Type::DataSource(name) => write!(f, "source({name})"),
        Type::ChanDom(name, _) => write!(f, "chan({name})"),
        Type::Param(param) => write!(f, "{}", param.spelling),
        Type::FamilyApp(app) => {
            let args: Vec<String> = app
                .args
                .iter()
                .map(|a| symbolic::symbolic_under(&a.term, binders, ctx))
                .collect();
            write!(f, "{}({})", app.param.spelling, args.join(", "))
        }
        // `\\𝑘: 𝐾 -> 𝑇`: the body renders inside every binder.
        Type::Family {
            binders: bound,
            body,
        } => {
            let mut shown = Vec::with_capacity(bound.len());
            for (name, domain) in bound {
                let dom = at(ctx, domain, binders).to_string();
                match name {
                    Some(x) => shown.push(format!("{x}: {dom}")),
                    None => shown.push(format!("_: {dom}")),
                }
            }
            // Each crossing borrows the one before it, so the binders are entered by recursion.
            fn body_under(
                ctx: &RenderCtx<'_>,
                f: &mut fmt::Formatter<'_>,
                names: &[(Option<crate::ccl::Name>, Type)],
                body: &Type,
                binders: Option<&symbolic::PiBinderEnv<'_>>,
            ) -> fmt::Result {
                match names.split_first() {
                    None => write!(f, "{}", at(ctx, body, binders)),
                    Some(((name, _), rest)) => {
                        let inner = symbolic::PiBinderEnv::crossing(binders, name.as_ref());
                        body_under(ctx, f, rest, body, Some(&inner))
                    }
                }
            }
            write!(f, "\\{} -> ", shown.join(", "))?;
            body_under(ctx, f, bound, body, binders)
        }
        Type::Nominal(decl, args) if args.is_empty() => write!(f, "{}", decl.spelled()),
        Type::Nominal(decl, args) => {
            let args: Vec<String> = args
                .iter()
                .map(|t| at(ctx, t, binders).to_string())
                .collect();
            write!(f, "{}({})", decl.spelled(), args.join(", "))
        }
        // A type `let` renders as written, its definition once: substituting it would read the
        // body's variables, and rendering reads no solver state it is not given.
        Type::Let(l) => write!(
            f,
            "let {} = {} in {}",
            l.name,
            symbolic::symbolic_under(&l.definition, binders, ctx),
            at(ctx, &l.body, binders)
        ),
        // No program writes one, so it has no CHL spelling; this names both sides.
        Type::Split { input, output } => {
            write!(
                f,
                "in {} out {}",
                at(ctx, input, binders),
                at(ctx, output, binders)
            )
        }
        // The spec's notation, `forall (T, U <: B) V`.
        Type::Poly(poly) if poly.has_native_premises() || poly.requirements_read_argument() => {
            f.write_str(&crate::ccl::chl_print::Writer::default().ty_with(ctx, ty))
        }
        Type::Poly(poly) => {
            let poly = &poly.with_member_names();
            let params: Vec<String> = poly
                .params
                .iter()
                .filter(|p| !poly.is_member(&p.param))
                .map(|p| {
                    // A family is written applied to as many holes as it takes terms.
                    let name = match p.param.arity {
                        0 => p.param.spelling.to_string(),
                        n => format!("{}({})", p.param.spelling, vec!["_"; n].join(", ")),
                    };
                    match &p.kind {
                        TypeKind::Type => name,
                        TypeKind::SubtypesOf(bound) => format!(
                            "{name} <: {}{}",
                            at(ctx, bound, binders),
                            ctx.except_text(&p.param.clause_except)
                        ),
                        other => format!("{name}: {other}"),
                    }
                })
                .collect();
            // A function body's capabilities join the trait requirements after the codomain.
            let (body, capabilities) = match &poly.body {
                Type::Fun { capabilities, .. } => (
                    poly.body
                        .clone()
                        .with_capabilities(crate::ccl::capabilities::Capabilities::none()),
                    capabilities.clone(),
                ),
                body => (body.clone(), crate::ccl::capabilities::Capabilities::none()),
            };
            let requires = poly.requires_text(|t| at(ctx, t, binders).to_string());
            write!(
                f,
                "forall ({}) {}{}",
                params.join(", "),
                at(ctx, &body, binders),
                ctx.clauses(requires, &capabilities)
            )
        }
        Type::Txn(realm) if realm.is_default_realm() => write!(f, "Txn"),
        Type::Txn(realm) => write!(f, "Txn({})", at(ctx, realm, binders)),
        Type::History {
            function,
            history_kind,
        } => {
            let Type::Fun {
                binder,
                domain,
                codomain,
                ..
            } = function.peel_refinements()
            else {
                unreachable!("a history's function is a function, got {function:?}")
            };
            // The value renders inside the function's binder, as a function's codomain does.
            let inner = symbolic::PiBinderEnv::crossing_fun(binders, binder);
            let (value, domain) = (at(ctx, codomain, Some(&inner)), at(ctx, domain, binders));
            match (history_kind, binder.spelled()) {
                (HistoryKind::Overwrite, None) => write!(f, "Mut({value}, {domain})"),
                (HistoryKind::Overwrite, Some(k)) => write!(f, "Mut({value}, {k}: {domain})"),
                (HistoryKind::Append, None) => write!(f, "feed({domain} ⤇ {value})"),
                (HistoryKind::Append, Some(k)) => write!(f, "feed(({k}: {domain}) ⤇ {value})"),
            }
        }
        Type::WitnessRef(b) => {
            // Binder ids off by default: they would make every golden depend on minting
            // order for a distinction no reader of a single type needs, and two sums
            // differing only in binder identity are α-equivalent. `CCL_SHOW_BINDERS`
            // turns them on for the case that *is* about identity — two types that
            // print identically and compare unequal, where the plain rendering shows
            // nothing at all.
            if show_binders() {
                write!(f, "{b}")
            } else {
                write!(f, "σ")
            }
        }
        // `σ₁(𝑐)`: the subscript counts the sum's binders from one, outermost first.
        Type::CollectionProjection(p) => {
            let Some(position) = p.witness_position() else {
                return write!(
                    f,
                    "Keys({})",
                    symbolic::symbolic_under(&p.term, binders, ctx)
                );
            };
            let subscript: String = (position + 1)
                .to_string()
                .chars()
                .map(|d| char::from_u32(0x2080 + d.to_digit(10).unwrap_or(0)).unwrap_or(d))
                .collect();
            write!(
                f,
                "σ{subscript}({})",
                symbolic::symbolic_under(&p.term, binders, ctx)
            )
        }
    }
}

/// The literal in the canonical singleton spelling, a base refined by exactly
/// `__elem == <lit>`. This supplies the sole possible value of the refinement;
/// typing retains the general [`Type::Refinement`] representation.
pub(crate) fn singleton_value(ty: &Type) -> Option<&TypedExpr> {
    singleton_term(ty).filter(|term| matches!(term.node, TypedExprNode::Lit(_)))
}

/// The term that determines every member of a singleton domain.
pub(crate) fn singleton_term(ty: &Type) -> Option<&TypedExpr> {
    let Type::Refinement(_, refinements) = ty else {
        return None;
    };
    let r = refinements.sole()?;
    let TypedExprNode::BinOp {
        left,
        op: crate::ccl::BinOpKind::Compare(crate::ccl::CompareKind::Equals),
        right,
        ..
    } = &r.predicate.node
    else {
        return None;
    };
    let elem_lhs = matches!(&left.node, TypedExprNode::Var(n) if n.is_elem());
    (elem_lhs
        && (matches!(right.node, TypedExprNode::Lit(_))
            || crate::ccl::subst::free_elem_indices(right).is_empty()))
    .then_some(right.as_ref())
}

impl Type {
    /// The index range `0..len` of an in-memory sequence of `len` rows.
    pub fn index_range(len: usize) -> Self {
        Type::UIntRange(crate::interpreter::uint_of_row(len))
    }

    /// The product of `elems` — a [`Type::Tuple`], or [`BaseType::Unit`] when
    /// there are none.
    ///
    /// **There is exactly one empty product and it is `Unit`.** `Tuple([])` and
    /// `Record([])` are not valid types (`docs/chl-spec.md`, "6.6 The empty
    /// product is unit"), so any site building a tuple type from a
    /// *variable-length* collection must come through here rather than naming
    /// the variant. Sites with a literal two-or-more-element `vec![…]` can
    /// construct `Type::Tuple` directly — the invariant is not in question
    /// there.
    ///
    /// Two spellings for one type would fail
    /// to *reconcile*: a product with no fields has no keys to distinguish
    /// positional from named keying, so independent sites would each pick an
    /// empty spelling arbitrarily, and the post-inference consistency wall
    /// (which compares a node's recorded type against one rebuilt from its
    /// children) would reject the node — reporting the self-contradictory
    /// `expected (), found ()`, since both spellings render the same.
    pub fn tuple(elems: Vec<Self>) -> Self {
        if elems.is_empty() {
            return Type::Base(BaseType::Unit);
        }
        Type::Tuple(elems)
    }

    /// The dependent tuple of `components`, each a binder name and its type.
    /// A component's references to earlier components may be spelled by name or
    /// already be indices; names are closed here. When no component references
    /// an earlier one the result is the [`Type::tuple`] of the same types, so a
    /// tuple has one spelling, each component's references to binders around the
    /// tuple lowered past the components before it (`src/ccl/design/type-inference.md`,
    /// "Representation").
    pub fn dep_tuple_in(
        vars: &mut dyn Vars,
        components: Vec<(Option<crate::ccl::Name>, Self)>,
    ) -> Self {
        Self::dep_tuple_with_ids(vars, components, crate::ccl::Ids::Fresh)
    }

    /// [`Self::dep_tuple_in`] outside every typing run, through
    /// [`Closed`](crate::ccl::infer::solver::Closed).
    pub fn dep_tuple(components: Vec<(Option<crate::ccl::Name>, Self)>) -> Self {
        Self::dep_tuple_in(&mut Closed::default(), components)
    }

    /// [`Type::dep_tuple`], the terms its closing copies copied as `ids` says.
    pub(crate) fn dep_tuple_with_ids(
        vars: &mut dyn Vars,
        mut components: Vec<(Option<crate::ccl::Name>, Self)>,
        ids: crate::ccl::Ids,
    ) -> Self {
        crate::ccl::subst::close_tuple_components(vars, &mut components, ids);
        Self::closed_dep_tuple(vars, components, ids)
    }

    /// [`Type::dep_tuple`] of components already closed, each reading the components before
    /// it by index: the plain tuple where none reads another, as a rewrite of a dependent
    /// tuple's components can leave it. Nothing is closed by name, so a free name spelled like
    /// a component stays free.
    pub fn closed_dep_tuple(
        vars: &mut dyn Vars,
        components: Vec<(Option<crate::ccl::Name>, Self)>,
        ids: crate::ccl::Ids,
    ) -> Self {
        let dependent = components
            .iter()
            .enumerate()
            .any(|(k, (_, t))| crate::ccl::subst::references_binder_within(t, k as u32));
        if dependent {
            Type::DepTuple(components)
        } else {
            Type::tuple(crate::ccl::subst::tuple_of_components(
                vars, components, ids,
            ))
        }
    }

    /// The generalized parameter `self` is, bare or applied as a family
    /// (`src/ccl/design/type-parameters.md`, "Generalized types").
    pub fn generalized_param(&self) -> Option<&Rc<TypeParam>> {
        match self {
            Type::Param(p) if p.generalized => Some(p),
            Type::FamilyApp(app) => Some(&app.param),
            _ => None,
        }
    }

    /// The position and type of a field of a non-dependent product.
    pub(crate) fn product_field(&self, key: &ProjKey) -> Option<(usize, &Type)> {
        match (self.peel_refinements(), key) {
            (Type::Tuple(fields), key) => {
                let i = key.tuple_index()?;
                Some((i, fields.get(i)?))
            }
            (Type::Record(fields), ProjKey::Field(name)) => fields
                .iter()
                .enumerate()
                .find(|(_, (n, _))| n == name)
                .map(|(i, (_, ty))| (i, ty)),
            _ => None,
        }
    }

    /// The type of component `index` of a value `tuple` of type `self`, for a
    /// product type: a `Tuple`'s element, or a dependent tuple's component opened
    /// at `tuple.0 … tuple.(index − 1)`, outermost first. `project` builds the
    /// projection term `tuple.𝑗` with the type it is given, for the opening.
    pub fn component_type_in(
        &self,
        vars: &mut dyn Vars,
        index: usize,
        project: impl Fn(usize, &Type) -> TypedExpr,
    ) -> Option<Type> {
        match self.lets_distributed().peel_refinements() {
            Type::Tuple(ts) => ts.get(index).cloned(),
            Type::DepTuple(cs) => {
                cs.get(index)?;
                crate::ccl::subst::open_tuple_components(
                    vars,
                    &cs[..=index],
                    |j, earlier| {
                        crate::ccl::subst::Mapping::Discharge(Rc::new(project(j, earlier)))
                    },
                    crate::ccl::Ids::Fresh,
                )
                .pop()
            }
            _ => None,
        }
    }

    /// The function projecting component `index`, whose result reads earlier components of
    /// its own input. The caller records the projection terms the result type quotes.
    pub fn projection_type(&self, index: usize) -> Option<Type> {
        let input = crate::ccl::Name::fresh("__tuple");
        let result = self.component_type(index, |j, earlier| {
            let projection = TypedExpr::proj_index(j).with_ty(Type::fun_over(
                input.clone(),
                self.clone(),
                earlier.clone(),
                FunKind::Compute,
            ));
            TypedExpr::apply(TypedExpr::var(&input).with_ty(self.clone()), projection)
                .with_ty(earlier.clone())
        })?;
        Some(Type::fun_over(
            input,
            self.clone(),
            result,
            FunKind::Compute,
        ))
    }

    /// [`Self::component_type_in`] outside every typing run, through
    /// [`Closed`](crate::ccl::infer::solver::Closed).
    pub fn component_type(
        &self,
        index: usize,
        project: impl Fn(usize, &Type) -> TypedExpr,
    ) -> Option<Type> {
        self.component_type_in(&mut Closed::default(), index, project)
    }

    /// The named product of `fields` — a [`Type::Record`], or
    /// [`BaseType::Unit`] when there are none. See [`Type::tuple`] for why the
    /// empty case collapses.
    pub fn record(fields: Vec<(Label, Self)>) -> Self {
        if fields.is_empty() {
            return Type::Base(BaseType::Unit);
        }
        Type::Record(fields)
    }

    /// This function type with `capabilities` in place of its own.
    ///
    /// # Panics
    ///
    /// When `self` is not a function type.
    pub fn with_capabilities(self, capabilities: crate::ccl::capabilities::Capabilities) -> Self {
        match self {
            Type::Fun {
                binder,
                fun_kind,
                domain,
                codomain,
                ..
            } => Type::Fun {
                binder,
                fun_kind,
                domain,
                codomain,
                capabilities,
            },
            other => panic!("`with_effects` takes a function type, got {other}"),
        }
    }

    /// Helper for creating a non-dependent **compute** function type
    /// (`name: None`, `kind: Compute`).
    pub fn fun(domain: Self, codomain: Self) -> Self {
        Type::Fun {
            binder: FunBinder::None,
            fun_kind: FunKind::Compute,
            domain: Box::new(domain),
            codomain: Box::new(codomain),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        }
    }

    /// `Option(payload)`, an application of `option`, `std`'s `Option`
    /// ([`NominalDecl::is_option`](crate::ccl::nominal::NominalDecl::is_option)), which a
    /// checked lookup answers.
    pub fn option_of(option: &Rc<crate::ccl::nominal::NominalDecl>, payload: Self) -> Self {
        debug_assert!(option.is_option(), "`{}` is not `Option`", option.spelled());
        Type::Nominal(Rc::clone(option), vec![payload])
    }

    /// The payload of an [`option_of`](Self::option_of), or `None` for any other type.
    ///
    /// The constructor's inverse, for a rule that recovers an answer it recorded earlier
    /// rather than recomputing it.
    pub fn option_payload(&self) -> Option<&Self> {
        match self {
            Type::Nominal(decl, args) if decl.is_option() => args.first(),
            _ => None,
        }
    }

    /// A **closed** tagged sum: these arms and no others.
    ///
    /// The constructor for every *producer* of a sum. See [`Openness`].
    pub fn variant(arms: Vec<(FieldKey, Type)>) -> Self {
        Type::Variant(arms, Openness::Closed)
    }

    /// An **open** tagged sum: these arms, and possibly more.
    ///
    /// Only for a *demand* — the arm set a consumer commits to handling, where a
    /// subtype carrying further tags is admissible. See [`Openness`].
    pub fn open_variant(arms: Vec<(FieldKey, Type)>) -> Self {
        Type::Variant(arms, Openness::Open)
    }

    /// Helper for creating a dependent (Pi) **compute** function type
    /// `(name: domain) ⇒ codomain`.
    ///
    /// Construction closes: free references to `name` in `codomain` become
    /// de Bruijn indices ([`crate::ccl::subst::close_pi_binder`]), so the
    /// constructed function never carries a free name for its own binder and
    /// two α-variant function types are structurally identical. See
    /// `src/ccl/design/type-inference.md`, "Where the conversions run".
    pub fn pi_in(
        vars: &mut dyn Vars,
        name: impl Into<crate::ccl::Name>,
        domain: Self,
        codomain: Self,
    ) -> Self {
        Type::pi_kinded_in(vars, name, domain, codomain, FunKind::Compute)
    }

    /// [`Self::pi_in`] outside every typing run, through
    /// [`Closed`](crate::ccl::infer::solver::Closed).
    pub fn pi(name: impl Into<crate::ccl::Name>, domain: Self, codomain: Self) -> Self {
        Self::pi_in(&mut Closed::default(), name, domain, codomain)
    }

    /// [`Type::pi`] at an explicit kind, for a rebuild that carries the `FunKind`
    /// it is replacing: a group-by partition function is a dependent *collection*,
    /// so its Pi stays `⤇` instead of flattening to a compute function.
    ///
    /// Closes its codomain exactly as [`Type::pi`] does — the kind is the only
    /// difference, and reaching for a bare [`Type::Fun`] literal to get it is what
    /// leaves a free binder name in a stored type.
    pub fn pi_kinded_in(
        vars: &mut dyn Vars,
        name: impl Into<crate::ccl::Name>,
        domain: Self,
        codomain: Self,
        fun_kind: FunKind,
    ) -> Self {
        Self::pi_kinded_with_ids(
            vars,
            name,
            domain,
            codomain,
            fun_kind,
            crate::ccl::Ids::Fresh,
        )
    }

    /// [`Self::pi_kinded_in`] outside every typing run, through
    /// [`Closed`](crate::ccl::infer::solver::Closed).
    pub fn pi_kinded(
        name: impl Into<crate::ccl::Name>,
        domain: Self,
        codomain: Self,
        fun_kind: FunKind,
    ) -> Self {
        Self::pi_kinded_in(&mut Closed::default(), name, domain, codomain, fun_kind)
    }

    /// [`Type::pi_kinded`], the terms its closing copies copied as `ids` says.
    pub(crate) fn pi_kinded_with_ids(
        vars: &mut dyn Vars,
        name: impl Into<crate::ccl::Name>,
        domain: Self,
        codomain: Self,
        fun_kind: FunKind,
        ids: crate::ccl::Ids,
    ) -> Self {
        let name = name.into();
        let codomain = crate::ccl::subst::close_pi_binder(vars, &name, &codomain, ids);
        Type::Fun {
            binder: FunBinder::Whole(name),
            fun_kind,
            domain: Box::new(domain),
            codomain: Box::new(codomain),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        }
    }

    /// The first unnamed function anywhere in this type whose codomain reads the function by
    /// index ([`Type::assert_indices_bound`] at every depth).
    #[cfg(debug_assertions)]
    pub(crate) fn unbound_index_function(&self) -> Option<&Type> {
        if let Type::Fun {
            binder: FunBinder::None,
            codomain,
            ..
        } = self
            && crate::ccl::subst::references_enclosing_function(codomain)
        {
            return Some(self);
        }
        let mut found = None;
        self.walk_children(|c| {
            if found.is_none() {
                found = c.unbound_index_function();
            }
        });
        found
    }

    /// Panic where this type is an unnamed function whose codomain reads the function by index:
    /// an unnamed function counts as a crossing for the indices beneath it, so the reference
    /// has a binder to count but none to read. It was built as the plain form of a dependent
    /// function ([`Type::fun_over`]). Checked at the type's top, which is what a node stores; a
    /// function inside it is checked where a node stores that, so the check stays one scan of
    /// the codomain.
    #[cfg(debug_assertions)]
    pub(crate) fn assert_indices_bound(&self) {
        if let Type::Fun {
            binder: FunBinder::None,
            codomain,
            ..
        } = self.peel_refinements()
        {
            assert!(
                !crate::ccl::subst::references_enclosing_function(codomain),
                "an unnamed function's codomain reads the function by index: {self}"
            );
        }
    }

    /// The function of `binder` that `codomain` is: dependent, `binder` bound over the
    /// codomain, exactly where the codomain reads it
    /// ([`crate::ccl::subst::codomain_depends_on`]), and plain otherwise.
    ///
    /// A plain function over a codomain that reads its binder leaves the reference unbound
    /// in a stored type, so a rebuild whose codomain may read the binder states it through
    /// this rather than choosing between [`Type::pi_kinded`] and a plain [`Type::Fun`].
    pub fn fun_over_in(
        vars: &mut dyn Vars,
        binder: impl Into<crate::ccl::Name>,
        domain: Self,
        codomain: Self,
        fun_kind: FunKind,
    ) -> Self {
        let binder = binder.into();
        if crate::ccl::subst::codomain_depends_on(&binder, &codomain) {
            Type::pi_kinded_in(vars, binder, domain, codomain, fun_kind)
        } else {
            Type::Fun {
                binder: FunBinder::None,
                fun_kind,
                domain: Box::new(domain),
                codomain: Box::new(codomain),
                capabilities: crate::ccl::capabilities::Capabilities::none(),
            }
        }
    }
    /// The argument type of a lambda over `params`, each a parameter's name and type: the
    /// product of the types, where the product of one type is that type and of none is the
    /// unit. Two or more make a dependent tuple, a later parameter's type reading the earlier
    /// ones by name, which is the plain tuple when none does ([`Type::dep_tuple`]).
    pub fn params_domain(params: Vec<(crate::ccl::Name, Self)>) -> Self {
        let mut params = params;
        match params.len() {
            0 => Type::Base(BaseType::Unit),
            1 => params.pop().expect("one parameter").1,
            _ => Type::dep_tuple(params.into_iter().map(|(n, t)| (Some(n), t)).collect()),
        }
    }

    /// The type of a lambda over `params` whose body has type `codomain`, which reads the
    /// parameters by name: a function of [`Type::params_domain`].
    ///
    /// One parameter binds the whole input ([`Type::fun_over`]). Any other number is a
    /// parameter list ([`FunBinder::Parameters`]), each read by the parameter's name; a codomain
    /// reading none of them leaves them unnamed, the list's length kept. A function with no
    /// parameters takes the empty list, its domain unit.
    pub fn fun_of_params(
        params: Vec<(crate::ccl::Name, Self)>,
        codomain: Self,
        fun_kind: FunKind,
    ) -> Self {
        match params.len() {
            1 => {
                let (name, domain) = params.into_iter().next().expect("one parameter");
                Type::fun_over(name, domain, codomain, fun_kind)
            }
            _ => {
                let names: Vec<Option<crate::ccl::Name>> =
                    params.iter().map(|(n, _)| Some(n.clone())).collect();
                let domain = Type::params_domain(params);
                Type::fun_binding(FunBinder::Parameters(names), domain, codomain, fun_kind)
            }
        }
    }

    /// The function of `binder` that `codomain` is: `binder` bound over the codomain, its
    /// references closed into indices, where the codomain reads it, and unnamed otherwise
    /// ([`Type::fun_over`] for any [`FunBinder`]; [`FunBinder::unread`]).
    pub fn fun_binding(binder: FunBinder, domain: Self, codomain: Self, fun_kind: FunKind) -> Self {
        let binder = if crate::ccl::subst::binder_reads(&binder, &codomain)
            || (binder.parameter_count().is_some() && matches!(domain.former(), Type::DepTuple(_)))
        {
            binder
        } else {
            binder.unread()
        };
        let codomain = crate::ccl::subst::close_at_binder(
            &mut Closed::default(),
            &binder,
            &codomain,
            crate::ccl::Ids::Fresh,
        );
        Type::Fun {
            binder,
            fun_kind,
            domain: Box::new(domain),
            codomain: Box::new(codomain),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        }
    }

    /// [`Self::fun_over_in`] outside every typing run, through
    /// [`Closed`](crate::ccl::infer::solver::Closed).
    pub fn fun_over(
        binder: impl Into<crate::ccl::Name>,
        domain: Self,
        codomain: Self,
        fun_kind: FunKind,
    ) -> Self {
        Self::fun_over_in(&mut Closed::default(), binder, domain, codomain, fun_kind)
    }

    /// The family `\\𝑘₀: 𝐾₀, … -> body` ([`Type::Family`]), closing the body's references
    /// to the binders by name into indices, as [`Type::pi`] closes a codomain.
    pub fn family(vars: &mut dyn Vars, binders: Vec<(crate::ccl::Name, Self)>, body: Self) -> Self {
        Self::family_with_ids(vars, binders, body, crate::ccl::Ids::Fresh)
    }

    /// [`Type::family`], the terms its closing copies copied as `ids` says.
    pub(crate) fn family_with_ids(
        vars: &mut dyn Vars,
        binders: Vec<(crate::ccl::Name, Self)>,
        body: Self,
        ids: crate::ccl::Ids,
    ) -> Self {
        let names: Vec<Option<crate::ccl::Name>> =
            binders.iter().map(|(n, _)| Some(n.clone())).collect();
        let body = crate::ccl::subst::close_pi_binders(vars, &names, &body, ids);
        Type::Family {
            binders: binders.into_iter().map(|(n, t)| (Some(n), t)).collect(),
            body: Box::new(body),
        }
    }

    /// A **feed channel**'s type — the append-law history over `domain`, rendered
    /// `feed(domain ⤇ value)`.
    ///
    /// Argument order is `as_feed`'s return order, so a round trip reads the same way in
    /// both directions.
    pub fn feed(domain: Self, value: Self) -> Self {
        Self::history(domain, value, HistoryKind::Append)
    }

    /// A **mutable variable**'s type — the overwrite-law history, rendered
    /// `Mut(value, domain)`.
    ///
    /// Argument order matches [`Type::feed`] and [`Type::as_feed`] rather than the
    /// rendering, so the two constructors do not disagree about which slot comes first.
    pub fn mutable(domain: Self, value: Self) -> Self {
        Self::history(domain, value, HistoryKind::Overwrite)
    }

    /// A history at an explicit [`HistoryKind`], for a rebuild carrying the kind it
    /// replaces.
    ///
    /// The function is unnamed: no value reads its position. A history holds its data
    /// function as a [`Type::Fun`], so the function's binding rules, closing included
    /// ([`Type::pi_kinded`]), are the history's too.
    pub fn history(domain: Self, value: Self, history_kind: HistoryKind) -> Self {
        Self::history_over(Type::data_fun(domain, value), history_kind)
    }

    /// A history whose value at position `key` may read `key`: the function
    /// `(key : domain) ⤇ value`, closed over `key` as [`Type::pi_kinded`] closes.
    pub fn history_keyed(
        solver: &mut Solver,
        key: impl Into<crate::ccl::Name>,
        domain: Self,
        value: Self,
        history_kind: HistoryKind,
    ) -> Self {
        Self::history_over(
            Type::pi_kinded_in(solver, key, domain, value, FunKind::Data(None)),
            history_kind,
        )
    }

    /// The history denoting `function`, an unrefined data function. The one place a history
    /// is built: a rebuild that maps a history's function comes through here with the
    /// function it built.
    pub fn history_over(function: Self, history_kind: HistoryKind) -> Self {
        debug_assert!(
            matches!(function, Type::Fun { .. }),
            "a history denotes an unrefined data function `domain ⤇ value`, got {function}"
        );
        Type::History {
            function: Box::new(function),
            history_kind,
        }
    }

    /// The `(domain, value)` of this history's function, the value in its stored form: closed
    /// over the function's binder where the function names one. `None` if this is not a history.
    pub fn history_parts(&self) -> Option<(&Type, &Type, HistoryKind)> {
        let Type::History {
            function,
            history_kind,
        } = self.peel_refinements()
        else {
            return None;
        };
        let Type::Fun {
            domain, codomain, ..
        } = function.as_ref()
        else {
            unreachable!("a history denotes an unrefined function, got {function}")
        };
        Some((domain, codomain, *history_kind))
    }

    /// This type's [`FunKind`] if it is a function, looking through refinements.
    ///
    /// A refined function (`{Fun | p}`) still carries a kind, and a match on the
    /// bare type drops it, so every reader that wants the kind wants this.
    pub fn fun_kind(&self) -> Option<&FunKind> {
        // A function's kind is its shape's, under the type `let`s around it.
        match self.former() {
            Type::Fun { fun_kind, .. } => Some(fun_kind),
            Type::Poly(p) if p.is_generalized() => p.body.fun_kind(),
            _ => None,
        }
    }

    /// Helper for creating a non-dependent **data** function type
    /// (`name: None`, `kind: Data`) — a collection `domain ⤇ codomain`.
    pub fn data_fun(domain: Self, codomain: Self) -> Self {
        Type::Fun {
            binder: FunBinder::None,
            fun_kind: FunKind::Data(None),
            domain: Box::new(domain),
            codomain: Box::new(codomain),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        }
    }

    /// The annotation on an unboxed loop source. Its index stays in scope while inference
    /// determines the element at that index.
    pub(crate) fn loop_source(domain: Type) -> Self {
        Self::Fun {
            binder: FunBinder::Whole(crate::ccl::Name::fresh("__src_k")),
            fun_kind: FunKind::Data(None),
            domain: Box::new(domain),
            codomain: Box::new(Self::Hole),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        }
    }

    /// A **consumer's** collection function standing at `level`: data by construction,
    /// polymorphic in the slot ([`FunKind::fresh_data_at`]) so a plain collection and a sum
    /// satisfy it alike.
    pub fn consumer_fun(
        solver: &mut Solver,
        level: crate::ccl::infer_var::Level,
        telescope: &crate::ccl::infer_var::Telescope,
        domain: Self,
        codomain: Self,
    ) -> Self {
        let fun_kind = FunKind::fresh_data_at(solver, level, telescope);
        // The parts sit under the binders the kind may come to have.
        InferVar::place_parts_under(solver, &domain, &fun_kind);
        InferVar::place_parts_under(solver, &codomain, &fun_kind);
        Type::Fun {
            binder: FunBinder::None,
            fun_kind,
            domain: Box::new(domain),
            codomain: Box::new(codomain),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        }
    }

    /// `rebuilt` wearing the sum `exemplar` carries, or `rebuilt` unchanged where there is
    /// none to put back.
    ///
    /// **A sum is a fact about a node, not about its parts.** The binder rides the kind and
    /// the codomain mentions no witness, so nothing a reconstruction reads from a node's
    /// children says its morphism is a collection over one — the lambda rule builds a
    /// compute Pi, and the point-free construction builds a plain function. Every pass that
    /// rebuilds a Σ-typed node therefore has to put the wrapper back from what the node
    /// records, and did so three times with the guard written out each time.
    ///
    /// The domain and codomain still come from `rebuilt`, so a genuine disagreement about
    /// either survives whatever comparison follows.
    pub fn sum_like(vars: &mut dyn Vars, exemplar: &Type, rebuilt: Type) -> Type {
        match (exemplar.sum(), rebuilt.domain(), rebuilt.codomain()) {
            (Some(_), Some(d), Some(c)) => Type::fun_like_in(vars, exemplar, d, c),
            _ => rebuilt,
        }
    }

    /// Rebuild a function type copying `name` and `kind` from an `exemplar`
    /// `Fun`, so a downstream rebuild (lambda elimination, inlining, planning)
    /// can never silently flip a data function to compute or drop its Pi binder. A
    /// non-`Fun` exemplar yields a plain `Compute` function type with no binder —
    /// the safe default at a site with no function type to copy from.
    ///
    /// **A feed channel is a function too**, before `channelize` has made it one: a
    /// [`HistoryKind::Append`] history states the collection `domain ⤇ value`, and
    /// `channelize::erase_chan_domains_in_type` erases it to exactly that. A pass that
    /// rebuilds around a still-unerased place type — the chain a per-iteration feed becomes —
    /// has a kind to copy, and taking the `Compute` default there declares a collection a
    /// compute function. ([`HistoryKind::Overwrite`] is not this case: a mutable variable's
    /// place type erases to its *value*, so it states no function type to copy.)
    ///
    /// **A sum is a function.** `Σ (𝑤 : 𝐾). (𝑤 ⤇ 𝑉)` is a collection exactly as `𝐷 ⤇ 𝑉`
    /// is; the witness binder only says its domain is whichever candidate was taken. So
    /// a sum exemplar rebuilds its *body* and puts the result back under the same
    /// witness — dropping that binder is the same silent loss as flipping the kind, and
    /// it is worse, because the rebuilt domain is usually the witness itself and a
    /// `WitnessRef` outside its binder means nothing at all.
    pub fn fun_like_in(vars: &mut dyn Vars, exemplar: &Type, domain: Self, codomain: Self) -> Self {
        match exemplar {
            Type::Fun {
                binder,
                fun_kind,
                capabilities,
                ..
            } => {
                // The exemplar's kind is copied as it stands, variable included: a
                // variable *is* the kind at that position, and reading what the solver has
                // recorded on it would make a rebuild depend on when it ran.
                // Construction closes (see [`Type::pi`]): a rebuild computes
                // its codomain from node types, which reference the binder by
                // name. Idempotent on a codomain extracted from a closed
                // function — its references are already indices.
                let codomain = crate::ccl::subst::close_at_binder(
                    vars,
                    binder,
                    &codomain,
                    crate::ccl::Ids::Fresh,
                );
                Type::Fun {
                    binder: binder.clone(),
                    fun_kind: fun_kind.clone(),
                    domain: Box::new(domain),
                    codomain: Box::new(codomain),
                    capabilities: capabilities.clone(),
                }
            }
            Type::History {
                history_kind: HistoryKind::Append,
                ..
            } => Type::data_fun(domain, codomain),
            // A function under type `let`s is the function it holds.
            Type::Let(l) => Self::fun_like_in(vars, &l.body, domain, codomain),
            _ => Type::fun(domain, codomain),
        }
    }

    /// [`Self::fun_like_in`] outside every typing run, through
    /// [`Closed`](crate::ccl::infer::solver::Closed).
    pub fn fun_like(exemplar: &Type, domain: Self, codomain: Self) -> Self {
        Self::fun_like_in(&mut Closed::default(), exemplar, domain, codomain)
    }

    /// Is this a type inference has yet to determine — a [`Type::Hole`] placeholder
    /// or an unsolved [`Type::Infer`] variable?
    ///
    /// The rebuilding constructors below refuse to build a function type over one:
    /// a type derived from a placeholder is a guess, and `Hole` is the answer
    /// inference can still fill.
    pub fn is_unresolved(&self) -> bool {
        self.is_unresolved_variable()
            || matches!(
                self,
                Type::Hole | Type::SharedHole(_) | Type::BoundedHole(_)
            )
    }

    /// An unresolved type variable, whether its run is still active or has closed it.
    pub fn is_unresolved_variable(&self) -> bool {
        matches!(
            self,
            Type::Infer(_) | Type::BarrierHole(_) | Type::Undetermined(_)
        )
    }

    /// [`Self::fun_like`], returning [`Type::Hole`] when either side is unresolved.
    ///
    /// The rebuilding passes set a result type only where concrete type information
    /// is available, leaving `Hole` for inference to fill rather than committing to a
    /// type built from one.
    pub fn fun_like_or_hole(
        vars: &mut dyn Vars,
        exemplar: &Type,
        domain: &Type,
        codomain: &Type,
    ) -> Self {
        if domain.is_unresolved() || codomain.is_unresolved() {
            Type::Hole
        } else {
            Type::fun_like_in(vars, exemplar, domain.clone(), codomain.clone())
        }
    }

    /// [`Self::fun`] — a `Compute` function with no Pi binder — returning
    /// [`Type::Hole`] when either side is unresolved.
    ///
    /// Callers are the sites where `Compute` is the answer rather than a default: the
    /// type a built-in carries when it stands in a node's function slot (`zip`,
    /// `curry`, `const`, `apply`, an aggregate). Such a built-in transforms morphisms
    /// and has no data behind it, and whatever kind does matter rides the `codomain`
    /// the caller computed. Rebuilding a morphism's own type is the other case and
    /// takes [`Self::fun_like_or_hole`]; `Compute` there reads a collection as a
    /// compute function and strands its consumer.
    pub fn compute_fun_or_hole(domain: &Type, codomain: &Type) -> Self {
        if domain.is_unresolved() || codomain.is_unresolved() {
            Type::Hole
        } else {
            Type::fun(domain.clone(), codomain.clone())
        }
    }

    /// Build `base` narrowed by `refinements` — **the** way to construct a
    /// [`Type::Refinement`], establishing both of its invariants.
    ///
    /// Empty `refinements` yields `base` unrefined (a position claiming nothing is
    /// its base type), and a `base` that is already refined has its refinements
    /// merged in rather than stacked on top, so refinement sets never nest.
    /// Flattening is sound because every refinement at a position restricts the same
    /// underlying element: a refinement narrows which values inhabit a type, it
    /// does not change them, so an outer refinement's [`REFINEMENT_BINDER`] ranges
    /// over exactly the values the inner one does.
    pub fn refined(base: Type, refinements: RefinementSet) -> Type {
        if refinements.is_empty() {
            return base;
        }
        // **A predicate's own `let`s are the type's.** A transparent `let` at a predicate's root
        // binds a definition that reads no element, which is a type `let` around the refined
        // type ([`TypeLet::refinement_under`] is the other direction), so it stands there.
        if refinements.iter().any(|r| root_let(&r.predicate).is_some()) {
            let _f = crate::ccl::provenance::copy_frame("ty.lift_predicate_let");
            let mut lets: Vec<(crate::ccl::Name, Rc<HeldTerm>)> = Vec::new();
            let mut bare = RefinementSet::new();
            for r in refinements.iter() {
                let mut predicate: &TypedExpr = &r.predicate;
                while let Some((name, definition, body)) = root_let(predicate) {
                    if !lets.iter().any(|(n, _)| n == name) {
                        lets.push((
                            name.clone(),
                            HeldTerm::new(crate::ccl::Duplicate::duplicate(definition)),
                        ));
                    }
                    predicate = body;
                }
                bare.insert(if std::ptr::eq(predicate, r.predicate.term()) {
                    r.clone()
                } else {
                    Refinement::born(HeldTerm::derived(
                        crate::ccl::Duplicate::duplicate(predicate),
                        &r.predicate,
                    ))
                });
            }
            return lets
                .into_iter()
                .rev()
                .fold(Type::refined(base, bare), |ty, (name, definition)| {
                    TypeLet::innermost(name, definition, ty)
                });
        }
        match base {
            Type::Refinement(inner, existing) => {
                Type::Refinement(inner, existing.union(&refinements))
            }
            // A type `let` over the base stays at the position holding the reads of its binder,
            // which is the refinement's: the refinements join the ones under it. A refinement
            // added here reads no binder of the `let`, which is bound in the base alone.
            Type::Let(l) => {
                let TypeLet {
                    name,
                    definition,
                    body,
                    ..
                } = Rc::unwrap_or_clone(l);
                TypeLet::wrap(name, definition, Type::refined(body, refinements))
            }
            bare => Type::Refinement(Box::new(bare), refinements),
        }
    }

    /// [`Type::refined`] with a single refinement — the common case at a site that
    /// mints one predicate.
    pub fn refined_one(base: Type, refinement: Refinement) -> Type {
        Type::refined(base, RefinementSet::one(refinement))
    }

    /// The refinements carried at this position — empty for an unrefined type, so a
    /// caller can compare or filter what two positions demand without
    /// case-splitting on whether either is refined.
    ///
    /// A type `let` over refinements has none of its own at its root: those under it read its
    /// binder, and a caller asking for this position's refinements wants them, which
    /// [`Self::standalone_refinements`] gives. Asserted, so no caller drops them silently.
    #[track_caller]
    pub fn refinements(&self) -> &[Refinement] {
        match self {
            Type::Refinement(_, refinements) => refinements.as_slice(),
            Type::Let(_) => {
                debug_assert!(
                    !matches!(TypeLet::peel(self).1, Type::Refinement(..)),
                    "refinements read at a type `let`, which holds them: \
                     `standalone_refinements` gives them with the definitions they read"
                );
                &[]
            }
            _ => &[],
        }
    }

    /// The refinements at this node itself, for a walk over a type's structure: a type `let`
    /// holds none at its own node, its body being its child.
    pub fn own_refinements(&self) -> &[Refinement] {
        match self {
            Type::Refinement(_, refinements) => refinements.as_slice(),
            _ => &[],
        }
    }

    /// This type with the type `let`s at its root moved into each part that reads them
    /// ([`TypeLet::innermost_each`]): a function's, a product's, a variant's, a nominal type's, a
    /// history's, a split's, a family's, or a refinement's base, so its shape
    /// stands at the root and a part taken out of it stands alone. A `let` the refinements read stays around
    /// them, and a definition reading a binder by index stays where it is, since moved under the
    /// function's binder its indices would count one more.
    pub fn lets_distributed(&self) -> Cow<'_, Type> {
        let (lets, under) = TypeLet::peel(self);
        if lets.is_empty() || lets.iter().any(|l| reads_an_index(&l.definition)) {
            return Cow::Borrowed(self);
        }
        fn go(lets: &[&TypeLet], ty: &Type) -> Type {
            match ty {
                Type::Refinement(base, refinements) => {
                    let read = refinements
                        .iter()
                        .flat_map(crate::ccl::subst::refinement_free_vars)
                        .any(|n| lets.iter().any(|l| l.name == n));
                    if read {
                        TypeLet::innermost_each(lets, ty.clone())
                    } else {
                        Type::Refinement(Box::new(go(lets, base)), refinements.clone())
                    }
                }
                Type::Fun {
                    binder,
                    fun_kind,
                    domain,
                    codomain,
                    capabilities,
                } => {
                    // A sum's candidates stand where its domain does, outside its binders.
                    let mut fun_kind = fun_kind.clone();
                    for w in fun_kind.witnesses_mut() {
                        for t in w.types_mut() {
                            *t = TypeLet::innermost_each(lets, std::mem::replace(t, Type::Hole));
                        }
                    }
                    Type::Fun {
                        binder: binder.clone(),
                        fun_kind,
                        domain: Box::new(TypeLet::innermost_each(lets, (**domain).clone())),
                        codomain: Box::new(TypeLet::innermost_each(lets, (**codomain).clone())),
                        capabilities: capabilities.clone(),
                    }
                }
                Type::Tuple(components) => Type::Tuple(
                    components
                        .iter()
                        .map(|c| TypeLet::innermost_each(lets, c.clone()))
                        .collect(),
                ),
                Type::Record(fields) => Type::Record(
                    fields
                        .iter()
                        .map(|(label, c)| (label.clone(), TypeLet::innermost_each(lets, c.clone())))
                        .collect(),
                ),
                // A definition reads no component's binder, so it stands in a component as it
                // does around the tuple.
                Type::DepTuple(components) => Type::DepTuple(
                    components
                        .iter()
                        .map(|(n, c)| (n.clone(), TypeLet::innermost_each(lets, c.clone())))
                        .collect(),
                ),
                Type::Variant(arms, openness) => Type::Variant(
                    arms.iter()
                        .map(|(tag, c)| (tag.clone(), TypeLet::innermost_each(lets, c.clone())))
                        .collect(),
                    *openness,
                ),
                Type::Nominal(decl, args) => Type::Nominal(
                    Rc::clone(decl),
                    args.iter()
                        .map(|a| TypeLet::innermost_each(lets, a.clone()))
                        .collect(),
                ),
                Type::History {
                    function,
                    history_kind,
                } => Type::History {
                    function: Box::new(go(lets, function)),
                    history_kind: *history_kind,
                },
                Type::Split { input, output } => Type::Split {
                    input: Box::new(TypeLet::innermost_each(lets, (**input).clone())),
                    output: Box::new(TypeLet::innermost_each(lets, (**output).clone())),
                },
                // A definition reads no binder of the family, so it stands in the body as it
                // does around the family.
                Type::Family { binders, body } => Type::Family {
                    binders: binders
                        .iter()
                        .map(|(n, d)| (n.clone(), TypeLet::innermost_each(lets, d.clone())))
                        .collect(),
                    body: Box::new(TypeLet::innermost_each(lets, (**body).clone())),
                },
                other => TypeLet::innermost_each(lets, other.clone()),
            }
        }
        Cow::Owned(go(&lets, under))
    }

    /// The refinements at this position, under the type `let`s at its root, each standing
    /// alone with the definitions it reads ([`TypeLet::refinement_under`]).
    pub fn standalone_refinements(&self) -> Vec<Refinement> {
        let (lets, under) = TypeLet::peel(self);
        let refinements = match under {
            Type::Refinement(_, refinements) => refinements.as_slice(),
            _ => &[],
        };
        refinements
            .iter()
            .map(|r| TypeLet::refinement_under(&lets, r))
            .collect()
    }
    /// This type with each witness in `renaming`'s domain replaced by the one it maps to —
    /// **binders included**, so a sum whose binder is renamed is α-converted rather than
    /// having its body's occurrences captured by a name it no longer introduces. The
    /// identity when `renaming` is empty.
    pub fn rename_witnesses(&self, renaming: &WitnessRenaming) -> Type {
        if renaming.is_empty() {
            return self.clone();
        }
        match self {
            // **A reference is a name, so a rename is the whole rewrite.** What the binder
            // ranges over lives on the binder; there is no copy here to carry across.
            Type::WitnessRef(w) => Type::WitnessRef(*renaming.get(w).unwrap_or(w)),
            // An function's slot binders rename with their occurrences — a sum whose binder
            // is renamed is α-converted rather than having its domain's occurrences
            // captured by a name it no longer introduces.
            Type::Fun {
                binder,
                fun_kind: FunKind::Data(Some(ws)),
                domain,
                codomain,
                capabilities,
            } => Type::Fun {
                binder: binder.clone(),
                fun_kind: FunKind::Data(Some(Rc::new(
                    ws.iter()
                        .map(|w| {
                            Witness::with_id(
                                renaming.get(w.id()).cloned().unwrap_or_else(|| *w.id()),
                                w.type_kind().map_children(|t| t.rename_witnesses(renaming)),
                            )
                        })
                        .collect(),
                ))),
                domain: Box::new(domain.rename_witnesses(renaming)),
                codomain: Box::new(codomain.rename_witnesses(renaming)),
                capabilities: capabilities.clone(),
            },
            other => {
                let mut out = other.clone();
                out.walk_children_mut(|t| *t = t.rename_witnesses(renaming));
                out
            }
        }
    }

    /// Look through every outer [`Type::Refinement`] layer, returning the bare
    /// structural type underneath. Borrowing and non-allocating; refinements
    /// nested inside the structure are left in place.
    ///
    /// **A shape test looks through a refinement**, and that is not leniency: a
    /// refinement is a claim about a value, not part of the shape carrying it, so
    /// `{(𝐷 ⇒ 𝑉) | 𝑝}` *is* a function and `{Mut(𝑉, 𝐷) | 𝑝}` *is* a mutable variable.
    /// Anything that dispatches on or destructures a shape peels first — including
    /// the place accessors below.
    ///
    /// The all-depths counterpart, [`crate::ccl::ccl_utils::strip_refinements`],
    /// is a different operation: it drops claims rather than looking past them,
    /// allocates, and is only meaningful on a resolved type. It is the wrong tool
    /// for a shape test, and the difference is not cosmetic — it erases
    /// refinements at every depth, a Σ's candidate domains included, and a
    /// candidate's refinement is the program's filter. Reading a domain out of a
    /// deep-stripped copy drops that filter, and with it the `Restrict` it would
    /// have compiled to.
    /// **The fun kind of the function this type may be** — a function's own, or the slot a
    /// variable carries for whatever function it turns out to stand for.
    ///
    /// A variable answers too, which is what carries a fun kind along a variable-to-variable
    /// edge: a collection reaching `?a` and `?a` flowing into `?b` puts that collection below
    /// `?b`'s kind as well, without either edge having to know what the variables are.
    pub fn fun_kind_of(&self) -> Option<FunKind> {
        match self.former() {
            Type::Fun { fun_kind, .. } => Some(fun_kind.clone()),
            Type::Infer(v) => Some(FunKind::Var(Rc::clone(v.fun_kind()))),
            _ => None,
        }
    }

    /// The parameter and the index arguments at this occurrence.
    pub(crate) fn applied_parameter(&self) -> Option<(&TypeParam, &[FamilyArg])> {
        match self {
            Type::Param(parameter) => Some((parameter, &[])),
            Type::FamilyApp(app) => Some((&app.param, &app.args)),
            _ => None,
        }
    }

    /// Whether the outer type has no function kind, regardless of its parameters.
    /// A parameter, projection, or unresolved type can still denote a function.
    pub(crate) fn has_no_fun_kind(&self) -> bool {
        match self {
            Type::Refinement(base, _) => base.has_no_fun_kind(),
            Type::Let(ty) => ty.body.has_no_fun_kind(),
            Type::CollectionProjection(projection) => {
                projection
                    .witness()
                    .is_some_and(|witness| match witness.range.as_ref() {
                        TypeKind::UIntRanges => true,
                        TypeKind::Enumerated(choices) => choices.iter().all(Type::has_no_fun_kind),
                        _ => false,
                    })
            }
            Type::Base(_)
            | Type::UIntRange(_)
            | Type::Tuple(_)
            | Type::OpenTuple(_)
            | Type::DepTuple(_)
            | Type::Record(_)
            | Type::Variant(..)
            | Type::DataSource(_)
            | Type::ChanDom(..)
            | Type::Txn(_)
            | Type::History { .. }
            | Type::Nominal(..) => true,
            Type::Fun { .. }
            | Type::Hole
            | Type::SharedHole(_)
            | Type::BoundedHole(_)
            | Type::BarrierHole(_)
            | Type::Infer(_)
            | Type::Undetermined(_)
            | Type::WitnessRef(_)
            | Type::Param(_)
            | Type::FamilyApp(_)
            | Type::Family { .. }
            | Type::Poly(_)
            | Type::Split { .. } => false,
        }
    }

    /// Does a refinement ride anywhere in this type — at this position or under
    /// it?
    ///
    /// The question a pass asks before rewriting a term the type holds a copy
    /// of: a predicate is a term riding a type slot, and a pass that rewrites
    /// the term copy alone leaves the two unequal where inference dedups them by
    /// structural equality (`crate::ccl::anf`, the refined `Cast` contract).
    pub fn carries_refinement(&self) -> bool {
        self.holds_type(&|ty| matches!(ty, Type::Refinement(..)))
    }

    /// The type whose shape this one has: a nominal type's
    /// [`representation`](crate::ccl::nominal::NominalDecl::representation), and every other
    /// type itself.
    ///
    /// A nominal type keeps its name to operator conversion, so a pass that reads a value's
    /// shape, rather than relating its type, reads it through this
    /// (`src/ccl/design/nominal-types.md`, "After inference"). Only the head is replaced:
    /// a nominal type inside the representation is read through again where a walk reaches
    /// it.
    pub fn structure_in(&self, vars: &mut dyn Vars) -> Cow<'_, Type> {
        match self {
            Type::Nominal(decl, args) => Cow::Owned(decl.representation(vars, args)),
            _ => Cow::Borrowed(self),
        }
    }

    /// [`Self::structure_in`] outside every typing run, through
    /// [`Closed`](crate::ccl::infer::solver::Closed).
    pub fn structure(&self) -> Cow<'_, Type> {
        self.structure_in(&mut Closed::default())
    }

    /// Whether this holds no inference variable and no type parameter: a type an instance head
    /// can be matched against.
    pub fn names_no_variable(&self) -> bool {
        if matches!(
            self,
            Type::Infer(_)
                | Type::Param(_)
                | Type::FamilyApp(_)
                | Type::BarrierHole(_)
                | Type::Hole
                | Type::SharedHole(_)
                | Type::Undetermined(_)
        ) {
            return false;
        }
        let mut closed = true;
        self.walk_children(|child| closed &= child.names_no_variable());
        closed
    }

    /// Whether a [`Type::Nominal`] occurs anywhere in this type.
    pub fn mentions_nominal(&self) -> bool {
        self.holds_type(&|ty| matches!(ty, Type::Nominal(..)))
    }

    /// The type under the type `let`s and the refinements at this type's root: the former it
    /// is built by (a function, a product, a base, …), for a caller that tests which one. Its
    /// parts may read the `let`s' binders, so a caller taking a part out of it takes it from
    /// [`Self::lets_distributed`] instead.
    pub fn former(&self) -> &Type {
        TypeLet::peel(self).1.peel_refinements()
    }

    pub fn peel_refinements(&self) -> &Type {
        match self {
            // One layer suffices: `Type::refined` flattens, so a refinement's
            // base is never itself refined.
            Type::Refinement(inner, _) => inner,
            // A type `let` decorates the shape under it as a refinement does: where the bare
            // shape reads none of the `let`s' binders (their reads are in the refinements' own
            // predicates), it is the shape, with no binding to keep.
            Type::Let(_) => {
                let (lets, under) = TypeLet::peel(self);
                let bare = under.peel_refinements();
                let reads = crate::ccl::subst::type_free_vars(bare);
                if lets.iter().any(|l| reads.contains(&l.name)) {
                    self
                } else {
                    bare
                }
            }
            other => other,
        }
    }

    /// The value type of the mutable variable this denotes, or `None` if it is not
    /// one.
    ///
    /// A mutable variable is a [`HistoryKind::Overwrite`] history `Mut(𝑉, 𝐷)`, and
    /// this is `𝑉` — what one read of it yields. A feed channel is deliberately
    /// *not* one ([`Type::as_feed`]): it reads as its whole collection, so the two are
    /// never interchangeable at a read.
    pub fn mut_value_type(&self) -> Option<&Type> {
        match self.history_parts() {
            Some((_, value, HistoryKind::Overwrite)) => Some(value),
            _ => None,
        }
    }

    /// The `(domain, value)` of the feed channel this denotes, or `None` if it is
    /// not one.
    ///
    /// A channel is a [`HistoryKind::Append`] history, and what a read of it yields
    /// is the whole read view `domain ⤇ value` — hence the pair, where
    /// [`Type::mut_value_type`] returns a single value type. The value is in its stored
    /// form, closed over the function's binder where the value depends on its key; the read
    /// function itself is [`Type::read_view`].
    pub fn as_feed(&self) -> Option<(&Type, &Type)> {
        match self.history_parts() {
            Some((domain, value, HistoryKind::Append)) => Some((domain, value)),
            _ => None,
        }
    }

    /// The exact type of an ordinary value read. Mutable variables yield their
    /// value and Feeds yield their collection. Value refinements are retained.
    pub fn read_value_type(&self) -> &Type {
        self.as_place().map_or(self, |place| place.value)
    }

    /// This type as a place, with its kind and the type a read of it has, or `None` for a
    /// value type.
    pub fn as_place(&self) -> Option<crate::ccl::place::PlaceType<'_>> {
        use crate::ccl::place::{PlaceKind, PlaceType};
        // The place is read in this type's own parts, so none stands under a type `let`.
        debug_assert!(
            !matches!(self.peel_refinements(), Type::Let(_))
                || !matches!(self.former(), Type::History { .. }),
            "a place type under a type `let`: {self}"
        );
        match self.peel_refinements() {
            Type::History {
                history_kind: HistoryKind::Overwrite,
                ..
            } => {
                let (domain, value, _) = self
                    .history_parts()
                    .expect("an overwrite history holds a value");
                Some(PlaceType {
                    kind: if domain.is_txn() {
                        PlaceKind::Cell
                    } else {
                        PlaceKind::Mutable
                    },
                    value,
                })
            }
            Type::History {
                function,
                history_kind: HistoryKind::Append,
            } => Some(PlaceType {
                kind: PlaceKind::Deferred,
                value: function,
            }),
            _ => None,
        }
    }

    /// The **read view** of this type: what a reference to it denotes when read, with
    /// refinement tags looked through and a place type resolved to the state behind it.
    ///
    /// The view is kind-specific. A mutable variable reads as one value
    /// ([`Type::mut_value_type`]); a feed channel reads as the whole collection it has
    /// accumulated, the data function `domain ⤇ value` ([`Type::as_feed`]). Anything else
    /// is its own read view, which makes this idempotent. Emit's `read_through` is the
    /// deref a reader applies while inference runs; this is the post-inference
    /// counterpart, with no solver left to defer to.
    ///
    /// **No read view carries a Σ.** A history's function is `Data(None)`, with no witness
    /// binders, so a consumer reading witness binders off a channel's read view finds none —
    /// because a place holds none, not because the view dropped them.
    pub fn read_view(&self) -> Cow<'_, Type> {
        let mut peeled = self.peel_refinements();
        while let Some(value) = peeled.mut_value_type() {
            peeled = value.peel_refinements();
        }
        match peeled {
            // The function is the read view, its binder included: the row at `𝑘` reads `𝑘`.
            Type::History {
                function,
                history_kind: HistoryKind::Append,
            } => Cow::Borrowed(function),
            other => Cow::Borrowed(other),
        }
    }

    /// Whether this type names a mutable or deferred place.
    pub fn is_place(&self) -> bool {
        self.as_place().is_some()
    }

    /// Whether this denotes a **collection**: a data function, which the runtime sweeps.
    ///
    /// A compute function tiles at a function extent too and is not swept, so [`FunKind`]
    /// separates the two. A refinement is a fact about the value rather than a different
    /// shape, so it peels first, and a filtered collection is a collection.
    pub fn is_collection(&self) -> bool {
        matches!(
            self.former(),
            Type::Fun {
                fun_kind: FunKind::Data(..),
                ..
            }
        )
    }

    /// The type of a **list**: a dependent sum `Σ (𝐷: UIntRanges). 𝐷 ⤇ elem` — a
    /// *type*-witness whose kind is every index range ([`TypeKind::UIntRanges`]), so
    /// the length is the witness **domain** rather than a separate scalar value, and
    /// `len` is a property of that domain. An `Array` reaches it as `box(arr)`, whose
    /// one-candidate sum `Σ (𝐷 ∈ {0..k}). 𝐷 ⤇ elem` is contained by plain type-kind
    /// containment: `{0..k} ⊆ UIntRanges`. The `box` is not optional — without it there
    /// is no edge at all (`src/ccl/design/type-inference.md`, "Only a term builds a sum").
    ///
    /// There is no `{𝑖 | 𝑖 < 𝑛}` domain refinement: the *kind* already
    /// says "a dense prefix range", so nothing needs saying about the elements — and
    /// a filtered range, being a `Refinement` rather than a `UIntRange`, is excluded
    /// by construction rather than by a gate that must remember not to strip
    /// refinements.
    ///
    /// Contrast a conditional collection, whose kind is a *finite* candidate set
    /// ([`TypeKind::Enumerated`]).
    pub fn list_of(elem: Type) -> Self {
        Type::sum_over(TypeKind::UIntRanges, None, elem)
    }

    /// The type of a **map**: the dependent sum `Σ (𝜎 : SubtypesOf(key)). 𝜎 ⤇ value`.
    ///
    /// Its domain is whichever set of keys the map turned out to hold, and the kind bounds
    /// that set by a type rather than naming its members — so a map keyed by a refined `Int`
    /// satisfies a demand for one keyed by `Int`, and not conversely
    /// ([`TypeKind::SubtypesOf`]). Contrast [`list_of`](Self::list_of), whose
    /// [`UIntRanges`](TypeKind::UIntRanges) takes no parameter, and a conditional collection,
    /// whose candidates are named.
    ///
    /// **The witness function is a Pi**, for the reason [`full_map_of`](Self::full_map_of)
    /// is one: a map's value may depend on its key, so the type declares the binder that
    /// dependence names. `box` puts the same binder on the same position
    /// (`a_boxed_dependent_collection_declares_its_binder_on_the_witness`), so without it
    /// an initializer's dependent codomain has no name here to correspond with and lands
    /// as a bound naming a binder the holder's telescope does not hold
    /// (`src/ccl/design/type-inference.md`, "The invariant"). Coalesce strips a binder the
    /// codomain does not reference, so a non-dependent map renders and compares as
    /// `𝜎 ⤇ 𝑉` either way.
    pub fn map_of(key: Type, value: Type) -> Self {
        Type::sum_over(
            TypeKind::SubtypesOf(Box::new(key)),
            Some(crate::ccl::Name::fresh("__map_k")),
            value,
        )
    }

    /// The type of a **set**: [`map_of`](Self::map_of) at a `unit` value, so the key domain
    /// is the payload and the codomain carries nothing.
    pub fn set_of(key: Type) -> Self {
        Type::map_of(key, Type::Base(BaseType::Unit))
    }

    /// The type of a **full map**: the data function `(𝑘: 𝐾) ⤇ 𝑉`, holding a value for
    /// every key of `𝐾` so a lookup needs no proof of presence. Not a sum
    /// (`src/ccl/design/collections.md`, "Collection type annotations").
    ///
    /// **A Pi, always.** A full map's value may depend on its key — a `groupby`'s group is
    /// `{𝐼 | key(𝑖) == 𝑘} ⤇ 𝑉` — so the type declares the binder that dependence names.
    /// Without one the codomain edge has no name to align the initializer's binder to
    /// ([`crate::ccl::subst::Subst::aligned`]), and the dependent codomain lands as a
    /// bound naming a binder the holder's telescope does not hold
    /// (`src/ccl/design/type-inference.md`, "The invariant"). A codomain that does not
    /// reference the binder is an ordinary function either way, so the Pi costs a
    /// non-dependent full map nothing.
    ///
    /// The binder is **freshly minted**: two annotation sites are two binding sites and the
    /// closure check is a lookup by uid.
    pub fn full_map_of(vars: &mut dyn Vars, key: Type, value: Type) -> Self {
        Type::pi_kinded_in(
            vars,
            crate::ccl::Name::fresh("__map_k"),
            key,
            value,
            FunKind::Data(None),
        )
    }

    /// The type of a **collection**: the dependent sum `Σ (𝐷: Any). 𝐷 ⤇ elem` — a
    /// *type*-witness of [`TypeKind::Type`] (the universe of types). Its domain is an
    /// unknown, unordered, opaque domain, which is what makes it the ⊤ of the kind
    /// order.
    ///
    /// `Type` is that ⊤ and **nothing more**: it admits every type, which is what makes
    /// the edge to ⊤ fall out of the ordinary rule instead of needing a row per kind.
    ///
    /// Reaching this type is [`Builtin::Box`](crate::ccl::Builtin)-mediated like every
    /// other subtyping edge into a sum: a bare
    /// `𝐷 ⤇ 𝑉` is *not* below it, because that edge would build a sum by
    /// subsumption, and a structural top is an upper bound of every pair of data
    /// functions — which is precisely the implicit join the explicit-`box` design
    /// exists to surface (`src/ccl/design/type-inference.md`, "Only a term builds a sum").
    ///
    /// Contrast a conditional collection
    /// ([`TypeKind::Enumerated`] — a *finite* set of candidate domains) and
    /// [`list_of`](Self::list_of) (`TypeKind::UIntRanges` — every index range). This is
    /// the non-enumerable, opaque-domain sibling.
    pub fn collection_of(elem: Type) -> Self {
        Type::sum_over(TypeKind::Type, None, elem)
    }

    /// The domain of the function this type denotes, seeing through a sum's binder.
    ///
    /// **A sum is a function.** `Σ (𝑤 : 𝐾). (𝑤 ⤇ 𝑉)` is the same collection as `𝐷 ⤇ 𝑉`,
    /// with a binder saying its domain is whichever candidate the witness took — so the
    /// domain it reports is that witness. Callers that go on to *rebuild* the function are
    /// safe by construction ([`fun_like`](Self::fun_like) re-closes the binder); a caller
    /// that instead *inspects* the answer must ask whether it is witness-bound before
    /// treating it as a domain it can read (`iterate` does, since an undetermined witness
    /// has no static extent).
    ///
    pub fn domain(&self) -> Option<Type> {
        match self {
            Type::Fun { domain, .. } => Some(domain.as_ref().clone()),
            // A generalized type's structure is its body's, its parameters standing for any type
            // (`src/ccl/design/type-parameters.md`, "Generalized types").
            Type::Poly(p) if p.is_generalized() => p.body.domain(),
            // A type `let`'s structure is its body's, each part under the `let`.
            Type::Let(l) => l.body.domain().map(|d| l.over(d)),
            _ => None,
        }
    }

    /// The codomain of the function this type denotes, seeing through a sum's binder.
    ///
    /// Unlike [`domain`](Self::domain) this is always safe to read: a factored sum shares
    /// one element type across its candidates, so the codomain never mentions the witness.
    pub fn codomain(&self) -> Option<Type> {
        match self {
            Type::Fun { codomain, .. } => Some(codomain.as_ref().clone()),
            Type::Poly(p) if p.is_generalized() => p.body.codomain(),
            Type::Let(l) => l.body.codomain().map(|c| l.over(c)),
            _ => None,
        }
    }

    /// Whether the function this type denotes is indexed by a **witness** rather than by a
    /// written domain — the closed and open spellings of one collection, answered together.
    ///
    /// After `lambda_elim` a collection has two spellings, and which one a reader meets is
    /// a fact about position, not about the collection: the `Σ` sits at the position that
    /// binds the witness, and every interior position carries the sum's *body* with the
    /// witness free (a `Compose` chain composes on codomains, and a `Σ` has none — so
    /// exactly one position per chain can hold the binder). Both spell the same collection,
    /// so a reader asking "is this indexed by a witness" must accept either, and a reader
    /// that tests only the slot silently answers `false` at every interior position.
    ///
    /// Refinements are peeled: a consumer's filter rides the witness (`{𝑤 | 𝑝}`), so a
    /// restricted collection is witness-indexed like an unrestricted one.
    pub fn is_witness_indexed(&self) -> bool {
        let head = {
            let mut t = self;
            while let Type::Refinement(inner, _) = t {
                t = inner;
            }
            t
        };
        head.sum().is_some() || has_free_witness_ref(head, &[])
    }

    /// The kind the witness indexing this collection ranges over — **only where the binder
    /// is**.
    ///
    /// `None` says one of two things, and the difference is what a caller has to think
    /// about: either no witness indexes this collection, or the binder is at an enclosing
    /// position and this is its body ([`is_witness_indexed`](Self::is_witness_indexed)
    /// separates the two). A range belongs to a witness, so the body genuinely cannot
    /// answer: nothing in it names one.
    ///
    /// So a caller needing the kind after inference must read it off a position that binds:
    /// a `box`'s own function type states the sum it introduces, and no rewrite retypes it.
    /// Asking the *node* instead is how a determined witness goes unrecognized wherever the
    /// introduction is interior to a chain.
    pub fn witness_kind(&self) -> Option<TypeKind> {
        match self {
            Type::Refinement(inner, _) => inner.witness_kind(),
            Type::Fun { fun_kind, .. } => fun_kind.witnesses().first().map(Witness::type_kind),
            // Read with the type `let`s in the candidates that read them.
            Type::Let(_) => match self.lets_distributed() {
                Cow::Owned(distributed) if !matches!(distributed, Type::Let(_)) => {
                    distributed.witness_kind()
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// A structural copy with every Σ binder **canonicalized by nesting depth**, so that two
    /// α-equivalent sums compare equal.
    ///
    /// Binder ids are minted per sum and globally unique, which is what lets an occurrence
    /// name its binder after a term has been taken apart. The price is that two sums built by
    /// *different derivations* — an inferred type and a hand-written expected one — are
    /// structurally unequal though they denote the same type. This is the witness counterpart
    /// of [`without_pi_names`](Self::without_pi_names), and exists for the same reason.
    ///
    /// Canonicalization is by **de Bruijn index**, not by erasure: replacing every binder with
    /// one constant would make `Σ 𝑤₁. Σ 𝑤₂. 𝑤₁` and `Σ 𝑤₁. Σ 𝑤₂. 𝑤₂` compare equal, which is
    /// the distinction the ids exist to keep.
    #[cfg(test)]
    pub fn without_witness_binders(&self) -> Type {
        fn go(ty: &Type, scope: &mut Vec<WitnessId>) -> Type {
            use crate::ccl::infer_var::WitnessBinderId;
            match ty {
                // Index from the innermost binder outward, so the name is the *shape* of the
                // reference rather than the identity of what it points at. An occurrence with
                // no binder in scope keeps its own id: it is free, and the free-witness check
                // is what has an opinion about that.
                Type::WitnessRef(w) => match scope.iter().rev().position(|b| b == w) {
                    Some(depth) => Type::WitnessRef(WitnessId(WitnessBinderId(depth as u32))),
                    None => Type::WitnessRef(*w),
                },
                Type::Fun {
                    binder,
                    fun_kind: FunKind::Data(Some(ws)),
                    domain,
                    codomain,
                    capabilities,
                } => {
                    // The slot is a telescope: binder 𝑖's kind is canonicalized under
                    // binders 0‥𝑖−1, the domain and codomain under all of them.
                    let base = scope.len();
                    let mut kinds: Vec<TypeKind> = Vec::new();
                    for w in ws.iter() {
                        kinds.push(w.type_kind().map_children(|t| go(t, scope)));
                        scope.push(*w.id());
                    }
                    let domain = go(domain, scope);
                    let codomain = go(codomain, scope);
                    scope.truncate(base);
                    // De Bruijn *depth* as the binder, which is the whole point of this
                    // canonicalization — so it is a deliberate re-binding rather than a
                    // derivation, and `bound_to` is how it is said.
                    Type::Fun {
                        binder: binder.clone(),
                        fun_kind: FunKind::Data(Some(Rc::new(
                            kinds
                                .into_iter()
                                .enumerate()
                                .map(|(i, k)| {
                                    Witness::bound_to(WitnessBinderId((base + i) as u32), k)
                                })
                                .collect(),
                        ))),
                        domain: Box::new(domain),
                        codomain: Box::new(codomain),
                        capabilities: capabilities.clone(),
                    }
                }
                other => {
                    let mut out = other.clone();
                    out.walk_children_mut(|c| *c = go(c, scope));
                    out
                }
            }
        }
        go(self, &mut Vec::new())
    }

    /// A structural copy with every Pi binder name erased (`Fun.binder → None`)
    /// and every function **kind** canonicalized to `Compute`.
    ///
    /// The binder is load-bearing only inside the type solver (it carries
    /// dependent-refinement correspondences); downstream passes treat function
    /// types structurally and a `Some`/`None` binder is the same type to them.
    /// Use this when comparing types for structural equality across a pass that
    /// does not preserve the cosmetic binder.
    ///
    /// FunKind is normalized for the same reason the binder is: these comparisons
    /// are about domain and codomain structure, not provenance. Elimination does
    /// carry a lambda's kind across (`elim_lambda_kinded`); normalizing here only
    /// keeps the structural asserts (and the feed-operand agreement check) from
    /// comparing it.
    ///
    /// Binder **presence** is all this canonicalizes. It does not reconcile the
    /// two binder-reference coordinates: a refinement spelled as an index and its
    /// name-spelled twin stay unequal here, so the comparisons below hold
    /// only between two types on the same side of a construction boundary. That
    /// is the invariant they are checking, not an assumption they make — a pass
    /// that dropped a binder and left the index behind fails them.
    ///
    /// Under the Barendregt convention the blindness needed at the remaining
    /// call sites (lambda elimination's type-preservation asserts) is exactly
    /// `Some` vs `None`: both compared types descend from one derivation, so
    /// when both carry a binder it is the *same* [`crate::ccl::Name`] (uids are preserved
    /// by every copy in the chain). What elimination does not preserve is
    /// the binder's presence — the rebuilt function types ([`Type::compute_fun_or_hole`],
    /// [`Type::fun`]) are constructed with `name: None`. If those sites ever
    /// preserve binders on rebuilt types, this helper can retire.
    /// `self` with every record's fields and every sum's arms in key order, recursively:
    /// the form two spellings of one type share when they differ only in that order.
    pub fn canonical(&self) -> Type {
        fn sort(ty: &mut Type) {
            ty.walk_children_mut(sort);
            match ty {
                Type::Record(fields) => fields.sort_by(|(a, _), (b, _)| a.cmp(b)),
                Type::Variant(arms, _) => arms.sort_by(|(a, _), (b, _)| a.cmp(b)),
                _ => {}
            }
        }
        let mut ty = self.clone();
        sort(&mut ty);
        ty
    }

    pub fn without_pi_names(&self) -> Type {
        match self {
            Type::Fun {
                binder,
                fun_kind,
                domain,
                codomain,
                ..
            } => Type::Fun {
                // A parameter list's length is shape, not a name.
                binder: binder.unread(),
                // Canonicalize the kind so the comparison is about *shape*. Nothing
                // here says elimination may lose it — `elim_lambda_kinded` carries a
                // lambda's kind across — only that these asserts are checking
                // domain/codomain structure and the Pi binder, not provenance. A sum's
                // binders stay: erasing them would orphan the domain's occurrences, and
                // being a sum is shape, not provenance.
                fun_kind: match fun_kind.witnesses() {
                    [] => FunKind::Compute,
                    ws => FunKind::Data(Some(Rc::new(
                        ws.iter()
                            .map(|w| w.map_types(|t| t.without_pi_names()))
                            .collect(),
                    ))),
                },
                domain: Box::new(domain.without_pi_names()),
                codomain: Box::new(codomain.without_pi_names()),
                capabilities: crate::ccl::capabilities::Capabilities::none(),
            },
            Type::BoundedHole(t) => Type::BoundedHole(Box::new(t.without_pi_names())),
            Type::Tuple(ts) => Type::Tuple(ts.iter().map(|t| t.without_pi_names()).collect()),
            Type::OpenTuple(ts) => {
                Type::OpenTuple(ts.iter().map(|t| t.without_pi_names()).collect())
            }
            Type::DepTuple(cs) => Type::DepTuple(
                cs.iter()
                    .map(|(_, t)| (None, t.without_pi_names()))
                    .collect(),
            ),
            Type::Family { binders, body } => Type::Family {
                binders: binders
                    .iter()
                    .map(|(_, t)| (None, t.without_pi_names()))
                    .collect(),
                body: Box::new(body.without_pi_names()),
            },
            Type::Record(fs) => Type::Record(
                fs.iter()
                    .map(|(n, t)| (n.clone(), t.without_pi_names()))
                    .collect(),
            ),
            Type::Variant(tags, openness) => Type::Variant(
                tags.iter()
                    .map(|(k, t)| (k.clone(), t.without_pi_names()))
                    .collect(),
                *openness,
            ),
            Type::Refinement(base, refinements) => {
                Type::refined(base.without_pi_names(), refinements.clone())
            }
            Type::History {
                function,
                history_kind,
            } => Type::history_over(function.without_pi_names(), *history_kind),
            Type::Poly(poly) => Type::Poly(Rc::new(poly.map_types(Type::without_pi_names))),
            Type::Nominal(decl, args) => Type::Nominal(
                decl.clone(),
                args.iter().map(Type::without_pi_names).collect(),
            ),
            Type::Split { input, output } => Type::Split {
                input: Box::new(input.without_pi_names()),
                output: Box::new(output.without_pi_names()),
            },
            // Dropping names moves no read, so the `let` stays where it stands.
            Type::Let(l) => Type::Let(Rc::new(TypeLet::new(
                l.name.clone(),
                Rc::clone(&l.definition),
                l.body.without_pi_names(),
            ))),
            Type::Base(_)
            | Type::UIntRange(_)
            | Type::Hole
            | Type::SharedHole(_)
            | Type::BarrierHole(_)
            | Type::Infer(_)
            | Type::DataSource(_)
            | Type::Undetermined(_)
            | Type::ChanDom(..)
            | Type::WitnessRef(_)
            | Type::CollectionProjection(_)
            | Type::Param(_)
            | Type::FamilyApp(_)
            | Type::Txn(_) => self.clone(),
        }
    }

    /// Create a fresh [`Type::Infer`] variable for use in tests.
    ///
    /// Use this only when constructing expressions in tests that will not be
    /// run through inference (e.g. to exercise pretty-printing or symbolic
    /// output), or to provide an unannotated parameter type that inference
    /// will fill in.
    #[cfg(test)]
    pub fn infer(solver: &mut Solver) -> Self {
        Type::Infer(InferVar::fresh(solver, 0))
    }

    /// Does this type hold a position nothing has resolved yet?
    ///
    /// What a *rejecting* caller must ask before it reads a structural answer: two types that
    /// differ today can still be resolved to the same one, so refusing on a difference is
    /// sound only where nothing is left to resolve.
    ///
    /// [`crate::ccl::subst::type_contains_infer`] answers the `Infer` half and is the cheaper
    /// check where that is all a caller wants; this one is the whole of "unresolved", which is
    /// what certainty needs — see the transient-variant table on [`Type`].
    ///
    /// **A refinement counts as unresolved.** Equality compares a predicate, and the
    /// predicate's own type slots are not reachable from [`walk_children`](Self::walk_children)
    /// — reading them needs `crate::ccl::ccl_utils::walk_refined_predicates` and its visited
    /// set. Answering "unresolved" instead abstains, which costs a refusal this has no
    /// measured caller for and never costs correctness.
    pub fn holds_an_unresolved_position(&self) -> bool {
        self.holds_type(&|ty| ty.is_unresolved() || matches!(ty, Type::Refinement(..)))
    }

    /// Every term this type or any of its nested type children holds, in pre-order: each
    /// refinement's predicate and each witness projection's sum ([`HeldTerm`]), those at a
    /// level before that level's children.
    ///
    /// The one place that shape is written. Three callers need it and each wants something
    /// different from a held term — its ids, its `Rc` identity, the term itself as a child
    /// edge — so what they share is the descent and not the projection. A type variant that
    /// holds a term is remembered here once rather than in each.
    ///
    /// Does **not** descend into a held term's own type slots: the term is a
    /// [`TypedExpr`], so its slots are an expression walk's business. A caller that needs
    /// them recurses itself, which `collect_tree_ids` and `predicate_id_collisions`
    /// (`crate::ccl::context`) both do.
    pub fn walk_held_terms<'a>(&'a self, f: &mut impl FnMut(&'a Rc<HeldTerm>)) {
        match self {
            Type::Refinement(_, refinements) => {
                for r in refinements.iter() {
                    f(&r.predicate);
                }
            }
            _ => self.held_terms().for_each(&mut *f),
        }
        self.walk_children(|c| c.walk_held_terms(f));
    }

    /// The terms this type holds outside a refinement, at its own node and not its children's:
    /// a witness projection's sum, a family's arguments and a type `let`'s definition. A
    /// substitution, a binder walk or a hash treats each as it treats a refinement's predicate,
    /// except that it binds no element.
    pub fn held_terms(&self) -> impl Iterator<Item = &Rc<HeldTerm>> {
        let (projected, arguments) = match self {
            Type::CollectionProjection(p) => (Some(&p.term), None),
            Type::Let(l) => (Some(&l.definition), None),
            Type::FamilyApp(app) => (None, Some(app.args.iter().map(|a| &a.term))),
            _ => (None, None),
        };
        projected.into_iter().chain(arguments.into_iter().flatten())
    }

    /// [`held_terms`](Self::held_terms), each as the [`TermHolder`] holding it, for a
    /// rewrite that re-points it.
    pub fn held_terms_mut(&mut self) -> impl Iterator<Item = &mut dyn TermHolder> {
        let (projected, arguments) = match self {
            Type::CollectionProjection(p) => (Some(p as &mut dyn TermHolder), None),
            Type::Let(l) => (Some(Rc::make_mut(l) as &mut dyn TermHolder), None),
            Type::FamilyApp(app) => (
                None,
                Some(app.args.iter_mut().map(|a| a as &mut dyn TermHolder)),
            ),
            _ => (None, None),
        };
        projected.into_iter().chain(arguments.into_iter().flatten())
    }

    /// Invoke `f` on each direct child [`Type`] of this type.
    ///
    /// "Direct child" means a `Type` reachable through this type's value
    /// fields — the domain and codomain of a `Fun` **and the candidate domains of its Σ
    /// binder kinds**, the elements of a `Tuple` / `Record`, the payloads of a `Variant`, and
    /// the base of a `Refinement`.
    ///
    /// Does **not** descend into the refinement *predicate* (which is a
    /// [`TypedExpr`], not a `Type`).  Callers that need to walk a
    /// refinement's predicate must handle [`Type::Refinement`] explicitly
    /// — e.g. by matching on it before calling this helper.
    pub fn walk_children<'a>(&'a self, mut f: impl FnMut(&'a Type)) {
        self.walk_positions(&mut |_, child| f(child));
    }

    /// The direct type children and their relative positions, before following held terms.
    pub(crate) fn walk_positions<'a>(&'a self, f: &mut dyn FnMut(TypePosition, &'a Type)) {
        if structural_type_children!(self, walk_structural_type_children, f) {
            return;
        }
        walk_special_type_children!(self, f, shared);
    }

    /// Mutable analog of [`walk_children`](Self::walk_children).
    pub fn walk_children_mut(&mut self, mut f: impl FnMut(&mut Type)) {
        self.walk_positions_mut(&mut |_, child| f(child));
    }

    pub(crate) fn walk_positions_mut(&mut self, f: &mut dyn FnMut(TypePosition, &mut Type)) {
        if structural_type_children!(&mut *self, walk_structural_type_children, f) {
            return;
        }
        walk_special_type_children!(self, f, mutable);
    }

    /// Map an ordinary structural constructor, or return `None` for a leaf or a constructor
    /// whose transport also interprets its binding, held terms or solver handles.
    pub(crate) fn map_structural_children(&self, f: &mut dyn TypeChildMapper) -> Option<Type> {
        structural_type_children!(self, map_structural_type_children, f)
    }

    /// Fold `f` left-to-right over the direct child [`Type`]s, starting
    /// from `init`.  Mirrors [`TypedExpr::fold_children`].
    pub fn fold_children<T>(&self, init: T, mut f: impl FnMut(T, &Type) -> T) -> T {
        let mut acc = Some(init);
        self.walk_children(|t| {
            let v = acc
                .take()
                .expect("Type::fold_children: closure invoked re-entrantly");
            acc = Some(f(v, t));
        });
        acc.expect("Type::fold_children: walk_children dropped accumulator")
    }

    /// Return `true` if `f` returns `true` for any direct child [`Type`]. Mirrors
    /// [`TypedExpr::any_child`].
    ///
    /// Calls `f` on the children in [`Type::walk_children`] order until one returns `true`;
    /// the remaining children are visited without calling `f`.
    pub fn any_child(&self, mut f: impl FnMut(&Type) -> bool) -> bool {
        let mut found = false;
        self.walk_children(|t| {
            if !found && f(t) {
                found = true;
            }
        });
        found
    }

    /// The commit domain of the realm `realm`.
    pub fn txn(realm: Type) -> Self {
        Type::Txn(Box::new(realm))
    }

    /// The default realm's commit domain, for a test that builds IR without lowering
    /// `std::txn` ([`crate::ccl::nominal::default_realm_for_tests`]).
    #[cfg(any(test, feature = "test-helpers"))]
    pub fn default_txn_for_tests() -> Self {
        Type::txn(Type::Nominal(
            crate::ccl::nominal::default_realm_for_tests(),
            Vec::new(),
        ))
    }

    /// The realm whose transactions sequence this domain, if it is a commit domain.
    pub fn transaction_realm(&self) -> Option<&Type> {
        match self.peel_refinements() {
            Type::Txn(realm) => Some(realm),
            _ => None,
        }
    }

    /// Whether the domain sequences a transaction store.
    pub fn is_txn(&self) -> bool {
        self.transaction_realm().is_some()
    }

    /// Lookup types in the current value scope. A nested function has its own inputs.
    pub(crate) fn lookups(&self) -> Vec<&FamilyApp> {
        fn collect<'a>(ty: &'a Type, apps: &mut Vec<&'a FamilyApp>) {
            match ty {
                Type::FamilyApp(app) if app.lookup_arguments().is_some() => apps.push(app),
                Type::Fun { .. } | Type::Poly(_) | Type::FamilyApp(_) => (),
                _ => ty.walk_children(|child| collect(child, apps)),
            }
        }
        let mut apps = Vec::new();
        collect(self, &mut apps);
        apps
    }

    /// Whether this is `std::txn`'s default realm.
    pub fn is_default_realm(&self) -> bool {
        matches!(self, Type::Nominal(decl, _) if decl.is_default_realm())
    }

    /// Whether this type, or a type in its own structure, satisfies `hit`: this type, then
    /// each child [`Self::walk_children`] reaches, at any depth. Refinement predicates are
    /// not entered, so a type a predicate's own nodes carry is not reached; that needs
    /// `crate::ccl::ccl_utils::walk_refined_predicates`.
    pub fn holds_type<F: Fn(&Type) -> bool + ?Sized>(&self, hit: &F) -> bool {
        hit(self) || self.any_child(|child| child.holds_type(hit))
    }

    /// Read each inference slot once, without recursively expanding its replacement.
    pub(crate) fn read_inferred_types(
        &self,
        read: &mut impl FnMut(&Rc<InferVar>) -> Option<Type>,
    ) -> Type {
        fn go(ty: &mut Type, read: &mut impl FnMut(&Rc<InferVar>) -> Option<Type>) {
            if let Type::Infer(v) = ty {
                if let Some(view) = read(v) {
                    *ty = view;
                }
            } else {
                ty.walk_children_mut(|child| go(child, read));
            }
        }
        let mut ty = self.clone();
        go(&mut ty, read);
        ty
    }

    /// Call `f` on each inference variable in this type or a child [`Self::walk_children`]
    /// reaches, at any depth, in pre-order. Neither a variable's bounds nor a refinement
    /// predicate is entered.
    pub fn walk_infer_vars(&self, f: &mut impl FnMut(&Rc<InferVar>)) {
        if let Type::Infer(v) = self {
            f(v);
        }
        self.walk_children(|child| child.walk_infer_vars(f));
    }

    /// [`Self::walk_infer_vars`], with each variable the term names this type binds around it:
    /// a function's binder over its codomain, and the binders of a family or dependent
    /// tuple over the parts that follow them.
    pub fn walk_infer_vars_under_binders(
        &self,
        f: &mut impl FnMut(&Rc<InferVar>, &[crate::ccl::Name]),
    ) {
        use crate::ccl::Name;
        fn go(t: &Type, bound: &mut Vec<Name>, f: &mut impl FnMut(&Rc<InferVar>, &[Name])) {
            if let Type::Infer(v) = t {
                f(v, bound);
            }
            match t {
                Type::Fun {
                    binder, codomain, ..
                } => t.walk_children(|child| {
                    if std::ptr::eq(child, codomain.as_ref()) {
                        let depth = bound.len();
                        bound.extend(binder.names().cloned());
                        go(child, bound, f);
                        bound.truncate(depth);
                    } else {
                        go(child, bound, f);
                    }
                }),
                Type::Family { binders, body } => {
                    let depth = bound.len();
                    for (name, domain) in binders {
                        go(domain, bound, f);
                        bound.extend(name.iter().cloned());
                    }
                    go(body, bound, f);
                    bound.truncate(depth);
                }
                Type::DepTuple(components) => {
                    let depth = bound.len();
                    for (name, component) in components {
                        go(component, bound, f);
                        bound.extend(name.iter().cloned());
                    }
                    bound.truncate(depth);
                }
                _ => t.walk_children(|child| go(child, bound, f)),
            }
        }
        go(self, &mut Vec::new(), f);
    }
}

/// Represents a type refinement: a base type narrowed by a boolean predicate.
///
/// The refinement *is a binding form*. Rather than carry a per-refinement
/// binder name, every refinement implicitly binds the single reserved
/// [`REFINEMENT_BINDER`], which ranges over the refined base type and is free
/// in [`predicate`]. A predicate references its own element through that one
/// name; nested refinements simply shadow it, which is the correct lexical
/// scoping (a predicate never refers to an *outer* refinement's element, only
/// to its own plus enclosing `Fun`-binders, which have their own distinct
/// names). A fixed binder means refinement equality is plain structural
/// equality of the bare predicate — no α-renaming needed.
///
/// [`predicate`]: Refinement::predicate
#[derive(Clone)]
pub struct Refinement {
    /// A **bare**, *immutable* boolean expression (not a lambda) in which
    /// [`REFINEMENT_BINDER`] is free. Compiled as an element-wise loop join
    /// when its type is iterated. A rewrite produces a *new* term (structural
    /// `Rc` sharing keeps that cheap); nothing mutates a predicate in place,
    /// so a predicate that flows around is never resolved out from under a
    /// hash key.
    ///
    /// **Rewriting predicates in a pass? Do not assign a freshly-built `Rc`
    /// here per occurrence.** One predicate term rides many type slots as a
    /// *shared* `Rc` (a comprehension's filtered domain appears on its source,
    /// map, cast, and consumer-contract types); rebuilding each occurrence
    /// independently splits that sharing, and while that's invisible to
    /// correctness it makes planning recompile one predicate once per
    /// occurrence — superlinearly, on nested comprehensions. Route rewrites
    /// through [`crate::ccl::ccl_utils::walk_refined_predicates_mut`] /
    /// [`crate::ccl::ccl_utils::PredMemo`], which preserve the sharing across a
    /// pass. Use [`Refinement::born`] only for a new allocation, of a new predicate or
    /// of one copy. Guarded by `tests/it/predicate_sharing.rs`.
    pub predicate: Rc<HeldTerm>,
}

/// A term a type holds: a refinement's predicate, the sum a [`CollectionProjection`] projects, a
/// [`FamilyApp`]'s argument, or a [`TypeLet`]'s definition. It lives in the allocation the type
/// slots holding it share ([`TermHolder`]), with the forms equality and hashing compare it in: its
/// normal form, computed once for every slot holding the allocation, and its reads through the
/// definitions of the scopes it is read in ([`HeldTerm::read_through`]). A held term is immutable,
/// so nothing computed for it goes stale.
///
/// A held term also carries its origin ([`HeldOrigin`]): the held term it is a copy or rewrite of,
/// through every copy, or itself where it was built from a term no type held.
pub struct HeldTerm {
    term: TypedExpr,
    origin: HeldOrigin,
    normal: std::cell::OnceCell<CachedNormal>,
    reads: RefCell<Vec<ReadThrough>>,
}

/// A held term's normal form ([`crate::ccl::ccl_utils::normal_form`]), whether it is the same in
/// every run ([`crate::ccl::ccl_utils::normal_form_detached`]), and the binders its reduction took
/// apart reads of ([`ccl_utils::normal_form_taking_apart`]).
#[derive(Clone)]
struct CachedNormal {
    normal: Rc<TypedExpr>,
    in_every_run: bool,
    taken_apart: Rc<[crate::ccl::Name]>,
}

/// A held term read through the definitions of one scope ([`HeldTerm::read_through`]), raised by
/// `by`, with each binder the read looked up and the definition the scope gave for it.
struct ReadThrough {
    by: u32,
    lookups: Vec<Lookup>,
    read: Rc<TypedExpr>,
}

/// A binder a read through definitions looked up, and the type `let` definition the scope gave
/// for it with the binders it is raised by, or none. The definition's `Rc` keeps its allocation,
/// so no other definition takes its address while the read is kept.
type Lookup = (crate::ccl::Name, Option<(Rc<HeldTerm>, u32)>);

/// What the scope a held term is read in gives for a binder ([`HeldTerm::read_through`]).
pub(crate) enum Defined<'a> {
    /// A type `let`'s definition, read `by` binders below the `let`.
    Let(Rc<HeldTerm>, u32),
    /// A definition the caller supplies ([`Definitions`]). No allocation holds it, so a read
    /// through it is not kept.
    Supplied(&'a TypedExpr),
}

/// The scope a held term is read in: what it gives for each binder ([`Defined`]).
pub(crate) type ReadScope<'s, 'a> = dyn FnMut(&crate::ccl::Name) -> Option<Defined<'a>> + 's;

/// The lookups a read through definitions made, and whether every answer is a type `let`'s
/// definition or none, so the read can be kept by them.
struct Lookups {
    made: Vec<Lookup>,
    keepable: bool,
}

impl Lookups {
    fn new() -> Self {
        Lookups {
            made: Vec::new(),
            keepable: true,
        }
    }

    /// What `scope` gives for `n`, recorded.
    fn ask<'a>(
        &mut self,
        scope: &mut ReadScope<'_, 'a>,
        n: &crate::ccl::Name,
    ) -> Option<Defined<'a>> {
        let answer = scope(n);
        let recorded = match &answer {
            None => None,
            Some(Defined::Let(d, by)) => Some((Rc::clone(d), *by)),
            Some(Defined::Supplied(_)) => {
                self.keepable = false;
                return answer;
            }
        };
        if !self.made.iter().any(|(m, _)| m == n) {
            self.made.push((n.clone(), recorded));
        }
        answer
    }

    /// Whether `scope` gives for `n` what `was` records.
    fn gives(&mut self, scope: &mut ReadScope<'_, '_>, (n, was): &Lookup) -> bool {
        match (self.ask(scope, n), was) {
            (None, None) => true,
            (Some(Defined::Let(d, by)), Some((e, at))) => Rc::ptr_eq(&d, e) && by == *at,
            _ => false,
        }
    }

    fn absorb(&mut self, other: Lookups) {
        self.keepable &= other.keepable;
        for l in other.made {
            if !self.made.iter().any(|(m, _)| *m == l.0) {
                self.made.push(l);
            }
        }
    }
}

/// What identifies a held term's origin ([`HeldTerm::origin`]). Copies of one held term share
/// its origin, and held terms built apart have different ones even where they are equal, so
/// passes that share equal copies share only copies of one origin
/// (`src/ccl/design/type-inference.md`, "Copies of one held term share after coalesce").
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct HeldOrigin(u64);

static NEXT_HELD_ORIGIN: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

impl HeldTerm {
    /// `term` as a held term of its own origin: a term no type held before. A copy or rewrite of
    /// a held term takes that term's origin instead ([`Self::derived`]).
    pub fn new(term: TypedExpr) -> Rc<HeldTerm> {
        Rc::new(HeldTerm {
            term,
            origin: HeldOrigin(NEXT_HELD_ORIGIN.fetch_add(1, Ordering::Relaxed)),
            normal: std::cell::OnceCell::new(),
            reads: RefCell::new(Vec::new()),
        })
    }

    /// `term`, a copy or rewrite of `from`, as a held term of `from`'s origin.
    pub fn derived(term: TypedExpr, from: &HeldTerm) -> Rc<HeldTerm> {
        Rc::new(HeldTerm {
            term,
            origin: from.origin,
            normal: std::cell::OnceCell::new(),
            reads: RefCell::new(Vec::new()),
        })
    }

    /// The held term this one is a copy or rewrite of, through every copy ([`HeldOrigin`]).
    pub fn origin(&self) -> HeldOrigin {
        self.origin
    }

    /// The held term.
    pub fn term(&self) -> &TypedExpr {
        &self.term
    }

    fn cached(&self) -> &CachedNormal {
        self.normal.get_or_init(|| {
            let (normal, in_every_run, taken_apart) =
                ccl_utils::normal_form_taking_apart(&self.term);
            CachedNormal {
                normal: Rc::new(normal),
                in_every_run,
                taken_apart: taken_apart.into(),
            }
        })
    }

    /// The term's normal form ([`crate::ccl::ccl_utils::normal_form`]).
    pub(crate) fn normal(&self) -> Rc<TypedExpr> {
        Rc::clone(&self.cached().normal)
    }

    /// [`Self::normal`], with the binders its reduction took apart reads of
    /// ([`ccl_utils::normal_form_taking_apart`]).
    pub(crate) fn normal_taking_apart(&self) -> (Rc<TypedExpr>, Rc<[crate::ccl::Name]>) {
        let cached = self.cached();
        (Rc::clone(&cached.normal), Rc::clone(&cached.taken_apart))
    }

    /// [`Self::normal`] where it is the same in every run, so a reader of its type slots may take
    /// it in any.
    pub(crate) fn normal_in_every_run(&self) -> Option<Rc<TypedExpr>> {
        let cached = self.cached();
        cached.in_every_run.then(|| Rc::clone(&cached.normal))
    }

    /// The term as a read `by` binders below its position reads it in `scope`: raised by `by`,
    /// in normal form, and with each free read of a binder `scope` defines discharged where a
    /// reduction takes the read apart, and reduced there ([`ccl_utils::normal_form_through`]).
    ///
    /// The read is kept with the lookups it made, and a scope that gives the same definitions for
    /// them reads the term alike, so it reuses the read.
    pub(crate) fn read_through(&self, by: u32, scope: &mut ReadScope<'_, '_>) -> Rc<TypedExpr> {
        self.read_recording(by, scope, &mut Lookups::new())
    }

    fn read_recording<'a>(
        &self,
        by: u32,
        scope: &mut ReadScope<'_, 'a>,
        outer: &mut Lookups,
    ) -> Rc<TypedExpr> {
        let cached = self.cached();
        // Raising a normal form leaves it normal: a reduction reads no index.
        let raised = || {
            if by > 0 && reads_an_index(&cached.normal) {
                Rc::new(crate::ccl::subst::raised_term(&cached.normal, by))
            } else {
                Rc::clone(&cached.normal)
            }
        };
        let mut defined = false;
        for n in cached.taken_apart.iter() {
            defined |= outer.ask(scope, n).is_some();
        }
        if !defined {
            return raised();
        }
        let kept = self
            .reads
            .borrow()
            .iter()
            .find(|r| r.by == by && r.lookups.iter().all(|l| outer.gives(scope, l)))
            .map(|r| Rc::clone(&r.read));
        if let Some(read) = kept {
            return read;
        }
        let mut own = Lookups::new();
        let read = Rc::new(ccl_utils::normal_form_through(&raised(), &mut |n| {
            Some(read_defined(own.ask(scope, n)?, scope, &mut own))
        }));
        if own.keepable {
            self.reads.borrow_mut().push(ReadThrough {
                by,
                lookups: own.made.clone(),
                read: Rc::clone(&read),
            });
        }
        outer.absorb(own);
        read
    }
}

/// The definition `defined` as a read of its binder reads it in `scope`
/// ([`HeldTerm::read_through`]).
fn read_defined<'a>(
    defined: Defined<'a>,
    scope: &mut ReadScope<'_, 'a>,
    lookups: &mut Lookups,
) -> Rc<TypedExpr> {
    match defined {
        Defined::Let(d, by) => d.read_recording(by, scope, lookups),
        Defined::Supplied(t) => {
            let (normal, _, taken_apart) = ccl_utils::normal_form_taking_apart(t);
            let mut defined = false;
            for n in &taken_apart {
                defined |= lookups.ask(scope, n).is_some();
            }
            if !defined {
                return Rc::new(normal);
            }
            Rc::new(ccl_utils::normal_form_through(&normal, &mut |n| {
                Some(read_defined(lookups.ask(scope, n)?, scope, lookups))
            }))
        }
    }
}

impl std::ops::Deref for HeldTerm {
    type Target = TypedExpr;
    fn deref(&self) -> &TypedExpr {
        &self.term
    }
}

impl fmt::Debug for HeldTerm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.term.fmt(f)
    }
}

impl PartialEq for HeldTerm {
    fn eq(&self, other: &Self) -> bool {
        self.term == other.term
    }
}

impl fmt::Debug for Refinement {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Refinement")
            .field("predicate", &self.predicate)
            .finish()
    }
}

impl Refinement {
    /// The predicate's normal form ([`crate::ccl::ccl_utils::normal_form`]).
    pub(crate) fn normal(&self) -> Rc<TypedExpr> {
        self.predicate.normal()
    }

    /// [`Self::normal`] where it is the same in every run, so a reader of its type slots may take
    /// it in any.
    pub(crate) fn normal_in_every_run(&self) -> Option<Rc<TypedExpr>> {
        self.predicate.normal_in_every_run()
    }
}

/// The part of a collection [`CollectionProjection`] reads.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum CollectionPart {
    Witness(usize),
    Keys,
}

/// The keys of a collection or one witness of its sum, read through the collection value.
#[derive(Clone)]
pub struct CollectionProjection {
    pub term: Rc<HeldTerm>,
    pub(crate) part: CollectionPart,
}

impl CollectionProjection {
    pub fn witness_at(term: Rc<HeldTerm>, position: usize) -> Self {
        Self {
            term,
            part: CollectionPart::Witness(position),
        }
    }

    pub(crate) fn keys(term: Rc<HeldTerm>) -> Self {
        Self {
            term,
            part: CollectionPart::Keys,
        }
    }

    pub(crate) fn witness_position(&self) -> Option<usize> {
        let CollectionPart::Witness(position) = self.part else {
            return None;
        };
        Some(position)
    }

    pub(crate) fn with_term(&self, term: Rc<HeldTerm>) -> Self {
        Self {
            term,
            part: self.part,
        }
    }

    pub(crate) fn known_type(&self, vars: &mut dyn Vars) -> Option<Type> {
        match self.part {
            CollectionPart::Witness(_) => self.witness()?.sole_candidate(),
            CollectionPart::Keys => known_collection_view(vars, &self.term.ty, Some(&self.term))?
                .peel_refinements()
                .domain(),
        }
    }

    pub(crate) fn key_view(&self, solver: &mut Solver) -> Option<(Type, Subst)> {
        if self.part != CollectionPart::Keys {
            return None;
        }
        if let Some(keys) = self.known_type(solver) {
            return Some((keys, Subst::id()));
        }
        let shape = |solver: &Solver, ty: &Type| {
            let Type::Fun {
                fun_kind, domain, ..
            } = ty.peel_refinements()
            else {
                return None;
            };
            if !fun_kind.resolved_in(solver).is_data()
                || matches!(&**domain, Type::CollectionProjection(other) if self == other)
            {
                return None;
            }
            Some(((**domain).clone(), fun_kind.clone()))
        };
        // A use of a dependent collection may carry a suspended application
        // of its type. Read its domain in the application's scope before
        // projecting witnesses through this particular collection value.
        // Several equalities can reach the same source. Its shape is
        // independent of the path. Compose only the path that supplies it.
        let mut pending = Vec::new();
        let mut seen = std::collections::HashSet::new();
        let mut path = Vec::<Subst>::new();
        let mut ty = Cow::Borrowed(&self.term.ty);
        let (domain, kind) = loop {
            if let Some(result) = ty.find_same_scope_bound(solver, true, |ty| shape(solver, ty)) {
                break result;
            }
            if let Type::Infer(view) = ty.peel_refinements() {
                for (source, step) in view.term_views(solver) {
                    if seen.insert(source.uid) {
                        pending.push((source, step, path.len()));
                    }
                }
            }
            let (source, step, depth) = pending.pop()?;
            path.truncate(depth);
            path.push(step.clone());
            ty = Cow::Owned(Type::Infer(Rc::clone(source)));
        };
        let frame = path
            .iter()
            .fold(Subst::id(), |outer, step| Subst::then(solver, step, &outer));
        Some((
            domain,
            frame.project_witnesses_through(solver, &kind, &self.term),
        ))
    }

    /// The term's normal form ([`crate::ccl::ccl_utils::normal_form`]).
    pub(crate) fn normal(&self) -> Rc<TypedExpr> {
        self.term.normal()
    }

    /// The witness this projects, as the term's own type binds it, its candidates under the
    /// type `let`s that type holds ([`Type::lets_distributed`]).
    pub fn witness(&self) -> Option<Witness> {
        self.term
            .ty
            .lets_distributed()
            .peel_refinements()
            .sum()?
            .get(self.witness_position()?)
            .cloned()
    }
}

/// Read the shape a known collection supplies through its value. A boxed
/// collection needs the value to project the witnesses it carries.
fn known_collection_view<'a>(
    vars: &mut dyn Vars,
    ty: &'a Type,
    value: Option<&Rc<HeldTerm>>,
) -> Option<Cow<'a, Type>> {
    let ty = ty.lets_distributed();
    match ty.peel_refinements() {
        Type::Fun {
            fun_kind: FunKind::Data(None),
            ..
        } => Some(ty),
        boxed @ Type::Fun {
            fun_kind: FunKind::Data(Some(_)),
            ..
        } => unboxed_type_in(vars, boxed, value?).map(Cow::Owned),
        _ => None,
    }
}

/// The result of a lookup at a key already checked against the collection's
/// domain. An abstract collection leaves this calculation pending.
pub(crate) fn collection_result_at_in(
    vars: &mut dyn Vars,
    ty: &Type,
    value: Option<&Rc<HeldTerm>>,
    key: &TypedExpr,
) -> Option<Type> {
    let view = known_collection_view(vars, ty, value)?;
    let Type::Fun {
        binder, codomain, ..
    } = view.peel_refinements()
    else {
        unreachable!("a collection view is a function");
    };
    Some(crate::ccl::subst::discharge_at_binder_in(
        vars, binder, key, codomain,
    ))
}

/// A collection after witness projection, retaining its own keys and exact
/// lookup result while its shape is abstract.
pub(crate) fn collection_lookup_view_in(vars: &mut dyn Vars, collection: Rc<HeldTerm>) -> Type {
    let key = crate::ccl::Name::fresh("key");
    let keys = Type::CollectionProjection(CollectionProjection::keys(Rc::clone(&collection)));
    let index = HeldTerm::new(TypedExpr::var(key.clone()).with_ty(keys.clone()));
    let result = Type::FamilyApp(FamilyApp::collection_lookup(collection, index));
    Type::pi_kinded_in(vars, key, keys, result, FunKind::Data(None))
}

impl Type {
    /// Read a bound connected by identity frames. Without lower bounds every
    /// result is an upper bound, which can be used to type the original term.
    pub(crate) fn find_same_scope_bound<'a, R>(
        &'a self,
        solver: &'a Solver,
        include_lower: bool,
        mut read: impl FnMut(&'a Type) -> Option<R>,
    ) -> Option<R> {
        let mut pending = vec![self];
        let mut seen = std::collections::HashSet::new();
        while let Some(ty) = pending.pop() {
            if let Some(answer) = read(ty) {
                return Some(answer);
            }
            match ty.peel_refinements() {
                Type::Param(p) => pending.extend(p.bound.iter()),
                Type::Infer(v) if seen.insert(v.uid) => {
                    let bounds = v.bounds(solver);
                    let lower = if include_lower {
                        bounds.lower().as_slice()
                    } else {
                        &[]
                    };
                    pending.extend(
                        lower
                            .iter()
                            .chain(bounds.upper().iter())
                            .filter(|bound| bound.same_scope())
                            .map(|bound| &bound.ty),
                    );
                }
                _ => {}
            }
        }
        None
    }

    /// Whether an upper bound fixes this value's structural collection shape.
    pub(crate) fn has_collection_upper_bound(&self, solver: &Solver) -> bool {
        self.find_same_scope_bound(solver, false, |ty| {
            matches!(ty.former(), Type::Fun { fun_kind, .. } if fun_kind.resolved_in(solver).is_data())
                .then_some(())
        }).is_some()
    }
}

/// The witnesses `ty` references, outside refinement predicates.
pub fn witness_references(ty: &Type) -> std::collections::BTreeSet<WitnessId> {
    fn go(t: &Type, out: &mut std::collections::BTreeSet<WitnessId>) {
        if let Type::WitnessRef(w) = t {
            out.insert(*w);
        }
        t.walk_children(|c| go(c, out));
    }
    let mut out = std::collections::BTreeSet::new();
    go(ty, &mut out);
    out
}

/// `witness`, the sum's binder at `position`, projected through `term`: `σᵢ(term)`, or the one
/// candidate a determined witness has, which is what the projection is whatever term it reads.
/// Every projection a pass builds from a sum it holds is spelled here, so a determined one has
/// one spelling.
pub fn projected_witness(term: &Rc<HeldTerm>, position: usize, witness: &Witness) -> Type {
    witness.sole_candidate().unwrap_or_else(|| {
        Type::CollectionProjection(CollectionProjection::witness_at(Rc::clone(term), position))
    })
}

/// The type `unbox(𝑡)` has for a term `𝑡` of the sum type `sum_ty`: the sum's body with each
/// witness it binds replaced by its projection through `𝑡` (`src/ccl/design/collections.md`,
/// "Projecting a sum's witness"). `None` when `sum_ty` binds no witness.
pub fn unboxed_type_in(vars: &mut dyn Vars, sum_ty: &Type, term: &Rc<HeldTerm>) -> Option<Type> {
    let witnesses = sum_ty.sum_binders();
    if witnesses.is_empty() {
        return None;
    }
    Some(
        witnesses
            .iter()
            .enumerate()
            .fold(sum_ty.clone(), |ty, (position, witness)| {
                let projection = projected_witness(term, position, witness);
                instantiate_witness(vars, &ty, witness.id(), &projection)
            }),
    )
}

/// [`unboxed_type_in`] outside every typing run, through
/// [`Closed`](crate::ccl::infer::solver::Closed).
pub fn unboxed_type(sum_ty: &Type, term: &Rc<HeldTerm>) -> Option<Type> {
    unboxed_type_in(&mut Closed::default(), sum_ty, term)
}

/// The type a use of [`crate::ccl::Builtin::Unbox`] stamps for an argument of type `sum_ty`:
/// `(𝑐 : sum_ty) ⇒ unboxed_type(sum_ty, 𝑐)`, closed over its binder. `None` when `sum_ty` binds
/// no witness. The binder's reference lives in a type, so the caller opens the provenance frame
/// it is minted under.
pub fn unbox_type_in(vars: &mut dyn Vars, sum_ty: &Type) -> Option<Type> {
    let boxed = crate::ccl::Name::fresh("__boxed");
    let term = HeldTerm::new(TypedExpr::var(boxed.clone()).with_ty(sum_ty.clone()));
    let body = unboxed_type_in(vars, sum_ty, &term)?;
    Some(Type::pi_in(vars, boxed, sum_ty.clone(), body))
}

/// [`unbox_type_in`] outside every typing run, through
/// [`Closed`](crate::ccl::infer::solver::Closed).
pub fn unbox_type(sum_ty: &Type) -> Option<Type> {
    unbox_type_in(&mut Closed::default(), sum_ty)
}

/// The type every use of [`crate::ccl::Builtin::IntToUint`] stamps:
/// `(𝑥 : Int) ⇒ {UInt | (𝑥, __elem) ▷ int_eq_uint}`, closed over its binder.
///
/// The predicate's nodes are minted here and live in a type slot, which no fold over the term
/// reaches, so `record` receives the predicate to record them.
pub fn int_to_uint_type(vars: &mut dyn Vars, record: impl FnOnce(&TypedExpr)) -> Type {
    let int = Type::Base(BaseType::Int);
    let uint = Type::Base(BaseType::UInt);
    let x = crate::ccl::Name::fresh("__int");
    let pair = TypedExpr::tuple(vec![
        TypedExpr::var(x.clone()).with_ty(int.clone()),
        TypedExpr::var(crate::ccl::Name::elem()).with_ty(uint.clone()),
    ])
    .with_ty(Type::Tuple(vec![int.clone(), uint.clone()]));
    let relation = TypedExpr::builtin(crate::ccl::Builtin::IntEqUint).with_ty(Type::fun(
        Type::Tuple(vec![int.clone(), uint.clone()]),
        Type::Base(BaseType::Bool),
    ));
    let predicate = TypedExpr::apply(pair, relation).with_ty(Type::Base(BaseType::Bool));
    record(&predicate);
    Type::pi_in(
        vars,
        x,
        int,
        Type::refined_one(uint, Refinement::born(HeldTerm::new(predicate))),
    )
}

impl PartialEq for CollectionProjection {
    /// Equal positions of terms equal as [`Refinement`] predicates are: pointer-equal, or
    /// equal by normal form with their type slots skipped.
    fn eq(&self, other: &Self) -> bool {
        self.part == other.part
            && (Rc::ptr_eq(&self.term, &other.term)
                || eq_term_modulo_ty_slots(&self.normal(), &other.normal()))
    }
}

impl Eq for CollectionProjection {}

impl std::hash::Hash for CollectionProjection {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.part.hash(state);
        hash_term_modulo_ty_slots(&self.normal(), state);
    }
}

impl fmt::Debug for CollectionProjection {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CollectionProjection")
            .field("term", &self.term)
            .field("part", &self.part)
            .finish()
    }
}

/// What holds a held term ([`HeldTerm`]): a refinement, a [`CollectionProjection`], a [`FamilyApp`]'s
/// argument, or a [`TypeLet`].
///
/// A held term rides every type slot its type reaches, shared by `Rc`, so a pass rewriting the
/// terms a type holds rebuilds it once and re-points every occurrence at the rebuild
/// ([`crate::ccl::ccl_utils::PredMemo`]).
pub trait TermHolder {
    /// The held term.
    fn held(&self) -> &Rc<HeldTerm>;
    /// Install `to` as the held term.
    fn replace_held(&mut self, to: Rc<HeldTerm>);
}

impl TermHolder for Rc<HeldTerm> {
    fn held(&self) -> &Rc<HeldTerm> {
        self
    }
    fn replace_held(&mut self, to: Rc<HeldTerm>) {
        *self = to;
    }
}

impl TermHolder for Refinement {
    fn held(&self) -> &Rc<HeldTerm> {
        &self.predicate
    }
    fn replace_held(&mut self, to: Rc<HeldTerm>) {
        // The rewrite half of the boundary `Refinement::born` guards: a pass that
        // substitutes into a predicate can put a whole function body there, and
        // this is where such a term would be installed. Checked only where the
        // term actually changes — re-pointing at the `Rc` already installed
        // re-checks what was checked when it was installed.
        if !Rc::ptr_eq(&self.predicate, &to) {
            debug_assert_predicate_shape(&to);
        }
        self.predicate = to;
    }
}

impl TermHolder for CollectionProjection {
    fn held(&self) -> &Rc<HeldTerm> {
        &self.term
    }
    fn replace_held(&mut self, to: Rc<HeldTerm>) {
        self.term = to;
    }
}

/// A generalized family parameter applied to its arguments ([`Type::FamilyApp`]): as many terms as
/// the parameter's [`arity`](TypeParam::arity), each reading binders of the type around it.
///
/// Each argument is held as a refinement holds its predicate, and compared and hashed with
/// its type slots skipped.
#[derive(Clone)]
pub struct FamilyApp {
    pub param: Rc<TypeParam>,
    pub args: Vec<FamilyArg>,
}

/// One argument of a [`FamilyApp`].
#[derive(Clone)]
pub struct FamilyArg {
    pub term: Rc<HeldTerm>,
}

thread_local! {
    /// The intrinsic family is fixed in every scheme. Its arguments carry their actual types.
    static LOOKUP_FAMILY: Rc<TypeParam> =
        TypeParam::opened_family("Element", 0, None, None, vec![Type::Hole, Type::Hole]);
}

/// Match one family application against the indices of a quantified premise.
/// A later operand can supply remaining indices, or confirm an earlier choice.
pub(crate) fn match_family_indices(
    binders: &[(crate::ccl::Name, Type)],
    terms: &mut [Option<Rc<HeldTerm>>],
    stated: &FamilyApp,
    actual: &FamilyApp,
) -> Option<()> {
    if stated.param != actual.param || stated.args.len() != actual.args.len() {
        return None;
    }
    if let Some((source, _)) = stated.lookup_arguments()
        && let Some((value, _)) = actual.lookup_arguments()
    {
        // A scoped collection member carries the earlier indices in the type of
        // the collection itself. Recover them under the same binder correspondence.
        match (&source.ty, &value.ty) {
            (Type::FamilyApp(source), Type::FamilyApp(value)) => {
                match_family_indices(binders, terms, source, value)?;
            }
            (source, value) if source == value => (),
            _ => return None,
        }
    }
    for (arg, given) in stated.args.iter().zip(&actual.args) {
        if let TypedExprNode::Var(n) = &arg.term.node
            && let Some(i) = binders.iter().position(|(b, _)| b == n)
        {
            if let Some(first) = &terms[i] {
                if !eq_term_modulo_ty_slots(first, &given.term) {
                    return None;
                }
            } else {
                terms[i] = Some(Rc::clone(&given.term));
            }
        } else if !eq_term_modulo_ty_slots(&arg.term, &given.term) {
            return None;
        }
    }
    Some(())
}

impl FamilyApp {
    pub fn new(param: Rc<TypeParam>, args: Vec<Rc<HeldTerm>>) -> Self {
        debug_assert_eq!(
            args.len(),
            param.arity,
            "family `{}` applied to {} terms, its arity {}",
            param.spelling,
            args.len(),
            param.arity
        );
        FamilyApp {
            param,
            args: args.into_iter().map(|term| FamilyArg { term }).collect(),
        }
    }

    /// The exact result of reading `collection` at a key in its domain.
    pub(crate) fn collection_lookup(collection: Rc<HeldTerm>, key: Rc<HeldTerm>) -> Self {
        Self::new(LOOKUP_FAMILY.with(Rc::clone), vec![collection, key])
    }

    pub(crate) fn lookup_arguments(&self) -> Option<(&Rc<HeldTerm>, &Rc<HeldTerm>)> {
        if !LOOKUP_FAMILY.with(|p| Rc::ptr_eq(p, &self.param)) {
            return None;
        }
        let [collection, key] = self.args.as_slice() else {
            unreachable!("lookup reads a collection and a key");
        };
        Some((&collection.term, &key.term))
    }

    pub(crate) fn known_lookup(&self, vars: &mut dyn Vars) -> Option<Type> {
        let (collection, key) = self.lookup_arguments()?;
        collection_result_at_in(vars, &collection.ty, Some(collection), key)
    }
}

impl PartialEq for FamilyApp {
    fn eq(&self, other: &Self) -> bool {
        self.param == other.param
            && self.lookup_arguments().map(|(c, _)| &c.ty)
                == other.lookup_arguments().map(|(c, _)| &c.ty)
            && self.args.len() == other.args.len()
            && self.args.iter().zip(&other.args).all(|(a, b)| {
                Rc::ptr_eq(&a.term, &b.term) || eq_term_modulo_ty_slots(&a.term, &b.term)
            })
    }
}

impl Eq for FamilyApp {}

impl std::hash::Hash for FamilyApp {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.param.hash(state);
        if let Some((collection, _)) = self.lookup_arguments() {
            collection.ty.hash(state);
        }
        for a in &self.args {
            hash_term_modulo_ty_slots(&a.term, state);
        }
    }
}

impl fmt::Debug for FamilyApp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FamilyApp")
            .field("param", &self.param)
            .field(
                "args",
                &self.args.iter().map(|a| &a.term).collect::<Vec<_>>(),
            )
            .finish()
    }
}

impl TermHolder for FamilyArg {
    fn held(&self) -> &Rc<HeldTerm> {
        &self.term
    }
    fn replace_held(&mut self, to: Rc<HeldTerm>) {
        self.term = to;
    }
}

/// A type `let` ([`Type::Let`]): its binder, the binder's definition and the type the
/// binder scopes over.
///
/// Two are equal when their definitions' normal forms are equal, as two predicates are, and
/// their bodies are equal once one binder is renamed to the other: each copy of a `let` binds a
/// name of its own. The hash reads the definition alone, which equal `let`s share.
#[derive(Clone)]
pub struct TypeLet {
    pub name: crate::ccl::Name,
    pub definition: Rc<HeldTerm>,
    pub body: Type,
}

impl TypeLet {
    pub fn new(name: crate::ccl::Name, definition: Rc<HeldTerm>, body: Type) -> Self {
        TypeLet {
            name,
            definition,
            body,
        }
    }

    /// The definition's normal form ([`crate::ccl::ccl_utils::normal_form`]).
    pub(crate) fn normal(&self) -> Rc<TypedExpr> {
        self.definition.normal()
    }

    /// `let name = definition in body` in normal form: `body` itself where it does not read
    /// `name`, since a `let` whose binder its body does not read holds nothing.
    pub fn wrap(name: crate::ccl::Name, definition: Rc<HeldTerm>, body: Type) -> Type {
        if ccl_utils::is_free_in_type(&name, &body) {
            Type::Let(Rc::new(TypeLet::new(name, definition, body)))
        } else {
            body
        }
    }

    /// This `let` over `body`, in normal form: placed at the innermost position holding every
    /// read of its binder, and gone where `body` reads none ([`Self::innermost`]).
    pub fn over(&self, body: Type) -> Type {
        TypeLet::innermost(self.name.clone(), Rc::clone(&self.definition), body)
    }

    /// `let name = definition in body` at the innermost position of `body` holding every read
    /// of `name`, so the reads share one binder; `body` itself where it reads none.
    ///
    /// A position whose own held terms read `name` (a predicate, a projection's term, a family's
    /// arguments, another `let`'s definition) holds the `let` around it. Otherwise a `let` read
    /// in one child only moves into that child. It moves under a binder that the indices of a
    /// closed type count (a codomain, a later dependent component, a family's body) only when
    /// the definition reads no index, since its indices count the binders it stands under.
    pub fn innermost(name: crate::ccl::Name, definition: Rc<HeldTerm>, body: Type) -> Type {
        let reads = |ty: &Type| ccl_utils::is_free_in_type(&name, ty);
        if !reads(&body) {
            return body;
        }
        let own = body
            .own_refinements()
            .iter()
            .map(|r| &r.predicate)
            .chain(body.held_terms())
            .any(|t| ccl_utils::is_free(&name, t));
        if !own {
            let deepened = children_under_indexed_binders(&body);
            let under = |i: usize| deepened.iter().find(|(c, _)| *c == i).map(|(_, b)| b);
            let mut readers = Vec::new();
            let mut i = 0;
            body.walk_children(|c| {
                if reads(c) {
                    readers.push(i);
                }
                i += 1;
            });
            if let [only] = readers[..]
                && (under(only).is_none() || !reads_an_index(&definition))
            {
                // Moved under binders, the definition reads the ones it names by index, as a
                // stored type spells a reference to a binder it is under.
                let definition = match under(only) {
                    Some(binders)
                        if binders
                            .iter()
                            .flat_map(FunBinder::names)
                            .any(|b| ccl_utils::is_free(b, &definition)) =>
                    {
                        let mut scope = crate::ccl::subst::RefinementScope::default();
                        for b in binders {
                            scope.enter(b.clone());
                        }
                        let mut quoted =
                            TypeLet::new(name.clone(), Rc::clone(&definition), Type::Hole);
                        scope.close_held(&mut Closed::default(), &mut quoted);
                        quoted.definition
                    }
                    _ => definition,
                };
                let mut body = body;
                let mut i = 0;
                body.walk_children_mut(|c| {
                    if i == only {
                        let child = std::mem::replace(c, Type::Hole);
                        *c = TypeLet::innermost(name.clone(), Rc::clone(&definition), child);
                    }
                    i += 1;
                });
                return body;
            }
        }
        Type::Let(Rc::new(TypeLet::new(name, definition, body)))
    }

    /// `refinement`, read under `lets` (outermost first, as [`Self::peel`] gives them), standing
    /// alone: its predicate under a term `let` for each definition it reads, directly or through
    /// another's definition. The definitions read no element, so they stand where the predicate
    /// does. [`Type::refined`] lifts them back out of a predicate it is given, so a pass that
    /// takes a refinement out of a type and puts it into another leaves the type form.
    pub fn refinement_under(lets: &[&TypeLet], refinement: &Refinement) -> Refinement {
        let needed = TypeLet::read_by(lets, ccl_utils::free_names(&refinement.predicate));
        if !needed.contains(&true) {
            return refinement.clone();
        }
        let _g = crate::ccl::provenance::enter(
            refinement.predicate.node_id(),
            "ty.refinement_under_lets",
            crate::ccl::provenance::Nature::Machinery,
        );
        let predicate = crate::ccl::Duplicate::duplicate(refinement.predicate.term());
        Refinement::born(HeldTerm::derived(
            TypeLet::term_under(lets, &needed, predicate),
            &refinement.predicate,
        ))
    }

    /// Which of `lets` (outermost first) a term reading `reads` reads, directly or through
    /// another's definition, as one flag per `let`.
    pub fn read_by(
        lets: &[&TypeLet],
        reads: impl IntoIterator<Item = crate::ccl::Name>,
    ) -> Vec<bool> {
        let mut needed = vec![false; lets.len()];
        let mut reads: std::collections::HashSet<_> = reads.into_iter().collect();
        // A definition reads the binders outside its own let. In reverse order,
        // its reads are added only after crossing the binder it introduces.
        for (l, needed) in lets.iter().zip(&mut needed).rev() {
            *needed = reads.remove(&l.name);
            if *needed {
                reads.extend(ccl_utils::free_names(&l.definition));
            }
        }
        needed
    }

    /// `term` under a term `let` for each of `lets` (outermost first) that `needed` flags
    /// ([`Self::read_by`]), outermost first. The definitions read no element, so they stand
    /// wherever a term reading them does. Mints the `let`s and copies the definitions, so the
    /// caller holds a recording open.
    pub fn term_under(lets: &[&TypeLet], needed: &[bool], term: TypedExpr) -> TypedExpr {
        let mut term = term;
        for (l, _) in lets.iter().zip(needed).rev().filter(|(_, n)| **n) {
            term = Self::bind_term(&l.name, &l.definition, term);
        }
        term
    }

    /// Bind a checked definition in a term held by a type. Its type is lifted out of the binder.
    pub(crate) fn bind_term(
        name: &crate::ccl::Name,
        definition: &TypedExpr,
        body: TypedExpr,
    ) -> TypedExpr {
        debug_assert!(
            crate::ccl::subst::free_elem_indices(definition).is_empty(),
            "a type `let`'s definition reads no refinement's element"
        );
        let mut binding =
            crate::ccl::TypedBinding::new_unannotated(name.clone(), crate::ccl::Occurrence::mint());
        binding.ty = definition.ty.clone();
        TypedExpr::let_in(binding, crate::ccl::Duplicate::duplicate(definition), body)
    }

    /// `ty` under the type `let`s at its root, outermost first, and the type they hold.
    pub fn peel(ty: &Type) -> (Vec<&TypeLet>, &Type) {
        let mut lets = Vec::new();
        let mut at = ty;
        while let Type::Let(l) = at {
            lets.push(&**l);
            at = &l.body;
        }
        (lets, at)
    }

    /// `part`, a part of a type [`Self::peel`] took `lets` off, back under each of them it
    /// reads ([`Self::over`]).
    pub fn rewrap(lets: &[&TypeLet], part: Type) -> Type {
        lets.iter().rev().fold(part, |part, l| l.over(part))
    }

    /// `part`, a part of a type [`Self::peel`] took `lets` off, with each of them it reads
    /// placed at the innermost position holding its reads ([`Self::innermost`]), so a part of
    /// `part` taken apart in turn takes the `let`s it reads with it.
    pub fn innermost_each(lets: &[&TypeLet], part: Type) -> Type {
        if lets.is_empty() {
            return part;
        }
        // Only the `let`s `part` reads, directly or through another's definition, stand in it,
        // so its reads are walked once to find them.
        let needed = TypeLet::read_by(lets, crate::ccl::subst::type_free_vars(&part));
        lets.iter()
            .zip(needed)
            .rev()
            .filter(|(_, needed)| *needed)
            .fold(part, |part, (l, _)| {
                TypeLet::innermost(l.name.clone(), Rc::clone(&l.definition), part)
            })
    }

    /// The body with the definition written at each read, where the definition is a term no
    /// larger than a read of the binder: a variable or a literal (the rule
    /// [`crate::ccl::subst::Subst::let_exit`] states). A pass that rewrites a definition into
    /// one keeps the normal form with this. The definition is discharged as
    /// [`Self::discharged`] discharges it. `None` where nothing is discharged.
    pub fn inline_atomic(&self) -> Option<Type> {
        self.inline_atomic_in(&mut Closed::default())
    }

    pub(crate) fn inline_atomic_in(&self, vars: &mut dyn Vars) -> Option<Type> {
        let atomic = matches!(
            atomic_definition(&self.definition),
            Some(AtomicRoot::Index | AtomicRoot::Name | AtomicRoot::Literal)
        );
        if !atomic || crate::ccl::subst::type_contains_infer(&self.body) {
            return None;
        }
        Some(self.discharged_in(vars))
    }

    /// The body with the definition written at each read of the binder, raised from where the
    /// `let` stands to the read by the binders between, which its indices count. Each copy is
    /// a duplicate.
    pub fn discharged(&self) -> Type {
        self.discharged_in(&mut Closed::default())
    }

    fn discharged_in(&self, vars: &mut dyn Vars) -> Type {
        let _g = crate::ccl::provenance::enter(
            self.definition.node_id(),
            "ty.let_discharged",
            crate::ccl::provenance::Nature::Machinery,
        );
        discharge_root_let(vars, self, crate::ccl::Ids::Fresh)
    }

    /// The body with this `let`'s binder renamed to `to`.
    pub fn body_as(&self, to: &crate::ccl::Name) -> Type {
        if *to == self.name {
            return self.body.clone();
        }
        let mut body = self.body.clone();
        let renames: crate::ccl::scope::Renames =
            std::iter::once((self.name.clone(), to.clone())).collect();
        crate::ccl::scope::rename_names_in_type(&mut body, &renames, crate::ccl::Ids::Kept);
        body
    }
}

impl Type {
    /// The type under the type `let`s at this type's root, to rewrite in place
    /// ([`TypeLet::peel`]).
    pub fn under_lets_mut(&mut self) -> &mut Type {
        match self {
            Type::Let(l) => Rc::make_mut(l).body.under_lets_mut(),
            other => other,
        }
    }
}

/// The body of the `let` `l` with its definition discharged at each read of its binder, raised
/// from where the `let` stands to the read by the binders between, which its indices count.
/// Every other `let` stays, its definition reading `l`'s discharged. The copies take `ids`.
fn discharge_root_let(vars: &mut dyn Vars, l: &TypeLet, ids: crate::ccl::Ids) -> Type {
    fn held(root: &TypeLet, term: &TypedExpr, depth: u32, ids: crate::ccl::Ids) -> Option<Subst> {
        ccl_utils::free_names(term).contains(&root.name).then(|| {
            let raised = crate::ccl::subst::raised_term_copying(&root.definition, depth, ids);
            Subst::discharge(root.name.clone(), raised).copying(ids)
        })
    }
    fn go(
        vars: &mut dyn Vars,
        ty: &Type,
        root: &TypeLet,
        depth: u32,
        ids: crate::ccl::Ids,
    ) -> Type {
        if let Type::Let(l) = ty {
            let definition = match held(root, &l.definition, depth, ids) {
                Some(s) => HeldTerm::derived(s.apply_expr_in(vars, &l.definition), &l.definition),
                None => Rc::clone(&l.definition),
            };
            let body = if root.name == l.name {
                l.body.clone()
            } else {
                go(vars, &l.body, root, depth, ids)
            };
            return TypeLet::wrap(l.name.clone(), definition, body);
        }
        let mut out = ty.clone();
        match &mut out {
            Type::Refinement(_, refinements) => refinements.rewrite_each(|_, r| {
                if let Some(s) = held(root, &r.predicate, depth, ids) {
                    *r = s.force_refinement(vars, r);
                }
            }),
            _ => {
                for quoted in out.held_terms_mut() {
                    if let Some(s) = held(root, quoted.held(), depth, ids) {
                        let rewritten =
                            HeldTerm::derived(s.apply_expr_in(vars, quoted.held()), quoted.held());
                        quoted.replace_held(rewritten);
                    }
                }
            }
        }
        let deepened = children_under_indexed_binders(&out);
        let mut i = 0;
        out.walk_children_mut(|c| {
            let by = deepened
                .iter()
                .find(|(j, _)| *j == i)
                .map_or(0, |(_, binders)| binders.len() as u32);
            *c = go(vars, c, root, depth + by, ids);
            i += 1;
        });
        out
    }
    go(vars, &l.body, l, 0, ids)
}

/// Whether `term` reads a binder of an enclosing function type by index ([`Name::PiBound`]),
/// in its term or in a type slot. [`ccl_utils::free_names`] leaves such a reference out: it is
/// bound by the type, not free in it.
///
/// [`Name::PiBound`]: crate::ccl::Name::PiBound
pub(crate) fn reads_an_index(term: &TypedExpr) -> bool {
    let mut found = matches!(&term.node, TypedExprNode::Var(n) if n.pi_bound_index().is_some());
    term.walk_type_slots(|t| {
        found |= !found && crate::ccl::subst::references_binder_within(t, u32::MAX);
    });
    term.walk_children(|c| found |= !found && reads_an_index(c));
    found
}

/// The transparent `let` at `predicate`'s root, as its binder, definition and body
/// ([`Type::refined`]); `None` where the root is no such `let`, where its definition reads an
/// element, which only the refinement binds, or where it holds a `defer`.
fn root_let(predicate: &TypedExpr) -> Option<(&crate::ccl::Name, &TypedExpr, &TypedExpr)> {
    let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = &predicate.node
    else {
        return None;
    };
    // A `defer` declares a handle rather than defining a value, and a type holds only values.
    if binding.transparency != crate::ccl::BindingTransparency::Transparent
        || !crate::ccl::subst::free_elem_indices(bound_expr).is_empty()
        || crate::ccl::channelize::holds_defer(bound_expr)
    {
        return None;
    }
    Some((&binding.name, bound_expr, body))
}

/// What a definition no larger than a read of its binder starts from: a literal, or the
/// variable a path of projections reads (`x`, `x.0`, `x.name.1`), named in a scope, referenced
/// by index, or a refinement's element.
pub(crate) enum AtomicRoot {
    Literal,
    Name,
    Index,
    Element,
}

/// The root of `definition` where it is a literal or a path of projections of a variable,
/// which a `let` holds nothing by binding ([`TypeLet::inline_atomic`],
/// [`crate::ccl::subst::Subst::let_exit`]): it names a value rather than computing one.
pub(crate) fn atomic_definition(definition: &TypedExpr) -> Option<AtomicRoot> {
    match &definition.node {
        TypedExprNode::Lit(_) => Some(AtomicRoot::Literal),
        TypedExprNode::Var(n) if n.pi_bound_index().is_some() => Some(AtomicRoot::Index),
        TypedExprNode::Var(n) if n.elem_index().is_some() => Some(AtomicRoot::Element),
        TypedExprNode::Var(_) => Some(AtomicRoot::Name),
        TypedExprNode::Apply { function, argument }
            if matches!(function.node, TypedExprNode::Proj(_)) =>
        {
            match atomic_definition(argument)? {
                AtomicRoot::Literal => None,
                root => Some(root),
            }
        }
        _ => None,
    }
}

/// The positions, in [`Type::walk_children`]'s order, of `ty`'s children that stand under a
/// binder a closed type's indices count, each with those binders, outermost first: a function's
/// codomain, a dependent tuple's components after the first, a family's body.
pub(crate) fn children_under_indexed_binders(ty: &Type) -> Vec<(usize, Vec<FunBinder>)> {
    match ty {
        Type::Fun { binder, .. } => {
            let mut count = 0;
            ty.walk_children(|_| count += 1);
            vec![(count - 1, vec![binder.clone()])]
        }
        Type::DepTuple(components) => (1..components.len())
            .map(|k| {
                (
                    k,
                    components[..k]
                        .iter()
                        .map(|(n, _)| n.clone().into())
                        .collect(),
                )
            })
            .collect(),
        Type::Family { binders, .. } if !binders.is_empty() => {
            vec![(
                binders.len(),
                binders.iter().map(|(n, _)| n.clone().into()).collect(),
            )]
        }
        _ => Vec::new(),
    }
}

impl PartialEq for TypeLet {
    fn eq(&self, other: &Self) -> bool {
        (Rc::ptr_eq(&self.definition, &other.definition)
            || eq_term_modulo_ty_slots(&self.normal(), &other.normal()))
            && self.body == other.body_as(&self.name)
    }
}

impl Eq for TypeLet {}

/// A hash of `e` that equal terms share when compared with type slots skipped
/// ([`eq_term_modulo_ty_slots`]).
pub(crate) fn term_hash_modulo_ty_slots(e: &TypedExpr) -> u64 {
    use std::hash::Hasher;
    let mut state = std::collections::hash_map::DefaultHasher::new();
    hash_term_modulo_ty_slots(e, &mut state);
    state.finish()
}

impl std::hash::Hash for TypeLet {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        hash_term_modulo_ty_slots(&self.normal(), state);
    }
}

impl fmt::Debug for TypeLet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TypeLet")
            .field("name", &self.name)
            .field("definition", &self.definition)
            .field("body", &self.body)
            .finish()
    }
}

impl TermHolder for TypeLet {
    fn held(&self) -> &Rc<HeldTerm> {
        &self.definition
    }
    fn replace_held(&mut self, to: Rc<HeldTerm>) {
        self.definition = to;
    }
}

/// Pointer identity of a refinement's predicate term.
///
/// Traversals that descend into refinement predicates use this as a
/// visited-set key to avoid re-walking a predicate term shared by `Rc` across
/// several occurrences (the term graph is a DAG — immutable `Rc<TypedExpr>`
/// cannot form a cycle). It identifies *this very `Rc`*, unlike
/// [`Refinement`]'s structural `PartialEq`, and costs nothing to compute.
/// Only meaningful while the `Rc` is alive — hold it no longer than a
/// traversal over a tree that owns the `Rc`s (a freed address can be reused).
pub type PredicateId = *const HeldTerm;

/// The single reserved binder every [`Refinement`] implicitly introduces. It
/// is free in a refinement's predicate and ranges over the refined base type.
/// Disjoint from user identifiers by construction (lowering never produces
/// it). A nested refinement reads an enclosing one's element by index
/// ([`crate::ccl::Name::elem_at`]).
pub const REFINEMENT_BINDER: &str = "__elem";

/// The refinement an operator states of its result: the result is the operation applied to the
/// operands of one use, `__elem == 𝑎 op 𝑏` or `__elem == op 𝑎`.
///
/// The template holds the `^` operator whose use states it, and the predicate applies that
/// operator's unrefined sibling: `^-`'s result is refined by `__elem == 𝑎 - 𝑏`. A predicate is
/// a proposition, never typed by inference, so a `^` operator in one would state nothing more
/// than its sibling does.
///
/// A trait-typed operator's obligation applies it to the operands it recorded when it deposits
/// the result ([`OutputRefinement`](crate::ccl::infer::solver::traits::OutputRefinement)); a
/// scheme-typed one applies it where its rule types the node.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RefinementTemplate {
    /// The result is `𝑎 op 𝑏`.
    BinOp(crate::ccl::BinOpKind),
    /// The result is `op 𝑎`.
    UnaryOp(crate::ccl::UnaryOpKind),
}

impl RefinementTemplate {
    /// The scalar result types on which an operator can state a value predicate.
    pub(crate) fn supports_result(result: &Type) -> bool {
        matches!(
            result,
            Type::Base(BaseType::Int | BaseType::UInt | BaseType::Bool)
        )
    }

    /// The bare predicate refining a result of base `result` computed from `operands`, or
    /// `None` where `result` is not a base the operation's predicate states: `Int`, `UInt`
    /// and `Bool`. The trait obligation checks that the instance supplies the primitive before
    /// building its predicate.
    ///
    /// Bare in the sense of [`crate::ccl::ccl_utils::refine_with_bare`]: [`crate::ccl::Name::elem`]
    /// is free, and the refinement it lands in binds it. The element and the operation's node
    /// are typed at `result`, the comparison at `Bool`.
    ///
    /// # Panics
    ///
    /// If `operands` does not hold one term per operand of the operation.
    pub fn predicate(
        self,
        solver: &mut Solver,
        result: &Type,
        operands: &[impl std::borrow::Borrow<TypedExpr>],
    ) -> Option<TypedExpr> {
        if !Self::supports_result(result) {
            return None;
        }
        // The operands move under the refinement the predicate lands in, so an element
        // reference they read free names one refinement further out.
        let mut under =
            |t: &TypedExpr| crate::ccl::subst::shift_elems(solver, t, 1, crate::ccl::Ids::Fresh);
        let operation = match (self, operands) {
            (Self::BinOp(op), [a, b]) => {
                TypedExpr::binop(under(a.borrow()), op.unrefined(), under(b.borrow()))
            }
            (Self::UnaryOp(op), [a]) => TypedExpr::unary(op.unrefined(), under(a.borrow())),
            _ => panic!(
                "{self:?} receives one term per operand of its operation, not {}",
                operands.len()
            ),
        };
        Some(
            TypedExpr::binop(
                TypedExpr::var(crate::ccl::Name::elem()).with_ty(result.clone()),
                crate::ccl::BinOpKind::Compare(crate::ccl::CompareKind::Equals),
                operation.with_ty(result.clone()),
            )
            .with_ty(Type::Base(BaseType::Bool)),
        )
    }

    /// `result` refined by [`Self::predicate`], or `result` unchanged where the predicate
    /// states nothing of it.
    pub fn refine(
        self,
        solver: &mut Solver,
        result: Type,
        operands: &[impl std::borrow::Borrow<TypedExpr>],
    ) -> Type {
        match self.predicate(solver, &result, operands) {
            Some(predicate) => {
                Type::refined_one(result, Refinement::born(HeldTerm::new(predicate)))
            }
            None => result,
        }
    }
}

/// The statement shape `e` holds, if any: a node a term a type holds cannot hold
/// ([`debug_assert_predicate_shape`]).
pub(crate) fn statement_shape(e: &TypedExpr) -> Option<&'static str> {
    use TypedExprNode as N;
    let here = match &e.node {
        N::MutDecl { .. } => Some("MutDecl"),
        N::MutWrite { .. } => Some("MutWrite"),
        N::For { .. } => Some("For"),
        N::Begin { .. } => Some("Begin"),
        N::LetRec { .. } => Some("LetRec"),
        N::Transact { .. } => Some("Transact"),
        N::LetType { .. } => Some("LetType"),
        N::Run { .. } => Some("Run"),
        _ => None,
    };
    if here.is_some() {
        return here;
    }
    // A cast's `target` is a type, so `walk_children` does not reach it, while
    // `eq_term_modulo_ty_slots` does compare that slot. A statement shape nested one refinement
    // deep is the same violation as one at the top, so the guard has to reach as deep as the
    // comparison it backs.
    if let N::Cast { target, .. } = &e.node
        && let Some(set) = ccl_utils::cast_target_refinement(target)
        && let Some(found) = set.iter().find_map(|r| statement_shape(&r.predicate))
    {
        return Some(found);
    }
    let mut found = None;
    e.walk_children(|c| {
        if found.is_none() {
            found = statement_shape(c);
        }
    });
    found
}

/// A refinement predicate is a **boolean expression over
/// [`crate::ccl::REFINEMENT_BINDER`]**: it holds no `MutDecl`, `MutWrite`, `For`,
/// `Begin`, `LetRec`, `Transact` or `LetType`.
///
/// Asserted at every site that installs a predicate ([`Refinement::born`], and the
/// rewrite path's `point_at`) rather than at a later wall, because the
/// mutability-elimination phases do not rewrite inside a predicate: a statement shape
/// installed in one is never eliminated, and surfaces two passes later as a surviving
/// type rather than as the term that carried it.
#[track_caller]
pub(crate) fn debug_assert_predicate_shape(predicate: &TypedExpr) {
    #[cfg(debug_assertions)]
    {
        if let Some(shape) = statement_shape(predicate) {
            panic!(
                "a refinement predicate holds a `{shape}`, which is a statement shape \
                 rather than a boolean expression over the element binder: {}",
                symbolic::symbolic(predicate),
            );
        }
    }
    #[cfg(not(debug_assertions))]
    let _ = predicate;
}

impl Refinement {
    /// Whether this predicate is a collection's **present-key membership** test,
    /// `__elem ▷ (𝑚 ▷ collection_contains)`.
    ///
    /// A keyed collection's domain carries one of these to say which keys are present.
    /// It is carried and never executed (`Builtin::CollectionContains`), which is what
    /// separates it from a filter the program wrote: a pass that compiles refinements into
    /// terms has to leave this one alone.
    pub fn is_collection_membership(&self) -> bool {
        // A refinement standing alone holds the definitions it reads as `let`s at its
        // predicate's root ([`TypeLet::refinement_under`]), which leave it a membership.
        let mut at: &TypedExpr = &self.predicate;
        while let TypedExprNode::Let { body, .. } = &at.node {
            at = body;
        }
        membership_collection_of(at).is_some()
    }

    /// The collection `𝑚` of a [membership](Self::is_collection_membership) refinement
    /// `__elem ▷ (𝑚 ▷ collection_contains)`, whose keys are the ones present. `None` for any
    /// other refinement.
    pub fn membership_collection(&self) -> Option<&TypedExpr> {
        membership_collection_of(&self.predicate)
    }
}

/// The collection `𝑚` of a membership predicate `__elem ▷ (𝑚 ▷ collection_contains)`
/// ([`Refinement::membership_collection`]); `None` for any other predicate.
fn membership_collection_of(predicate: &TypedExpr) -> Option<&TypedExpr> {
    let TypedExprNode::Apply { argument, function } = &predicate.node else {
        return None;
    };
    if !matches!(&argument.node, TypedExprNode::Var(n) if n.is_elem()) {
        return None;
    }
    let TypedExprNode::Apply {
        argument: collection,
        function: characteristic,
    } = &function.node
    else {
        return None;
    };
    matches!(
        &characteristic.node,
        TypedExprNode::Builtin(crate::ccl::Builtin::CollectionContains)
    )
    .then_some(collection)
}

impl Refinement {
    /// Construct a refinement over a new allocation, one this call site creates: a new
    /// predicate ([`HeldTerm::new`]: a freshly-emitted filter, a synthesized loop-join
    /// condition) or a copy of one ([`HeldTerm::derived`]). Prefer this to a
    /// `Refinement { predicate }` literal so the intent is legible. A rewrite of a predicate
    /// several slots share flows through [`crate::ccl::ccl_utils::PredMemo`] instead, which
    /// keeps occurrences that shared one `Rc` sharing one `Rc` (see the note on
    /// [`Refinement::predicate`]).
    pub fn born(predicate: Rc<HeldTerm>) -> Self {
        debug_assert_predicate_shape(&predicate);
        Refinement { predicate }
    }

    /// Construct a refinement **deliberately sharing** an existing predicate
    /// term: a second occurrence of *the same* refinement, in another type slot.
    /// This is what lowering does when one filtered domain rides a source, a map,
    /// a cast target, and a consumer contract — one allocation, several slots —
    /// and it is the sharing every rebuilding pass then has to preserve.
    ///
    /// Distinct from [`born`](Self::born) in intent, not mechanism: `born` says
    /// "this predicate did not exist before", this says "this predicate already
    /// exists and I mean to alias it". Together they are the only two spellings —
    /// a `Refinement { predicate }` literal states neither.
    pub fn sharing(predicate: &Rc<HeldTerm>) -> Self {
        debug_assert_predicate_shape(predicate);
        Refinement {
            predicate: Rc::clone(predicate),
        }
    }

    /// The [`PredicateId`] of this refinement's predicate term.
    pub fn predicate_id(&self) -> PredicateId {
        Rc::as_ptr(&self.predicate)
    }
}

impl PartialEq for Refinement {
    /// Two refinements match iff they carry structurally equal predicate
    /// *terms*: [`Ord for Refinement`](#impl-Ord-for-Refinement) answers `Equal`, which is
    /// [`eq_term_modulo_ty_slots`] of their normal forms. Structural equality makes
    /// refinement-bearing `Type`/`Expr` equality agnostic to *where* a
    /// predicate was constructed, so a `{D | p}` that join planning
    /// re-minted at a marker (`make_iterate` / `make_restrict` /
    /// `refine_with`) compares equal to its structural twin — which is what
    /// lets the post-planning `typecheck` chain the re-minted refinements. This
    /// is *equality*, not implication — `{T | p}` and `{T | q}` with
    /// structurally-distinct predicates remain unequal.
    ///
    /// The comparison is **type-blind**: a predicate's embedded `Type`s are
    /// inference metadata, so copies of one predicate — freshened for a
    /// specialization, rebuilt by a discharge, pinned at different use types —
    /// denote the same refinement while their type slots differ. Comparing the
    /// term and skipping the types keeps those copies equal, exactly as the
    /// [`Hash`](std::hash::Hash) impl keeps them hash-equal.
    ///
    /// Every refinement binds the same reserved [`REFINEMENT_BINDER`], so
    /// equality is plain structural equality of the bare predicate — the
    /// binder appears identically on both sides, with no α-renaming to do.
    ///
    /// Pointer-equal predicates short-circuit: a refinement that merely flows
    /// around (a vacuous substitution) keeps sharing its predicate `Rc`, so
    /// the common case never compares structure.
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}

impl Eq for Refinement {}

impl PartialOrd for Refinement {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Refinement {
    /// The structural order of the predicates' normal forms ([`cmp_term_modulo_ty_slots`]),
    /// with pointer-equal predicates equal. `dependency_order` breaks ties between
    /// refinements by it.
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        if Rc::ptr_eq(&self.predicate, &other.predicate) {
            return std::cmp::Ordering::Equal;
        }
        cmp_term_modulo_ty_slots(&self.normal(), &other.normal())
    }
}

/// Structural order used only to compare a nominal instance named by a term. It distinguishes
/// precisely the fields type equality reads, not the fields a hash happens to include.
/// Variable identities participate only at positions whose equality is identity-based.
pub(crate) fn cmp_type_for_term(a: &Type, b: &Type) -> std::cmp::Ordering {
    use Type::*;
    use std::cmp::Ordering::Equal;
    // A type `let` has the identity of its body where its definition is read. Compare the
    // discharged spelling, on a detached copy: held type slots may still belong to a run and
    // must not be read or changed by this order.
    fn discharged(l: &Rc<TypeLet>) -> Type {
        let mut ty = Let(Rc::clone(l));
        ccl_utils::walk_held_terms_mut(
            &mut ty,
            &ccl_utils::PredMemo::replacing(),
            &(),
            &mut |term, _| crate::ccl::infer::close_term(term),
        );
        match ty {
            Let(l) => discharge_root_let(&mut Closed::default(), &l, crate::ccl::Ids::Kept),
            other => other,
        }
    }
    if (matches!(a, Let(_)) || matches!(b, Let(_))) && a == b {
        return Equal;
    }
    if let Let(l) = a {
        return cmp_type_for_term(&discharged(l), b);
    }
    if let Let(l) = b {
        return cmp_type_for_term(a, &discharged(l));
    }

    fn rank(t: &Type) -> u8 {
        match t {
            Base(_) => 0,
            UIntRange(_) => 1,
            Fun { .. } => 2,
            Tuple(_) => 3,
            OpenTuple(_) => 4,
            DepTuple(_) => 5,
            Record(_) => 6,
            Variant(..) => 7,
            Refinement(..) => 8,
            Hole => 9,
            SharedHole(_) => 10,
            BoundedHole(_) => 11,
            BarrierHole(_) => 12,
            Infer(_) => 13,
            Undetermined(_) => 14,
            DataSource(_) => 15,
            ChanDom(..) => 16,
            Txn(_) => 17,
            History { .. } => 18,
            WitnessRef(_) => 19,
            CollectionProjection(_) => 20,
            Param(_) => 21,
            FamilyApp(_) => 22,
            Family { .. } => 23,
            Poly(_) => 24,
            Nominal(..) => 25,
            Split { .. } => 26,
            Let(_) => unreachable!("a type let is discharged before ordering"),
        }
    }
    match (a, b) {
        (Base(a), Base(b)) => a.cmp(b),
        (UIntRange(a), UIntRange(b)) => a.cmp(b),
        (Txn(a), Txn(b)) => cmp_type_for_term(a, b),
        (
            Fun {
                binder: a,
                fun_kind: ak,
                domain: ad,
                codomain: ac,
                capabilities: ae,
            },
            Fun {
                binder: b,
                fun_kind: bk,
                domain: bd,
                codomain: bc,
                capabilities: be,
            },
        ) => a
            .cmp(b)
            .then_with(|| cmp_type_for_term(ad, bd))
            .then_with(|| cmp_type_for_term(ac, bc))
            .then_with(|| cmp_fun_kind_for_term(ak, bk))
            .then_with(|| cmp_capabilities_for_term(ae, be)),
        (Tuple(a), Tuple(b)) | (OpenTuple(a), OpenTuple(b)) => cmp_type_lists_for_term(a, b),
        (DepTuple(a), DepTuple(b)) => cmp_labeled_types_for_term(a, b),
        (Record(a), Record(b)) => cmp_labeled_types_for_term(a, b),
        (Variant(a, ao), Variant(b, bo)) => {
            ao.cmp(bo).then_with(|| cmp_labeled_types_for_term(a, b))
        }
        (Refinement(a, ap), Refinement(b, bp)) => cmp_type_for_term(a, b).then_with(|| {
            let mut ap = ap.iter().collect::<Vec<_>>();
            let mut bp = bp.iter().collect::<Vec<_>>();
            ap.sort();
            bp.sort();
            ap.cmp(&bp)
        }),
        (Hole, Hole) => Equal,
        (SharedHole(a), SharedHole(b)) => a.cmp(b),
        (BoundedHole(a), BoundedHole(b)) => cmp_type_for_term(a, b),
        (BarrierHole(a), BarrierHole(b)) => a.cmp(b),
        (Infer(a), Infer(b)) => a.uid.cmp(&b.uid),
        (Undetermined(a), Undetermined(b)) => a.cmp(b),
        (DataSource(a), DataSource(b)) => a.cmp(b),
        (ChanDom(a, _), ChanDom(b, _)) => a.cmp(b),
        (
            History {
                function: a,
                history_kind: ak,
            },
            History {
                function: b,
                history_kind: bk,
            },
        ) => ak.cmp(bk).then_with(|| cmp_type_for_term(a, b)),
        (WitnessRef(a), WitnessRef(b)) => a.cmp(b),
        (CollectionProjection(a), CollectionProjection(b)) => a
            .part
            .cmp(&b.part)
            .then_with(|| cmp_term_modulo_ty_slots(&a.normal(), &b.normal())),
        (Param(a), Param(b)) => a.cmp(b),
        (FamilyApp(a), FamilyApp(b)) => a
            .param
            .cmp(&b.param)
            .then_with(|| match (a.lookup_arguments(), b.lookup_arguments()) {
                (Some((a, _)), Some((b, _))) => cmp_type_for_term(&a.ty, &b.ty),
                _ => Equal,
            })
            .then_with(|| a.args.len().cmp(&b.args.len()))
            .then_with(|| {
                first_unequal(
                    a.args
                        .iter()
                        .zip(&b.args)
                        .map(|(x, y)| cmp_term_modulo_ty_slots(&x.term, &y.term)),
                )
            }),
        (
            Family {
                binders: a,
                body: ab,
            },
            Family {
                binders: b,
                body: bb,
            },
        ) => cmp_labeled_types_for_term(a, b).then_with(|| cmp_type_for_term(ab, bb)),
        (Poly(a), Poly(b)) => cmp_type_for_term(&a.body, &b.body)
            .then_with(|| a.params.len().cmp(&b.params.len()))
            .then_with(|| {
                first_unequal(a.params.iter().zip(&b.params).map(|(x, y)| {
                    x.param
                        .cmp(&y.param)
                        .then_with(|| x.param.index_names().cmp(y.param.index_names()))
                        .then_with(|| cmp_kind_for_term(&x.kind, &y.kind))
                }))
            })
            .then_with(|| a.requires.len().cmp(&b.requires.len()))
            .then_with(|| {
                first_unequal(
                    a.requires
                        .iter()
                        .zip(&b.requires)
                        .map(|(x, y)| cmp_trait_for_term(x, y)),
                )
            })
            .then_with(|| a.memberships.len().cmp(&b.memberships.len()))
            .then_with(|| {
                first_unequal(a.memberships.iter().zip(&b.memberships).map(|(x, y)| {
                    cmp_type_for_term(&x.ty, &y.ty)
                        .then_with(|| cmp_kind_for_term(&x.kind, &y.kind))
                        .then_with(|| {
                            first_unequal(x.binders.iter().zip(&y.binders).map(
                                |((xn, xt), (yn, yt))| {
                                    xn.cmp(yn).then_with(|| cmp_type_for_term(xt, yt))
                                },
                            ))
                        })
                        .then_with(|| x.binders.len().cmp(&y.binders.len()))
                }))
            })
            .then_with(|| a.subtypes.len().cmp(&b.subtypes.len()))
            .then_with(|| {
                first_unequal(a.subtypes.iter().zip(&b.subtypes).map(|(x, y)| {
                    cmp_type_for_term(&x.lower, &y.lower)
                        .then_with(|| cmp_type_for_term(&x.upper, &y.upper))
                        .then_with(|| x.defines_family.cmp(&y.defines_family))
                        .then_with(|| x.cmp_context(y))
                }))
            })
            .then_with(|| a.result_barriers.cmp(&b.result_barriers))
            .then_with(|| a.function_kinds.cmp_for_term(&b.function_kinds))
            .then_with(|| a.capability_scheme.cmp_for_term(&b.capability_scheme)),
        (Nominal(a, aa), Nominal(b, ba)) => a
            .term_order(b)
            .then_with(|| cmp_type_lists_for_term(aa, ba)),
        (
            Split {
                input: a,
                output: ao,
            },
            Split {
                input: b,
                output: bo,
            },
        ) => cmp_type_for_term(a, b).then_with(|| cmp_type_for_term(ao, bo)),
        _ => rank(a).cmp(&rank(b)),
    }
}

pub(crate) fn cmp_type_lists_for_term(a: &[Type], b: &[Type]) -> std::cmp::Ordering {
    a.len()
        .cmp(&b.len())
        .then_with(|| first_unequal(a.iter().zip(b).map(|(x, y)| cmp_type_for_term(x, y))))
}

fn cmp_labeled_types_for_term<L: Ord>(a: &[(L, Type)], b: &[(L, Type)]) -> std::cmp::Ordering {
    a.len().cmp(&b.len()).then_with(|| {
        first_unequal(
            a.iter()
                .zip(b)
                .map(|((l, x), (r, y))| l.cmp(r).then_with(|| cmp_type_for_term(x, y))),
        )
    })
}

fn cmp_kind_for_term(a: &TypeKind, b: &TypeKind) -> std::cmp::Ordering {
    use TypeKind::*;
    use std::cmp::Ordering::Equal;
    let rank = |k: &TypeKind| match k {
        Enumerated(_) => 0,
        UIntRanges => 1,
        SubtypesOf(_) => 2,
        Type => 3,
        Family { .. } => 4,
    };
    match (a, b) {
        (Enumerated(a), Enumerated(b)) => cmp_type_lists_for_term(a, b),
        (UIntRanges, UIntRanges) | (Type, Type) => Equal,
        (SubtypesOf(a), SubtypesOf(b)) => cmp_type_for_term(a, b),
        (
            Family {
                types: a,
                indices: ai,
            },
            Family {
                types: b,
                indices: bi,
            },
        ) => ai.cmp(bi).then_with(|| cmp_type_lists_for_term(a, b)),
        _ => rank(a).cmp(&rank(b)),
    }
}

fn cmp_fun_kind_for_term(a: &FunKind, b: &FunKind) -> std::cmp::Ordering {
    use FunKind::*;
    let rank = |k: &FunKind| match k {
        Compute => 0,
        Data(_) => 1,
        Var(_) => 2,
    };
    match (a, b) {
        (Data(a), Data(b)) => a.cmp(b),
        (Var(a), Var(b)) => a.uid.cmp(&b.uid),
        _ => rank(a).cmp(&rank(b)),
    }
}

pub(crate) fn cmp_trait_for_term(a: &TraitRequirement, b: &TraitRequirement) -> std::cmp::Ordering {
    a.trait_
        .cmp(&b.trait_)
        .then_with(|| cmp_type_lists_for_term(&a.args, &b.args))
        .then_with(|| a.terms.cmp(&b.terms))
        .then_with(|| cmp_labeled_types_for_term(&a.assoc, &b.assoc))
        .then_with(|| cmp_labeled_types_for_term(&a.binders, &b.binders))
        .then_with(|| a.output_refinement.cmp(&b.output_refinement))
}

pub(crate) fn cmp_capabilities_for_term(
    a: &crate::ccl::capabilities::Capabilities,
    b: &crate::ccl::capabilities::Capabilities,
) -> std::cmp::Ordering {
    use crate::ccl::capabilities::{CapabilitySet, Repr};
    fn cmp_set(a: &CapabilitySet, b: &CapabilitySet) -> std::cmp::Ordering {
        a.requires
            .len()
            .cmp(&b.requires.len())
            .then_with(|| {
                first_unequal(a.requires.iter().zip(&b.requires).map(|(x, y)| {
                    cmp_trait_for_term(x.requirement(), y.requirement()).then_with(|| x.cmp(y))
                }))
            })
            .then_with(|| a.causes.cmp(&b.causes))
            .then_with(|| a.params.cmp(&b.params))
            .then_with(|| {
                a.vars
                    .iter()
                    .map(|(k, v)| (k, v.var.uid, v.at_position))
                    .cmp(b.vars.iter().map(|(k, v)| (k, v.var.uid, v.at_position)))
            })
            .then_with(|| a.tops.cmp(&b.tops))
    }
    let rank = |r: &Repr| match r {
        Repr::Clause(_) => 0,
        Repr::Var(_) => 1,
        Repr::Children(_) => 2,
        Repr::Split { .. } => 3,
    };
    match (a.repr(), b.repr()) {
        (Repr::Clause(a), Repr::Clause(b)) => {
            cmp_set(&a.set, &b.set).then_with(|| a.form().cmp(&b.form()))
        }
        (Repr::Var(a), Repr::Var(b)) => a.uid.cmp(&b.uid),
        (
            Repr::Split {
                accepted: a,
                provided: ad,
            },
            Repr::Split {
                accepted: b,
                provided: bd,
            },
        ) => a.uid.cmp(&b.uid).then_with(|| ad.uid.cmp(&bd.uid)),
        (Repr::Children(a), Repr::Children(b)) => a.cmp_for_term(b),
        (a, b) => rank(a).cmp(&rank(b)),
    }
}

/// Structural identity of a *typed* term carried by a native context
/// morphism. The term determines the substitution's value; its type and
/// capability slots determine the judgments that travel with that value.
pub(crate) fn cmp_typed_scheme_terms(a: &TypedExpr, b: &TypedExpr) -> std::cmp::Ordering {
    fn metadata(a: &TypedExpr, b: &TypedExpr) -> std::cmp::Ordering {
        let (mut at, mut bt) = (Vec::new(), Vec::new());
        a.walk_type_slots(|t| at.push(t));
        b.walk_type_slots(|t| bt.push(t));
        at.len()
            .cmp(&bt.len())
            .then_with(|| {
                first_unequal(at.into_iter().zip(bt).map(|(a, b)| cmp_type_for_term(a, b)))
            })
            .then_with(|| cmp_capabilities_for_term(&a.capabilities, &b.capabilities))
            .then_with(|| cmp_capabilities_for_term(&a.own_capabilities, &b.own_capabilities))
            .then_with(|| {
                let (mut ac, mut bc) = (Vec::new(), Vec::new());
                a.walk_children(|t| ac.push(t));
                b.walk_children(|t| bc.push(t));
                ac.len().cmp(&bc.len()).then_with(|| {
                    first_unequal(ac.into_iter().zip(bc).map(|(a, b)| metadata(a, b)))
                })
            })
    }
    cmp_term_modulo_ty_slots(a, b).then_with(|| metadata(a, b))
}

/// Structural order on **terms**, ignoring their type slots. Two terms are equal under it
/// exactly where [`eq_term_modulo_ty_slots`] holds, and [`hash_term_modulo_ty_slots`] is its
/// hashing counterpart. It compares node shape, scalar leaves (operators, builtins, literals,
/// names, tags), binder names, and child `Expr`s pairwise, but never the embedded `Type`s
/// (`ty` slots, annotations, binding types). Those are inference metadata, and copies of one
/// term legitimately differ in them (freshened for a specialization, rebuilt by a discharge,
/// pinned at different use types). So this is a structural relation chosen for its context,
/// not an approximation of a finer one — there is no plan to make it a derived `==`
/// (which would wrongly compare those slots).
///
/// [`Refinement`]'s `Ord` and `PartialEq` ask it about predicate terms, where equality is the
/// "same restriction" relation and the order breaks ties in `dependency_order`.
/// `planning::groupby`'s pointful-site match asks about two collection paths drawn from one.
/// [`crate::ccl::subst::Subst::eq_modulo_ty_slots`] asks about a discharge's
/// captured argument, which is *any* expression the program wrote — a function body
/// among them. So every node a program can build needs an arm here, and the
/// restriction that a predicate is a boolean expression over
/// [`crate::ccl::REFINEMENT_BINDER`] is asserted where predicates are installed
/// ([`Refinement::born`]) rather than left implicit in this match.
///
/// The relation is **α-invariant**: a reference to a binder the predicate
/// itself introduces compares by *position* rather than by name, so two
/// predicates that differ only in an interior binder's identity are the same
/// restriction. Two lowerings of one filter mint that binder independently —
/// `[x for x in xs if x > 1]` written twice gives `λ x#3 → x#3 > 1` and
/// `λ x#6 → x#6 > 1` — and comparing them by name splits a refinement set that
/// should dedup, which a `Data` domain then reports as two domains that do not
/// join. A reference to a binder *outside* the predicate still compares by
/// name, which is what keeps two refinements about different enclosing binders
/// apart (uids make that comparison exact).
///
/// [`hash_term_modulo_ty_slots`] threads the same scope and hashes a bound
/// reference by position, so the `Eq`/`Hash` contract survives α-invariance.
///
/// One type-anchored slot **is** compared: a [`TypedExprNode::Cast`]'s
/// `target` carries the cast's domain-refinement *predicate term*
/// ([`ccl_utils::cast_target_refinement`]) — a semantic filter, not inference
/// metadata. Two predicates that each contain a cast and differ only in the
/// nested filter (e.g. embedded comprehensions filtering `> 0` vs `< 0`)
/// denote different refinements; conflating them would let refinement-deficit
/// matching accept an unsatisfied demand and refinement dedup drop a runtime
/// `Restrict`. The target's *base* types are still skipped. The recursion
/// terminates on tree shape alone: a predicate is an immutable `Rc<TypedExpr>`,
/// which is acyclic, so cast targets cannot cycle back into a term under
/// comparison — no coinduction guard is needed.
///
/// Everything this distinguishes beyond [`hash_term_modulo_ty_slots`]'s
/// stream (binder names, `Source` names, a [`TypedExprNode::MutWrite`]'s written
/// name, record field names, pattern tags, cast-target predicates) makes it finer
/// than hash, preserving the `Eq`/`Hash` contract.
///
/// The order is a function of the two terms alone. Nodes of different shapes order by
/// [`shape_rank`]. Within a shape, leaves order by their own order, then children left to
/// right, and a shorter list orders before a longer one. A reference bound inside the compared
/// terms orders by its binder's position, before every free reference, and two free references
/// order by name. A cast target's refinement set orders by its size, then by its members sorted
/// in this order. Two nominal declarations order by
/// [`NominalDecl::term_order`](crate::ccl::nominal::NominalDecl::term_order).
pub fn cmp_term_modulo_ty_slots(a: &TypedExpr, b: &TypedExpr) -> std::cmp::Ordering {
    cmp_term_modulo_ty_slots_go(a, b, &mut TermEq::default())
}

/// Whether `a` and `b` are structurally equal with their type slots skipped:
/// [`cmp_term_modulo_ty_slots`] answers `Equal`.
pub fn eq_term_modulo_ty_slots(a: &TypedExpr, b: &TypedExpr) -> bool {
    cmp_term_modulo_ty_slots(a, b).is_eq()
}

/// What a free read of a binder stands for in a comparison under definitions
/// ([`eq_term_under_definitions`]): the binder's definition, or `None` for a binder it leaves as
/// read.
pub(crate) type Definitions<'d> = dyn Fn(&crate::ccl::Name) -> Option<&'d TypedExpr> + 'd;

/// Whether `a` and `b` are equal under `definitions`: [`eq_term_modulo_ty_slots`], with a free
/// read of a binder `definitions` defines comparing as its definition, so a term reading the
/// binder and the same term with the definition discharged compare equal. The definitions read no
/// binder the compared terms introduce.
///
/// Two reads of distinct binders compare their definitions once per pair of binders, so a
/// comparison costs at most the size of the terms compared plus that of each pair of
/// definitions, however many reads share a definition.
pub(crate) fn eq_term_under_definitions<'d>(
    a: &TypedExpr,
    b: &TypedExpr,
    definitions: &'d Definitions<'d>,
) -> bool {
    cmp_term_modulo_ty_slots_go(
        a,
        b,
        &mut TermEq {
            definitions: Some(definitions),
            ..TermEq::default()
        },
    )
    .is_eq()
}

/// Whether `a` and `b` are equal under `definitions`: alpha-equivalent ([`BinderNames::Alpha`]),
/// with each free read of a binder `definitions` defines standing for its definition
/// ([`type_eq_go`]).
pub(crate) fn type_eq_under_definitions<'d>(
    a: &'d Type,
    b: &'d Type,
    definitions: &'d Definitions<'d>,
) -> bool {
    type_eq_go(
        a,
        b,
        &mut TermEq {
            names: BinderNames::Alpha,
            definitions: Some(definitions),
            ..TermEq::default()
        },
    )
}

/// Whether `a` and `b` are alpha-equivalent: equal with each binder one names differently from
/// the other paired with the other's ([`type_eq_under_definitions`], defining no binder).
pub(crate) fn alpha_eq(a: &Type, b: &Type) -> bool {
    type_eq_under_definitions(a, b, &|_| None)
}

/// A definition a held term reads ([`type_eq_reading`]): its binder, the definition, and the
/// binders it is raised by.
pub(crate) type LetReadDefinition = (crate::ccl::Name, Rc<HeldTerm>, u32);

/// Compare held terms in one type scope, in normal form and reading definitions
/// at their distance from the terms' position.
pub(crate) fn held_eq_reading<'d>(
    a: &HeldTerm,
    b: &HeldTerm,
    definitions: impl Iterator<Item = (&'d crate::ccl::Name, &'d Rc<HeldTerm>, u32)> + Clone,
) -> bool {
    let depth = definitions.clone().map(|(_, _, by)| by).max().unwrap_or(0);
    let definitions: Vec<_> = definitions
        .map(|(name, term, by)| (name.clone(), term, depth - by))
        .collect();
    TermEq {
        names: BinderNames::Alpha,
        definitions: Some(&|_| None),
        left_lets: definitions.clone(),
        right_lets: definitions,
        left_depth: depth,
        right_depth: depth,
        ..TermEq::default()
    }
    .held_eq(a, b)
}

/// Whether `a` and `b` are alpha-equivalent, where each side's held terms read the definitions
/// its reads give, each by its binder, the definition and the binders it is raised by there
/// ([`TermHasher::reading`] hashes them alike).
pub(crate) fn type_eq_reading(
    a: &Type,
    a_reads: &[LetReadDefinition],
    b: &Type,
    b_reads: &[LetReadDefinition],
) -> bool {
    fn lets(
        reads: &[LetReadDefinition],
        depth: u32,
    ) -> Vec<(crate::ccl::Name, &Rc<HeldTerm>, u32)> {
        reads
            .iter()
            .map(|(n, d, by)| (n.clone(), d, depth - by))
            .collect()
    }
    let none = |_: &crate::ccl::Name| None;
    let depth = |reads: &[LetReadDefinition]| reads.iter().map(|(_, _, by)| *by).max().unwrap_or(0);
    let (left_depth, right_depth) = (depth(a_reads), depth(b_reads));
    type_eq_go(
        a,
        b,
        &mut TermEq {
            names: BinderNames::Alpha,
            definitions: Some(&none),
            left_lets: lets(a_reads, left_depth),
            right_lets: lets(b_reads, right_depth),
            left_depth,
            right_depth,
            ..TermEq::default()
        },
    )
}

impl PartialEq for Type {
    fn eq(&self, other: &Self) -> bool {
        let none = |_: &crate::ccl::Name| None;
        let mut cx = TermEq {
            definitions: Some(&none),
            ..TermEq::default()
        };
        let equal = type_eq_go(self, other, &mut cx);
        // Equal types hash alike. Types equal as spelled do by construction, so the check runs
        // where the comparison read a definition to equate two spellings.
        #[cfg(debug_assertions)]
        if equal && cx.read_through {
            let hash = |t: &Type| {
                use std::hash::{Hash, Hasher};
                let mut h = std::collections::hash_map::DefaultHasher::new();
                t.hash(&mut h);
                h.finish()
            };
            assert_eq!(
                hash(self),
                hash(other),
                "types equal through a definition hash apart:\n  {self}\n  {other}"
            );
        }
        equal
    }
}

impl Eq for Type {}

impl std::hash::Hash for Type {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        type_hash_go(self, &mut TermHasher::default(), state);
    }
}

/// How a comparison takes the names two types give the binders around a part they share.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum BinderNames {
    /// Spelled alike, as `Type`'s `==` and hash take them: a binder pairs with no other.
    #[default]
    Exact,
    /// Each side's name for a binder pairs with the other's: alpha-equivalence.
    Alpha,
}

/// The comparison of two types, for `Type`'s `==` and [`type_eq_under_definitions`] alike.
///
/// A type `let` stands for its body with its definition read at each read of its binder. A
/// refinement is a set of predicates, each compared by its normal form. A held term's free read
/// of a defined binder compares as the definition ([`TermEq`]). The positions two types share
/// are those [`crate::ccl::pairing::paired_parts`] pairs, with the binders around them taken as
/// `cx.names` says. [`type_hash_go`] hashes what [`BinderNames::Exact`] compares.
fn type_eq_go<'d>(a: &'d Type, b: &'d Type, cx: &mut TermEq<'d>) -> bool {
    use Type as T;
    if let T::Let(l) = a {
        let previous = cx.left_context;
        cx.next_context += 1;
        cx.left_context = cx.next_context;
        cx.left_lets
            .push((l.name.clone(), &l.definition, cx.left_depth));
        let equal = type_eq_go(&l.body, b, cx);
        cx.left_lets.pop();
        cx.left_context = previous;
        return equal;
    }
    if let T::Let(l) = b {
        let previous = cx.right_context;
        cx.next_context += 1;
        cx.right_context = cx.next_context;
        cx.right_lets
            .push((l.name.clone(), &l.definition, cx.right_depth));
        let equal = type_eq_go(a, &l.body, cx);
        cx.right_lets.pop();
        cx.right_context = previous;
        return equal;
    }
    match (a, b) {
        (T::Refinement(x, xs), T::Refinement(y, ys)) => {
            // A set: each member of either is one of the other's.
            type_eq_go(x, y, cx)
                && xs
                    .iter()
                    .all(|r| ys.iter().any(|q| refinement_eq_go(r, q, cx)))
                && ys
                    .iter()
                    .all(|q| xs.iter().any(|r| refinement_eq_go(r, q, cx)))
        }
        (T::Refinement(..), _) | (_, T::Refinement(..)) => false,
        (T::CollectionProjection(x), T::CollectionProjection(y)) => {
            x.part == y.part && cx.held_eq(&x.term, &y.term)
        }
        (T::FamilyApp(x), T::FamilyApp(y)) => {
            x.param == y.param
                && match (x.lookup_arguments(), y.lookup_arguments()) {
                    (Some((a, _)), Some((b, _))) => type_eq_go(&a.ty, &b.ty, cx),
                    _ => true,
                }
                && x.args.len() == y.args.len()
                && x.args
                    .iter()
                    .zip(&y.args)
                    .all(|(p, q)| cmp_term_modulo_ty_slots_go(&p.term, &q.term, cx).is_eq())
        }
        (T::BoundedHole(x), T::BoundedHole(y)) => type_eq_go(x, y, cx),
        (T::Fun { binder: l, .. }, T::Fun { binder: r, .. })
            if l.parameter_count() != r.parameter_count() =>
        {
            false
        }
        // Exact equality compares ordered fields. Pairing by label searches for each field.
        (T::Record(x), T::Record(y)) if cx.names == BinderNames::Exact => {
            x.len() == y.len()
                && x.iter()
                    .zip(y)
                    .all(|((l, a), (r, b))| l == r && type_eq_go(a, b, cx))
        }
        (T::Variant(x, xo), T::Variant(y, yo)) if cx.names == BinderNames::Exact => {
            xo == yo
                && x.len() == y.len()
                && x.iter()
                    .zip(y)
                    .all(|((l, a), (r, b))| l == r && type_eq_go(a, b, cx))
        }
        _ => match crate::ccl::pairing::paired_parts(a, b) {
            Some(pairing) => {
                // A witness's identity does not depend on the number of its candidates.
                let exact = pairing.exact
                    || matches!((a, b),
                    (T::Fun { fun_kind: x, capabilities: xc, .. },
                     T::Fun { fun_kind: y, capabilities: yc, .. }) if x == y && xc == yc);
                exact
                    && (cx.names == BinderNames::Alpha || spelled_alike(a, b))
                    && pairing.parts.iter().all(|part| part_eq(a, b, part, cx))
            }
            None => leaf_eq(a, b),
        },
    }
}

/// Whether the part `part` of `a` and `b` is one part ([`type_eq_go`]), under the binders each
/// puts around it. A witness is one by its identity ([`Witness`]'s `==`), so the types one
/// witness ranges over on both sides are no part to compare, and exact names compare a funkind
/// by its witnesses' identity alone ([`spelled_alike`]).
fn part_eq<'d>(
    a: &'d Type,
    b: &'d Type,
    part: &crate::ccl::pairing::Paired<'d>,
    cx: &mut TermEq<'d>,
) -> bool {
    use crate::ccl::pairing::PartAt;
    if let PartAt::Candidate { witness, .. } = part.at
        && (cx.names == BinderNames::Exact || same_witness(a, b, witness))
    {
        return true;
    }
    let paired = cx.pairs.len();
    if cx.names == BinderNames::Alpha {
        for (l, r) in &part.binders {
            if let (Some(l), Some(r)) = (l, r) {
                cx.pairs.push(((*l).clone(), (*r).clone()));
            }
        }
    }
    let (crossed_left, crossed_right) = (
        indexed_binders_over(a, &part.at),
        indexed_binders_over(b, &part.at),
    );
    cx.left_depth += crossed_left;
    cx.right_depth += crossed_right;
    let equal = type_eq_go(part.left, part.right, cx);
    cx.left_depth -= crossed_left;
    cx.right_depth -= crossed_right;
    cx.pairs.truncate(paired);
    equal
}

/// Whether the functions `a` and `b` hold one witness at position `w` of their Σ binders.
fn same_witness(a: &Type, b: &Type, w: usize) -> bool {
    match (a, b) {
        (Type::Fun { fun_kind: x, .. }, Type::Fun { fun_kind: y, .. }) => x
            .witnesses()
            .get(w)
            .is_some_and(|v| y.witnesses().get(w) == Some(v)),
        _ => false,
    }
}

/// Whether two types [`crate::ccl::pairing::paired_parts`] pairs spell alike what
/// [`BinderNames::Exact`] compares beside their parts: one variant, binders named alike, one
/// funkind, and fields and tags in one order, as [`type_hash_go`] hashes them.
fn spelled_alike(a: &Type, b: &Type) -> bool {
    use Type as T;
    match (a, b) {
        (
            T::Fun {
                binder: b1,
                fun_kind: k1,
                ..
            },
            T::Fun {
                binder: b2,
                fun_kind: k2,
                ..
            },
        ) => b1 == b2 && k1 == k2,
        (T::DepTuple(x), T::DepTuple(y)) => x.iter().zip(y).all(|((n, _), (m, _))| n == m),
        (T::Family { binders: x, .. }, T::Family { binders: y, .. }) => {
            x.iter().zip(y).all(|((n, _), (m, _))| n == m)
        }
        (T::Record(x), T::Record(y)) => x.iter().zip(y).all(|((l, _), (m, _))| l == m),
        (T::Variant(x, _), T::Variant(y, _)) => x.iter().zip(y).all(|((l, _), (m, _))| l == m),
        _ => std::mem::discriminant(a) == std::mem::discriminant(b),
    }
}

/// Whether two types [`crate::ccl::pairing::paired_parts`] pairs nothing of are equal: two
/// leaves stating one thing. A generalized type is closed, reading no `let` either side is
/// under, so it compares as it stands.
fn leaf_eq(a: &Type, b: &Type) -> bool {
    use Type as T;
    match a {
        T::Base(x) => matches!(b, T::Base(y) if x == y),
        T::UIntRange(x) => matches!(b, T::UIntRange(y) if x == y),
        T::Hole => matches!(b, T::Hole),
        T::Txn(x) => matches!(b, T::Txn(y) if x == y),
        T::SharedHole(x) => matches!(b, T::SharedHole(y) if x == y),
        T::BarrierHole(x) => matches!(b, T::BarrierHole(y) if x == y),
        T::Infer(x) => matches!(b, T::Infer(y) if x == y),
        T::Undetermined(x) => matches!(b, T::Undetermined(y) if x == y),
        T::DataSource(x) => matches!(b, T::DataSource(y) if x == y),
        T::ChanDom(x, l) => matches!(b, T::ChanDom(y, m) if x == y && l == m),
        T::WitnessRef(x) => matches!(b, T::WitnessRef(y) if x == y),
        T::Param(x) => matches!(b, T::Param(y) if x == y),
        T::Poly(x) => matches!(b, T::Poly(y) if x == y),
        // Types of corresponding shapes pair, and the walk takes the rest before pairing.
        T::Fun { .. }
        | T::Tuple(_)
        | T::OpenTuple(_)
        | T::DepTuple(_)
        | T::Record(_)
        | T::Variant(..)
        | T::Nominal(..)
        | T::History { .. }
        | T::Split { .. }
        | T::Family { .. }
        | T::Let(_)
        | T::Refinement(..)
        | T::BoundedHole(_)
        | T::CollectionProjection(_)
        | T::FamilyApp(_) => false,
    }
}

/// `Type`'s hash, over the parts [`type_eq_go`] compares with [`BinderNames::Exact`]: a type `let` hashes as its
/// body, and a held term reading its binder as the term with the definition discharged
/// ([`TermHasher`]).
fn type_hash_go<H: std::hash::Hasher>(t: &Type, hx: &mut TermHasher, state: &mut H) {
    use Type as T;
    use std::hash::Hash;
    fn under<H: std::hash::Hasher>(t: &Type, n: u32, hx: &mut TermHasher, state: &mut H) {
        hx.descend(n);
        type_hash_go(t, hx, state);
        hx.ascend(n);
    }
    if let T::Let(l) = t {
        hx.enter_let(l);
        type_hash_go(&l.body, hx, state);
        hx.exit_let();
        return;
    }
    std::mem::discriminant(t).hash(state);
    match t {
        T::Fun {
            binder,
            fun_kind,
            domain,
            codomain,
            capabilities,
        } => {
            binder.hash(state);
            fun_kind.hash(state);
            capabilities.hash(state);
            type_hash_go(domain, hx, state);
            under(codomain, 1, hx, state);
        }
        T::Tuple(x) | T::OpenTuple(x) | T::Nominal(_, x) => {
            if let T::Nominal(d, _) = t {
                d.hash(state);
            }
            x.len().hash(state);
            for s in x {
                type_hash_go(s, hx, state);
            }
        }
        T::DepTuple(x) => {
            x.len().hash(state);
            for (k, (n, s)) in x.iter().enumerate() {
                n.hash(state);
                under(s, k as u32, hx, state);
            }
        }
        T::Record(x) => {
            x.len().hash(state);
            for (l, s) in x {
                l.hash(state);
                type_hash_go(s, hx, state);
            }
        }
        T::Variant(x, o) => {
            o.hash(state);
            x.len().hash(state);
            for (l, s) in x {
                l.hash(state);
                type_hash_go(s, hx, state);
            }
        }
        T::Refinement(x, xs) => {
            type_hash_go(x, hx, state);
            // A set, so each distinct member hash once, in any order.
            let mut members: Vec<u64> = xs.iter().map(|r| hx.held_term(&r.predicate)).collect();
            members.sort_unstable();
            members.dedup();
            members.len().hash(state);
            members
                .iter()
                .fold(0u64, |acc, h| acc.wrapping_add(*h))
                .hash(state);
        }
        T::BoundedHole(x) => type_hash_go(x, hx, state),
        T::History {
            function,
            history_kind,
        } => {
            history_kind.hash(state);
            type_hash_go(function, hx, state);
        }
        T::CollectionProjection(p) => {
            p.part.hash(state);
            state.write_u64(hx.held_term(&p.term));
        }
        T::FamilyApp(f) => {
            f.param.hash(state);
            if let Some((collection, _)) = f.lookup_arguments() {
                type_hash_go(&collection.ty, hx, state);
            }
            for a in &f.args {
                state.write_u64(hx.term(&a.term));
            }
        }
        T::Family { binders, body } => {
            binders.len().hash(state);
            for (n, d) in binders {
                n.hash(state);
                type_hash_go(d, hx, state);
            }
            under(body, binders.len() as u32, hx, state);
        }
        T::Split { input, output } => {
            type_hash_go(input, hx, state);
            type_hash_go(output, hx, state);
        }
        T::Base(x) => x.hash(state),
        T::UIntRange(x) => x.hash(state),
        T::Txn(realm) => type_hash_go(realm, hx, state),
        T::Hole => {}
        T::SharedHole(x) => x.hash(state),
        T::BarrierHole(x) => x.hash(state),
        T::Infer(x) => x.hash(state),
        T::Undetermined(x) => x.hash(state),
        T::DataSource(x) => x.hash(state),
        T::ChanDom(x, l) => {
            x.hash(state);
            l.hash(state);
        }
        T::WitnessRef(x) => x.hash(state),
        T::Param(x) => x.hash(state),
        T::Poly(x) => x.hash(state),
        T::Let(_) => unreachable!("a type `let` hashes as its body"),
    }
}

/// A type `let`'s binder and definition, as a substitution's `let` exit holds them
/// ([`crate::ccl::subst::Subst::force_refinement_holding`]).
pub(crate) type TypeLetExit = (crate::ccl::Name, Rc<HeldTerm>);

/// Whether `x`, read under the type `let`s `x_lets`, and `y`, read under `y_lets`, are one
/// refinement: each side's read of a binder its `let`s define compares as the definition
/// ([`refinement_eq_go`]). The `let`s stand where the refinements do, outermost first.
pub(crate) fn refinement_eq_under_lets(
    x: &Refinement,
    x_lets: &[TypeLetExit],
    y: &Refinement,
    y_lets: &[TypeLetExit],
) -> bool {
    if x_lets.is_empty() && y_lets.is_empty() {
        return x == y;
    }
    let none = |_: &crate::ccl::Name| None;
    let mut cx = TermEq {
        definitions: Some(&none),
        ..TermEq::default()
    };
    cx.left_lets = x_lets.iter().map(|(n, d)| (n.clone(), d, 0)).collect();
    cx.right_lets = y_lets.iter().map(|(n, d)| (n.clone(), d, 0)).collect();
    refinement_eq_go(x, y, &mut cx)
}

/// [`type_eq_under_definitions`] for two refinements.
pub(crate) fn refinement_eq_under_definitions<'d>(
    x: &Refinement,
    y: &Refinement,
    definitions: &'d Definitions<'d>,
) -> bool {
    refinement_eq_go(
        x,
        y,
        &mut TermEq {
            names: BinderNames::Alpha,
            definitions: Some(definitions),
            ..TermEq::default()
        },
    )
}

fn refinement_eq_go(x: &Refinement, y: &Refinement, cx: &mut TermEq<'_>) -> bool {
    cx.held_eq(&x.predicate, &y.predicate)
}

/// The binders of `ty` an index counts at its part `at` ([`children_under_indexed_binders`]).
fn indexed_binders_over(ty: &Type, at: &crate::ccl::pairing::PartAt) -> u32 {
    use crate::ccl::pairing::PartAt;
    match (ty, at) {
        (Type::Fun { .. }, PartAt::Codomain) => 1,
        (Type::DepTuple(_), PartAt::Component(k)) => *k as u32,
        (Type::Family { binders, .. }, PartAt::FamilyBody) => binders.len() as u32,
        _ => 0,
    }
}

/// A definition being compared, by address, depth and definition context.
type DefinitionReadKey = (*const TypedExpr, u32, usize);

/// What an [`eq_term_modulo_ty_slots`] comparison carries down.
#[derive(Default)]
struct TermEq<'d> {
    /// How a type comparison takes the binders around a shared part ([`type_eq_go`]).
    names: BinderNames,
    /// The binders the two sides have introduced ([`cmp_paired_refs`]).
    pairs: Vec<(crate::ccl::Name, crate::ccl::Name)>,
    /// What a free read stands for ([`eq_term_under_definitions`]).
    definitions: Option<&'d Definitions<'d>>,
    /// The type `let`s each side's type walk is under, innermost last
    /// ([`type_eq_under_definitions`]). They come before `definitions`: a copy of a part whose
    /// `let`s a substitution rewrote binds a binder `definitions` defines otherwise.
    /// Each with the binders its indices count around the `let`.
    left_lets: Vec<(crate::ccl::Name, &'d Rc<HeldTerm>, u32)>,
    right_lets: Vec<(crate::ccl::Name, &'d Rc<HeldTerm>, u32)>,
    /// The binders an index counts around the position each side's type walk has reached.
    left_depth: u32,
    right_depth: u32,
    /// Each entered type-let context receives a distinct identity within the comparison.
    /// A definition can read differently in two contexts at the same depth.
    next_context: usize,
    left_context: usize,
    right_context: usize,
    /// The pairs of definitions compared so far, by depth and definition context.
    compared: std::collections::HashMap<(DefinitionReadKey, DefinitionReadKey), bool>,
    /// Each supplied definition as a read compares it ([`TermEq::read_definition`]), by the
    /// definition, its side and its context. A type `let`'s definition keeps its reads itself
    /// ([`HeldTerm::read_through`]).
    read: std::collections::HashMap<(*const TypedExpr, bool, usize), Rc<TypedExpr>>,
    /// Whether the comparison found two parts equal by reading a definition, where their
    /// spellings differ. Only then can a hash that follows the spelling disagree, which
    /// `Type`'s `==` checks in a debug build.
    read_through: bool,
}

/// A definition a comparison reads: a type `let`'s, or one the caller supplies
/// ([`TermEq::definitions`]).
#[derive(Clone, Copy)]
enum DefinitionTerm<'d> {
    Let(&'d Rc<HeldTerm>),
    Supplied(&'d TypedExpr),
}

impl<'d> DefinitionTerm<'d> {
    fn term(self) -> &'d TypedExpr {
        match self {
            DefinitionTerm::Let(d) => d.term(),
            DefinitionTerm::Supplied(d) => d,
        }
    }
}

/// A free read's definition in a comparison ([`TermEq::definition_of`]): the definition, and the
/// binders an index counts between its `let` and the read.
struct ReadDefinition<'d> {
    definition: DefinitionTerm<'d>,
    by: u32,
    /// How many of its side's `let`s stand outside the definition's own: the ones it can read.
    /// `None` for a definition the caller supplies ([`TermEq::definitions`]).
    context: Option<usize>,
}

impl<'d> TermEq<'d> {
    /// Whether the `let`s outside a definition on the left, the first `left` of them, and those
    /// outside one on the right are the same `let`s: one name each, bound to one definition at
    /// one depth. A definition the caller supplies reads the caller's definitions alone, which
    /// are one on both sides.
    fn same_context(&self, left: Option<usize>, right: Option<usize>) -> bool {
        match (left, right) {
            (None, None) => true,
            (Some(l), Some(r)) => {
                l == r
                    && self.left_lets[..l]
                        .iter()
                        .zip(&self.right_lets[..r])
                        .all(|((m, d, a), (n, e, b))| m == n && Rc::ptr_eq(d, e) && a == b)
            }
            _ => false,
        }
    }

    /// Whether one term reads alike on both sides: the `let`s each side is under are the same
    /// ([`Self::same_context`]), and each binder the sides introduced has one name on both.
    fn reads_alike(&self) -> bool {
        self.same_context(Some(self.left_lets.len()), Some(self.right_lets.len()))
            && self.pairs.iter().all(|(l, r)| l == r)
    }

    /// The definition of `e` when it is a free read of a defined binder. `left` says which side
    /// of the pairing `e` is on.
    fn definition_of(&self, e: &TypedExpr, left: bool) -> Option<ReadDefinition<'d>> {
        let TypedExprNode::Var(n) = &e.node else {
            return None;
        };
        self.definition_of_name(n, left)
    }

    /// [`Self::definition_of`] for a free read of `n`.
    fn definition_of_name(&self, n: &crate::ccl::Name, left: bool) -> Option<ReadDefinition<'d>> {
        let bound = self
            .pairs
            .iter()
            .any(|(l, r)| if left { l == n } else { r == n });
        if bound {
            return None;
        }
        let (lets, depth) = if left {
            (&self.left_lets, self.left_depth)
        } else {
            (&self.right_lets, self.right_depth)
        };
        match lets.iter().rposition(|(l, _, _)| l == n) {
            Some(i) => {
                let (_, d, at) = lets[i];
                Some(ReadDefinition {
                    definition: DefinitionTerm::Let(d),
                    by: depth - at,
                    context: Some(i),
                })
            }
            None => self.definitions?(n).map(|d| ReadDefinition {
                definition: DefinitionTerm::Supplied(d),
                by: 0,
                context: None,
            }),
        }
    }

    /// What side `left` gives for a free read of `n`, as a held term read through its
    /// definitions asks ([`HeldTerm::read_through`]).
    fn defined(&self, n: &crate::ccl::Name, left: bool) -> Option<Defined<'d>> {
        self.definition_of_name(n, left)
            .map(|d| match d.definition {
                DefinitionTerm::Let(h) => Defined::Let(Rc::clone(h), d.by),
                DefinitionTerm::Supplied(t) => Defined::Supplied(t),
            })
    }

    /// Whether `d`, standing `by` binders above `other`, equals `other` (`d_left` says which
    /// side `d` is on). Its indices count the binders between, so it is raised by them. It
    /// compares in normal form, as the terms reading it do.
    fn definition_eq(&mut self, d: &ReadDefinition<'d>, other: &TypedExpr, d_left: bool) -> bool {
        let d = self.read_definition(d, d_left);
        if d_left {
            cmp_term_modulo_ty_slots_go(&d, other, self).is_eq()
        } else {
            cmp_term_modulo_ty_slots_go(other, &d, self).is_eq()
        }
    }

    /// Whether `a` and `b` are equal once a free read of a defined binder on either side is
    /// its definition, when either side is one; `None` when neither is.
    fn eq_through_definitions(&mut self, a: &TypedExpr, b: &TypedExpr) -> Option<bool> {
        self.definitions?;
        let (da, db) = (self.definition_of(a, true), self.definition_of(b, false));
        // One binder read free on both sides is one value. A binder both sides define compares
        // by its definitions, each read where its own `let` stands: one shared definition term
        // can read a binder one side defines and the other reads free.
        if let (TypedExprNode::Var(x), TypedExprNode::Var(y)) = (&a.node, &b.node)
            && cmp_paired_refs(&self.pairs, x, y).is_eq()
            && da.is_none()
            && db.is_none()
        {
            return Some(true);
        }
        let equal = match (da, db) {
            (None, None) => None,
            (Some(d), None) => Some(self.definition_eq(&d, b, true)),
            (None, Some(d)) => Some(self.definition_eq(&d, a, false)),
            // One definition read at one depth under the same `let`s on both sides is one
            // value: everything it can read is defined alike.
            (Some(da), Some(db))
                if std::ptr::eq(da.definition.term(), db.definition.term())
                    && da.by == db.by
                    && self.same_context(da.context, db.context) =>
            {
                Some(true)
            }
            (Some(da), Some(db)) => {
                let key = (
                    (
                        std::ptr::from_ref(da.definition.term()),
                        da.by,
                        self.left_context,
                    ),
                    (
                        std::ptr::from_ref(db.definition.term()),
                        db.by,
                        self.right_context,
                    ),
                );
                if let Some(&known) = self.compared.get(&key) {
                    return Some(known);
                }
                // Definitions read no binder either side introduces, so the outcome holds under
                // any pairing.
                let pairs = std::mem::take(&mut self.pairs);
                let (ra, rb) = (
                    self.read_definition(&da, true),
                    self.read_definition(&db, false),
                );
                let equal = cmp_term_modulo_ty_slots_go(&ra, &rb, self).is_eq();
                self.pairs = pairs;
                self.compared.insert(key, equal);
                Some(equal)
            }
        };
        self.read_through |= equal == Some(true);
        equal
    }
}

impl<'d> TermEq<'d> {
    /// Whether the two held terms compare equal in the scopes from which they are read.
    fn held_eq(&mut self, a: &HeldTerm, b: &HeldTerm) -> bool {
        (std::ptr::eq(a, b) && self.reads_alike()) || {
            let a = self.held_read(a, true);
            let b = self.held_read(b, false);
            cmp_term_modulo_ty_slots_go(&a, &b, self).is_eq()
        }
    }

    /// The definition `d` as a read standing `by` binders below its `let` on side `left`
    /// compares it: raised by those binders, which its indices count, and in normal form, the
    /// form the terms reading it compare in, read through side `left`'s definitions
    /// ([`HeldTerm::read_through`]).
    fn read_definition(&mut self, d: &ReadDefinition<'d>, left: bool) -> Rc<TypedExpr> {
        let this = &*self;
        let mut scope = |n: &crate::ccl::Name| this.defined(n, left);
        match d.definition {
            DefinitionTerm::Let(h) => h.read_through(d.by, &mut scope),
            DefinitionTerm::Supplied(t) => {
                let context = if left {
                    self.left_context
                } else {
                    self.right_context
                };
                let key = (std::ptr::from_ref(t), left, context);
                if let Some(read) = self.read.get(&key) {
                    return Rc::clone(read);
                }
                let read = read_defined(Defined::Supplied(t), &mut scope, &mut Lookups::new());
                self.read.insert(key, Rc::clone(&read));
                read
            }
        }
    }

    /// The held term `held` as side `left` compares it: its normal form, read through side
    /// `left`'s definitions where a reduction takes a read of one apart
    /// ([`HeldTerm::read_through`]).
    fn held_read(&mut self, held: &HeldTerm, left: bool) -> Rc<TypedExpr> {
        let (normal, taken_apart) = held.normal_taking_apart();
        if !taken_apart
            .iter()
            .any(|n| self.definition_of_name(n, left).is_some())
        {
            return normal;
        }
        self.read_through = true;
        let this = &*self;
        held.read_through(0, &mut |n| this.defined(n, left))
    }
}

/// Binders the two sides of a [`cmp_term_modulo_ty_slots`] comparison have
/// introduced, paired and innermost last. A reference that resolves to a pair orders by
/// that pair's position, and before a reference that resolves to none. Two references that
/// resolve to none order by name. `rposition` is what makes shadowing right: the innermost
/// pair spelling a name is the one it resolves to.
fn cmp_paired_refs(
    pairs: &[(crate::ccl::Name, crate::ccl::Name)],
    x: &crate::ccl::Name,
    y: &crate::ccl::Name,
) -> std::cmp::Ordering {
    use std::cmp::Ordering::{Greater, Less};
    match (
        pairs.iter().rposition(|(l, _)| l == x),
        pairs.iter().rposition(|(_, r)| r == y),
    ) {
        (Some(i), Some(j)) => i.cmp(&j),
        (None, None) => x.cmp(y),
        (Some(_), None) => Less,
        (None, Some(_)) => Greater,
    }
}

/// The first of `orders` that is not `Equal`, or `Equal`. `orders` runs lazily, so the
/// comparison stops at the first child that decides it.
fn first_unequal(mut orders: impl Iterator<Item = std::cmp::Ordering>) -> std::cmp::Ordering {
    orders
        .find(|order| order.is_ne())
        .unwrap_or(std::cmp::Ordering::Equal)
}

/// Compare `xs` and `ys` pairwise, a shorter list before a longer one.
fn cmp_term_lists(xs: &[TypedExpr], ys: &[TypedExpr], cx: &mut TermEq<'_>) -> std::cmp::Ordering {
    xs.len().cmp(&ys.len()).then_with(|| {
        first_unequal(
            xs.iter()
                .zip(ys)
                .map(|(x, y)| cmp_term_modulo_ty_slots_go(x, y, cx)),
        )
    })
}

/// Compare two optional children, an absent one before a present one.
fn cmp_optional_terms(
    x: Option<&TypedExpr>,
    y: Option<&TypedExpr>,
    cx: &mut TermEq<'_>,
) -> std::cmp::Ordering {
    use std::cmp::Ordering::{Equal, Greater, Less};
    match (x, y) {
        (None, None) => Equal,
        (None, Some(_)) => Less,
        (Some(_), None) => Greater,
        (Some(x), Some(y)) => cmp_term_modulo_ty_slots_go(x, y, cx),
    }
}

/// Compare `children` pairwise with `(l, r)` paired over them, restoring `pairs` before
/// returning: the binder scopes over these children and nothing after them.
fn cmp_under_binder(
    cx: &mut TermEq<'_>,
    l: &crate::ccl::Name,
    r: &crate::ccl::Name,
    children: &[(&TypedExpr, &TypedExpr)],
) -> std::cmp::Ordering {
    cx.pairs.push((l.clone(), r.clone()));
    let order = first_unequal(
        children
            .iter()
            .map(|(x, y)| cmp_term_modulo_ty_slots_go(x, y, cx)),
    );
    cx.pairs.pop();
    order
}

/// Compare two cast targets' domain-refinement predicates term-wise (see
/// [`cmp_term_modulo_ty_slots`]): a target with none before one with some, then by the
/// number of predicates, then by the predicates of each sorted in this order.
///
/// Each set is sorted **under the enclosing pairing**: a nested predicate may reference a
/// binder the outer predicate introduced (a comprehension inside a filter), and that
/// reference resolves by position like any other, so the comparison cannot start a fresh
/// pairing the way `RefinementSet`'s own `PartialEq` does. A side sorts under the pairing of
/// its own binders with themselves, which orders its members as the other side's
/// counterparts order. Equal sorted lists are then exactly equal sets. Members compare by
/// normal form, as every predicate does (`src/ccl/design/type-inference.md`, "Predicates are
/// compared by normal form"). The mutual recursion terminates on tree shape: predicates are
/// acyclic `Rc<TypedExpr>`s, so a cast target cannot contain the term comparing it.
fn cmp_cast_target_predicates(t1: &Type, t2: &Type, cx: &mut TermEq<'_>) -> std::cmp::Ordering {
    use std::cmp::Ordering::{Equal, Greater, Less};
    match (
        ccl_utils::cast_target_refinement(t1),
        ccl_utils::cast_target_refinement(t2),
    ) {
        (None, None) => Equal,
        (None, Some(_)) => Less,
        (Some(_), None) => Greater,
        (Some(s1), Some(s2)) => s1.len().cmp(&s2.len()).then_with(|| {
            let sorted = |set: &RefinementSet, pairs: Vec<(crate::ccl::Name, crate::ccl::Name)>| {
                let mut normals: Vec<Rc<TypedExpr>> = set.iter().map(Refinement::normal).collect();
                let mut own = TermEq {
                    pairs,
                    ..TermEq::default()
                };
                normals.sort_by(|x, y| cmp_term_modulo_ty_slots_go(x, y, &mut own));
                normals
            };
            let left = sorted(
                &s1,
                cx.pairs
                    .iter()
                    .map(|(l, _)| (l.clone(), l.clone()))
                    .collect(),
            );
            let right = sorted(
                &s2,
                cx.pairs
                    .iter()
                    .map(|(_, r)| (r.clone(), r.clone()))
                    .collect(),
            );
            first_unequal(
                left.iter()
                    .zip(&right)
                    .map(|(x, y)| cmp_term_modulo_ty_slots_go(x, y, cx)),
            )
        }),
    }
}

/// Whether `ty` contains a **free** [`Type::WitnessRef`] — one that no enclosing function's
/// slot *within this type* binds.
///
/// A bound witness is ordinary and expected: it is how a sum's body names the domain the
/// witness picked. A **free** one is a type that has lost its binder, which is what
/// happens when a pass reaches into a sum for its body and does not put the binder back. Such a
/// type means nothing on its own — `s` denotes "whichever domain", and with no sum there
/// is no "which" to range over — so consumers downstream read it as a concrete leaf and
/// compare it against real domains.
///
/// The scoping mirrors witness substitution exactly: a sum binds the witness in its
/// **body**, while its kind's candidates are written in the enclosing scope, so a
/// reference among them belongs to an *outer* binder and is free unless one exists.
/// `in_scope` are the binders already open around this type — empty for a standalone
/// type, and the enclosing tree's binders for a type slot inside a term (see
/// `debug_assert_no_free_witness`).
pub fn has_free_witness_ref(ty: &Type, in_scope: &[WitnessId]) -> bool {
    !free_witness_refs(ty, in_scope).is_empty()
}

/// Which witnesses `ty` mentions free — the witnesses of
/// [`has_free_witness_ref`], for a caller that must act on *who* rather than
/// on whether.
///
/// A domain that **is** the witness names one; a domain that merely *mentions* it —
/// `(𝑤, 𝐷)`, the index of a summed collection iterated beside a second generator — names
/// it just as much, and reading only the whole misses it. Every free occurrence is
/// reported, in first-encounter order, without duplicates.
pub fn free_witness_refs(ty: &Type, in_scope: &[WitnessId]) -> Vec<WitnessId> {
    free_witness_refs_with(ty, in_scope, None)
}

/// Free witnesses when live function kinds also bind their known witness names.
pub(crate) fn free_witness_refs_in(
    solver: &Solver,
    ty: &Type,
    in_scope: &[WitnessId],
) -> Vec<WitnessId> {
    free_witness_refs_with(ty, in_scope, Some(solver))
}

fn free_witness_refs_with(
    ty: &Type,
    in_scope: &[WitnessId],
    solver: Option<&Solver>,
) -> Vec<WitnessId> {
    fn go<'ty>(
        ty: &'ty Type,
        scope: &mut Vec<WitnessId>,
        kinds: &mut Vec<&'ty FunKindVar>,
        solver: Option<&Solver>,
        found: &mut Vec<WitnessId>,
    ) {
        match ty {
            // Free iff it names no binder in scope. Testing the **name** rather than
            // "is there a sum somewhere above" is what makes this catch the real error:
            // an occurrence sitting under an *unrelated* sum is still free.
            Type::WitnessRef(w) => {
                // **Bound iff it names a binder in scope.** A reference is a name, so this
                // is name membership and nothing else.
                if !scope.contains(w)
                    && !found.contains(w)
                    && !solver
                        .is_some_and(|solver| kinds.iter().any(|kind| kind.may_bind(solver, w)))
                {
                    found.push(*w);
                }
            }
            Type::Fun {
                fun_kind: FunKind::Data(Some(ws)),
                domain,
                codomain,
                ..
            } if !ws.is_empty() => {
                // The slot is a **telescope**: binder 𝑖's kind is written under binders
                // 0‥𝑖−1 (a nested source's candidates may name the outer witness), and
                // the domain and codomain are under all of them.
                let base = scope.len();
                for w in ws.iter() {
                    for t in w.types() {
                        go(t, scope, kinds, solver, found);
                    }
                    scope.push(*w.id());
                }
                go(domain, scope, kinds, solver, found);
                go(codomain, scope, kinds, solver, found);
                scope.truncate(base);
            }
            Type::Fun {
                fun_kind: FunKind::Var(kind),
                domain,
                codomain,
                ..
            } if solver.is_some() || kind.has_quantified_names() => {
                let base = scope.len();
                scope.extend_from_slice(kind.declared_binder_ids());
                if solver.is_some() {
                    kinds.push(kind);
                }
                go(domain, scope, kinds, solver, found);
                go(codomain, scope, kinds, solver, found);
                if solver.is_some() {
                    kinds.pop();
                }
                scope.truncate(base);
            }
            other => other.walk_children(|c| go(c, scope, kinds, solver, found)),
        }
    }
    let mut found = Vec::new();
    go(
        ty,
        &mut in_scope.to_vec(),
        &mut Vec::new(),
        solver,
        &mut found,
    );
    found
}

/// Replace every occurrence of `binder` in `ty` by `candidate` — the same substitution
/// [`Type::instantiate_sum`] performs, for a type reached from outside a sum's body.
///
/// Two shapes arrive here, and realization ([`crate::ccl::planning`]) walks a leg's type
/// slots without knowing which it holds. A witness **escapes** its sum once a term is
/// decomposed: a filter's predicate is indexed by the element, so its types name the
/// witness while no `Σ` is in sight, and instantiating means substituting at the
/// occurrences with no binder to strip. A slot may equally still hold the **whole sum**,
/// which this opens at `candidate` rather than walking through
/// ([`WitnessMapping::Discharge`](crate::ccl::subst::WitnessMapping::Discharge)).
pub fn instantiate_witness(
    vars: &mut dyn Vars,
    ty: &Type,
    binder: &WitnessId,
    candidate: &Type,
) -> Type {
    Subst::discharge_witness(binder, candidate).apply_type_in(vars, ty)
}

/// Whether `ty` mentions `binder` anywhere. Binder ids are globally unique, so any
/// occurrence is this binder's and no scope tracking is needed to recognise one.
pub(crate) fn mentions_witness(ty: &Type, binder: &WitnessId) -> bool {
    ty.holds_type(&|ty| matches!(ty, Type::WitnessRef(w) if w == binder))
}

/// A renaming of witness references, applied by [`Type::rename_witnesses`].
pub type WitnessRenaming = std::collections::BTreeMap<WitnessId, WitnessId>;

/// The order [`cmp_term_modulo_ty_slots`] gives nodes of different shapes.
///
/// Exhaustive, with no `_`: a variant added to [`TypedExprNode`] stops this compiling,
/// which is the signal to give it a rank and an arm in [`cmp_term_modulo_ty_slots_go`].
fn shape_rank(node: &TypedExprNode) -> u8 {
    use TypedExprNode as N;
    match node {
        N::Lit(_) => 0,
        N::Var(_) => 1,
        N::Builtin(_) => 2,
        N::Apply { .. } => 3,
        N::Cast { .. } => 4,
        N::BinOp { .. } => 5,
        N::UnaryOp(..) => 6,
        N::Borrow(_) => 7,
        N::Lambda { .. } => 8,
        N::Aggregate { .. } => 9,
        N::Let { .. } => 10,
        N::List(_) => 11,
        N::Case { .. } => 12,
        N::Raise { .. } => 13,
        N::Try { .. } => 14,
        N::VariantCtor { .. } => 15,
        N::NominalCtor { .. } => 16,
        N::Method { .. } => 17,
        N::TraitFn { .. } => 18,
        N::For { .. } => 19,
        N::MutDecl { .. } => 20,
        N::MutWrite { .. } => 21,
        N::Tuple(_) => 22,
        N::Arguments(_) => 23,
        N::Proj(_) => 24,
        N::Record(_) => 25,
        N::Source(..) => 26,
        N::Compose(_) => 27,
        N::Copair(_) => 28,
        N::DisjointJoin(_) => 29,
        N::Realized { .. } => 30,
        N::ExprStmt { .. } => 31,
        N::Feed { .. } => 32,
        N::Define { .. } => 33,
        N::Defer => 34,
        N::Abstract => 35,
        N::Begin { .. } => 36,
        N::LoadFrom(_) => 37,
        N::Reading(_) => 38,
        N::Error => 39,
        // The shapes no term this walk compares holds. They have a rank, so a comparison
        // with another shape is answered, and no arm, so two of one shape panic.
        N::Comprehension { .. } => 40,
        N::DefGroup { .. } => 41,
        N::LetRec { .. } => 42,
        N::Transact { .. } => 43,
        N::LetType { .. } => 44,
        N::Run { .. } => 45,
    }
}

/// The order [`cmp_term_modulo_ty_slots`] gives builtins: by variant, then by payload. A
/// constructor's declaration orders by
/// [`NominalDecl::term_order`](crate::ccl::nominal::NominalDecl::term_order),
/// since a nominal type has no order of its own. Exhaustive like [`shape_rank`].
fn cmp_builtins(a: &crate::ccl::Builtin, b: &crate::ccl::Builtin) -> std::cmp::Ordering {
    use crate::ccl::Builtin as B;
    fn rank(builtin: &B) -> u8 {
        match builtin {
            B::Id => 0,
            B::Box => 1,
            B::Unbox => 2,
            B::EmptyMap => 3,
            B::Curry => 4,
            B::CurryOver => 5,
            B::StrengthOver => 6,
            B::Const => 7,
            B::Zip => 8,
            B::Apply => 9,
            B::Map => 10,
            B::MapDomain => 11,
            B::Compose => 12,
            B::Converse => 13,
            B::Uncurry(_) => 14,
            B::Restrict => 15,
            B::Iterate => 16,
            B::PermuteDomain => 17,
            B::FlattenDomain => 18,
            B::BinOp(_) => 19,
            B::Neg => 20,
            B::NotFn => 21,
            B::FilterValues => 22,
            B::Sum => 23,
            B::Max => 24,
            B::Min => 25,
            B::Drain => 26,
            B::Sole => 27,
            B::FinalOrDefault => 28,
            B::GetPrevSeq => 29,
            B::GetPrevTxn => 30,
            B::BeginTxn => 31,
            B::AwaitFinal => 32,
            B::Copair => 33,
            B::FinalRead => 34,
            B::VariantProject(_) => 35,
            B::VariantWrap(_) => 36,
            B::CollectionContains => 37,
            B::LookupChecked => 38,
            B::Insert => 39,
            B::VariantIs(_) => 40,
            B::IntToUint => 41,
            B::IntEqUint => 42,
            B::Reading(_) => 43,
            B::CtorIs(_) => 44,
            B::CtorPayload(_) => 45,
            B::Primitive(_) => 46,
        }
    }
    match (a, b) {
        (B::Uncurry(x), B::Uncurry(y)) => x.cmp(y),
        (B::BinOp(x), B::BinOp(y)) => x.cmp(y),
        (B::VariantProject(x), B::VariantProject(y))
        | (B::VariantWrap(x), B::VariantWrap(y))
        | (B::VariantIs(x), B::VariantIs(y)) => x.cmp(y),
        (B::Reading(x), B::Reading(y)) => x.cmp(y),
        (B::Primitive(x), B::Primitive(y)) => x.cmp(y),
        (B::CtorIs(x), B::CtorIs(y)) | (B::CtorPayload(x), B::CtorPayload(y)) => x.cmp(y),
        _ => rank(a).cmp(&rank(b)),
    }
}

/// The order [`cmp_term_modulo_ty_slots`] gives two branch heads: a tag before a
/// constructor, tags by label, and constructors by
/// [`NominalDecl::term_order`](crate::ccl::nominal::NominalDecl::term_order)
/// then name.
fn cmp_pattern_heads(
    a: &crate::ccl::expr::PatternHead,
    b: &crate::ccl::expr::PatternHead,
) -> std::cmp::Ordering {
    use crate::ccl::expr::PatternHead as H;
    use std::cmp::Ordering::{Greater, Less};
    match (a, b) {
        (H::Tag(x), H::Tag(y)) => x.cmp(y),
        (H::Constructor { decl: d1, ctor: c1 }, H::Constructor { decl: d2, ctor: c2 }) => {
            d1.term_order(d2).then_with(|| c1.cmp(c2))
        }
        (H::Tag(_), H::Constructor { .. }) => Less,
        (H::Constructor { .. }, H::Tag(_)) => Greater,
    }
}

fn cmp_places_modulo_ty_slots(
    a: &crate::ccl::place::Place,
    b: &crate::ccl::place::Place,
    cx: &mut TermEq<'_>,
) -> std::cmp::Ordering {
    use crate::ccl::place::Projection::{Field, Index};
    use std::cmp::Ordering::{Greater, Less};
    cmp_paired_refs(&cx.pairs, &a.root, &b.root)
        .then_with(|| a.path.len().cmp(&b.path.len()))
        .then_with(|| {
            first_unequal(a.path.iter().zip(&b.path).map(|(x, y)| match (x, y) {
                (Field { key: x, .. }, Field { key: y, .. }) => x.cmp(y),
                (Index(x), Index(y)) => cmp_term_modulo_ty_slots_go(x, y, cx),
                (Field { .. }, Index(_)) => Less,
                (Index(_), Field { .. }) => Greater,
            }))
        })
}

/// Recursive worker for [`cmp_term_modulo_ty_slots`].
fn cmp_term_modulo_ty_slots_go(
    a: &TypedExpr,
    b: &TypedExpr,
    cx: &mut TermEq<'_>,
) -> std::cmp::Ordering {
    // A comparison reading definitions decides equality alone, which is all its callers ask
    // ([`eq_term_under_definitions`]): two terms that differ once a read is its definition
    // order as the plain terms do, or one way where those are alike.
    if let Some(equal) = cx.eq_through_definitions(a, b) {
        if equal {
            return Equal;
        }
        let plain = cmp_term_modulo_ty_slots(a, b);
        return if plain.is_eq() {
            std::cmp::Ordering::Less
        } else {
            plain
        };
    }
    use TypedExprNode as N;
    use std::cmp::Ordering::Equal;
    match (&a.node, &b.node) {
        (N::Lit(x), N::Lit(y)) => x.cmp(y),
        (N::Var(x), N::Var(y)) => cmp_paired_refs(&cx.pairs, x, y),
        (N::Borrow(x), N::Borrow(y)) => cmp_places_modulo_ty_slots(x, y, cx),
        (N::Builtin(x), N::Builtin(y)) => cmp_builtins(x, y),
        (
            N::TraitFn {
                trait_: t1,
                function: f1,
                ..
            },
            N::TraitFn {
                trait_: t2,
                function: f2,
                ..
            },
        ) => t1.cmp(t2).then_with(|| f1.cmp(f2)),
        (N::Proj(x), N::Proj(y)) => x.cmp(y),
        (N::Source(x, p), N::Source(y, q)) => x.cmp(y).then_with(|| p.cmp(q)),
        // A `LoadFrom` name is not a reference to a binder the compared term introduces:
        // it addresses a variable the *retired* version declared, so it is that source's
        // own spelling and compares as one (`src/ccl/scope.rs`, where it is a leaf rather
        // than a `VarRef`). Resolving it through the pairing would equate two spellings
        // that name different predecessors' variables.
        (N::LoadFrom(x), N::LoadFrom(y)) => x.cmp(y),
        (N::Reading(x), N::Reading(y)) => x.cmp(y),
        (N::Defer, N::Defer) | (N::Abstract, N::Abstract) | (N::Error, N::Error) => Equal,
        (
            N::Apply {
                function: f1,
                argument: a1,
            },
            N::Apply {
                function: f2,
                argument: a2,
            },
        ) => cmp_term_modulo_ty_slots_go(f1, f2, cx)
            .then_with(|| cmp_term_modulo_ty_slots_go(a1, a2, cx)),
        (
            N::Cast {
                value: v1,
                target: t1,
            },
            N::Cast {
                value: v2,
                target: t2,
            },
        ) => cmp_term_modulo_ty_slots_go(v1, v2, cx)
            .then_with(|| cmp_cast_target_predicates(t1, t2, cx)),
        (
            N::BinOp {
                left: l1,
                op: o1,
                right: r1,
                ..
            },
            N::BinOp {
                left: l2,
                op: o2,
                right: r2,
                ..
            },
        ) => o1
            .cmp(o2)
            .then_with(|| cmp_term_modulo_ty_slots_go(l1, l2, cx))
            .then_with(|| cmp_term_modulo_ty_slots_go(r1, r2, cx)),
        (N::UnaryOp(k1, e1, _), N::UnaryOp(k2, e2, _)) => k1
            .cmp(k2)
            .then_with(|| cmp_term_modulo_ty_slots_go(e1, e2, cx)),
        (
            N::Lambda {
                params: p1,
                body: b1,
            },
            N::Lambda {
                params: p2,
                body: b2,
            },
            // A lambda's parameters are binders the predicate introduces: pair
            // them in order and compare the bodies under the pairing, so the bodies'
            // references to them match by position.
        ) => p1.len().cmp(&p2.len()).then_with(|| {
            let base = cx.pairs.len();
            cx.pairs.extend(
                p1.iter()
                    .zip(p2)
                    .map(|(a, b)| (a.name.clone(), b.name.clone())),
            );
            let order = cmp_term_modulo_ty_slots_go(b1, b2, cx);
            cx.pairs.truncate(base);
            order
        }),
        (
            N::Aggregate {
                input: i1,
                kind: k1,
            },
            N::Aggregate {
                input: i2,
                kind: k2,
            },
        ) => k1
            .cmp(k2)
            .then_with(|| cmp_term_modulo_ty_slots_go(i1, i2, cx)),
        // `bound_expr` or `init` sits outside the binder's scope; the binder scopes over
        // `body`.
        (
            N::Let {
                binding: bd1,
                bound_expr: e1,
                body: b1,
            },
            N::Let {
                binding: bd2,
                bound_expr: e2,
                body: b2,
            },
        ) => cmp_term_modulo_ty_slots_go(e1, e2, cx)
            .then_with(|| cmp_under_binder(cx, &bd1.name, &bd2.name, &[(b1, b2)])),
        (
            N::MutDecl {
                storage: s1,
                binding: bd1,
                init: e1,
                body: b1,
            },
            N::MutDecl {
                storage: s2,
                binding: bd2,
                init: e2,
                body: b2,
            },
        ) => s1
            .cmp(s2)
            .then_with(|| cmp_term_modulo_ty_slots_go(e1, e2, cx))
            .then_with(|| cmp_under_binder(cx, &bd1.name, &bd2.name, &[(b1, b2)])),
        (
            N::For {
                position: p1,
                target: t1,
                iter: it1,
                body: b1,
            },
            N::For {
                position: p2,
                target: t2,
                iter: it2,
                body: b2,
            },
            // The source is evaluated outside the loop; the position and target are bound over
            // the body.
        ) => cmp_term_modulo_ty_slots_go(it1, it2, cx).then_with(|| {
            cx.pairs.push(((**p1).clone(), (**p2).clone()));
            let order = cmp_under_binder(cx, &t1.name, &t2.name, &[(b1, b2)]);
            cx.pairs.pop();
            order
        }),
        (
            N::MutWrite {
                place: p1,
                value: v1,
            },
            N::MutWrite {
                place: p2,
                value: v2,
            },
        ) => cmp_places_modulo_ty_slots(p1, p2, cx)
            .then_with(|| cmp_term_modulo_ty_slots_go(v1, v2, cx)),
        (
            N::Begin {
                body: b1,
                commits_on: c1,
                domain: d1,
            },
            N::Begin {
                body: b2,
                commits_on: c2,
                domain: d2,
            },
        ) => cmp_type_for_term(d1, d2)
            .then_with(|| c1.cmp(c2))
            .then_with(|| cmp_term_modulo_ty_slots_go(b1, b2, cx)),
        (N::List(x), N::List(y))
        | (N::Tuple(x), N::Tuple(y))
        | (N::Arguments(x), N::Arguments(y))
        | (N::Compose(x), N::Compose(y))
        | (N::Copair(x), N::Copair(y))
        | (N::DisjointJoin(x), N::DisjointJoin(y))
        | (N::Realized { legs: x, .. }, N::Realized { legs: y, .. }) => cmp_term_lists(x, y, cx),
        (
            N::Case {
                scrutinee: s1,
                branches: br1,
                refuted: r1,
            },
            N::Case {
                scrutinee: s2,
                branches: br2,
                refuted: r2,
            },
        ) => cmp_optional_terms(s1.as_deref(), s2.as_deref(), cx)
            .then_with(|| r1.cmp(r2))
            .then_with(|| br1.len().cmp(&br2.len()))
            .then_with(|| {
                first_unequal(br1.iter().zip(br2).map(|(x, y)| {
                    use std::cmp::Ordering::{Greater, Less};
                    match (&x.pattern, &y.pattern) {
                        // A payload binder scopes over the guard and the body
                        // both, so both compare under the pairing.
                        (Some(p), Some(q)) => cmp_pattern_heads(&p.head, &q.head).then_with(|| {
                            cmp_under_binder(
                                cx,
                                &p.binding.name,
                                &q.binding.name,
                                &[(&x.guard, &y.guard), (&x.body, &y.body)],
                            )
                        }),
                        (None, None) => cmp_term_modulo_ty_slots_go(&x.guard, &y.guard, cx)
                            .then_with(|| cmp_term_modulo_ty_slots_go(&x.body, &y.body, cx)),
                        (None, Some(_)) => Less,
                        (Some(_), None) => Greater,
                    }
                }))
            }),
        (N::Raise { value: v1 }, N::Raise { value: v2 }) => cmp_term_modulo_ty_slots_go(v1, v2, cx),
        // Each clause binds its exception in its body; which type it catches is a type slot.
        (
            N::Try {
                body: b1,
                handlers: h1,
            },
            N::Try {
                body: b2,
                handlers: h2,
            },
        ) => cmp_term_modulo_ty_slots_go(b1, b2, cx)
            .then_with(|| h1.len().cmp(&h2.len()))
            .then_with(|| {
                first_unequal(h1.iter().zip(h2).map(|(x, y)| {
                    cmp_under_binder(cx, &x.binding.name, &y.binding.name, &[(&x.body, &y.body)])
                }))
            }),
        (
            N::VariantCtor {
                tag_occurrence: _,
                tag: t1,
                payload: p1,
            },
            N::VariantCtor {
                tag_occurrence: _,
                tag: t2,
                payload: p2,
            },
        ) => t1
            .cmp(t2)
            .then_with(|| cmp_term_modulo_ty_slots_go(p1, p2, cx)),
        (
            N::NominalCtor {
                decl: d1,
                ctor: c1,
                payload: p1,
            },
            N::NominalCtor {
                decl: d2,
                ctor: c2,
                payload: p2,
            },
        ) => d1
            .term_order(d2)
            .then_with(|| c1.cmp(c2))
            .then_with(|| cmp_term_modulo_ty_slots_go(p1, p2, cx)),
        (
            N::Method {
                name: m1,
                args: a1,
                candidates: c1,
                ..
            },
            N::Method {
                name: m2,
                args: a2,
                candidates: c2,
                ..
            },
        ) => m1
            .cmp(m2)
            .then_with(|| a1.cmp(a2))
            .then_with(|| c1.len().cmp(&c2.len()))
            .then_with(|| {
                first_unequal(c1.iter().zip(c2).map(|(x, y)| {
                    x.decl
                        .term_order(&y.decl)
                        .then_with(|| x.params.cmp(&y.params))
                        .then_with(|| cmp_term_modulo_ty_slots_go(&x.function, &y.function, cx))
                }))
            }),
        (N::Record(f1), N::Record(f2)) => f1.len().cmp(&f2.len()).then_with(|| {
            first_unequal(f1.iter().zip(f2).map(|(x, y)| {
                x.label
                    .cmp(&y.label)
                    .then_with(|| cmp_term_modulo_ty_slots_go(&x.value, &y.value, cx))
            }))
        }),
        (N::ExprStmt { expr: e1, body: b1 }, N::ExprStmt { expr: e2, body: b2 }) => {
            cmp_term_modulo_ty_slots_go(e1, e2, cx)
                .then_with(|| cmp_term_modulo_ty_slots_go(b1, b2, cx))
        }
        (
            N::Feed {
                name_occurrence: _,
                name: n1,
                value: v1,
                ..
            },
            N::Feed {
                name_occurrence: _,
                name: n2,
                value: v2,
                ..
            },
        )
        | (
            N::Define {
                name_occurrence: _,
                name: n1,
                value: v1,
            },
            N::Define {
                name_occurrence: _,
                name: n2,
                value: v2,
            },
            // A `Feed`/`Define` name is a *use* of the binder that introduced
            // the place (`ccl::scope`), so it resolves like any reference.
        ) => {
            cmp_paired_refs(&cx.pairs, n1, n2).then_with(|| cmp_term_modulo_ty_slots_go(v1, v2, cx))
        }
        _ => {
            // Two nodes of one shape that reach here are a shape with no arm, which has no
            // order, and answering one would make a term compare unequal to a structural
            // copy of itself. `LetRec`, `Transact`, `LetType`, `Run`, `Comprehension` and
            // `DefGroup` are the shapes left out. A predicate never acquires one: the phases
            // that mint them do not rewrite inside a predicate
            // (`debug_assert_predicate_shape`). Neither does a discharge's captured argument,
            // taken during inference, before those phases run.
            let (x, y) = (shape_rank(&a.node), shape_rank(&b.node));
            assert_ne!(
                x,
                y,
                "two nodes of shape {:?} compared, which no term this walk compares holds",
                std::mem::discriminant(&a.node),
            );
            x.cmp(&y)
        }
    }
}

/// Structural hash of a term, the hashing counterpart of
/// [`eq_term_modulo_ty_slots`]: it hashes the term's node discriminant
/// and scalar leaves (operators, builtins, literals, names) and recurses
/// into child `Expr`s, but never hashes the embedded `Type`s. Skipping
/// types keeps the hash stable while inference resolves the term's
/// type slots in place, and keeps it non-recursive through refinements (so
/// it always terminates and adds no extra borrows).
///
/// A reference to a binder the term itself introduces hashes as that
/// binder's **position**, counted from the innermost binder, not its name, which is what makes
/// the hash α-invariant alongside `eq`. A binder's own name is never hashed, so hash stays
/// coarser than `eq` and the `Eq`/`Hash` contract holds.
///
/// The generic walk covers the two shapes `eq` has no arm for, hashing their children
/// in the enclosing scope. That direction is the safe one: `eq` answering `false` makes
/// it finer, and a hash coarser than `eq` is what the contract asks for.
fn hash_term_modulo_ty_slots<H: std::hash::Hasher>(e: &TypedExpr, state: &mut H) {
    state.write_u64(TermHasher::default().term(e));
}

/// The hash of a term ([`hash_term_modulo_ty_slots`]) where a free read of a binder a type `let`
/// defines hashes as that definition, so a term reading the binder and the term with the
/// definition discharged hash alike, as [`eq_term_under_definitions`] compares them alike.
///
/// Each node's hash is built from its children's, so a definition's hash stands in for the
/// subtree it would be discharged as. A definition hashes in normal form, the form the terms
/// reading it are compared in, raised by the binders between its `let` and the read, which its
/// indices count ([`definition_read`]). Each definition hashes once per number of binders it is
/// raised by.
#[derive(Default)]
pub(crate) struct TermHasher {
    /// The type `let`s around the position hashed, innermost last: each binder, its
    /// definition, and the binders its indices count around the `let`.
    lets: Vec<LetDefinitionRead>,
    /// The binders an index counts around the position hashed.
    depth: u32,
    /// Each definition's hash, by its address, depth and definition context.
    hashed: std::collections::HashMap<(*const HeldTerm, u32, usize), u64>,
    next_context: usize,
}

/// A type `let` a [`TermHasher`] is under.
struct LetDefinitionRead {
    name: crate::ccl::Name,
    definition: Rc<HeldTerm>,
    at: u32,
    context: usize,
}

impl TermHasher {
    /// A hasher at a position reading the definitions `reads`, each by its binder, the
    /// definition, and the binders it is raised by there.
    pub(crate) fn reading(reads: impl Iterator<Item = LetReadDefinition>) -> Self {
        let reads: Vec<_> = reads.collect();
        let depth = reads.iter().map(|(_, _, by)| *by).max().unwrap_or(0);
        TermHasher {
            lets: reads
                .into_iter()
                .map(|(name, definition, by)| LetDefinitionRead {
                    name,
                    definition,
                    at: depth - by,
                    context: 0,
                })
                .collect(),
            depth,
            ..TermHasher::default()
        }
    }

    /// The hash of `e`, standing at the position this hasher has reached.
    pub(crate) fn term(&mut self, e: &TypedExpr) -> u64 {
        self.node(e, &mut Vec::new(), 0)
    }

    /// The hash of the held term `held`, read through the definitions of the type `let`s this
    /// hasher is under ([`HeldTerm::read_through`]), as [`eq_term_under_definitions`] compares
    /// it.
    pub(crate) fn held_term(&mut self, held: &HeldTerm) -> u64 {
        let this = &*self;
        let read = held.read_through(0, &mut |n| this.defined(n));
        self.term(&read)
    }

    /// Enter the type `let` `l`.
    pub(crate) fn enter_let(&mut self, l: &TypeLet) {
        self.next_context += 1;
        self.lets.push(LetDefinitionRead {
            name: l.name.clone(),
            definition: Rc::clone(&l.definition),
            at: self.depth,
            context: self.next_context,
        });
    }

    /// Leave the innermost type `let`.
    pub(crate) fn exit_let(&mut self) {
        self.lets.pop();
    }

    /// Cross `n` binders an index counts.
    pub(crate) fn descend(&mut self, n: u32) {
        self.depth += n;
    }

    /// Come back up `n` binders an index counts.
    pub(crate) fn ascend(&mut self, n: u32) {
        self.depth -= n;
    }

    /// The innermost type `let` binding `n`, with the binders between it and this position.
    fn held(&self, n: &crate::ccl::Name) -> Option<(usize, u32)> {
        let i = self.lets.iter().rposition(|l| l.name == *n)?;
        Some((i, self.depth - self.lets[i].at))
    }

    /// What this hasher's type `let`s give for a free read of `n`, as a held term read through
    /// them asks ([`HeldTerm::read_through`]).
    fn defined(&self, n: &crate::ccl::Name) -> Option<Defined<'static>> {
        let (i, by) = self.held(n)?;
        Some(Defined::Let(Rc::clone(&self.lets[i].definition), by))
    }

    /// The hash of the definition of the type `let` `i`, read `by` binders below it.
    fn definition(&mut self, i: usize, by: u32) -> u64 {
        let context = self.lets.last().map_or(0, |l| l.context);
        let key = (Rc::as_ptr(&self.lets[i].definition), by, context);
        if let Some(&h) = self.hashed.get(&key) {
            return h;
        }
        let definition = Rc::clone(&self.lets[i].definition);
        let (normal, taken_apart) = definition.normal_taking_apart();
        // A definition reads no binder the term reading it introduces. Where no reduction takes
        // a type `let`'s binder apart in it, its normal form is the read's, with its indices raised as
        // it hashes.
        let h = if taken_apart.iter().any(|n| self.held(n).is_some()) {
            let this = &*self;
            let read = definition.read_through(by, &mut |n| this.defined(n));
            self.node(&read, &mut Vec::new(), 0)
        } else {
            self.node(&normal, &mut Vec::new(), by)
        };
        self.hashed.insert(key, h);
        h
    }

    /// `e`'s hash, where `scope` holds the binders `e`'s term introduced around it, innermost
    /// last, and `raise` is what `e`'s indices are raised by.
    fn node(&mut self, e: &TypedExpr, scope: &mut Vec<crate::ccl::Name>, raise: u32) -> u64 {
        use std::hash::{Hash, Hasher};
        if let TypedExprNode::Var(n) = &e.node
            && !scope.contains(n)
            && let Some((i, by)) = self.held(n)
        {
            return self.definition(i, by);
        }
        let mut state = std::collections::hash_map::DefaultHasher::new();
        std::mem::discriminant(&e.node).hash(&mut state);
        match &e.node {
            TypedExprNode::Lit(Lit::Int(n)) => n.hash(&mut state),
            TypedExprNode::Lit(Lit::String(s)) => s.hash(&mut state),
            TypedExprNode::Lit(Lit::Bool(b)) => b.hash(&mut state),
            TypedExprNode::Lit(Lit::Unit) => {}
            // A bound reference hashes by position (innermost match, so shadowing
            // resolves as it does in `eq`); a free one by name, and an index raised.
            TypedExprNode::Var(name) => match scope.iter().rposition(|b| b == name) {
                Some(level) => (0u8, scope.len() - level).hash(&mut state),
                None => match name {
                    crate::ccl::Name::PiBound(r) => {
                        (1u8, r.index + raise, r.component).hash(&mut state);
                    }
                    _ => (2u8, name).hash(&mut state),
                },
            },
            TypedExprNode::Builtin(b) => b.hash(&mut state),
            TypedExprNode::BinOp { op, .. } => op.hash(&mut state),
            TypedExprNode::UnaryOp(kind, ..) => kind.hash(&mut state),
            TypedExprNode::Aggregate { kind, .. } => kind.hash(&mut state),
            TypedExprNode::VariantCtor { tag, .. } => tag.hash(&mut state),
            TypedExprNode::NominalCtor { decl, ctor, .. } => {
                decl.hash(&mut state);
                ctor.hash(&mut state);
            }
            // The candidates' functions are children, hashed below. Their declarations and
            // parameter counts, which `eq` also compares, are left out: candidates that differ only
            // there hash alike, which a hash may do.
            TypedExprNode::Method { name, args, .. } => {
                name.hash(&mut state);
                args.hash(&mut state);
            }
            TypedExprNode::TraitFn {
                trait_, function, ..
            } => {
                trait_.hash(&mut state);
                function.hash(&mut state);
            }
            TypedExprNode::Proj(ProjKey::Index(i)) => i.hash(&mut state),
            TypedExprNode::Proj(ProjKey::Field(f)) => f.hash(&mut state),
            _ => {}
        }
        // The binding arms `eq` handles, threading the same scope over the same
        // children. Every other node's children sit in the node's own scope, so the
        // generic walk covers them.
        if let TypedExprNode::Lambda { params, .. } = &e.node {
            params.len().hash(&mut state);
        }
        let mut child = |this: &mut Self, c: &TypedExpr, scope: &mut Vec<crate::ccl::Name>| {
            let h = this.node(c, scope, raise);
            state.write_u64(h);
        };
        match &e.node {
            TypedExprNode::Lambda { params, body } => {
                let base = scope.len();
                scope.extend(params.iter().map(|p| p.name.clone()));
                child(self, body, scope);
                scope.truncate(base);
            }
            TypedExprNode::Let {
                binding,
                bound_expr,
                body,
            } => {
                child(self, bound_expr, scope);
                scope.push(binding.name.clone());
                child(self, body, scope);
                scope.pop();
            }
            // A mutable variable introduction and a loop bind over their bodies, and `eq`
            // pairs those binders. Without the same scoping here a reference under one
            // hashes by name where `eq` matched it by position, so two terms `eq` equates
            // hash apart — the direction that breaks the `Eq`/`Hash` contract.
            TypedExprNode::MutDecl {
                storage,
                binding,
                init,
                body,
            } => {
                child(self, init, scope);
                scope.push(binding.name.clone());
                child(self, body, scope);
                scope.pop();
                storage.hash(&mut state);
            }
            TypedExprNode::For {
                position,
                target,
                iter,
                body,
            } => {
                child(self, iter, scope);
                scope.push((**position).clone());
                scope.push(target.name.clone());
                child(self, body, scope);
                scope.pop();
                scope.pop();
            }
            TypedExprNode::Case {
                scrutinee,
                branches,
                ..
            } => {
                if let Some(s) = scrutinee {
                    child(self, s, scope);
                }
                for b in branches {
                    match &b.pattern {
                        Some(p) => {
                            scope.push(p.binding.name.clone());
                            child(self, &b.guard, scope);
                            child(self, &b.body, scope);
                            scope.pop();
                        }
                        None => {
                            child(self, &b.guard, scope);
                            child(self, &b.body, scope);
                        }
                    }
                }
            }
            _ => e.walk_children(|c| child(self, c, scope)),
        }
        state.finish()
    }
}

impl std::hash::Hash for Refinement {
    /// Hashes the predicate's *structure* (refined `Type`s are hashed as
    /// `ConstrainCache` keys). [`hash_term_modulo_ty_slots`] hashes the
    /// predicate's node shape and scalar leaves but skips embedded `Type`s,
    /// so the hash is stable even though a refinement's twin may carry
    /// differently-resolved type slots; `==` ([`eq_term_modulo_ty_slots`]) is
    /// the matching type-blind relation, finer only by leaves the hash skips,
    /// which keeps the `Eq`/`Hash` contract. The predicate is immutable, so a
    /// `Type` used as a `ConstrainCache` key never re-hashes differently.
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        hash_term_modulo_ty_slots(&self.normal(), state);
    }
}

/// The refinements carried at one refined position: an **unordered set** of
/// [`Refinement`]s, deduplicated by their structural [`PartialEq`].
///
/// A refined type narrows its base by the *conjunction* of these refinements, and
/// conjunction is commutative, idempotent, and associative — so a set is the
/// honest carrier and a chain of nested `{{𝑇 | 𝑝} | 𝑞}` layers was not. That
/// chain gave one representation three incompatible readings: a *set* to
/// subtyping (the deficit machinery compares layers as a set), a *stack* to
/// planning (whichever layer sat outermost drove which restrict it built), and
/// an *identity* to `SpecKey` and the recorded-vs-recomputed walls (`Type`'s
/// derived equality is position-sensitive). Layers accumulated in constraint
/// *arrival* order, so the stack reading made typing depend on the order two
/// bounds happened to meet at a variable. Set semantics deletes the degree of
/// freedom rather than pinning it to a canonical order: there is no position to
/// read, so planning is free to apply predicates in whatever order it likes
/// (cheapest filter first, say) without changing an identity.
///
/// The invariant, maintained by [`insert`](Self::insert) and relied on by
/// [`PartialEq`]: **no two members are equal**. Given that, mutual containment
/// reduces to equal length plus one-way containment.
#[derive(Debug, Clone, Default)]
pub struct RefinementSet(Vec<Refinement>);

/// The physical order refinement sets are built in: the order-independence **stress knob**,
/// set by `CAMBRA_REFINEMENT_ORDER` to `forward` (the default), `reverse`, or `random:<seed>`.
///
/// Set semantics makes the backing `Vec`'s order meaningless by contract, and flipping it
/// is what exercises that: a consumer letting the order reach something
/// observable, or a dedup keeping the first-inserted of two `eq`-equal members whose
/// (type-blind-equal) predicate terms carry different embedded type slots.
///
/// It reaches planning too, which is the harder half. Planning fixes an order to build its
/// `restrict` chain, and where a predicate reads a value another refinement narrowed that
/// order is the program's, not planning's — so the chain has to recover it from the
/// predicates rather than from the storage this knob reverses
/// ([`application_order`]). The compiled term is expected to be identical either way.
///
/// Under `random:<seed>`, a compile builds every set in one order, drawn from the seed and the
/// program's sources ([`ProgramOrder::enter`]). A set built outside a compile takes the order
/// drawn from the seed and the current thread's name, which the test harness sets to the test's.
/// One seed therefore makes the same choices on every run.
///
/// The knob is read in debug builds and test builds only (`ENABLED`), so a shipped compiler cannot
/// be perturbed by the environment. It is compiled into every build, so every configuration CI
/// compiles type-checks it.
mod refinement_order {
    use std::cell::Cell;
    use std::hash::{DefaultHasher, Hash, Hasher};
    use std::sync::LazyLock;

    use chl_parser::source_map::SourceMap;

    /// Whether this build reads `CAMBRA_REFINEMENT_ORDER`. Otherwise every set is built forward.
    pub(super) const ENABLED: bool = cfg!(any(debug_assertions, test));

    enum Setting {
        Forward,
        Reverse,
        Random(String),
    }

    static SETTING: LazyLock<Setting> = LazyLock::new(|| {
        let Ok(value) = std::env::var("CAMBRA_REFINEMENT_ORDER") else {
            return Setting::Forward;
        };
        match value.as_str() {
            "forward" => Setting::Forward,
            "reverse" => Setting::Reverse,
            _ => match value.strip_prefix("random:") {
                Some(seed) => Setting::Random(seed.to_owned()),
                None => panic!(
                    "CAMBRA_REFINEMENT_ORDER is `forward`, `reverse` or `random:<seed>`, not \
                     `{value}`"
                ),
            },
        }
    });

    thread_local! {
        /// Under `random`, the order of the compile running on this thread.
        static PROGRAM: Cell<Option<bool>> = const { Cell::new(None) };
        /// Under `random`, the order drawn from this thread's name, once drawn.
        static THREAD: Cell<Option<bool>> = const { Cell::new(None) };
    }

    fn draw(seed: &str, key: impl Hash) -> bool {
        let mut hasher = DefaultHasher::new();
        seed.hash(&mut hasher);
        key.hash(&mut hasher);
        hasher.finish() & 1 == 1
    }

    /// Whether a set built now goes in reversed order.
    pub(super) fn reversed() -> bool {
        if !ENABLED {
            return false;
        }
        match &*SETTING {
            Setting::Forward => false,
            Setting::Reverse => true,
            Setting::Random(seed) => PROGRAM.get().unwrap_or_else(|| {
                THREAD.get().unwrap_or_else(|| {
                    let drawn = draw(seed, std::thread::current().name());
                    THREAD.set(Some(drawn));
                    drawn
                })
            }),
        }
    }

    /// The order a compile builds its sets in, from [`ProgramOrder::enter`] until dropped.
    pub struct ProgramOrder {
        outer: Option<bool>,
    }

    impl ProgramOrder {
        /// Under `random`, draw this compile's order from the seed and `sources`, every file's
        /// path and text in order. Under `forward` and `reverse` the order is already fixed.
        pub fn enter(sources: &SourceMap) -> Self {
            let outer = PROGRAM.get();
            if ENABLED && let Setting::Random(seed) = &*SETTING {
                let files: Vec<(&str, &str)> = sources
                    .files()
                    .map(|file| (sources.path(file), sources.text(file)))
                    .collect();
                PROGRAM.set(Some(draw(seed, files)));
            }
            ProgramOrder { outer }
        }
    }

    impl Drop for ProgramOrder {
        fn drop(&mut self) {
            PROGRAM.set(self.outer);
        }
    }
}

pub(crate) use refinement_order::ProgramOrder;

impl RefinementSet {
    /// The empty set — an unrefined position.
    pub fn new() -> Self {
        RefinementSet(Vec::new())
    }

    /// The singleton set carrying one refinement.
    pub fn one(r: Refinement) -> Self {
        RefinementSet(vec![r])
    }

    /// Add a refinement, keeping the set deduplicated. Returns whether it was new.
    ///
    /// A refinement already present is dropped rather than replacing the incumbent:
    /// the two are equal as *restrictions* ([`eq_term_modulo_ty_slots`]), and
    /// keeping the incumbent preserves whatever predicate `Rc` sharing the
    /// position already had. The exception is an incumbent spelled over its own
    /// narrowing, which the newcomer replaces ([`replaces_equal`]).
    pub fn insert(&mut self, r: Refinement) -> bool {
        if let Some(incumbent) = self.0.iter_mut().find(|e| **e == r) {
            if replaces_equal(incumbent, &r) {
                *incumbent = r;
            }
            return false;
        }
        if refinement_order::reversed() {
            self.0.insert(0, r);
        } else {
            self.0.push(r);
        }
        true
    }

    /// Add every refinement of `other`.
    pub fn extend(&mut self, other: impl IntoIterator<Item = Refinement>) {
        for r in other {
            self.insert(r);
        }
    }

    /// The union of two sets — the position carries every refinement either side
    /// imposes.
    /// This is the *meet* of the refined types (a narrower value satisfies
    /// more), so it is what a negative-polarity merge performs.
    pub fn union(mut self, other: &RefinementSet) -> Self {
        self.extend(other.iter().cloned());
        self
    }

    /// The intersection — only the refinements *both* sides guarantee, which is
    /// what a value known to be one of two things reliably carries (the
    /// positive-polarity merge, and the *join* of the refined types).
    pub fn intersect(&self, other: &RefinementSet) -> Self {
        RefinementSet(
            self.0
                .iter()
                .filter(|r| other.contains(r))
                .cloned()
                .collect(),
        )
    }

    pub(crate) fn retain(&mut self, keep: impl FnMut(&Refinement) -> bool) {
        self.0.retain(keep);
    }

    pub fn contains(&self, r: &Refinement) -> bool {
        self.0.contains(r)
    }

    pub fn as_slice(&self) -> &[Refinement] {
        &self.0
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn iter(&self) -> std::slice::Iter<'_, Refinement> {
        self.0.iter()
    }

    /// Rewrite every refinement's predicate in place, then re-establish the dedup
    /// invariant.
    ///
    /// The passes that rewrite predicates — substitution forcing, predicate
    /// compilation, binder conversion, node typing — cannot change *which*
    /// positions are refined, but they can make two distinct refinements **equal**:
    /// a substitution mapping two binders onto one term, or a compilation
    /// normalizing two spellings of one predicate. The set would then hold a
    /// duplicate, and [`PartialEq`] reads cardinality, so two sets equal as sets
    /// would compare unequal — and a set is an identity at the trivial-equality
    /// short-circuit, at cache keys, and at the recorded-vs-recomputed walls.
    /// Re-deduplicating after the walk is what makes the invariant hold by
    /// construction instead of being re-argued at each of the eight rewrite sites.
    ///
    /// No program in the suite reaches a collapsing rewrite, in either physical
    /// order; the dedup is what would notice one starting to, and
    /// `a_rewrite_that_collapses_two_refinements_leaves_a_set` reaches it directly.
    ///
    /// The closure sees each refinement's **physical** index, for a caller pairing
    /// per-position context onto the walk ([`application_elem_types`]).
    pub fn rewrite_each(&mut self, mut f: impl FnMut(usize, &mut Refinement)) {
        let outcome = self.try_rewrite_each(|i, r| {
            f(i, r);
            Ok::<(), std::convert::Infallible>(())
        });
        debug_assert!(outcome.is_ok(), "an infallible rewrite cannot fail");
    }

    /// [`rewrite_each`](Self::rewrite_each) for a rewrite that can fail. The
    /// dedup runs whether or not the walk completed, so a set is never left
    /// holding a duplicate on the error path.
    pub fn try_rewrite_each<E>(
        &mut self,
        mut f: impl FnMut(usize, &mut Refinement) -> Result<(), E>,
    ) -> Result<(), E> {
        let mut outcome = Ok(());
        for (i, r) in self.0.iter_mut().enumerate() {
            if let Err(e) = f(i, r) {
                outcome = Err(e);
                break;
            }
        }
        if self.0.len() > 1 {
            let mut kept: Vec<Refinement> = Vec::with_capacity(self.0.len());
            for r in self.0.drain(..) {
                match kept.iter_mut().find(|e| **e == r) {
                    Some(incumbent) if replaces_equal(incumbent, &r) => *incumbent = r,
                    Some(_) => {}
                    None => kept.push(r),
                }
            }
            self.0 = kept;
        }
        outcome
    }

    /// The sole refinement, or `None` if the set does not hold exactly one.
    ///
    /// For the positions built with exactly one predicate by construction — a
    /// `cast` target's domain refinement, a literal singleton's pin — where
    /// "the" refinement is a real notion rather than a position in a chain.
    pub fn sole(&self) -> Option<&Refinement> {
        match self.0.as_slice() {
            [r] => Some(r),
            _ => None,
        }
    }
}

/// Walk `refinements` in **application order**: each refinement paired with the type its
/// element has at the point that refinement applies — `base` narrowed by every refinement
/// applied before it.
///
/// A refinement set is unordered as a *fact* about a value, but materializing it is a
/// pipeline — planning emits one `restrict` per refinement — and a pipeline is
/// sequential: stage 𝑘 reads elements already narrowed by stages 1..𝑘-1, so its
/// element type is not the bare base. Planning therefore *chooses* an order here.
/// Which order is free (any of them yields a well-typed pipeline for the same
/// final domain, and a cost model could pick the cheapest filter first); what is
/// not free is choosing *differently* in two places, since the types along the
/// pipeline and the predicates compiled for it must agree.
///
/// **The first compilation stamps the order.** The three sites that need an order (the
/// `restrict` chain, the predicates compiled for it, and the check that re-derives both) run
/// at different points of the pipeline, and compiling a predicate rewrites its term.
/// `dependency_order` breaks ties by the predicates' structural order, but planning's
/// `compile_refinements` types each predicate at its stage type, so a compiled predicate
/// carries every refinement applied before it in its own types, and the tie becomes a
/// dependency. Every site after the first compilation recovers that order from the
/// dependencies, whatever the compiled terms are. See `src/ccl/design/type-inference.md`,
/// "Materializing a refinement set is a pipeline, and a pipeline is ordered".
///
/// Nothing in the type system may read that order back: [`RefinementSet`]'s equality is
/// order-insensitive, so what planning fixes here never reaches an identity. That split —
/// order-blind types, an order fixed once at planning — is what lets a cost model pick a
/// different one later without touching anything above.
pub fn application_order<'a>(
    refinements: &'a [Refinement],
    base: &'a Type,
) -> impl Iterator<Item = (&'a Refinement, Type)> + 'a {
    let mut narrowed = RefinementSet::new();
    dependency_order(refinements).into_iter().map(move |r| {
        let elem_ty = Type::refined(base.clone(), narrowed.clone());
        narrowed.insert(r.clone());
        (r, elem_ty)
    })
}

/// `refinements`, with each one placed after any it reads a value already narrowed by.
///
/// Most pairs are independent and are ordered by their predicates' structural order
/// ([`Ord for Refinement`](Refinement#impl-Ord-for-Refinement)), so the answer is a function
/// of the set's members and not of how they accumulated. Some are not: the
/// outer filter of `[y for y in [x for x in xs if p] if q]` reads the `p`-filtered
/// collection, so `q`'s predicate carries `{𝐷 | p}` in its own types and `q` cannot be
/// applied to elements `p` has not yet removed. That is the program's nesting rather than
/// anything planning chose, and it survives the flattening of `{{𝐷 | p} | q}` into one set
/// only inside `q`'s predicate — so it is read back from there.
///
/// TODO(widen-at-the-copy): recovery, for a dependency that need not exist. A predicate is
/// only ever asked about elements the whole set admits, and those satisfy `p` whatever order
/// the restricts ran in, so `q` reading its source at `𝐷` would answer identically and
/// nothing would order the pair at all. What makes `q` carry `{𝐷 | p}` is that its *copy of
/// the source* inherits the source's own refined type when the copy is made. Building that
/// copy at the base instead would delete this function.
///
/// Widening the predicate afterwards does not: measured at three sites (`Type::refined`, and
/// a memoized planning pass keyed on the siblings and on the base), all of which
/// desynchronize `q`'s copy from the term it mirrors, whose type still carries `p` — and the
/// producer/consumer refinement match is structural, so the two then disagree about the
/// domain.
///
/// Nor does building the copy at the base, which is the obvious reading of the paragraph
/// above and is wrong. Measured by copying the value under the source's domain-refining
/// cast — unrefined where it is built — and `q` carries `{𝐷 | p}` regardless, because the
/// copy does not *inherit* that type but **acquires** it from its use: the predicate applies
/// the copy at `__elem`, `__elem` ranges over the domain being refined, and for the outer
/// comprehension that domain is the source's own `{𝐷 | p}`. A data function's domain is
/// invariant, so the application fixes the copy's domain to it, whichever sub-term was
/// copied. Closing this needs the predicate to read a *different* collection — the
/// unfiltered source — rather than the same one at a wider type, and for a nested
/// comprehension that form is inside the inner one's lowering rather than at this site.
fn dependency_order(refinements: &[Refinement]) -> Vec<&Refinement> {
    let mut remaining: Vec<&Refinement> = refinements.iter().collect();
    // **Ties break on content, never on where the set happens to hold them.** A set's
    // physical order carries no meaning, so letting it decide between two *independent*
    // predicates makes the compiled term a function of how the refinements accumulated —
    // which is exactly what `CAMBRA_REFINEMENT_ORDER=reverse` exists to catch. Sorting
    // first makes the selection below pick the least ready member in the structural order,
    // so the dependency constraint decides where it applies and the structural order decides
    // the rest.
    remaining.sort();
    let mut ordered = Vec::with_capacity(remaining.len());
    while !remaining.is_empty() {
        // The first whose dependencies are all placed. A cycle is unrepresentable — a
        // predicate cannot read a narrowing it is itself part of — so the fallback is
        // unreachable and taking the head keeps this total rather than partial.
        let next = remaining
            .iter()
            .position(|r| {
                !remaining
                    .iter()
                    .any(|o| !std::ptr::eq(*o, *r) && predicate_reads(&r.predicate, o))
            })
            .unwrap_or(0);
        ordered.push(remaining.remove(next));
    }
    ordered
}

/// Whether `pred` reads a value `earlier` has narrowed: some type inside it carries `earlier`.
fn predicate_reads(pred: &TypedExpr, earlier: &Refinement) -> bool {
    let mut found = false;
    pred.walk_type_slots(|ty| {
        found = found
            || ty.holds_type(&|t| matches!(t, Type::Refinement(_, set) if set.contains(earlier)));
    });
    found || pred.any_child(|child| predicate_reads(child, earlier))
}

/// Of two equal refinements, whether `newcomer` should replace `incumbent`: exactly when the
/// incumbent's spelling reads the narrowing the refinement itself imposes and the newcomer's does
/// not.
///
/// Equal refinements denote one restriction ([`eq_term_modulo_ty_slots`]), but their spellings
/// carry their own types. A substitution can turn a predicate reading a filtered collection into
/// a spelling of that collection's own filter: in `[a for a in xs₁ if a < 3]` where
/// `xs₁ = [b for b in xs if b < 3]`, discharging `xs₁` makes the outer predicate equal to the
/// inner one while its copy of `xs₁` is typed over `{𝐷 | b < 3}`. That spelling can be applied
/// only after itself, so a set holding it alone has no [`application_order`]. Which spelling a
/// set keeps then decides whether it type-checks, and the choice must not depend on the order the
/// two arrived in. The nested `< 3` filters in `tests/it/compilation_pipeline/comprehensions.rs`'s
/// `test_comprehensions` reach it under `CAMBRA_REFINEMENT_ORDER=reverse`.
fn replaces_equal(incumbent: &Refinement, newcomer: &Refinement) -> bool {
    predicate_reads(&incumbent.predicate, incumbent)
        && !predicate_reads(&newcomer.predicate, newcomer)
}

/// [`application_order`]'s element types, indexed by each refinement's position in
/// `refinements` — for a site that rewrites the set in place and so walks it in its own
/// order.
///
/// Application order is a **permutation** of that one whenever a predicate reads a value
/// another refinement narrowed ([`application_order`]), so zipping the ordered types onto a
/// positional walk pairs refinements with the wrong element type — silently, since the two
/// sequences have equal length. This does the permutation.
pub fn application_elem_types(refinements: &[Refinement], base: &Type) -> Vec<Type> {
    let mut out = vec![base.clone(); refinements.len()];
    for (r, elem_ty) in application_order(refinements, base) {
        // `application_order` borrows the very slice it was handed, so pointer identity
        // locates the refinement exactly — `PartialEq` would not, being type-blind and
        // therefore able to match a sibling.
        let idx = refinements
            .iter()
            .position(|c| std::ptr::eq(c, r))
            .expect("application_order yields borrows into `refinements`");
        out[idx] = elem_ty;
    }
    out
}

impl PartialEq for RefinementSet {
    /// Set equality. Sound as stated because both sides are deduplicated
    /// ([`insert`](RefinementSet::insert)), so equal cardinality plus one-way
    /// containment is mutual containment.
    fn eq(&self, other: &Self) -> bool {
        self.0.len() == other.0.len() && self.0.iter().all(|r| other.0.contains(r))
    }
}

impl Eq for RefinementSet {}

impl std::hash::Hash for RefinementSet {
    /// Order-insensitive, as [`PartialEq`] demands: each member's hash is
    /// folded in with a commutative operation. `wrapping_add` rather than
    /// `XOR` because XOR lets two hash-colliding members cancel to the empty
    /// set's hash; the length is mixed in for the same reason.
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let mut combined: u64 = 0;
        for r in &self.0 {
            let mut h = std::collections::hash_map::DefaultHasher::new();
            std::hash::Hash::hash(r, &mut h);
            combined = combined.wrapping_add(std::hash::Hasher::finish(&h));
        }
        std::hash::Hash::hash(&self.0.len(), state);
        std::hash::Hash::hash(&combined, state);
    }
}

impl FromIterator<Refinement> for RefinementSet {
    fn from_iter<I: IntoIterator<Item = Refinement>>(iter: I) -> Self {
        let mut out = RefinementSet::new();
        out.extend(iter);
        out
    }
}

impl IntoIterator for RefinementSet {
    type Item = Refinement;
    type IntoIter = std::vec::IntoIter<Refinement>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

impl<'a> IntoIterator for &'a RefinementSet {
    type Item = &'a Refinement;
    type IntoIter = std::slice::Iter<'a, Refinement>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

impl From<Refinement> for RefinementSet {
    fn from(r: Refinement) -> Self {
        RefinementSet::one(r)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_quantified_requirement_renames_dependent_binder_types() {
        let solver = &mut Solver::new();
        let outer = Name::fresh("outer");
        let inner = Name::fresh("inner");
        let int = Type::Base(BaseType::Int);
        let singleton = |name: &Name| {
            Type::refined_one(
                int.clone(),
                Refinement::born(HeldTerm::new(
                    TypedExpr::binop(
                        TypedExpr::var(Name::elem()).with_ty(int.clone()),
                        BinOpKind::Compare(CompareKind::Equals),
                        TypedExpr::var(name.clone()).with_ty(int.clone()),
                    )
                    .with_ty(Type::Base(BaseType::Bool)),
                )),
            )
        };
        let requirement = TraitRequirement {
            trait_: crate::ccl::infer::solver::traits::Trait::method("member"),
            args: vec![singleton(&inner)],
            terms: Vec::new(),
            effect_assoc: Vec::new(),
            assoc: Vec::new(),
            binders: vec![
                (outer.clone(), int.clone()),
                (inner.clone(), singleton(&outer)),
            ],
            output_refinement: None,
            at: None,
            obligation_source: None,
        };
        let renamed = [Name::fresh("a"), Name::fresh("b")];
        let r = requirement.with_binders_named(solver, &renamed);
        assert_eq!(r.binders[1].0, renamed[1]);
        assert_eq!(r.binders[1].1, singleton(&renamed[0]));
        assert_eq!(r.args[0], singleton(&renamed[1]));
    }

    /// A chain of kinds, each related to the one before, leaves every node within `log₂ 𝑛` parent
    /// steps of its root in both union-finds.
    #[test]
    fn a_chain_of_related_kinds_keeps_its_classes_shallow() {
        let solver = &mut Solver::new();
        let vars: Vec<_> = (0..1024)
            .map(|_| FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty()))
            .collect();
        let mut classes = KindClasses::default();
        let nodes: Vec<usize> = vars.iter().map(|v| classes.node(v, &[])).collect();
        for pair in nodes.windows(2) {
            classes.relate(pair[1], pair[0]);
        }
        let depth = |parent: &[usize], mut n: usize| {
            let mut steps = 0;
            while parent[n] != n {
                n = parent[n];
                steps += 1;
            }
            steps
        };
        for parent in [&classes.pin_parent, &classes.name_parent] {
            let deepest = nodes.iter().map(|&n| depth(parent, n)).max();
            assert!(
                deepest <= Some(10),
                "1024 related kinds left a node {deepest:?} steps from its root"
            );
        }
    }

    #[test]
    fn merging_funkind_name_classes_is_order_independent() {
        let solver = &mut Solver::new();
        let vars: Vec<_> = (0..3)
            .map(|_| FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty()))
            .collect();
        let names: Vec<_> = (0..4)
            .map(|_| *Witness::mint(TypeKind::UIntRanges).id())
            .collect();
        let merge = |pairs: [(usize, usize); 2]| {
            let mut classes = KindClasses::default();
            classes.node(&vars[0], &[names[0], names[1]]);
            classes.node(&vars[1], &[names[0], names[2]]);
            classes.node(&vars[2], &[names[3], names[1]]);
            for (a, b) in pairs {
                classes.copied(a, b);
            }
            let root = classes.name_root(&vars[0]).unwrap();
            classes.names[root].positions.clone()
        };
        assert_eq!(merge([(0, 1), (1, 2)]), merge([(2, 1), (0, 2)]));
    }

    #[test]
    #[should_panic(expected = "occupies two positions in one funkind name class")]
    fn a_funkind_name_class_cannot_place_one_witness_twice() {
        let mut names = NameFacts::default();
        let name = *Witness::mint(TypeKind::UIntRanges).id();
        names.record_position(name, 0);
        names.record_position(name, 1);
    }

    #[test]
    fn foreign_kinds_answer_their_own_pins_and_components() {
        let data = FunKindVar::unowned_data(None);
        let open = FunKindVar::fresh(
            &mut Solver::new(),
            0,
            &crate::ccl::infer_var::Telescope::empty(),
        )
        .closed(None);
        for vars in [&Solver::new() as &dyn Vars, &Closed::default()] {
            assert_eq!(data.resolved_in(vars), KindPin::Data);
            assert_eq!(open.resolved_in(vars), KindPin::Unpinned);
            assert!(!data.same_component(vars, &open));
            assert!(!open.same_component(vars, &data));
        }
    }

    #[test]
    fn closed_variable_is_an_unresolved_position() {
        let ty = Type::Undetermined(crate::ccl::infer_var::fresh_infer_var_id());
        assert!(ty.is_unresolved());
        assert!(ty.holds_an_unresolved_position());
        assert!(crate::ccl::subst::type_contains_infer(&ty));
    }

    /// A funkind edge keeps the entries of its substitution that act on its far side
    /// (`acting_on_kind`): a variable's telescope, or the types a sum's binders range over. Drawn
    /// again under a substitution that differs only off that side, the edge records once; drawn
    /// under one that differs on it, the edge records again.
    #[test]
    fn a_kind_edge_records_the_entries_acting_on_its_far_side() {
        use crate::ccl::infer_var::Telescope;
        use crate::ccl::subst::Subst;
        let solver = &mut Solver::new();
        let (x, z) = (Name::raw("x"), Name::raw("z"));
        let at = |solver: &mut Solver, x_at: i64, z_at: i64| {
            Subst::then(
                solver,
                &Subst::discharge(x.clone(), TypedExpr::lit(Lit::int(x_at))),
                &Subst::discharge(z.clone(), TypedExpr::lit(Lit::int(z_at))),
            )
        };
        let reading_x = Type::refined_one(
            Type::Base(BaseType::Int),
            Refinement::born(HeldTerm::new(TypedExpr::binop(
                TypedExpr::var(Name::elem()),
                BinOpKind::Compare(CompareKind::Equals),
                TypedExpr::var(x.clone()),
            ))),
        );
        let over_x = FunKind::Var(FunKindVar::fresh(
            solver,
            0,
            &Telescope::empty().extended(x.clone()),
        ));
        let sum_over_x = FunKind::Data(Some(Rc::new(vec![Witness::mint(TypeKind::SubtypesOf(
            Box::new(reading_x),
        ))])));
        for far in [over_x, sum_over_x] {
            let near = FunKindVar::fresh(solver, 0, &Telescope::empty());
            let (first, off_the_far_side, on_it) =
                (at(solver, 0, 1), at(solver, 0, 2), at(solver, 1, 1));
            near.record_under(solver, far.clone(), true, first);
            near.record_under(solver, far.clone(), true, off_the_far_side);
            assert_eq!(near.lower_edges(solver).len(), 1, "{far:?}");
            near.record_under(solver, far.clone(), true, on_it);
            assert_eq!(near.lower_edges(solver).len(), 2, "{far:?}");
        }
    }

    #[test]
    fn cached_witness_positions_read_new_names_edges_and_copies() {
        let solver = &mut Solver::new();
        let a = FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty());
        let b = FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty());
        a.record(solver, FunKind::Var(Rc::clone(&b)), true);
        let absent = *Witness::mint(TypeKind::UIntRanges).id();
        assert_eq!(a.binder_position(solver, &absent), None);
        let first = b.binder_id_at(solver, 0);
        assert_eq!(a.binder_position(solver, &first), Some(0));

        let c = FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty());
        let second = c.binder_id_at(solver, 1);
        assert_eq!(a.binder_position(solver, &second), None);
        b.record(solver, FunKind::Var(Rc::clone(&c)), false);
        assert_eq!(a.binder_position(solver, &second), Some(1));

        let original = FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty());
        let third = original.binder_id_at(solver, 2);
        assert_eq!(a.binder_position(solver, &third), None);
        c.copied_from(solver, &original);
        assert_eq!(a.binder_position(solver, &third), Some(2));

        let bound = Witness::mint(TypeKind::UIntRanges);
        assert_eq!(a.binder_position(solver, bound.id()), None);
        c.record(
            solver,
            FunKind::Data(Some(vec![bound.clone()].into())),
            true,
        );
        assert_eq!(a.binder_position(solver, bound.id()), Some(0));
    }

    #[test]
    fn a_cached_kind_component_reads_new_binders_and_edges() {
        let solver = &mut Solver::new();
        let a = FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty());
        let b = FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty());
        a.record(solver, FunKind::Var(Rc::clone(&b)), true);
        assert!(a.component_binder_ids(solver).is_empty());

        let first = b.binder_id_at(solver, 0);
        assert_eq!(a.component_binder_ids(solver), vec![first]);

        let c = FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty());
        let second = c.binder_id_at(solver, 0);
        b.record(solver, FunKind::Var(Rc::clone(&c)), true);
        assert!(a.same_component(solver, &c));
        assert_eq!(a.component_binder_ids(solver), vec![first, second]);

        let original = FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty());
        let third = original.binder_id_at(solver, 0);
        c.copied_from(solver, &original);
        assert_eq!(a.component_binder_ids(solver), vec![first, second, third]);
    }
    use crate::ccl::Annotation;
    use crate::ccl::Duplicate;
    use crate::ccl::Occurrence;

    /// An operator's predicate places its operands under the refinement it lands in, so an
    /// operand reading an enclosing refinement's element names it one refinement further out.
    /// `groupby`'s key predicate is such an operand.
    #[test]
    fn an_operator_predicate_shifts_the_elements_its_operands_read() {
        let solver = &mut Solver::new();
        let int = Type::Base(BaseType::Int);
        let add = RefinementTemplate::BinOp(BinOpKind::Arithmetic(
            crate::ccl::ArithmeticKind::AddRefined,
        ));
        let refined = add.refine(
            solver,
            int.clone(),
            &[
                TypedExpr::var(Name::elem()).with_ty(int.clone()),
                TypedExpr::lit(Lit::int(1)).with_ty(int.clone()),
            ],
        );
        assert_eq!(refined.to_string(), "{Int | __elem == __elem^1 + 1}");
    }

    /// `fun_over` binds its binder exactly where the codomain reads it.
    #[test]
    fn fun_over_binds_exactly_where_the_codomain_reads_it() {
        let k = Name::from("k");
        let reads_k = Type::refined(
            Type::Base(BaseType::Int),
            RefinementSet::one(Refinement::born(HeldTerm::new(
                crate::ccl::Expr::var(k.clone()).with_ty(Type::Base(BaseType::Int)),
            ))),
        );
        let dependent = Type::fun_over(
            k.clone(),
            Type::Base(BaseType::Int),
            reads_k.clone(),
            FunKind::Compute,
        );
        assert!(matches!(&dependent, Type::Fun { binder: FunBinder::Whole(n), .. } if *n == k));
        #[cfg(debug_assertions)]
        dependent.assert_indices_bound();
        let plain = Type::fun_over(
            k,
            Type::Base(BaseType::Int),
            Type::Base(BaseType::Int),
            FunKind::Compute,
        );
        assert!(matches!(
            plain,
            Type::Fun {
                binder: FunBinder::None,
                ..
            }
        ));
    }

    /// An unnamed function over a codomain that reads it by index reads a binder with no name.
    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "an unnamed function's codomain reads the function by index")]
    fn an_unnamed_function_s_codomain_may_not_read_it() {
        let k = Name::from("k");
        let reads_k = Type::refined(
            Type::Base(BaseType::Int),
            RefinementSet::one(Refinement::born(HeldTerm::new(
                crate::ccl::Expr::var(k.clone()).with_ty(Type::Base(BaseType::Int)),
            ))),
        );
        let Type::Fun { codomain, .. } = Type::pi(k, Type::Base(BaseType::Int), reads_k) else {
            unreachable!("a Pi is a function")
        };
        Type::Fun {
            binder: FunBinder::None,
            fun_kind: FunKind::Compute,
            domain: Box::new(Type::Base(BaseType::Int)),
            codomain,
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        }
        .assert_indices_bound();
    }

    #[test]
    fn collection_keys_project_each_witness_of_the_actual_value() {
        let solver = &mut Solver::new();
        let first = Witness::mint(TypeKind::UIntRanges);
        let second = Witness::mint(TypeKind::UIntRanges);
        let boxed = Type::fun_binding(
            FunBinder::None,
            Type::Tuple(vec![
                Type::WitnessRef(*first.id()),
                Type::WitnessRef(*second.id()),
            ]),
            Type::Base(BaseType::Int),
            FunKind::Data(Some(Rc::new(vec![first, second]))),
        );
        let term =
            |name| HeldTerm::new(crate::ccl::Expr::var(Name::fresh(name)).with_ty(boxed.clone()));
        let a = term("a");
        let b = term("b");
        let project = |term| Type::CollectionProjection(CollectionProjection::keys(term));
        let Type::CollectionProjection(keys) = project(Rc::clone(&a)) else {
            unreachable!();
        };
        let expected = Type::Tuple(
            (0..2)
                .map(|position| {
                    Type::CollectionProjection(CollectionProjection::witness_at(
                        Rc::clone(&a),
                        position,
                    ))
                })
                .collect(),
        );
        assert_eq!(keys.known_type(solver), Some(expected));
        assert_ne!(project(a), project(b));

        let ints = Type::data_fun(Type::UIntRange(2), Type::Base(BaseType::Int));
        let plain = HeldTerm::new(crate::ccl::Expr::var(Name::fresh("plain")).with_ty(ints));
        assert_eq!(
            CollectionProjection::keys(plain).known_type(solver),
            Some(Type::UIntRange(2))
        );
    }

    #[rstest::rstest]
    #[case::known_source_first(false)]
    #[case::known_source_last(true)]
    fn a_collection_view_uses_its_own_index_in_the_key_domain(#[case] known_last: bool) {
        use crate::ccl::infer_var::{InferVar, Telescope};

        let solver = &mut Solver::new();
        let index = Name::fresh("index");
        let actual = Name::fresh("actual");
        let int = Type::Base(BaseType::Int);
        let family = TypeParam::declared_family("Domain", 1);
        let demand = |name: &Name| {
            Type::FamilyApp(FamilyApp::new(
                Rc::clone(&family),
                vec![HeldTerm::new(
                    TypedExpr::var(name.clone()).with_ty(int.clone()),
                )],
            ))
        };
        let scope = Telescope::empty().extended(index.clone());
        let source = InferVar::fresh_in(solver, 1, &scope);
        let collection = Type::data_fun(demand(&index), int.clone());
        source
            .bounds_mut(solver)
            .upper_mut()
            .push(crate::ccl::Bound::conc(collection));
        // A second, equal source does not yet have a structural bound.
        // Finding the domain must not depend on which equality comes first.
        let other = InferVar::fresh_over(solver, 1, &scope, Rc::clone(source.fun_kind()));
        let rename = Subst::rename(index, actual.clone());
        let view = rename.apply_type_in(solver, &Type::Infer(source));
        let Type::Infer(variable) = &view else {
            panic!("expected a suspended view")
        };
        let bound = crate::ccl::Bound::suspended_on(&other, rename);
        let bounds = variable.bounds_mut(solver);
        bounds.lower_mut().push(bound.clone());
        bounds.upper_mut().push(bound);
        if known_last {
            bounds.lower_mut().reverse();
            bounds.upper_mut().reverse();
        }
        assert_eq!(variable.term_views(solver).count(), 2);
        let term = HeldTerm::new(TypedExpr::var(Name::fresh("xs")).with_ty(view));
        let (keys, frame) = CollectionProjection::keys(term).key_view(solver).unwrap();
        assert_eq!(frame.apply_type_in(solver, &keys), demand(&actual));
    }

    #[test]
    fn collection_lookup_preserves_the_family_at_the_actual_key() {
        let solver = &mut Solver::new();
        let key_domain = Type::UIntRange(3);
        let formal = Name::fresh("key");
        let family = TypeParam::declared_family("Values", 1);
        let result_at = |key: &TypedExpr| {
            Type::FamilyApp(FamilyApp::new(
                Rc::clone(&family),
                vec![HeldTerm::new(key.clone_preserving_ids())],
            ))
        };
        let formal_term = TypedExpr::var(formal.clone()).with_ty(key_domain.clone());
        let collection = Type::pi_kinded_in(
            solver,
            formal,
            key_domain.clone(),
            result_at(&formal_term),
            FunKind::Data(None),
        );
        let key = TypedExpr::var(Name::fresh("actual")).with_ty(key_domain);
        assert_eq!(
            collection_result_at_in(solver, &collection, None, &key),
            Some(result_at(&key)),
        );

        let abstract_type = Type::Param(TypeParam::opened("C", 0, Some(collection), None));
        assert!(collection_result_at_in(solver, &abstract_type, None, &key).is_none());
    }

    #[test]
    fn boxed_collection_lookup_preserves_the_actual_witness() {
        let solver = &mut Solver::new();
        let witness = Witness::mint(TypeKind::UIntRanges);
        let range = Type::WitnessRef(*witness.id());
        let boxed = Type::fun_binding(
            FunBinder::None,
            range.clone(),
            Type::Tuple(vec![Type::Base(BaseType::Int), range]),
            FunKind::Data(Some(Rc::new(vec![witness]))),
        );
        let value = |name| HeldTerm::new(TypedExpr::var(Name::fresh(name)).with_ty(boxed.clone()));
        let first = value("first");
        let second = value("second");
        let result_at = |solver: &mut Solver, value: &Rc<HeldTerm>| {
            let witness =
                Type::CollectionProjection(CollectionProjection::witness_at(Rc::clone(value), 0));
            let key = TypedExpr::var(Name::fresh("key")).with_ty(witness.clone());
            let result = collection_result_at_in(solver, &boxed, Some(value), &key);
            assert_eq!(
                result,
                Some(Type::Tuple(vec![Type::Base(BaseType::Int), witness]))
            );
            result
        };
        assert_ne!(result_at(solver, &first), result_at(solver, &second));
    }

    #[test]
    fn uint_range_display_uses_exclusive_length() {
        for n in [0, 1, 4, u64::MAX] {
            let ty = Type::UIntRange(n);
            assert_eq!(ty.to_string(), format!("0..{n}"));
            assert_eq!(serde_json::to_value(&ty).unwrap(), format!("0..{n}"));
        }
        assert_eq!(
            Type::data_fun(Type::UIntRange(0), Type::Base(BaseType::Int)).to_string(),
            "(0..0 ⤇ Int)"
        );
    }

    /// A witness projection whose held term changes compares by the new term's normal form.
    #[test]
    fn a_witness_projection_re_pointed_to_another_term_compares_by_the_new_term() {
        let one = || HeldTerm::new(TypedExpr::lit(Lit::int(1)));
        let mut projection = CollectionProjection::witness_at(one(), 0);
        let other = CollectionProjection::witness_at(one(), 0);
        assert_eq!(
            projection, other,
            "equal terms at distinct `Rc`s compare by normal form"
        );
        projection.term = HeldTerm::new(TypedExpr::lit(Lit::int(2)));
        assert_ne!(
            projection, other,
            "the cached normal form belongs to the term the projection no longer holds"
        );
    }

    /// A rebuild against a **sum** exemplar keeps the witness binder.
    ///
    /// `fun_like` exists so a downstream rebuild cannot silently drop what the exemplar
    /// knew. A sum knows one thing more than a plain function — that its domain is whichever
    /// candidate the witness took — and losing that is worse than losing the kind: the
    /// rebuilt domain is usually the witness itself, and a `WitnessRef` with no binder
    /// denotes nothing, so every later comparison reads it as a concrete leaf.
    #[test]
    fn fun_like_rebuilds_under_a_sum_exemplar() {
        let solver = &mut Solver::new();
        let int = Type::Base(BaseType::Int);
        let exemplar = Type::sum_over(
            TypeKind::Enumerated(vec![Type::UIntRange(2), Type::UIntRange(3)]),
            None,
            int.clone(),
        );
        let ex = exemplar.sum().expect("built as a sum")[0].clone();
        let rebuilt = Type::fun_like_in(
            solver,
            &exemplar,
            Type::WitnessRef(*ex.id()),
            Type::Base(BaseType::Bool),
        );
        let Some([w]) = rebuilt.sum() else {
            panic!("a sum exemplar must rebuild into a sum, got {rebuilt}");
        };
        // What a witness ranges over is **answered**, not written: its range is an index
        // variable and the candidates are recorded below it ([`Type::sum_over`]).
        assert_eq!(
            w.type_kind(),
            TypeKind::Enumerated(vec![Type::UIntRange(2), Type::UIntRange(3)]),
            "the witness's type kind carries over"
        );
        assert!(
            matches!(
                &rebuilt,
                Type::Fun {
                    fun_kind: FunKind::Data(..),
                    ..
                }
            ),
            "the body stays a data function, got {rebuilt}"
        );
        assert!(
            !has_free_witness_ref(&rebuilt, &[]),
            "the rebuilt domain's witness is bound by the rebuilt sum, got {rebuilt}"
        );
    }

    #[test]
    fn a_live_function_kind_binds_only_its_own_witness_names() {
        use crate::ccl::infer_var::Telescope;

        let solver = &mut Solver::new();
        let kind = FunKindVar::fresh(solver, 0, &Telescope::empty());
        let candidate = Witness::mint(TypeKind::Enumerated(vec![Type::UIntRange(3)]));
        kind.record(solver, FunKind::Data(Some(Rc::new(vec![candidate]))), true);
        let bound = kind.binder_id_at(solver, 0);
        let outside = *Witness::mint(TypeKind::Type).id();
        let ty = Type::fun_binding(
            FunBinder::None,
            Type::WitnessRef(bound),
            Type::WitnessRef(outside),
            FunKind::Var(kind),
        );
        assert_eq!(free_witness_refs_in(solver, &ty, &[]), [outside]);
    }

    use crate::ccl::{BinOpKind, CompareKind, Name};
    use rstest::rstest;

    /// [`hash_term_modulo_ty_slots`] of `e`, for asserting the `Eq`/`Hash` contract on a
    /// term that is not a predicate. [`refinement_hash`] cannot serve: it installs the
    /// term through [`Refinement::born`], which rejects the statement shapes.
    fn term_hash(e: &TypedExpr) -> u64 {
        use std::hash::Hasher;
        let mut h = std::collections::hash_map::DefaultHasher::new();
        hash_term_modulo_ty_slots(e, &mut h);
        h.finish()
    }

    /// `Refinement`'s hash of `pred`, for asserting the `Eq`/`Hash` contract.
    fn refinement_hash(pred: &TypedExpr) -> u64 {
        use std::hash::{Hash, Hasher};
        let mut h = std::collections::hash_map::DefaultHasher::new();
        Refinement::born(HeldTerm::new(pred.duplicate())).hash(&mut h);
        h.finish()
    }

    /// Two predicates equal under [`eq_term_modulo_ty_slots`] must hash alike,
    /// or a refinement is two different `HashMap` keys.
    fn assert_same_restriction(a: &TypedExpr, b: &TypedExpr) {
        assert!(
            eq_term_modulo_ty_slots(a, b),
            "expected the same restriction:\n  {}\n  {}",
            symbolic::symbolic(a),
            symbolic::symbolic(b),
        );
        assert_eq!(
            refinement_hash(a),
            refinement_hash(b),
            "equal refinements must hash alike (Eq/Hash contract)",
        );
    }

    /// A reference to a binder the predicate introduces compares by position,
    /// so two lowerings of one filter are the same restriction. Every binding form a
    /// *predicate* can hold gets its own case here: a form whose binder is compared by
    /// name instead would split the refinement set and a `Data` domain would then
    /// report two domains that do not join. The binding forms only a **term** can hold
    /// are covered by [`alpha_variant_terms_compare_and_hash_alike`], since
    /// `Refinement::born` rejects them in a predicate.
    #[rstest]
    // `λ p → p > 1`, the shape a filter lowers to.
    #[case::lambda(0)]
    // `let p = 1 in p > 1`.
    #[case::let_binding(1)]
    // `match _ { `some(p) → p > 1 }` — the payload binder scopes over guard and
    // body both.
    #[case::case_pattern(2)]
    fn alpha_variant_predicates_are_one_restriction(#[case] form: usize) {
        let build = |binder: &str| {
            let b = Name::raw(binder);
            let cmp = TypedExpr::binop(
                TypedExpr::var(b.clone()),
                BinOpKind::Compare(CompareKind::Greater),
                TypedExpr::lit(Lit::int(1)),
            );
            match form {
                0 => TypedExpr::lambda(b, Occurrence::mint(), Type::Base(BaseType::Int), cmp),
                1 => TypedExpr::let_bind(b, Occurrence::mint(), TypedExpr::lit(Lit::int(1)), cmp),
                _ => TypedExpr::match_expr(
                    TypedExpr::lit(Lit::Unit),
                    vec![crate::ccl::Branch {
                        pattern: Some(crate::ccl::Pattern {
                            head_occurrence: Occurrence::mint(),
                            head: crate::ccl::PatternHead::Tag("some".into()),
                            binding: crate::ccl::TypedBinding::new_annotated(
                                b,
                                Occurrence::mint(),
                                Annotation::new(Type::Base(BaseType::Int), Occurrence::mint()),
                            ),
                            empty_payload: false,
                        }),
                        guard: TypedExpr::lit(Lit::Bool(true)),
                        body: cmp,
                    }],
                ),
            }
        };
        assert_same_restriction(&build("p"), &build("q"));
    }

    /// The binding forms that reach this walk only as a **term**: a discharge captures
    /// whatever expression the program wrote, so a function body with a mutable
    /// accumulator and a loop is an ordinary argument to compare
    /// ([`crate::ccl::subst::Subst::eq_modulo_ty_slots`]).
    ///
    /// Both halves are asserted because α-invariance is the direction that can break the
    /// `Eq`/`Hash` contract: it makes `eq` *coarser*, so a hash that did not push the
    /// same binders would tell two equal terms apart by the names under them.
    #[test]
    fn alpha_variant_terms_compare_and_hash_alike() {
        let build = |acc: &str, item: &str, source: &str| {
            let (acc, item) = (Name::raw(acc), Name::raw(item));
            TypedExpr::mut_decl(
                acc.clone(),
                Occurrence::mint(),
                Type::mutable(Type::Hole, Type::Base(BaseType::Int)),
                TypedExpr::lit(Lit::int(0)),
                TypedExpr::for_loop(
                    item.clone(),
                    Occurrence::mint(),
                    TypedExpr::var(Name::raw(source)),
                    TypedExpr::mut_write(
                        acc.clone(),
                        Occurrence::mint(),
                        TypedExpr::binop(
                            TypedExpr::var(acc),
                            BinOpKind::Arithmetic(crate::ccl::ops::ArithmeticKind::Add),
                            TypedExpr::var(item),
                        ),
                    ),
                ),
            )
        };
        let (a, b) = (build("total", "x", "xs"), build("sum__2", "y", "xs"));
        assert!(
            eq_term_modulo_ty_slots(&a, &b),
            "\u{3b1}-variants of one term:\n  {}\n  {}",
            symbolic::symbolic(&a),
            symbolic::symbolic(&b),
        );
        assert_eq!(
            term_hash(&a),
            term_hash(&b),
            "equal terms must hash alike (Eq/Hash contract)",
        );
        // A *free* reference is the control: it still compares by name, so renaming the
        // loop's source makes a different term.
        assert!(!eq_term_modulo_ty_slots(&a, &build("total", "x", "ys")));
    }

    /// A term reading a type `let`'s binder and the term with the definition discharged hash alike, as
    /// they compare alike ([`TermHasher`]), with the definition raised by the binders between its
    /// `let` and the read.
    #[test]
    fn a_read_of_a_type_let_binder_hashes_as_its_definition() {
        let add = BinOpKind::Arithmetic(crate::ccl::ops::ArithmeticKind::Add);
        let mul = BinOpKind::Arithmetic(crate::ccl::ops::ArithmeticKind::Mul);
        let x = Name::raw("x");
        // Hashes are taken in normal form, as a held term's are.
        let normal = |e: &TypedExpr| ccl_utils::normal_form(e);
        let plain = |e: &TypedExpr| TermHasher::default().term(e);
        // `x = 𝑖₀ + y`, read one binder below its `let` as `x * 3`.
        let definition = TypedExpr::binop(
            TypedExpr::var(Name::pi_bound_bare(0)),
            add,
            TypedExpr::var(Name::raw("y")),
        );
        let held = TypeLet::new(x.clone(), HeldTerm::new(definition.duplicate()), Type::Hole);
        let reading = normal(&TypedExpr::binop(
            TypedExpr::var(x.clone()),
            mul,
            TypedExpr::lit(Lit::int(3)),
        ));
        let discharged = normal(&TypedExpr::binop(
            TypedExpr::binop(
                TypedExpr::var(Name::pi_bound_bare(1)),
                add,
                TypedExpr::var(Name::raw("y")),
            ),
            mul,
            TypedExpr::lit(Lit::int(3)),
        ));
        let mut below = TermHasher::default();
        below.enter_let(&held);
        below.descend(1);
        assert_eq!(
            below.term(&reading),
            plain(&discharged),
            "a read of a type `let`'s binder hashes as its definition, raised"
        );
        // Read at the `let` itself, the definition is not raised, and the written-in term
        // reading the index one further out is another term.
        let mut at_let = TermHasher::default();
        at_let.enter_let(&held);
        assert_ne!(at_let.term(&reading), plain(&discharged));
        // A free read no `let` defines still hashes by name.
        assert_ne!(plain(&reading), plain(&discharged));
    }

    /// A read a reduction takes apart compares and hashes as the reduction of the definition
    /// discharged: `x.0` under `let x = (g, 2)` is `g`, which a normal form reading `x` does not
    /// reduce to on its own ([`ccl_utils::normal_form_through`]).
    #[test]
    fn a_definition_a_reduction_takes_apart_reads_as_reduced() {
        let x = Name::raw("x");
        let pair = TypedExpr::tuple(vec![
            TypedExpr::var(Name::raw("g")),
            TypedExpr::lit(Lit::int(2)),
        ]);
        let first = |e: TypedExpr| {
            TypedExpr::apply(
                e,
                TypedExpr::throwaway(TypedExprNode::Proj(ProjKey::Index(0))).with_ty(Type::Hole),
            )
        };
        let projection = |e: TypedExpr| {
            Type::CollectionProjection(CollectionProjection::witness_at(HeldTerm::new(e), 0))
        };
        let held = Type::Let(Rc::new(TypeLet::new(
            x.clone(),
            HeldTerm::new(pair),
            projection(first(TypedExpr::var(x.clone()))),
        )));
        let reduced = projection(TypedExpr::var(Name::raw("g")));
        assert!(
            held == reduced,
            "`let x = (g, 2) in σ(x.0)` is `σ(g)`:\n  {held}\n  {reduced}"
        );
        let hash = |t: &Type| {
            use std::hash::{Hash, Hasher};
            let mut h = std::collections::hash_map::DefaultHasher::new();
            t.hash(&mut h);
            h.finish()
        };
        assert_eq!(hash(&held), hash(&reduced), "equal types hash alike");
        // The read stays a read where nothing takes it apart.
        let kept = projection(TypedExpr::var(Name::raw("h")));
        assert!(held != kept);
    }

    #[test]
    fn a_type_let_orders_as_its_discharged_body() {
        let solver = &mut Solver::new();
        let name = Name::raw("definition");
        let var = Type::Infer(InferVar::fresh(solver, 1));
        let pair = |first: i64| {
            TypedExpr::tuple(vec![
                TypedExpr::lit(Lit::int(first)).with_ty(var.clone()),
                TypedExpr::lit(Lit::int(2)),
            ])
            .with_ty(var.clone())
        };
        let projection = |term| {
            Type::CollectionProjection(CollectionProjection::witness_at(HeldTerm::new(term), 0))
        };
        let held = Type::Let(Rc::new(TypeLet::new(
            name.clone(),
            HeldTerm::new(pair(1)),
            projection(TypedExpr::var(name).with_ty(var.clone())),
        )));
        let one = projection(pair(1));
        let two = projection(pair(2));
        assert_eq!(held, one);
        assert_eq!(cmp_type_for_term(&held, &one), std::cmp::Ordering::Equal);
        assert_eq!(
            cmp_type_for_term(&held, &two),
            cmp_type_for_term(&one, &two)
        );
        assert_eq!(
            cmp_type_for_term(&two, &held),
            cmp_type_for_term(&two, &one)
        );
    }

    /// A definition read through another `let`'s binder compares as the definition with that
    /// binder's definition read in: `let c = 7 in let a = (c, 2) in σ(a)` is
    /// `let a = (7, 2) in σ(a)`.
    #[test]
    fn a_definition_reading_an_outer_let_compares_through_it() {
        let (c, a) = (Name::raw("c"), Name::raw("a"));
        let pair = |first: TypedExpr| TypedExpr::tuple(vec![first, TypedExpr::lit(Lit::int(2))]);
        let projection = |e: TypedExpr| {
            Type::CollectionProjection(CollectionProjection::witness_at(HeldTerm::new(e), 0))
        };
        let inner = |first: TypedExpr| {
            Type::Let(Rc::new(TypeLet::new(
                a.clone(),
                HeldTerm::new(pair(first)),
                projection(TypedExpr::var(a.clone())),
            )))
        };
        let held = Type::Let(Rc::new(TypeLet::new(
            c.clone(),
            HeldTerm::new(TypedExpr::lit(Lit::int(7))),
            inner(TypedExpr::var(c.clone())),
        )));
        let written = inner(TypedExpr::lit(Lit::int(7)));
        assert!(held == written, "{held}\n  {written}");
        assert!(written == held, "{written}\n  {held}");
    }

    #[test]
    fn a_shadowing_type_let_reads_outer_definitions_only_in_its_definition() {
        let name = Name::raw("key");
        let value = |n| TypedExpr::lit(Lit::int(n));
        let project = |term| {
            Type::CollectionProjection(CollectionProjection::witness_at(HeldTerm::new(term), 0))
        };
        let read = || TypedExpr::var(name.clone());
        let inner = TypeLet::new(name.clone(), HeldTerm::new(read()), project(read()));
        let outer = TypeLet::new(name.clone(), HeldTerm::new(value(1)), Type::Hole);
        assert_eq!(
            TypeLet::read_by(&[&outer, &inner], [name.clone()]),
            [true, true]
        );

        let inner = Type::Let(Rc::new(TypeLet::new(
            name.clone(),
            HeldTerm::new(value(2)),
            project(read()),
        )));
        let outer = TypeLet::new(
            name.clone(),
            HeldTerm::new(value(1)),
            Type::Tuple(vec![inner, project(read())]),
        );
        assert_eq!(
            outer.discharged(),
            Type::Tuple(vec![project(value(2)), project(value(1))])
        );
    }

    #[test]
    fn a_shared_definition_hashes_in_each_definition_context() {
        use std::hash::{Hash, Hasher};
        let c = Name::raw("c");
        let pair = |first: TypedExpr| TypedExpr::tuple(vec![first, TypedExpr::lit(Lit::int(2))]);
        let projection = |e: TypedExpr| {
            Type::CollectionProjection(CollectionProjection::witness_at(HeldTerm::new(e), 0))
        };
        let d = HeldTerm::new(pair(TypedExpr::var(c.clone())));
        let read = |name: &str| {
            let name = Name::raw(name);
            Type::Let(Rc::new(TypeLet::new(
                name.clone(),
                Rc::clone(&d),
                projection(TypedExpr::var(name)),
            )))
        };
        let bound = Type::Let(Rc::new(TypeLet::new(
            c.clone(),
            HeldTerm::new(TypedExpr::lit(Lit::int(7))),
            read("a"),
        )));
        let held = Type::Tuple(vec![bound, read("b")]);
        let discharged = Type::Tuple(vec![
            projection(pair(TypedExpr::lit(Lit::int(7)))),
            projection(pair(TypedExpr::var(c))),
        ]);
        assert_eq!(held, discharged);
        let hash = |ty: &Type| {
            let mut state = std::collections::hash_map::DefaultHasher::new();
            ty.hash(&mut state);
            state.finish()
        };
        assert_eq!(hash(&held), hash(&discharged));
    }

    #[test]
    fn a_shared_definition_is_compared_in_each_definition_context() {
        let c = Name::raw("c");
        let d = HeldTerm::new(TypedExpr::tuple(vec![
            TypedExpr::var(c.clone()),
            TypedExpr::lit(Lit::int(2)),
        ]));
        let read = |value: i64, name: &str| {
            let name = Name::raw(name);
            let inner = Type::Let(Rc::new(TypeLet::new(
                name.clone(),
                Rc::clone(&d),
                Type::CollectionProjection(CollectionProjection::witness_at(
                    HeldTerm::new(TypedExpr::var(name)),
                    0,
                )),
            )));
            Type::Let(Rc::new(TypeLet::new(
                c.clone(),
                HeldTerm::new(TypedExpr::lit(Lit::int(value))),
                inner,
            )))
        };
        let left = Type::Tuple(vec![read(7, "a"), read(8, "b")]);
        let right = Type::Tuple(vec![read(7, "q"), read(9, "r")]);
        assert_ne!(left, right);
    }

    #[test]
    fn the_same_witness_has_one_identity_under_widened_candidates() {
        use std::hash::{Hash, Hasher};
        let w = WitnessId(crate::ccl::infer_var::fresh_witness_binder_id());
        let function = |candidates| Type::Fun {
            binder: FunBinder::None,
            fun_kind: FunKind::Data(Some(Rc::new(vec![Witness::with_id(
                w,
                TypeKind::Enumerated(candidates),
            )]))),
            domain: Box::new(Type::WitnessRef(w)),
            codomain: Box::new(Type::Base(BaseType::Int)),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        let a = function(vec![Type::UIntRange(1)]);
        let b = function(vec![Type::UIntRange(1), Type::UIntRange(2)]);
        assert_eq!(a, b);
        let hash = |ty: &Type| {
            let mut state = std::collections::hash_map::DefaultHasher::new();
            ty.hash(&mut state);
            state.finish()
        };
        assert_eq!(hash(&a), hash(&b));
    }

    /// The keyed write and the `Begin` transaction block, the two arms
    /// [`alpha_variant_terms_compare_and_hash_alike`] does not reach. A keyed write is the
    /// shape `transact_phase` normalizes away, so it exists in exactly the window this walk
    /// runs in, and its key is a term the comparison reads.
    #[test]
    fn a_keyed_write_under_a_transaction_block_compares_its_key() {
        let build = |acc: &str, item: &str, key: i64| {
            let (acc, item) = (Name::raw(acc), Name::raw(item));
            TypedExpr::mut_decl(
                acc.clone(),
                Occurrence::mint(),
                Type::history(
                    Type::Hole,
                    Type::Base(BaseType::Int),
                    HistoryKind::Overwrite,
                ),
                TypedExpr::lit(Lit::int(0)),
                TypedExpr::begin(
                    Type::default_txn_for_tests(),
                    TypedExpr::for_loop(
                        item.clone(),
                        Occurrence::mint(),
                        TypedExpr::var(Name::raw("xs")),
                        TypedExpr::mut_write_keyed(
                            acc,
                            Occurrence::mint(),
                            TypedExpr::lit(Lit::int(key)),
                            TypedExpr::var(item),
                        ),
                    ),
                ),
            )
        };
        let (a, b) = (build("total", "x", 1), build("sum__2", "y", 1));
        assert!(
            eq_term_modulo_ty_slots(&a, &b),
            "\u{3b1}-variants through a `Begin` and a keyed write:\n  {}\n  {}",
            symbolic::symbolic(&a),
            symbolic::symbolic(&b),
        );
        assert_eq!(
            term_hash(&a),
            term_hash(&b),
            "equal terms must hash alike (Eq/Hash contract)",
        );
        // The key is half of what a keyed write says, so two writes at different keys are
        // two terms.
        assert!(!eq_term_modulo_ty_slots(&a, &build("total", "x", 2)));
    }

    /// A statement shape reaching a predicate is reported where the predicate is
    /// installed, so the pass that built it is named.
    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "which is a statement shape")]
    fn a_statement_shape_in_a_predicate_is_reported_at_the_boundary() {
        let offending = TypedExpr::for_loop(
            Name::raw("x"),
            Occurrence::mint(),
            TypedExpr::var(Name::raw("xs")),
            TypedExpr::mut_write(
                Name::raw("acc"),
                Occurrence::mint(),
                TypedExpr::lit(Lit::int(1)),
            ),
        );
        let _ = Refinement::born(HeldTerm::new(offending));
    }

    /// And one refinement deeper, which is as deep as [`eq_term_modulo_ty_slots`] compares:
    /// a cast's target predicate. The nested refinement is a struct literal, the one
    /// construction that does not pass the boundary itself, so the outer install is what
    /// has to find it.
    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "which is a statement shape")]
    fn a_statement_shape_under_a_cast_target_is_reported_too() {
        let offending = HeldTerm::new(TypedExpr::for_loop(
            Name::raw("x"),
            Occurrence::mint(),
            TypedExpr::var(Name::raw("xs")),
            TypedExpr::mut_write(
                Name::raw("acc"),
                Occurrence::mint(),
                TypedExpr::lit(Lit::int(1)),
            ),
        ));
        let target = Type::Fun {
            binder: FunBinder::None,
            fun_kind: FunKind::fresh_data(),
            domain: Box::new(Type::refined_one(
                Type::Hole,
                Refinement {
                    predicate: offending,
                },
            )),
            codomain: Box::new(Type::Hole),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        let cast = TypedExpr::cast(TypedExpr::var("xs"), target);
        let _ = Refinement::born(HeldTerm::new(cast));
    }

    /// Shadowing resolves innermost-first on both sides: the inner binder is
    /// what an inner reference denotes, whatever either side spells it.
    #[test]
    fn alpha_invariance_resolves_shadowing_innermost_first() {
        let nested = |outer: &str, inner: &str, referenced: &str| {
            let int = || Type::Base(BaseType::Int);
            TypedExpr::lambda(
                Name::raw(outer),
                Occurrence::mint(),
                int(),
                TypedExpr::lambda(
                    Name::raw(inner),
                    Occurrence::mint(),
                    int(),
                    TypedExpr::var(Name::raw(referenced)),
                ),
            )
        };
        // Both reference the inner binder, however each side spells the pair.
        assert_same_restriction(&nested("a", "b", "b"), &nested("x", "y", "y"));
        // A predicate whose inner binder shadows the outer: the reference is the
        // inner one on both sides.
        assert_same_restriction(&nested("a", "a", "a"), &nested("x", "x", "x"));
        // Referencing the *outer* binder is a different restriction from
        // referencing the inner one.
        assert!(!eq_term_modulo_ty_slots(
            &nested("a", "b", "a"),
            &nested("x", "y", "y")
        ));
    }

    /// A reference to a binder *outside* the predicate still compares by name.
    /// That is what keeps two refinements about different enclosing binders apart,
    /// and uids make the comparison exact.
    #[test]
    fn a_free_reference_still_compares_by_name() {
        let refinement = |free: &str| {
            TypedExpr::lambda(
                Name::raw("p"),
                Occurrence::mint(),
                Type::Base(BaseType::Int),
                TypedExpr::binop(
                    TypedExpr::var(Name::raw("p")),
                    BinOpKind::Compare(CompareKind::Equals),
                    TypedExpr::var(Name::raw(free)),
                ),
            )
        };
        assert_same_restriction(&refinement("k"), &refinement("k"));
        assert!(
            !eq_term_modulo_ty_slots(&refinement("k"), &refinement("m")),
            "distinct enclosing binders must stay distinct"
        );
    }

    /// A reference the binder captures is not a free reference that happens to
    /// share its spelling. `λ p → p > 1` and `λ q → p > 1` pair `p` with `q`, so
    /// the left `p` resolves to the binder while the right `p` resolves outside
    /// it — [`cmp_paired_refs`]'s mixed arms, and the one that makes the
    /// relation *sound* rather than merely coarse: equating these would let a
    /// refinement mentioning an enclosing binder be deduped against one that
    /// binds the name itself, capturing the free reference.
    ///
    /// Hash is unconstrained here. The `Eq`/`Hash` contract runs one way — equal
    /// refinements hash alike — so a hash coarser than this distinction is
    /// sound, which is why only equality is asserted.
    #[test]
    fn a_captured_reference_is_not_a_free_one_of_the_same_spelling() {
        let gt_one = |referenced: &str| {
            TypedExpr::binop(
                TypedExpr::var(Name::raw(referenced)),
                BinOpKind::Compare(CompareKind::Greater),
                TypedExpr::lit(Lit::int(1)),
            )
        };
        let binds_it = TypedExpr::lambda(
            Name::raw("p"),
            Occurrence::mint(),
            Type::Base(BaseType::Int),
            gt_one("p"),
        );
        let leaves_it_free = TypedExpr::lambda(
            Name::raw("q"),
            Occurrence::mint(),
            Type::Base(BaseType::Int),
            gt_one("p"),
        );
        assert!(
            !eq_term_modulo_ty_slots(&binds_it, &leaves_it_free),
            "a bound reference and a free one of the same spelling are two restrictions"
        );
        assert!(
            !eq_term_modulo_ty_slots(&leaves_it_free, &binds_it),
            "and the relation is symmetric, so the mirrored arm rejects too"
        );
    }

    /// Independent refinements apply in an order derived from their **content**, and each
    /// one's element type is the base narrowed by the ones before it.
    ///
    /// A set's physical order carries no meaning, so letting it decide makes the compiled
    /// term a function of how the refinements happened to accumulate — the dependence
    /// `CAMBRA_REFINEMENT_ORDER=reverse` exists to catch, and the one a content-addressed
    /// program cannot tolerate. Pinned by building one set in each storage order and
    /// checking both walks agree; following the storage would give two answers, which is
    /// the failure this guards.
    ///
    /// Content decides only where the dependency rule does not: see
    /// [`a_predicate_reading_a_narrowed_value_applies_after_that_narrowing`], which pins the
    /// half that outranks it.
    #[test]
    fn independent_refinements_order_by_content_not_by_storage() {
        let refinement = |name: &str| {
            Refinement::born(HeldTerm::new(TypedExpr::binop(
                TypedExpr::var(name),
                BinOpKind::Compare(CompareKind::Equals),
                TypedExpr::lit(Lit::int(1)),
            )))
        };
        let (a, b) = (refinement("a"), refinement("b"));
        let base = Type::Base(BaseType::Int);
        let narrowed_by =
            |r: &Refinement| Type::refined(base.clone(), RefinementSet::one(r.clone()));

        // `a == 1` renders below `b == 1`, so `a` applies first and sees the bare base
        // while `b` sees the base narrowed by `a` — from either storage order, which is the
        // whole claim. The vectors are *indexed by storage position*, so the same pairing
        // comes back permuted: `[a, b]` reads `[base, {base | a}]` and `[b, a]` reads
        // `[{base | a}, base]`. Comparing them elementwise would be comparing the storage
        // this test says is meaningless.
        let ab = application_elem_types(&[a.clone(), b.clone()], &base);
        let ba = application_elem_types(&[b.clone(), a.clone()], &base);
        assert_eq!(ab, vec![base.clone(), narrowed_by(&a)], "stored [a, b]");
        assert_eq!(
            ba,
            vec![narrowed_by(&a), base.clone()],
            "stored [b, a] — the same set accumulated the other way, so the same pairing \
             arrives at the other positions"
        );
    }

    /// A predicate that reads a value another refinement narrowed applies after it,
    /// whichever order the set holds them in.
    ///
    /// This ordering is the program's — the outer filter of a nested comprehension reads
    /// the inner-filtered collection — and flattening the two layers into one set records
    /// it nowhere but inside that predicate's own types
    /// ([`application_order`]). Pinned in the storage order that contradicts it, since the
    /// agreeing one passes whether or not the dependency is read at all.
    #[test]
    fn a_predicate_reading_a_narrowed_value_applies_after_that_narrowing() {
        let base = Type::Base(BaseType::Int);
        let inner = Refinement::born(HeldTerm::new(TypedExpr::binop(
            TypedExpr::var(Name::elem()),
            BinOpKind::Compare(CompareKind::Equals),
            TypedExpr::lit(Lit::int(1)),
        )));
        // The outer predicate reads a value typed at the inner refinement's narrowing.
        let outer = Refinement::born(HeldTerm::new(TypedExpr::binop(
            TypedExpr::var(Name::elem()).with_ty(Type::refined(
                base.clone(),
                RefinementSet::one(inner.clone()),
            )),
            BinOpKind::Compare(CompareKind::Equals),
            TypedExpr::lit(Lit::int(2)),
        )));

        // Stored outer-first, which is the order the dependency forbids.
        let elems = application_elem_types(&[outer.clone(), inner.clone()], &base);
        assert_eq!(
            elems,
            vec![Type::refined(base.clone(), RefinementSet::one(inner)), base],
            "the outer refinement applies second, under the narrowing it reads"
        );
    }

    /// A kind's [`resolved`](FunKindVar::resolved) answer follows a later stamp on a kind it
    /// reaches. `record` is exercised throughout the suite; `stamp_data` is written today only
    /// on variables nothing reaches yet.
    #[test]
    fn a_resolved_kind_follows_a_later_write_to_a_kind_it_reaches() {
        let solver = &mut Solver::new();
        let reaching = |solver: &mut Solver| {
            let (k1, k2) = (
                FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty()),
                FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty()),
            );
            k1.record(solver, FunKind::Var(Rc::clone(&k2)), true);
            assert_eq!(k1.resolved_in(solver), KindPin::Unpinned);
            (k1, k2)
        };
        let (k1, k2) = reaching(solver);
        k2.stamp_data(solver);
        assert_eq!(k1.resolved_in(solver), KindPin::Data);
    }

    /// Two kinds related through others share one pin ([`KindClasses`]): an edge between two
    /// classes of several members each joins what both say, and every member reads the join.
    #[test]
    fn kinds_related_through_others_share_one_pin() {
        let solver = &mut Solver::new();
        let ks: Vec<_> = (0..5)
            .map(|_| FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty()))
            .collect();
        // Two classes, {k0, k1, k2} and {k3, k4}, related both ways round.
        ks[0].record(solver, FunKind::Var(Rc::clone(&ks[1])), true);
        ks[2].record(solver, FunKind::Var(Rc::clone(&ks[1])), false);
        ks[4].record(solver, FunKind::Var(Rc::clone(&ks[3])), true);
        ks[4].stamp_data(solver);
        assert_eq!(ks[0].resolved_in(solver), KindPin::Unpinned);
        assert_eq!(ks[3].resolved_in(solver), KindPin::Data);
        ks[3].record(solver, FunKind::Var(Rc::clone(&ks[2])), true);
        for k in &ks {
            assert_eq!(k.resolved_in(solver), KindPin::Data);
        }
        ks[1].record(solver, FunKind::Compute, false);
        for k in &ks {
            assert_eq!(k.resolved_in(solver), KindPin::Conflict);
        }
    }

    /// Two predicates that each contain a [`TypedExprNode::Cast`] and differ
    /// only in the *target's* domain-refinement predicate denote different
    /// refinements: the nested filter is semantic, not inference metadata, so
    /// [`eq_term_modulo_ty_slots`] must compare cast targets rather than skip
    /// them as type slots (conflating them could drop a runtime `Restrict`).
    #[test]
    fn refinement_eq_distinguishes_cast_target_predicates() {
        let filter = |op: CompareKind| {
            TypedExpr::binop(
                TypedExpr::var("x"),
                BinOpKind::Compare(op),
                TypedExpr::lit(Lit::int(0)),
            )
        };
        let cast_pred = |op: CompareKind| {
            TypedExpr::cast(
                TypedExpr::var("xs"),
                ccl_utils::refined_data_fun(
                    Type::Hole,
                    filter(op),
                    Type::Hole,
                    FunKind::fresh_data(),
                ),
            )
        };
        let refinement = |pred: TypedExpr| Refinement::born(HeldTerm::new(pred));

        let gt = refinement(cast_pred(CompareKind::Greater));
        let gt_twin = refinement(cast_pred(CompareKind::Greater));
        let lt = refinement(cast_pred(CompareKind::Less));

        assert_eq!(
            gt, gt_twin,
            "casts with structurally equal target predicates are one refinement"
        );
        assert_ne!(
            gt, lt,
            "casts differing only in the target's nested filter are distinct refinements"
        );
    }

    /// A predicate reading a definition planning restaged equals one reading it unplanned.
    /// `𝑦 ▷ (𝑥 ▷ ((𝐹, 𝑔) ▷ curry_over))` reads as `𝑦 ▷ (𝑥 ▷ (𝑔 ▷ curry))`, and
    /// `𝑥 ▷ (𝑚 ▷ filter_values)`, `𝑥 ▷ (𝑢 ▷ (𝑝 ▷ restrict))` and `𝑥 ▷ (𝑘 ▷ (𝑓 ▷ converse))` as
    /// `𝑥`: an application reaches only keys in its function's domain, so the restriction a
    /// staged form adds changes no value read.
    #[test]
    fn a_staged_form_compares_as_what_it_stages() {
        let apply = |argument: TypedExpr, function: TypedExpr| TypedExpr::apply(argument, function);
        use crate::ccl::Builtin;
        let builtin = |b: Builtin| TypedExpr::builtin(b);
        let compare = |lhs: TypedExpr| {
            Refinement::born(HeldTerm::new(TypedExpr::binop(
                TypedExpr::var(Name::elem()),
                BinOpKind::Compare(CompareKind::Greater),
                lhs,
            )))
        };
        let read =
            |curried: TypedExpr| apply(TypedExpr::var("y"), apply(TypedExpr::var("x"), curried));

        let curried = read(apply(TypedExpr::var("g"), builtin(Builtin::Curry)));
        let staged = read(apply(
            TypedExpr::tuple(vec![TypedExpr::var("F"), TypedExpr::var("g")]),
            builtin(Builtin::CurryOver),
        ));
        assert_eq!(compare(curried), compare(staged));

        let filtered = apply(
            TypedExpr::var("x"),
            apply(TypedExpr::var("m"), builtin(Builtin::FilterValues)),
        );
        assert_eq!(compare(filtered), compare(TypedExpr::var("x")));

        // An iteration source narrowed by a filter maps each key it keeps to itself.
        let narrowed = apply(
            TypedExpr::var("x"),
            apply(
                TypedExpr::var("u"),
                apply(TypedExpr::var("p"), builtin(Builtin::Restrict)),
            ),
        );
        assert_eq!(compare(narrowed), compare(TypedExpr::var("x")));

        // A group's fiber under `converse` maps each of its keys to itself.
        let grouped = apply(
            TypedExpr::var("x"),
            apply(
                TypedExpr::var("k"),
                apply(TypedExpr::var("f"), builtin(Builtin::Converse)),
            ),
        );
        assert_eq!(compare(grouped), compare(TypedExpr::var("x")));
    }

    /// A rewrite that makes two refinements equal leaves a *set*, not a bag.
    ///
    /// [`RefinementSet::rewrite_each`]'s callers rewrite predicates in place, and a
    /// substitution mapping two binders onto one term collapses two refinements into
    /// one. `PartialEq` reads cardinality, so a surviving duplicate would make two
    /// sets equal as sets compare unequal.
    #[test]
    fn a_rewrite_that_collapses_two_refinements_leaves_a_set() {
        let eq_to = |name: &str| {
            Refinement::born(HeldTerm::new(TypedExpr::binop(
                TypedExpr::var(Name::elem()),
                BinOpKind::Compare(CompareKind::Equals),
                TypedExpr::var(Name::raw(name)),
            )))
        };
        let mut set = RefinementSet::new();
        set.insert(eq_to("x"));
        set.insert(eq_to("y"));
        assert_eq!(set.len(), 2, "two distinct predicates, two refinements");

        // The collapsing rewrite: both binder references become `z`.
        set.rewrite_each(|_, r| *r = eq_to("z"));

        assert_eq!(
            set.len(),
            1,
            "the collapsed pair is one refinement: {set:?}"
        );
        assert_eq!(
            set,
            RefinementSet::one(eq_to("z")),
            "and equals the set built with one insert"
        );
    }

    /// The same equality from the other side: two cast-target vintages that
    /// render identically stay two refinements.
    ///
    /// [`eq_term_modulo_ty_slots`] compares a cast's target predicate because
    /// that predicate is a semantic filter rather than inference metadata
    /// (pinned above by `refinement_eq_distinguishes_cast_target_predicates`).
    /// A resolved `ty` slot makes the rendering elide the target, so the two
    /// vintages are indistinguishable in a diagnostic — and a [`RefinementSet`]
    /// still holds both, because collapsing them would let refinement-deficit
    /// matching accept an unsatisfied demand.
    ///
    /// A pass that decides a cast's refinements from route-dependent context would
    /// mint such a pair out of *one* refinement, and dedup would then correctly refuse
    /// to collapse it — surfacing as a recorded type disagreeing with its
    /// recomputation while printing the same. No pass does: a cast's refinements are
    /// term-determined
    /// ([`ccl_utils::canonical_cast_ty`](crate::ccl::ccl_utils::canonical_cast_ty) /
    /// [`ccl_utils::canonicalize_cast_types`](crate::ccl::ccl_utils::canonicalize_cast_types)),
    /// pinned by `a_cast_target_does_not_carry_its_value_s_refinements`. Nor is the
    /// pair otherwise reachable: instrumenting [`RefinementSet::insert`] for a member
    /// rendering alike without being `eq` counts zero over the corpus in both physical
    /// orders, because a refinement's binding is its index rather than its spelling.
    /// So the hazard was in the pass, not in the equality this pins.
    #[test]
    fn cast_target_vintages_render_alike_but_do_not_dedup() {
        // Two casts of one value, differing *only* in their targets' domain
        // refinement — the shape a discharge mints at two comprehension depths.
        let vintage = |marker: i64| {
            let target = ccl_utils::refined_data_fun(
                Type::Base(BaseType::Int),
                TypedExpr::lit(Lit::int(marker)),
                Type::Base(BaseType::Int),
                FunKind::fresh_data(),
            );
            Refinement::born(HeldTerm::new(
                ccl_utils::make_cast(TypedExpr::lit(Lit::int(0)), target)
                    .with_ty(Type::Base(BaseType::Int)),
            ))
        };
        let (a, b) = (vintage(1), vintage(2));
        assert_eq!(
            symbolic::symbolic(&a.predicate),
            symbolic::symbolic(&b.predicate),
            "the two vintages must be indistinguishable in the rendering"
        );
        assert_ne!(a, b, "cast-target predicates distinguish the two vintages");

        let mut set = RefinementSet::new();
        set.insert(a);
        set.insert(b);
        assert_eq!(set.len(), 2, "vintages do not dedup: {set:?}");
    }

    /// A shape test looks *through* a refinement: a refined mutable variable is still
    /// one and a refined channel is still a channel. Nothing in the pipeline
    /// wraps a place type today — a place type is built structurally rather than
    /// resolved from a variable, so no position accumulates a refinement onto one — which
    /// is exactly why the rule needs stating here: it is the accessors' contract,
    /// not a shape a program can be written to exercise.
    #[test]
    fn place_accessors_see_through_a_refinement() {
        let refinement = Refinement::born(HeldTerm::new(TypedExpr::lit(Lit::Bool(true))));
        let refine = |t: Type| Type::refined_one(t, refinement.clone());
        let int = Type::Base(BaseType::Int);
        let mut_var = Type::mutable(Type::default_txn_for_tests(), int.clone());
        let channel = Type::feed(Type::UIntRange(3), int.clone());

        assert_eq!(refine(mut_var.clone()).mut_value_type(), Some(&int));
        assert_eq!(
            refine(channel.clone()).as_feed(),
            Some((&Type::UIntRange(3), &int))
        );
        assert!(refine(mut_var).is_place() && refine(channel.clone()).is_place());

        // The two kinds are not interchangeable: a channel reads as its whole
        // collection, a mutable variable as one value, so neither accessor answers for the other.
        assert_eq!(channel.mut_value_type(), None);
        assert_eq!(
            Type::mutable(Type::default_txn_for_tests(), int.clone()).as_feed(),
            None
        );

        // A refined *non*-place type peels to a non-place type, which is the case every
        // caller of these accessors actually hits (`x = 0; x += 1`).
        assert_eq!(refine(int).mut_value_type(), None);
    }

    /// The peel reaches the head and stops. A candidate's own filter is what the
    /// caller is about to read, so it has to survive the peel.
    #[test]
    fn peel_refinements_stops_at_the_head() {
        let claim = |tag: &str| Refinement::born(HeldTerm::new(TypedExpr::var(Name::from(tag))));
        let refine = |t: Type, tag: &str| Type::refined_one(t, claim(tag));
        let inner = Type::sum_over(
            TypeKind::Enumerated(vec![refine(Type::UIntRange(3), "p")]),
            None,
            Type::Base(BaseType::Int),
        );
        let wrapped = refine(refine(inner.clone(), "q"), "r");
        assert_eq!(wrapped.peel_refinements(), &inner);
    }

    /// The default realm's commit domain renders by its bare name, including as a function
    /// domain, and another realm's names the realm.
    #[test]
    fn txn_type_display() {
        let txn = Type::default_txn_for_tests();
        assert_eq!(txn.to_string(), "Txn");
        assert_eq!(
            Type::fun(txn, Type::Base(BaseType::Int)).to_string(),
            "(Txn ⇒ Int)"
        );
        let inventory = crate::ccl::nominal::NominalDecl::declared(
            "Inventory".into(),
            Vec::new(),
            chl_parser::ast::Span::new(chl_parser::FileId::ROOT, 0, 0),
            false,
        );
        assert_eq!(
            Type::txn(Type::Nominal(inventory, Vec::new())).to_string(),
            "Txn(Inventory)"
        );
    }

    /// A tagged sum renders in CHL's surface syntax: braces around the arms,
    /// each arm introduced by a backtick, its stored type in braces of its own.
    ///
    /// Three rules, all visible here. A `Unit` payload is the **nullary**
    /// constructor and renders bare — "stores nothing" is the whole content, so
    /// `` `abort{Unit} `` would spell an absence as a presence. A payload that
    /// already renders brace-delimited **reuses** those braces, which is what
    /// makes a record arm read `` `pair{a: Int, b: Int} ``. And a single-arm sum
    /// is not special-cased: it is just the general form with one arm.
    #[test]
    fn variant_type_display_is_surface_syntax() {
        let commit_abort = Type::variant(vec![
            (FieldKey::Name("commit".into()), Type::Base(BaseType::Int)),
            (FieldKey::Name("abort".into()), Type::Base(BaseType::Unit)),
        ]);
        assert_eq!(commit_abort.to_string(), "{`commit{Int} | `abort}");

        // Single arm, with and without a stored type.
        assert_eq!(
            Type::variant(vec![(
                FieldKey::Name("none".into()),
                Type::Base(BaseType::Unit)
            )])
            .to_string(),
            "{`none}"
        );
        assert_eq!(
            Type::variant(vec![(
                FieldKey::Name("some".into()),
                Type::Base(BaseType::Int)
            )])
            .to_string(),
            "{`some{Int}}"
        );

        // A record payload's braces are the arm's braces.
        let record = Type::Record(vec![
            ("a".into(), Type::Base(BaseType::Int)),
            ("b".into(), Type::Base(BaseType::Int)),
        ]);
        assert_eq!(
            Type::variant(vec![(FieldKey::Name("pair".into()), record)]).to_string(),
            "{`pair{a: Int, b: Int}}"
        );
    }

    /// An **anonymous positional** sum is not a tagged variant and keeps its own
    /// rendering: `++`/`Copair` produces `Index` keys that carry no
    /// user-meaningful information, so the arms print as a flat `A | B` join
    /// rather than being dressed up as surface arms nobody wrote.
    #[test]
    fn anonymous_positional_sum_still_renders_as_a_flat_join() {
        let anon = Type::variant(vec![
            (FieldKey::Index(0), Type::Base(BaseType::Int)),
            (FieldKey::Index(1), Type::Base(BaseType::String)),
        ]);
        assert_eq!(anon.to_string(), "Int | String");
    }

    // ----- TagMap -----

    fn name(s: &str) -> FieldKey {
        FieldKey::Name(s.into())
    }

    /// Arms land in canonical key order regardless of insertion order, so
    /// structural equality coincides with "same tags, same arms".
    #[test]
    fn tag_map_is_canonically_ordered() {
        let a = TagMap::from_arms(vec![(name("some"), 1), (name("none"), 2)]);
        let b = TagMap::from_arms(vec![(name("none"), 2), (name("some"), 1)]);
        assert_eq!(a, b, "insertion order must not be observable");
        assert_eq!(
            a.keys().cloned().collect::<Vec<_>>(),
            vec![name("none"), name("some")],
            "keys iterate in canonical order"
        );
    }

    /// Lookup is by tag, and an absent tag is `None` rather than an error —
    /// that is the width-subtyping case (the producer never emits it).
    #[test]
    fn tag_map_absent_tag_is_none_not_an_error() {
        let m = TagMap::from_arms(vec![(name("some"), 7)]);
        assert_eq!(m.get(&name("some")), Some(&7));
        assert_eq!(m.get(&name("none")), None);
        assert_eq!(m.position(&name("none")), None);
    }

    /// A tag's position depends on its own map's key set — the reason positions
    /// must never be compared across two sums.
    #[test]
    fn tag_map_position_is_relative_to_its_own_key_set() {
        let narrow = TagMap::from_arms(vec![(name("b"), ())]);
        let wide = TagMap::from_arms(vec![(name("a"), ()), (name("b"), ())]);
        assert_eq!(narrow.position(&name("b")), Some(0));
        assert_eq!(wide.position(&name("b")), Some(1));
    }

    /// Positional sums are the `Index`-keyed case of the same structure, and
    /// their keys sort numerically rather than lexicographically.
    #[test]
    fn tag_map_indexed_keys_sort_numerically() {
        let m = TagMap::from_arms((0..12).rev().map(|i| (FieldKey::Index(i), i)).collect());
        assert_eq!(
            m.keys().cloned().collect::<Vec<_>>(),
            (0..12).map(FieldKey::Index).collect::<Vec<_>>()
        );
        assert_eq!(m.position(&FieldKey::Index(10)), Some(10));
    }

    #[test]
    #[should_panic(expected = "duplicate tag")]
    fn tag_map_rejects_duplicate_tags() {
        let _ = TagMap::from_arms(vec![(name("a"), 1), (name("a"), 2)]);
    }

    /// A dependent function's refinement *stores* an index and *reads* as the
    /// binder's name, detached from the function or not. Two spellings, two
    /// mechanisms: a rendering that holds the function reads its name slot, and one that does
    /// not falls back to the reference's own hint. Identity is the index in
    /// both cases, which is what the assertion on the term checks.
    #[test]
    fn a_dependent_arrow_renders_its_binder_by_name() {
        let solver = &mut Solver::new();
        let k = Name::raw("k");
        let refined = Type::Refinement(
            Box::new(Type::Base(BaseType::Int)),
            Refinement::born(HeldTerm::new(TypedExpr::binop(
                TypedExpr::var(Name::elem()),
                BinOpKind::Compare(CompareKind::Equals),
                TypedExpr::var(k.clone()),
            )))
            .into(),
        );
        let ty = Type::pi_in(solver, k.clone(), Type::Base(BaseType::Int), refined);
        assert_eq!(ty.to_string(), "((k: Int) ⇒ {Int | __elem == k})");

        // Detached from the function, the reference still reads as the binder —
        // now off its own hint rather than off the function's name slot. A bare
        // `#0` in a diagnostic tells a reader nothing, and a fragment plucked
        // out of a half-assembled function is exactly what a diagnostic blames.
        let Type::Fun { codomain, .. } = &ty else {
            panic!("expected a function");
        };
        assert_eq!(codomain.to_string(), "{Int | __elem == k}");

        // Stored, though, it is the index: the spelling is metadata that
        // identity ignores, so the refinement is α-canonical.
        let Type::Refinement(_, refinements) = &**codomain else {
            panic!("expected the refinement");
        };
        let refinement = refinements.sole().expect("one refinement");
        let TypedExprNode::BinOp { right, .. } = &refinement.predicate.node else {
            panic!("expected the dependent refinement");
        };
        let TypedExprNode::Var(reference) = &right.node else {
            panic!("expected a variable reference");
        };
        assert_eq!(reference.pi_bound_index(), Some(0));
        assert_eq!(
            *reference,
            Name::pi_bound_bare(0),
            "the hint does not participate in identity"
        );
    }

    /// The index counts function crossings, so an unnamed function between the
    /// reference and its binder occupies an environment entry: dropping it
    /// would resolve the reference to the wrong binder.
    #[test]
    fn an_unnamed_crossing_still_counts_when_rendering() {
        let refined = Type::Refinement(
            Box::new(Type::Base(BaseType::Int)),
            Refinement::born(HeldTerm::new(TypedExpr::var(Name::pi_bound_bare(1)))).into(),
        );
        // (k: Int) ⇒ (Int ⇒ {Int | #1}) — one unnamed crossing in between.
        let ty = Type::Fun {
            binder: FunBinder::Whole(Name::raw("k")),
            fun_kind: FunKind::Compute,
            domain: Box::new(Type::Base(BaseType::Int)),
            codomain: Box::new(Type::fun(Type::Base(BaseType::Int), refined)),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        assert_eq!(ty.to_string(), "((k: Int) ⇒ (Int ⇒ {Int | k}))");
    }
}

#[cfg(test)]
mod witness_identity_tests {
    use super::*;

    /// Deriving carries the binder — a join widens a collection's candidates without
    /// making it a different collection.
    #[test]
    fn with_kind_keeps_the_witness() {
        let w = Witness::mint(TypeKind::Enumerated(vec![Type::UIntRange(2)]));
        let wider = Witness::with_id(
            *w.id(),
            TypeKind::Enumerated(vec![Type::UIntRange(2), Type::UIntRange(3)]),
        );
        assert_eq!(w.id().clone(), wider.id().clone());
    }

    /// Mapping the candidates is a derivation too, so it keeps the binder — this is what
    /// makes every pass's rebuild carry the identity without each one deciding to.
    #[test]
    fn map_types_keeps_the_witness() {
        let w = Witness::mint(TypeKind::Enumerated(vec![Type::UIntRange(2)]));
        let mapped = w.map_types(|_| Type::UIntRange(9));
        assert_eq!(w.id().clone(), mapped.id().clone());
        assert_eq!(
            mapped.type_kind(),
            TypeKind::Enumerated(vec![Type::UIntRange(9)])
        );
    }

    /// `fresh` is the one act of origination, so two of them are two witnesses even at an
    /// identical kind.
    #[test]
    fn fresh_witnesses_at_one_kind_stay_distinct() {
        let type_kind = TypeKind::Enumerated(vec![Type::UIntRange(2)]);
        assert_ne!(
            Witness::mint(type_kind.clone()).id(),
            Witness::mint(type_kind).id()
        );
    }

    /// α-conversion renames the body with the binder. Renaming one without the other is
    /// the stranding every constructor here exists to prevent, so the test asserts both
    /// halves moved together.
    #[test]
    fn alpha_convert_moves_the_body_with_the_binder() {
        let solver = &mut Solver::new();
        let sum = Type::sum_over(
            TypeKind::Enumerated(vec![Type::UIntRange(2), Type::UIntRange(3)]),
            None,
            Type::Base(BaseType::Int),
        );
        let converted = sum.alpha_convert_sum(solver);
        let old = &sum.sum().expect("a sum")[0];
        let new = converted.sum().expect("a sum")[0].clone();
        assert_ne!(old.id().clone(), new.id().clone(), "a fresh binder");
        assert_eq!(
            converted.domain(),
            Some(Type::WitnessRef(*new.id())),
            "and the domain names it, not the old one"
        );
        // The **name** is what α-conversion changes — a scheme binds its witness, so each
        // instantiation owes itself its own, asserted above. What the witness ranges over
        // is carried across unchanged: the kind lives on the binder, and renaming a binder
        // says nothing about it.
        assert_eq!(
            old.type_kind(),
            new.type_kind(),
            "ranging over the same domains"
        );
    }
}

#[cfg(test)]
mod witness_subst_tests {
    use super::*;

    fn range(n: u64) -> Type {
        Type::UIntRange(n)
    }

    /// Build a sum over a fresh witness, its body written against that witness's binder.
    fn sum(type_kind: TypeKind, body: impl FnOnce(Witness) -> Type) -> Type {
        let witness = Witness::mint(type_kind);
        let body = body(witness.clone());
        Type::sum_binding(witness, body)
    }

    /// Instantiating a witness in a type that **is** the sum binding it opens the sum: the
    /// choice is answered, so no binder is left to record it. Realization reaches this —
    /// a leg's type slot still holds the whole sum, and the leg's own domain is the answer
    /// ([`crate::ccl::ty::instantiate_witness`]). Walking through the sum instead would
    /// rebuild it around a body that no longer mentions its witness.
    #[test]
    fn instantiating_a_sum_at_its_own_binder_opens_it() {
        let solver = &mut Solver::new();
        let elem = Type::Base(BaseType::Int);
        let whole = sum(TypeKind::Enumerated(vec![range(2)]), |w| {
            Type::data_fun(Type::WitnessRef(*w.id()), elem.clone())
        });
        let binder = whole.sum().expect("a sum")[0].id();
        assert_eq!(
            instantiate_witness(solver, &whole, binder, &range(2)),
            Type::data_fun(range(2), elem),
            "the sum is opened at the candidate, not rebuilt around it"
        );
    }

    /// Instantiation rewrites the domain, leaving the codomain — the witness-independent
    /// residue — untouched.
    #[test]
    fn an_arrow_body_instantiates_only_its_domain() {
        let solver = &mut Solver::new();
        let s = sum(TypeKind::UIntRanges, |w| {
            Type::data_fun(Type::WitnessRef(*w.id()), Type::Base(BaseType::Int))
        });
        assert_eq!(
            s.instantiate_sum_in(solver, &range(2)),
            Type::data_fun(range(2), Type::Base(BaseType::Int))
        );
    }

    /// **Both spellings of one collection answer the same.** After `lambda_elim` the `Σ`
    /// sits at the position that binds the witness and every interior position carries the
    /// body with the witness free, so a reader testing only the slot answers `false` at
    /// every interior position — which is how a witness-indexed collection gets treated
    /// as a written domain.
    #[test]
    fn both_spellings_are_witness_indexed() {
        let int = Type::Base(BaseType::Int);
        let closed = sum(TypeKind::UIntRanges, |w| {
            Type::data_fun(Type::WitnessRef(*w.id()), int.clone())
        });
        // The open spelling: the same function with the occurrence free (no slot).
        let open = Type::data_fun(closed.domain().expect("a sum is a function"), int.clone());
        assert!(closed.is_witness_indexed(), "the closed spelling: {closed}");
        assert!(open.is_witness_indexed(), "the open spelling: {open}");
        // A written domain is neither.
        assert!(!Type::data_fun(range(2), int).is_witness_indexed());
    }

    /// A consumer's filter rides the witness, so a restricted collection is
    /// witness-indexed like an unrestricted one.
    #[test]
    fn a_restriction_does_not_hide_the_witness() {
        let inner = sum(TypeKind::UIntRanges, |w| {
            Type::data_fun(Type::WitnessRef(*w.id()), Type::Base(BaseType::Int))
        });
        let refined = Type::refined_one(
            inner,
            Refinement::born(HeldTerm::new(
                TypedExpr::new(TypedExprNode::Lit(Lit::Bool(true)))
                    .with_ty(Type::Base(BaseType::Bool)),
            )),
        );
        assert!(refined.is_witness_indexed());
        assert!(refined.witness_kind().is_some());
    }

    /// **Only a binding position carries the kind.** A range belongs to its binder, so the
    /// body cannot report one — and the `None` it answers is not "no witness", which is
    /// why the two questions are separate accessors. A caller needing the kind after
    /// inference has to read it off a position that binds.
    #[test]
    fn only_the_binding_position_reports_the_witness_kind() {
        let int = Type::Base(BaseType::Int);
        let closed = sum(TypeKind::Enumerated(vec![range(2)]), |w| {
            Type::data_fun(Type::WitnessRef(*w.id()), int.clone())
        });
        let open = Type::data_fun(closed.domain().expect("a sum is a function"), int.clone());
        assert_eq!(
            closed.witness_kind(),
            Some(TypeKind::Enumerated(vec![range(2)]))
        );
        assert_eq!(open.witness_kind(), None, "the body has no binder: {open}");
        // ...and it is witness-indexed all the same, which is the distinction.
        assert!(open.is_witness_indexed());
    }

    /// A nested sum's body names the **inner** binder, so substituting the outer one
    /// leaves it alone. The rule is identity, not nesting position: this holds however
    /// deeply the inner sum sits, and would hold even if it did not nest at all.
    #[test]
    fn a_nested_sums_body_is_not_captured() {
        let solver = &mut Solver::new();
        let inner = sum(TypeKind::UIntRanges, |w| {
            Type::data_fun(Type::WitnessRef(*w.id()), Type::Base(BaseType::Int))
        });
        let outer = sum(TypeKind::Enumerated(vec![range(1)]), |w| {
            Type::data_fun(Type::WitnessRef(*w.id()), inner.clone())
        });
        assert_eq!(
            outer.instantiate_sum_in(solver, &range(1)),
            Type::data_fun(range(1), inner.clone()),
            "the outer binder is substituted; the inner sum's domain is untouched"
        );
    }

    /// A candidate in a nested sum's **kind** is a type in the *outer* scope, so
    /// it may name the outer witness — and substituting the outer binder rewrites it,
    /// while the inner sum's own body is untouched in the same pass.
    #[test]
    fn a_nested_sums_candidates_are_in_the_outer_scope() {
        let solver = &mut Solver::new();
        let outer_witness = Witness::mint(TypeKind::Enumerated(vec![range(4)]));
        let inner = sum(
            TypeKind::Enumerated(vec![Type::WitnessRef(*outer_witness.id())]),
            |w| Type::data_fun(Type::WitnessRef(*w.id()), Type::Base(BaseType::Int)),
        );
        let inner_binder = *inner.sum().expect("a sum")[0].id();
        let outer = Type::sum_binding(outer_witness, inner);
        let got = outer.instantiate_sum_in(solver, &range(4));
        let Some([w]) = got.sum() else {
            panic!("instantiating the outer binder keeps the inner sum, got {got}");
        };
        assert_eq!(
            w.type_kind(),
            TypeKind::Enumerated(vec![range(4)]),
            "the outer witness in the inner kind is substituted"
        );
        assert_eq!(
            got.domain(),
            Some(Type::WitnessRef(inner_binder)),
            "the inner sum's own domain still names its own binder"
        );
    }
}
