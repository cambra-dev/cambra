//! Specialization keys retain two directed views of a use's live instantiation.
//!
//! Each view follows only the bound list selected by its current polarity;
//! [`KeyView::union`] accumulates contributions without narrowing. Keep the views
//! separate: merging them loses the direction in which a contribution arrived.
//!
//! [`spec_key`] reads the graph before the use's pin, not from a materialized
//! clone. The algorithm, equality rules, and traversal memo are specified in
//! `src/ccl/design/type-inference.md`, "Keying a specialization".
//! Graph changes and redundant-clone limits are described in
//! `src/ccl/design/type-inference.md`, "Key timing and precision limits".

use crate::ccl::infer::solver::Solver;
use std::collections::{BTreeMap, BTreeSet, HashMap, btree_map::Entry};
use std::fmt;
use std::rc::Rc;

use crate::ccl::nominal::Variance;
use crate::ccl::subst::{RefinementScope, Subst};
use crate::ccl::{FieldKey, HistoryKind, InferVarId, Refinement, Type};

use super::compact::{AtomKey, COMPONENT_ROUNDS, ConsultedNames, stands_for_a_variable};
use super::component_walk::{ComponentWalk, Exit};
use crate::ccl::ty::KindPin;

type FunctionHead = (KindPin, Option<usize>);

/// The identity of a use's instantiation, for deciding which uses may share one
/// monomorphization specialization: its two directed reads, kept apart (see the
/// module docs for why merging them is wrong).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SpecKey {
    /// The stamping view — a domain resolved from the definition's demands.
    positive: KeyView,
    /// The clone's view — a domain resolved from the argument that flowed in.
    /// This is the half that sees a use's refinements.
    negative: KeyView,
}

/// A canonical fingerprint of one position, under one directed read.
///
/// Every field accumulates by **union** ([`KeyView::union`]); the all-empty value
/// ([`Default`]) is both the "nothing concrete here" view and the merge identity.
/// Equality is structural, with refinement sets compared as *sets* (they accumulate
/// in first-insertion order, which is not canonical) — see the [`PartialEq`] impl.
#[derive(Debug, Clone, Default)]
struct KeyView {
    /// Leaf contributions (bases, ranges, sources, `Txn`, channel domains).
    atoms: BTreeSet<AtomKey>,
    /// The **shape** of each [`TypeKind`](crate::ccl::ty::TypeKind) a binder at this
    /// position ranges over, its children blanked.
    ///
    /// The children are not blanked away, they are keyed *elsewhere*: a kind's children are
    /// ordinary types ([`TypeKind::children`](crate::ccl::ty::TypeKind::children)), so they
    /// recurse into the fields above like any other child. What is left for this slot is
    /// which kind it was, and nothing else — without it two sums differing only in their
    /// kind would key alike and share a clone, the under-splitting direction and the unsound
    /// one. Compared as a set, like [`refinements`](Self::refinements).
    type_kinds: Vec<crate::ccl::ty::TypeKind>,
    /// Whether a **witness reference** stands at this position.
    ///
    /// The whole of what a reference contributes. A key that recorded *which* binder would
    /// split one specialization in two, since a binder is fresh per instantiation; a key
    /// that recorded nothing would merge a position that is a binder with one that is an
    /// ordinary domain.
    witness: bool,
    /// Refinements at this position, deduplicated by [`Refinement`]'s
    /// type-blind structural equality under the type `let`s each reads ([`KeyRefinement`]).
    /// Order is insertion order, so equality compares these as a set.
    refinements: Vec<KeyRefinement>,
    /// What a function at this position requires and causes, resolved: a clone has one set of
    /// capabilities at each node, so uses whose functions do different things share none
    /// (`src/ccl/design/type-inference.md`, "Capabilities on every expression"). Compared as a set.
    capabilities: Vec<KeyCapabilities>,
    /// Function contributions, keyed by kind and parameter count so a compute function and a data
    /// collection at one position stay distinguishable rather than one shadowing
    /// the other — exactly as [`history`](Self::history) is keyed by
    /// [`HistoryKind`]. Each maps to `(domain, codomain)`.
    ///
    /// The kind belongs in the key because it is what a clone *compiles to*: a
    /// specialization pinned at `⤇` iterates a domain that a `⇒` use does not
    /// supply. It is read through [`KindPin::of`], the same resolved-from-bounds
    /// view compaction uses, rather than off the [`FunKind`](crate::ccl::ty::FunKind)
    /// itself — an inferred kind is a variable here, and keying on its *identity*
    /// (fresh per instantiation) would split every use into its own key while
    /// telling us nothing.
    ///
    /// Like every other field this reads the live graph mid-solve, so a kind may
    /// still be accumulating; that is the same bargain the `Infer` bounds make, and
    /// the same guarantee holds — agreement with the pin, not omniscience.
    ///
    /// The Pi binder name is deliberately **not** part of the key. It is either
    /// cosmetic (stripped at materialization when no predicate references it) or
    /// it is referenced by a refinement predicate — and the predicate itself is in
    /// `refinements`, compared structurally. Keeping the name would also make the
    /// key sensitive to the solver's per-site fresh dependent-application binders
    /// (`Name::solver_arg`), which would split every use into its own key.
    fun: BTreeMap<FunctionHead, (Box<KeyView>, Box<KeyView>)>,
    /// Record/tuple fields, unioned. Tuples and records share this representation
    /// keyed by `Index` / `Name`, exactly as `compact_type` normalizes them.
    rec: BTreeMap<FieldKey, KeyView>,
    /// The width of each tuple contribution, beside its positions in [`rec`](Self::rec),
    /// as `compact_type` keeps a `TupleWidth` beside them. Without it a closed tuple and an
    /// open one listing the same positions would key alike, though a clone pinned at one
    /// fixes a width the other leaves open (`docs/chl-spec.md`, "Tuple width").
    tuple_widths: BTreeSet<TupleWidthKey>,
    /// A dependent tuple's components, unioned position by position, each keyed under the
    /// binders before it as `compact_go` compacts it. Kept apart from [`rec`](Self::rec) for
    /// the reason compaction keeps its slots apart: the two close references to the
    /// binders around the tuple at different depths. The names are spellings and not part
    /// of the key.
    dep_tuple: Vec<KeyView>,
    /// A family's domains and its body, keyed under the family's binders as `compact_go`
    /// compacts it. The names are spellings and not part of the key.
    family: Option<(Vec<KeyView>, Box<KeyView>)>,
    /// Variant tags, unioned.
    var: BTreeMap<FieldKey, KeyView>,
    /// History contributions, keyed by kind so an `Overwrite` and an `Append`
    /// place type at one position stay distinguishable rather than one shadowing the
    /// other. Each maps to `(value, domain)`.
    history: BTreeMap<HistoryKind, (Box<KeyView>, Box<KeyView>)>,
    /// Nominal contributions, keyed by declaration so two nominal types at one
    /// position stay distinguishable. Each maps to its arguments in order.
    nominal: crate::ccl::nominal::DeclMap<Vec<KeyView>>,
}

/// A refinement a key states, and the type `let`s it reads, outermost first
/// ([`Subst::force_refinement_holding`]). Two are one where they are equal with each read of a
/// binder taken as its definition ([`crate::ccl::ty::refinement_eq_under_lets`]).
#[derive(Debug, Clone)]
struct KeyRefinement {
    refinement: Refinement,
    lets: Vec<crate::ccl::ty::TypeLetExit>,
}

impl PartialEq for KeyRefinement {
    fn eq(&self, other: &Self) -> bool {
        crate::ccl::ty::refinement_eq_under_lets(
            &self.refinement,
            &self.lets,
            &other.refinement,
            &other.lets,
        )
    }
}

/// What a function at one position requires and causes, as a key reads it: each raised
/// exception by its site and resolved type, not by which copy it is
/// ([`crate::ccl::capabilities::ExceptionInstance`]), and the rest of the set as is
/// (`src/ccl/design/type-inference.md`, "Capabilities on every expression").
#[derive(Debug, Clone)]
struct KeyCapabilities {
    /// The set, with no `Raise`.
    set: crate::ccl::capabilities::CapabilitySet,
    /// Each raised exception's site and resolved type, deduplicated, compared as a set.
    raised: Vec<(crate::ccl::provenance::NodeId, Type)>,
}

impl KeyCapabilities {
    fn of(solver: &mut Solver, mut set: crate::ccl::capabilities::CapabilitySet) -> Self {
        use crate::ccl::capabilities::Effect;
        let mut raised = Vec::new();
        set.causes.retain(|e| {
            let Effect::Raise(r) = e else {
                return true;
            };
            raised.push((r.site, r.ty.clone()));
            false
        });
        let mut keyed: Vec<(crate::ccl::provenance::NodeId, Type)> = Vec::new();
        for (site, ty) in raised {
            let ty = crate::ccl::infer::solve::resolve_var_type(solver, &ty).unwrap_or(ty);
            if !keyed.contains(&(site, ty.clone())) {
                keyed.push((site, ty));
            }
        }
        KeyCapabilities { set, raised: keyed }
    }
}

impl PartialEq for KeyCapabilities {
    fn eq(&self, other: &Self) -> bool {
        self.set == other.set
            && self.raised.len() == other.raised.len()
            && self.raised.iter().all(|r| other.raised.contains(r))
    }
}

/// Structural equality, with `refinements` compared as a set.
///
/// Refinements accumulate in first-insertion order, which depends on the order the
/// walk happened to reach a variable's bounds — not on the position's meaning. A
/// positional comparison would therefore split two identical instantiations whose
/// bound lists were built in different orders. Both sides are deduplicated on
/// insertion, so equal lengths plus containment is set equality.
impl PartialEq for KeyView {
    fn eq(&self, other: &Self) -> bool {
        fn same_refinements(a: &[KeyRefinement], b: &[KeyRefinement]) -> bool {
            a.len() == b.len() && a.iter().all(|w| b.contains(w))
        }
        fn same_kinds(a: &[crate::ccl::ty::TypeKind], b: &[crate::ccl::ty::TypeKind]) -> bool {
            a.len() == b.len() && a.iter().all(|k| b.contains(k))
        }
        fn same_capabilities(a: &[KeyCapabilities], b: &[KeyCapabilities]) -> bool {
            a.len() == b.len() && a.iter().all(|e| b.contains(e))
        }
        self.atoms == other.atoms
            && self.witness == other.witness
            && same_kinds(&self.type_kinds, &other.type_kinds)
            && same_refinements(&self.refinements, &other.refinements)
            && same_capabilities(&self.capabilities, &other.capabilities)
            && self.fun == other.fun
            && self.rec == other.rec
            && self.tuple_widths == other.tuple_widths
            && self.dep_tuple == other.dep_tuple
            && self.family == other.family
            && self.var == other.var
            && self.history == other.history
            && self.nominal == other.nominal
    }
}

impl Eq for KeyView {}

impl KeyView {
    /// Fold `other` into `self` positionwise. Union everywhere: sets union, maps
    /// union by key with matching entries merged recursively, and a shape present
    /// on one side only passes through.
    fn union(&mut self, other: KeyView) {
        self.atoms.extend(other.atoms);
        self.witness |= other.witness;
        for k in other.type_kinds {
            if !self.type_kinds.contains(&k) {
                self.type_kinds.push(k);
            }
        }
        for r in other.refinements {
            if !self.refinements.contains(&r) {
                self.refinements.push(r);
            }
        }
        for e in other.capabilities {
            if !self.capabilities.contains(&e) {
                self.capabilities.push(e);
            }
        }
        for (kind, (domain, codomain)) in other.fun {
            match self.fun.entry(kind) {
                Entry::Vacant(e) => {
                    e.insert((domain, codomain));
                }
                Entry::Occupied(mut e) => {
                    let (d0, c0) = e.get_mut();
                    d0.union(*domain);
                    c0.union(*codomain);
                }
            }
        }
        union_map(&mut self.rec, other.rec);
        self.tuple_widths.extend(other.tuple_widths);
        if self.dep_tuple.is_empty() {
            self.dep_tuple = other.dep_tuple;
        } else if !other.dep_tuple.is_empty() {
            assert_eq!(
                self.dep_tuple.len(),
                other.dep_tuple.len(),
                "two dependent tuples of different lengths key one position"
            );
            for (mine, theirs) in self.dep_tuple.iter_mut().zip(other.dep_tuple) {
                mine.union(theirs);
            }
        }
        match (&mut self.family, other.family) {
            (_, None) => {}
            (None, theirs) => self.family = theirs,
            (Some((domains, body)), Some((their_domains, their_body))) => {
                assert_eq!(
                    domains.len(),
                    their_domains.len(),
                    "two families of different arities key one position"
                );
                for (mine, theirs) in domains.iter_mut().zip(their_domains) {
                    mine.union(theirs);
                }
                body.union(*their_body);
            }
        }
        union_map(&mut self.var, other.var);
        for (kind, (value, domain)) in other.history {
            match self.history.entry(kind) {
                Entry::Vacant(e) => {
                    e.insert((value, domain));
                }
                Entry::Occupied(mut e) => {
                    let (v0, d0) = e.get_mut();
                    v0.union(*value);
                    d0.union(*domain);
                }
            }
        }
        for (decl, args) in other.nominal {
            match self.nominal.get_mut(&decl) {
                None => self.nominal.insert(decl, args),
                Some(held) => {
                    for (a0, a) in held.iter_mut().zip(args) {
                        a0.union(a);
                    }
                }
            }
        }
    }

    /// Hide the opaque-dependent refinements at the covariant positions of this view, at a
    /// variance `position`: what a barrier variable's resolution drops
    /// (`CompactType::resolve_barrier_refinements` in `src/ccl/infer/solver/compact.rs`). A
    /// refinement at a contravariant or an invariant position is kept. The children's
    /// variances follow `key_go`'s polarities, with a history's children and an invariant
    /// nominal argument invariant.
    fn hide_opaque(&mut self, opaque: &[crate::ccl::Name], position: Variance) {
        debug_assert!(
            position != Variance::Bipolar,
            "a barrier resolution reads each side of a bipolar argument at its own variance"
        );
        if position == Variance::Covariant {
            self.refinements.retain(|r| {
                std::iter::once(&r.refinement.predicate)
                    .chain(r.lets.iter().map(|(_, definition)| definition))
                    .all(|term| crate::ccl::ccl_utils::free_among(opaque, term).is_empty())
            });
        }
        let at = |inner: Variance| position.compose(inner);
        for v in self
            .rec
            .values_mut()
            .chain(self.var.values_mut())
            .chain(&mut self.dep_tuple)
        {
            v.hide_opaque(opaque, at(Variance::Covariant));
        }
        for (domain, codomain) in self.fun.values_mut() {
            domain.hide_opaque(opaque, at(Variance::Contravariant));
            codomain.hide_opaque(opaque, at(Variance::Covariant));
        }
        for (value, domain) in self.history.values_mut() {
            value.hide_opaque(opaque, at(Variance::Invariant));
            domain.hide_opaque(opaque, at(Variance::Invariant));
        }
        if let Some((domains, body)) = &mut self.family {
            for d in domains {
                d.hide_opaque(opaque, at(Variance::Invariant));
            }
            body.hide_opaque(opaque, at(Variance::Covariant));
        }
        for (decl, args) in self.nominal.iter_mut() {
            let mut args = args.iter_mut();
            for v in &decl.body().variances {
                if *v == Variance::Bipolar {
                    args.next()
                        .into_iter()
                        .for_each(|a| a.hide_opaque(opaque, at(Variance::Contravariant)));
                    args.next()
                        .into_iter()
                        .for_each(|a| a.hide_opaque(opaque, at(Variance::Covariant)));
                } else {
                    args.next()
                        .into_iter()
                        .for_each(|a| a.hide_opaque(opaque, at(*v)));
                }
            }
            debug_assert!(
                args.next().is_none(),
                "a nominal view carries one argument per variance, two per bipolar one"
            );
        }
    }

    /// The marker a **witness reference** contributes: that the position is a binder, with
    /// no say in which. Its own slot rather than an atom, because there is no anonymous
    /// binder to build an atom from — anonymity is the absence of one.
    fn anonymous_witness() -> KeyView {
        KeyView {
            witness: true,
            ..Default::default()
        }
    }

    fn from_atom(a: AtomKey) -> KeyView {
        KeyView {
            atoms: BTreeSet::from([a]),
            ..Default::default()
        }
    }
}

/// A tuple contribution's width, as [`KeyView::tuple_widths`] keys it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum TupleWidthKey {
    /// A closed tuple of this many positions.
    Exactly(usize),
    /// An open tuple listing this many positions.
    AtLeast(usize),
}

fn union_map(into: &mut BTreeMap<FieldKey, KeyView>, from: BTreeMap<FieldKey, KeyView>) {
    for (k, v) in from {
        match into.entry(k) {
            Entry::Vacant(e) => {
                e.insert(v);
            }
            Entry::Occupied(mut e) => e.get_mut().union(v),
        }
    }
}

/// A terse, type-like rendering, for assertion messages and traces. An empty view
/// is `_`; a position with several contributions joins them with `&`.
impl fmt::Display for KeyView {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut parts: Vec<String> = self.atoms.iter().map(|a| a.to_type().to_string()).collect();
        for ((kind, count), (d, c)) in &self.fun {
            let arrow = match kind {
                KindPin::Data => "⤇",
                KindPin::Compute => "⇒",
                KindPin::Conflict => "⇒!",
                // Never reaches a key (`key_go` resolves it to the compute-function
                // default), but `KeyView` renders whatever it is handed.
                KindPin::Unpinned => "⇒?",
                KindPin::Plain | KindPin::Sum(_) => "⤇",
            };
            let count = count.map(|n| format!("/{n}")).unwrap_or_default();
            parts.push(format!("({d} {arrow}{count} {c})"));
        }
        if !self.rec.is_empty() {
            let mut fields: Vec<String> =
                self.rec.iter().map(|(k, v)| format!("{k}: {v}")).collect();
            if self
                .tuple_widths
                .iter()
                .any(|w| matches!(w, TupleWidthKey::AtLeast(_)))
            {
                fields.push("..".to_string());
            }
            parts.push(format!("({})", fields.join(", ")));
        }
        if !self.dep_tuple.is_empty() {
            let components: Vec<String> = self.dep_tuple.iter().map(|v| format!("{v}")).collect();
            parts.push(format!("({})", components.join(" × ")));
        }
        if let Some((domains, body)) = &self.family {
            let domains: Vec<String> = domains.iter().map(|v| format!("{v}")).collect();
            parts.push(format!("forall ({}) {body}", domains.join(", ")));
        }
        if !self.var.is_empty() {
            let tags: Vec<String> = self.var.iter().map(|(k, v)| format!(".{k}: {v}")).collect();
            parts.push(format!("[{}]", tags.join(" | ")));
        }
        for (kind, (value, domain)) in &self.history {
            let name = match kind {
                HistoryKind::Overwrite => "Mut",
                HistoryKind::Append => "Feed",
            };
            parts.push(format!("{name}({value}, {domain})"));
        }
        let base = if parts.is_empty() {
            "_".to_string()
        } else {
            parts.join(" & ")
        };
        if self.refinements.is_empty() {
            write!(f, "{base}")
        } else {
            let preds: Vec<String> = self
                .refinements
                .iter()
                .map(|w| crate::ccl::symbolic::symbolic(&w.refinement.predicate))
                .collect();
            write!(f, "{{{base} | {}}}", preds.join(", "))
        }
    }
}

/// Renders the two views, or just one when they agree (the common case for a
/// fully-determined instantiation).
impl fmt::Display for SpecKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.positive == self.negative {
            write!(f, "{}", self.positive)
        } else {
            write!(f, "{} ⊣ {}", self.positive, self.negative)
        }
    }
}

/// [`KeyCtx::memo`]'s key: the variable, the polarity and the enclosing binders.
type KeyMemoKey = (InferVarId, bool, Vec<crate::ccl::FunBinder>);

/// Walk-wide state: the variables being expanded, the per-variable memo, and where the bound
/// chain being followed started.
struct KeyCtx {
    /// Variables whose bounds are currently being walked, per polarity — the same
    /// key `compact_type`'s cycle guard uses, and for the same reason: a variable
    /// legitimately appears at both polarities in one type — and the cyclic components of
    /// the bound graph not yet finished ([`ComponentWalk`]).
    ///
    /// Deliberately coarser than `memo`'s key, which also carries the enclosing
    /// binders. The two agree on a cycle along one bound chain (`?a <: ?b` with
    /// `?b <: ?a`), which crosses no binder and so re-enters at the scope it left;
    /// `visiting_scopes` checks that in debug builds. Reaching a variable again across a
    /// structural boundary is a recursive type, which `coalesce_compact` rejects
    /// (`CoalesceError::RecursiveType`).
    ///
    /// The guard cannot simply take `memo`'s key: it is what bounds the walk, and
    /// a cycle that grew the binder stack on each turn would never repeat a finer
    /// key.
    walk: ComponentWalk<(InferVarId, bool), KeyView, (Vec<crate::ccl::FunBinder>, Subst)>,
    /// The index ([`ComponentWalk::next_index`]) the walk stood at when it last crossed a
    /// structural boundary: a variable entered at a lower index is behind one, so reaching it
    /// again is a recursive type rather than a cycle along a bound chain.
    chain_from: usize,
    /// The enclosing binders each in-flight visit was entered at, so a back edge can
    /// check it re-enters at the scope it left — the invariant stated on `walk`.
    #[cfg(debug_assertions)]
    visiting_scopes: HashMap<(InferVarId, bool), Vec<crate::ccl::FunBinder>>,
    /// Barrier variables whose lower bounds are currently being walked, the guard
    /// `compact_go`'s barrier arm runs on the same key, each with the innermost variable
    /// being expanded when it was entered: a barrier's lowers are read at positive polarity
    /// whatever the reference's. A lower reaching its own barrier again is a recursive type:
    /// the walk truncates it, and no variable from that innermost one up is memoized.
    visiting_barriers: HashMap<InferVarId, Option<usize>>,
    /// Completed keys per `(variable, polarity, enclosing binders)`, each with the
    /// substitution it was reached under. Where [`ConsultedNames`] accounts for every
    /// read, the memo keeps only the part of the substitution those reads can use.
    memo: HashMap<KeyMemoKey, Vec<(Subst, KeyView, usize)>>,
    /// The names below each variable a substitution could act on.
    consulted: ConsultedNames,
    /// How many variables the walk has expanded, for the tests to bound.
    #[cfg(test)]
    visits: usize,
    /// The functions the walk is inside of, and the closing memo over them. The same
    /// type `compact_go` threads, so a key and a compacted type cannot close one
    /// refinement two ways. A refinement lands index-spelled, so two α-variant
    /// instantiations key together and the memo shares their specialization.
    scope: RefinementScope,
    /// Each variable's own reads, for deciding which of its bounds are its own
    /// ([`bound_is_own`](crate::ccl::infer::solver::compact::bound_is_own)), as compaction
    /// decides it.
    own_content: crate::ccl::infer::solver::compact::ContentWalk,
}

/// The specialization key of `ty`: its two directed reads (see the module docs).
///
/// Reads the live bound graph, so it must be called with the graph in the state
/// the use's pin will see — i.e. *before* the pin, matching every other use's
/// key, so that both sides of a memo comparison are computed by one procedure at
/// one point in the pin's lifecycle.
pub fn spec_key(solver: &mut Solver, ty: &Type) -> SpecKey {
    let mut ctx = KeyCtx {
        walk: ComponentWalk::new(COMPONENT_ROUNDS),
        #[cfg(debug_assertions)]
        visiting_scopes: HashMap::new(),
        visiting_barriers: HashMap::new(),
        memo: HashMap::new(),
        consulted: ConsultedNames::new(),
        chain_from: 0,
        scope: RefinementScope::default(),
        own_content: Default::default(),
        #[cfg(test)]
        visits: 0,
    };
    // One walk-wide `ctx` for both reads: its memo is keyed by polarity, so the
    // two reads share it without contaminating each other.
    SpecKey {
        positive: key_go(solver, ty, true, &Subst::id(), &mut ctx),
        negative: key_go(solver, ty, false, &Subst::id(), &mut ctx),
    }
}

/// A binder's kind into `acc`: its children as types, at the kind's polarity, and its shape.
fn key_type_kind(
    solver: &mut Solver,
    type_kind: &crate::ccl::ty::TypeKind,
    pol: bool,
    subst_acc: &Subst,
    ctx: &mut KeyCtx,
    acc: &mut KeyView,
) {
    for child in type_kind.children() {
        acc.union(key_go(solver, child, pol, subst_acc, ctx));
    }
    let shape = type_kind.map_children(|_| Type::Hole);
    if !acc.type_kinds.contains(&shape) {
        acc.type_kinds.push(shape);
    }
}

/// Accumulate the evidence for a variable kind's witness range.
fn key_var_binder(
    solver: &mut Solver,
    k: &Rc<crate::ccl::ty::FunKindVar>,
    position: usize,
    pol: bool,
    subst_acc: &Subst,
    ctx: &mut KeyCtx,
    acc: &mut KeyView,
) {
    let _ = super::kind_range::fold(
        solver,
        k,
        position,
        subst_acc,
        |solver, kind, subst| key_type_kind(solver, kind, pol, subst, ctx, acc),
        |_, _, (), ()| (),
    );
}

fn key_go(
    solver: &mut Solver,
    ty: &Type,
    pol: bool,
    subst_acc: &Subst,
    ctx: &mut KeyCtx,
) -> KeyView {
    match ty {
        // `BoundedHole` is a *pre-inference* annotation marker: `normalize_annotation`
        // erases it into a bounded variable before any constraint is emitted, so
        // the solver never sees one.
        Type::BoundedHole(_) | Type::BarrierHole(_) => {
            unreachable!("{ty:?} reached the solver; `normalize_annotation` must erase it")
        }
        Type::Split { .. } => {
            unreachable!("a split argument stands only in a nominal type, which keys its sides")
        }
        // A type parameter keys by identity. A live use's instantiation holds none,
        // since instantiation replaces each with a fresh variable; a use inside a
        // generic definition checked alone, coalesced in place, does.
        Type::Base(_)
        | Type::UIntRange(_)
        | Type::DataSource(_)
        | Type::ChanDom(..)
        | Type::Param(_)
        | Type::Txn(_) => KeyView::from_atom(
            AtomKey::from_type(solver, ty).expect("every atomic type classifies as an AtomKey"),
        ),
        // No bound holds an undetermined type, since `constrain_go` records nothing for one, and
        // a run reads an imported one as a variable (`normalize_annotation`).
        Type::Undetermined(_) => unreachable!("an undetermined type reached `spec_key`: {ty}"),
        Type::Poly(_) => unreachable!("a polymorphic type reached `spec_key`"),
        // A type `let` stands for its body with the definition discharged, read as compaction
        // reads it.
        Type::Let(l) => {
            let acc = subst_acc.under_type_let(solver, l);
            key_go(solver, &l.body, pol, &acc, ctx)
        }
        // A `Hole` contributes nothing — the same "no information here" the
        // default key denotes, so a `Hole` keys identically to an
        // under-determined `Infer`. That collision cannot merge two uses that
        // actually differ, because emission normalizes every annotation
        // (`normalize_annotation` turns a `Hole` into a fresh `Type::Infer`), so
        // no `Hole` reaches a use's instantiation type in the first place. The
        // arm is for exhaustiveness, and "no information here" is the honest
        // reading if one ever did.
        // A `SharedHole` joins the `Hole` arm, mirroring `compact_go`: its id is a
        // lowering-time linkage and not part of the type, so there is nothing here to
        // key on either.
        Type::Hole | Type::SharedHole(_) => KeyView::default(),
        // A barrier variable keys as its resolution, as `compact_go` reads one:
        // its lower bounds, each read at positive polarity whatever the reference's, with
        // opaque-dependent covariant refinements removed. It stands in a use's
        // instantiation wherever an opaque-binding function's type does, so two uses whose
        // barrier variables resolve differently clone differently.
        Type::Infer(barrier) if barrier.is_barrier() => {
            if let Some(&entered_in) = ctx.visiting_barriers.get(&barrier.uid) {
                if let Some(from) = entered_in {
                    ctx.walk.taint_from(from);
                }
                return KeyView::default();
            }
            ctx.visiting_barriers
                .insert(barrier.uid, ctx.walk.innermost());
            // The lowers are read as new positions, as `compact_go` reads them.
            let chain_from = std::mem::replace(&mut ctx.chain_from, ctx.walk.next_index());
            let opaque = barrier
                .opaque()
                .expect("a barrier names the binders it hides");
            let subst_acc = subst_acc.shadow_all(opaque.iter());
            let lowers = barrier.bounds(solver).lower().to_vec();
            let mut acc = KeyView::default();
            for b in &lowers {
                let inner_acc = {
                    let rendered = b.render_subst(solver);
                    Subst::then(solver, &rendered, &subst_acc)
                };
                acc.union(key_go(solver, &b.ty, true, &inner_acc, ctx));
            }
            ctx.chain_from = chain_from;
            ctx.visiting_barriers.remove(&barrier.uid);
            acc.hide_opaque(opaque, Variance::Covariant);
            acc
        }
        // A witness reference contributes an **anonymous** marker: enough to tell a position
        // that is a witness from one that is an ordinary domain, and nothing more. Which
        // binder it is cannot count — a binder is fresh per instantiation, so keying on it
        // would make two keys for one specialization. Erased on the key rather than
        // substituted with a sentinel binder, which would be a third case in the id space
        // that everything else has to know not to mean anything.
        Type::WitnessRef(_) | Type::CollectionProjection(_) => KeyView::anonymous_witness(),
        Type::FamilyApp(app) if app.param.generalized => {
            unreachable!("a generalized family is born after inference")
        }
        // An opened family parameter's application is rigid inside the definition it is
        // opened for, as the parameter is, and keys as the atom compaction makes of it.
        Type::FamilyApp(_) => {
            let applied = ctx.scope.read_atom(subst_acc.apply_type_in(solver, ty));
            KeyView::from_atom(
                AtomKey::from_type(solver, &applied)
                    .expect("a family application classifies as an AtomKey"),
            )
        }
        // A refinement rides the position it refines. The accumulated substitution
        // is forced on it exactly as `compact_go` does, so a suspended
        // dependent-application discharge lands in the key as the predicate the
        // clone will actually carry — that is use-specific information, and two
        // uses discharging different arguments *should* key apart.
        Type::Refinement(inner, refinements) => {
            let mut k = key_go(solver, inner, pol, subst_acc, ctx);
            for r in refinements {
                // The type `let`s the substitution holds stay held: the key reads each one's
                // binder, beside its definition ([`KeyRefinement`]).
                let (r, lets) = subst_acc.force_refinement_holding(solver, r);
                // Closed against the walk's enclosing binders, as in `compact_go`:
                // the key stores the index-spelled refinement, so α-variant
                // instantiations key together. A definition stands where the refinement does,
                // so it closes alike.
                let r = KeyRefinement {
                    refinement: ctx.scope.read(solver, &r),
                    lets: lets
                        .into_iter()
                        .map(|(n, d)| {
                            let closed = ctx.scope.close(solver, &Refinement::born(d));
                            (n, closed.predicate)
                        })
                        .collect(),
                };
                if !k.refinements.contains(&r) {
                    k.refinements.push(r);
                }
            }
            k
        }
        Type::Fun {
            binder,
            domain,
            codomain,
            fun_kind,
            capabilities,
        } => {
            // The domain is contravariant — the flip that makes the dual read
            // follow an argument's *lower* bounds.
            let dom = key_go(solver, domain, !pol, subst_acc, ctx);
            // A Pi binder shadows the accumulated substitution inside the
            // codomain, as in `compact_go`. The binder *name* itself is not part
            // of the key — see `SpecKey::fun`.
            let cod_acc = binder
                .names()
                .fold(subst_acc.clone(), |acc, b| acc.shadow(b));
            // Entering the codomain crosses this function, as in `compact_go`.
            ctx.scope.enter(binder.clone());
            let cod = key_go(solver, codomain, pol, &cod_acc, ctx);
            ctx.scope.exit();
            // Resolved through `KindPin::of`, not off the `FunKind` itself: an
            // inferred kind is a variable whose identity is fresh per instantiation,
            // so keying on it would split every use; its pins are the answer, and
            // reading them here is what compaction does at the same point in the solve.
            //
            // An unpinned var keys as `Compute`, not as its own `Unknown`: nothing
            // required a kind, so coalesce gives it the compute-function default, and the
            // two would only ever differ before that. Keeping them apart would split
            // a generic use from a concrete compute one over a distinction that does
            // not reach the materialized type.
            let key_kind = match fun_kind.resolved_in(solver) {
                KindPin::Unpinned => KindPin::Compute,
                resolved => resolved,
            };
            // What the function does, resolved, as compaction resolves it.
            let does = capabilities.set_in(solver);
            let mut acc = KeyView {
                fun: BTreeMap::from([(
                    (key_kind, binder.parameter_count()),
                    (Box::new(dom), Box::new(cod)),
                )]),
                capabilities: if does.is_empty() {
                    Vec::new()
                } else {
                    vec![KeyCapabilities::of(solver, does)]
                },
                ..Default::default()
            };
            // A sum contributes its candidates too, each at this polarity — the same
            // no-flip `compact_go` uses, since a candidate is not a domain position.
            // The **binders are not part of the key**, for the reason the `fun` slot
            // does not key on a `FunKind` variable: `box`'s scheme α-converts its sum
            // at every instantiation, so the ids are fresh per use and keying on them
            // would split every use while telling us nothing about what the clone
            // compiles to.
            // **Children key as types, the kind itself as a shape.** One rule for every
            // kind: a candidate and a key bound's parameter are alike ordinary types, so
            // both recurse here at this polarity — the same no-flip `compact_go` uses, since
            // neither is a domain position — and what the kind adds beyond its children is
            // which kind it is.
            //
            // **A variable's binders key as what reaches them**, as `compact_go` ranges them
            // (`var_binder_kind`): two uses whose sums differ only in what a variable kind's
            // positions range over compile to clones over different domains, so a key
            // reading a variable as ranging over nothing shares one clone between them.
            match fun_kind {
                crate::ccl::ty::FunKind::Var(v) => {
                    for position in 0..v.arity(solver).unwrap_or(0) {
                        key_var_binder(solver, v, position, pol, subst_acc, ctx, &mut acc);
                    }
                }
                stated => {
                    for w in stated.witnesses() {
                        key_type_kind(solver, &w.type_kind(), pol, subst_acc, ctx, &mut acc);
                    }
                }
            }
            acc
        }
        // Component `𝑘` keys under the binders of the `𝑘` components before it, as
        // `compact_go` compacts it.
        Type::DepTuple(cs) => {
            let mut acc = subst_acc.clone();
            let mut components = Vec::with_capacity(cs.len());
            for (name, t) in cs {
                components.push(key_go(solver, t, pol, &acc, ctx));
                ctx.scope.enter(name.clone().into());
                if let Some(b) = name {
                    acc = acc.shadow(b);
                }
            }
            cs.iter().for_each(|_| ctx.scope.exit());
            KeyView {
                dep_tuple: components,
                ..Default::default()
            }
        }
        // A domain keys as an index type, at this polarity as a data domain does; the body
        // under every binder, as `compact_go` compacts it.
        Type::Family { binders, body } => {
            let domains = binders
                .iter()
                .map(|(_, t)| key_go(solver, t, pol, subst_acc, ctx))
                .collect();
            let mut acc = subst_acc.clone();
            for (name, _) in binders {
                ctx.scope.enter(name.clone().into());
                if let Some(b) = name {
                    acc = acc.shadow(b);
                }
            }
            let body = key_go(solver, body, pol, &acc, ctx);
            binders.iter().for_each(|_| ctx.scope.exit());
            KeyView {
                family: Some((domains, Box::new(body))),
                ..Default::default()
            }
        }
        Type::Tuple(ts) | Type::OpenTuple(ts) => KeyView {
            rec: ts
                .iter()
                .enumerate()
                .map(|(i, t)| (FieldKey::Index(i), key_go(solver, t, pol, subst_acc, ctx)))
                .collect(),
            tuple_widths: BTreeSet::from([if matches!(ty, Type::OpenTuple(_)) {
                TupleWidthKey::AtLeast(ts.len())
            } else {
                TupleWidthKey::Exactly(ts.len())
            }]),
            ..Default::default()
        },
        Type::Record(fs) => KeyView {
            rec: fs
                .iter()
                .map(|(n, t)| {
                    (
                        FieldKey::Name(n.clone()),
                        key_go(solver, t, pol, subst_acc, ctx),
                    )
                })
                .collect(),
            ..Default::default()
        },
        // Openness is a property of a *demand*, never of the value a
        // specialization is keyed on, so it does not enter the key.
        Type::Variant(tags, _) => KeyView {
            var: tags
                .iter()
                .map(|(k, t)| (k.clone(), key_go(solver, t, pol, subst_acc, ctx)))
                .collect(),
            ..Default::default()
        },
        // A history's children are invariant, so they recurse at the reference's
        // own polarity — no flip, matching `compact_go`. The function is taken apart rather
        // than keyed as the function it is, whose domain would flip; its binder is an
        // α-name, which a key leaves out as it does a function's.
        history @ Type::History { .. } => {
            let (domain, value, history_kind) = history.history_parts().expect("matched a history");
            let history_kind = &history_kind;
            let value = key_go(solver, value, pol, subst_acc, ctx);
            let domain = key_go(solver, domain, pol, subst_acc, ctx);
            KeyView {
                history: BTreeMap::from([(*history_kind, (Box::new(value), Box::new(domain)))]),
                ..Default::default()
            }
        }
        // A contravariant argument flips, as a function's domain does; an invariant one
        // keys at this polarity, as a history's children do. A bipolar one keys both its
        // sides, as compaction holds them (`NominalDecl::sided_variances`).
        Type::Nominal(decl, args) => {
            let mut sides = Vec::new();
            for (t, v) in args.iter().zip(&decl.body().variances) {
                if *v == Variance::Bipolar {
                    let (input, output) = crate::ccl::nominal::sides(t);
                    sides.push(key_go(solver, input, !pol, subst_acc, ctx));
                    sides.push(key_go(solver, output, pol, subst_acc, ctx));
                } else {
                    sides.push(key_go(solver, t, v.polarity(pol), subst_acc, ctx));
                }
            }
            let args = sides;
            KeyView {
                nominal: crate::ccl::nominal::DeclMap::from([(decl.clone(), args)]),
                ..Default::default()
            }
        }
        // A variable contributes its **polarity-correct** bounds only. Following
        // both here instead is what leaks out of this use's cone and into every
        // other use's arguments; the two root reads are what cover both
        // directions without ever mixing them at one variable. Neither
        // opposite-polarity read `compact_go` performs is mirrored here — the
        // undetermined position's collapse or the negative position's meet — because
        // the dual read already sees every bound either could reach, on whichever
        // root read follows that side.
        Type::Infer(state) => {
            // The walk reads this variable in its scope, so it carries only the entries acting
            // there, as compaction's `expand_variable` does.
            let in_scope = subst_acc.for_bound_walk(solver, &state.telescope);
            let subst_acc: &Subst = &in_scope;
            let visit_key = (state.uid, pol);
            let memo_key = (state.uid, pol, ctx.scope.enclosing().to_vec());
            let under = if subst_acc.is_id() {
                Subst::id()
            } else {
                ctx.consulted
                    .below(solver, state, pol)
                    .filter(|reads| !subst_acc.has_witnesses() || !reads.witnesses)
                    .map(|reads| subst_acc.restricted_to(&reads.names))
                    .unwrap_or_else(|| subst_acc.clone())
            };
            let context = (ctx.scope.enclosing().to_vec(), under);
            if ctx.walk.expanding(&visit_key) {
                if ctx.walk.entered_at(&visit_key) < ctx.chain_from {
                    // Reached again across a structural boundary: a recursive type. Truncated,
                    // and nothing above the variable is memoized.
                    ctx.walk.recursive_edge(&visit_key);
                    return KeyView::default();
                }
                // A cycle along one bound chain (`?a <: ?b` and `?b <: ?a` is ordinary)
                // reads the variable's key in its component's last round.
                #[cfg(debug_assertions)]
                debug_assert_eq!(
                    ctx.visiting_scopes.get(&visit_key).map(Vec::as_slice),
                    Some(ctx.scope.enclosing()),
                    "a cycle along one bound chain re-enters at different enclosing binders, \
                     so the guard is coarsening the key the memo distinguishes",
                );
                return ctx.walk.back_edge(&visit_key, &context).unwrap_or_default();
            }
            if let Some((_, k, index)) = ctx
                .memo
                .get(&memo_key)
                .and_then(|done| done.iter().find(|(at, _, _)| *at == context.1))
                && ctx.walk.reuse(*index)
            {
                return k.clone();
            }
            #[cfg(debug_assertions)]
            ctx.visiting_scopes
                .insert(visit_key, ctx.scope.enclosing().to_vec());
            #[cfg(test)]
            {
                ctx.visits += 1;
            }
            let bounds = {
                let b = state.bounds(solver);
                Rc::clone(if pol { b.lower() } else { b.upper() })
            };
            // A value read under no substitution is the union of its bounds' values, each
            // carried unchanged ([`ComponentWalk::exit`]).
            let uniform = context.1.is_id();
            let (acc, index, complete) = loop {
                ctx.walk.enter(visit_key, &context);
                let mut acc = KeyView::default();
                for b in bounds.iter() {
                    // A bound on an instance of this variable is the instance's, and the key
                    // reads it where compaction does: at the variable standing for the instance.
                    if !crate::ccl::infer::solver::compact::bound_is_own(
                        solver,
                        state,
                        b,
                        &mut ctx.own_content,
                    ) {
                        continue;
                    }
                    // Compose the edge's morphism before descending, as `compact_go`
                    // does: a bound reached transitively arrives with every edge's
                    // substitution composed.
                    let inner_acc = b.reading_subst(solver, &context.1);
                    // A bound that is not a variable is a structural boundary, behind which
                    // reaching a variable being expanded is a recursive type.
                    let chain_from = ctx.chain_from;
                    if !stands_for_a_variable(&b.ty) {
                        ctx.chain_from = ctx.walk.next_index();
                    }
                    acc.union(key_go(solver, &b.ty, pol, &inner_acc, ctx));
                    ctx.chain_from = chain_from;
                }
                match ctx.walk.exit(&acc, uniform) {
                    Exit::Done { index, memoizable } => break (acc, index, memoizable),
                    Exit::Rerun => {}
                    Exit::Unsettled { limit } => panic!(
                        "a specialization key's values round a cycle of bounds did not settle \
                         in {limit} rounds"
                    ),
                }
            };
            #[cfg(debug_assertions)]
            ctx.visiting_scopes.remove(&visit_key);
            if complete {
                let entries = ctx.memo.entry(memo_key).or_default();
                match entries.iter_mut().find(|(at, _, _)| *at == context.1) {
                    Some(stale) => *stale = (context.1, acc.clone(), index),
                    None => entries.push((context.1, acc.clone(), index)),
                }
            }
            acc
        }
    }
}

#[cfg(test)]
mod tests {
    // `ConstrainCache` keys on `(Type, Type)`; its interior mutability is
    // identity-by-`uid` and never inspected by `Hash`/`Eq`, so the lint's hazard
    // does not apply (see `constrain`'s module-level note).
    #![allow(clippy::mutable_key_type)]

    use std::rc::Rc;

    use super::*;
    use crate::ccl::infer::solver::{ConstrainCache, constrain_subtype, fresh_var};
    use crate::ccl::infer_var::Bound;
    use crate::ccl::{BaseType, Lit, TypedExpr};

    fn int() -> Type {
        Type::Base(BaseType::Int)
    }

    /// `{Int | __elem == n}` — a literal's singleton, the refinement every literal
    /// carries and therefore the one this key exists to see.
    fn singleton(n: i64) -> Type {
        crate::ccl::infer::lit_singleton(&Lit::int(n))
    }

    fn refined(marker: i64) -> Refinement {
        Refinement::born(crate::ccl::ty::HeldTerm::new(TypedExpr::lit(Lit::int(
            marker,
        ))))
    }

    #[test]
    fn a_lookup_keys_by_the_definition_of_its_index() {
        use crate::ccl::{
            HeldTerm, Name,
            ty::{FamilyApp, TypeLet},
        };
        let solver = &mut Solver::new();
        let lookup = |key| {
            Type::FamilyApp(FamilyApp::collection_lookup(
                HeldTerm::new(TypedExpr::var(Name::raw("g"))),
                HeldTerm::new(key),
            ))
        };
        let literal = |n| TypedExpr::lit(Lit::int(n)).with_ty(singleton(n));
        let local = |n| {
            Type::Let(Rc::new(TypeLet::new(
                Name::raw("key"),
                HeldTerm::new(literal(n)),
                lookup(TypedExpr::var(Name::raw("key")).with_ty(singleton(n))),
            )))
        };
        assert_eq!(
            spec_key(solver, &local(1)),
            spec_key(solver, &lookup(literal(1)))
        );
        assert_ne!(spec_key(solver, &local(1)), spec_key(solver, &local(2)));
    }

    #[test]
    fn a_barrier_keys_and_resolves_to_its_visible_refinements() {
        use crate::ccl::Name;
        use crate::ccl::infer::solver::{coalesce_compact, compact_type, test_helpers::dep_pred};

        let solver = &mut Solver::new();
        let visible = singleton(3);
        let hidden = Name::raw("snapshot");
        let lower = Type::refined_one(visible.clone(), Refinement::born(dep_pred("snapshot")));
        let barrier = Type::Infer(crate::ccl::infer_var::test_barrier(
            solver,
            Rc::from([hidden.clone()]),
            vec![Bound::conc(lower)],
            vec![],
        ));
        let graph = compact_type(solver, &barrier);
        assert_eq!(coalesce_compact(solver, &graph).unwrap(), visible);
        assert_eq!(spec_key(solver, &barrier), spec_key(solver, &visible));
        assert_ne!(spec_key(solver, &barrier), spec_key(solver, &singleton(4)));

        // A shared definition can read the snapshot through another definition.
        let alias = |name: &str, read: &str, body| {
            Type::Let(Rc::new(crate::ccl::ty::TypeLet::new(
                Name::raw(name),
                crate::ccl::HeldTerm::new(TypedExpr::var(Name::raw(read))),
                body,
            )))
        };
        let chained = Type::refined_one(visible.clone(), Refinement::born(dep_pred("second")));
        let chained = alias("first", "snapshot", alias("second", "first", chained));
        let shared = Type::Infer(crate::ccl::infer_var::test_barrier(
            solver,
            Rc::from([hidden.clone()]),
            vec![Bound::conc(chained)],
            vec![],
        ));
        let graph = compact_type(solver, &shared);
        assert_eq!(coalesce_compact(solver, &graph).unwrap(), visible);
        assert_eq!(spec_key(solver, &shared), spec_key(solver, &visible));

        // An outside renaming cannot make the barrier's private name visible.
        let under = Subst::rename(hidden, Name::raw("outside"));
        assert_eq!(
            key_go(solver, &barrier, true, &under, &mut fresh_ctx()),
            key_go(solver, &visible, true, &Subst::id(), &mut fresh_ctx())
        );
    }

    #[test]
    fn a_back_edge_under_a_renaming_reads_its_target_under_it() {
        use crate::ccl::{BinOpKind, CompareKind, Name};
        let solver = &mut Solver::new();
        let on = |name: &str| {
            let pred = TypedExpr::binop(
                TypedExpr::var(Name::elem()),
                BinOpKind::Compare(CompareKind::Equals),
                TypedExpr::var(Name::from(name)).with_ty(int()),
            );
            Type::refined_one(int(), Refinement::born(crate::ccl::ty::HeldTerm::new(pred)))
        };
        let a = fresh_var(solver, 0);
        let b = fresh_var(solver, 0);
        let (Type::Infer(av), Type::Infer(bv)) = (&a, &b) else {
            unreachable!()
        };
        av.bounds_mut(solver).lower_mut().push(Bound::conc(on("k")));
        let through = Bound::with_subst(solver, b.clone(), Subst::rename("k", "k2"));
        av.bounds_mut(solver).lower_mut().push(through);
        bv.bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(singleton(7)));
        bv.bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(a.clone()));
        let sigma = Subst::rename("k", "k2");
        let mut shared = fresh_ctx();
        key_go(solver, &a, true, &Subst::id(), &mut shared);
        let after = key_go(solver, &b, true, &sigma, &mut shared);
        let alone = key_go(solver, &b, true, &sigma, &mut fresh_ctx());
        assert_eq!(after, alone);
    }

    #[test]
    fn a_parameter_list_and_one_tuple_parameter_have_distinct_keys() {
        let parameters = Type::fun_of_params(
            vec![("a".into(), int()), ("b".into(), int())],
            int(),
            crate::ccl::FunKind::Compute,
        );
        let tuple = Type::fun(Type::tuple(vec![int(), int()]), int());
        let solver = &mut Solver::new();
        assert_ne!(spec_key(solver, &parameters), spec_key(solver, &tuple));
    }

    #[test]
    fn atoms_and_shapes_are_structural() {
        let solver = &mut Solver::new();
        assert_eq!(spec_key(solver, &int()), spec_key(solver, &int()));
        assert_ne!(
            spec_key(solver, &int()),
            spec_key(solver, &Type::Base(BaseType::String))
        );
        assert_eq!(
            spec_key(solver, &Type::Tuple(vec![int(), int()])),
            spec_key(solver, &Type::Tuple(vec![int(), int()]))
        );
        // Width matters: a key must not equate a 1-tuple with a 2-tuple, or a
        // narrowed domain would share a clone with an unnarrowed one.
        assert_ne!(
            spec_key(solver, &Type::Tuple(vec![int()])),
            spec_key(solver, &Type::Tuple(vec![int(), int()]))
        );
        // Nor a closed tuple with an open one listing the same positions: one fixes
        // the width the other leaves open.
        assert_ne!(
            spec_key(solver, &Type::Tuple(vec![int(), int()])),
            spec_key(solver, &Type::OpenTuple(vec![int(), int()]))
        );
    }

    #[test]
    fn refinements_participate_and_distinguish() {
        let solver = &mut Solver::new();
        assert_ne!(spec_key(solver, &int()), spec_key(solver, &singleton(1)));
        assert_ne!(
            spec_key(solver, &singleton(1)),
            spec_key(solver, &singleton(2))
        );
        assert_eq!(
            spec_key(solver, &singleton(1)),
            spec_key(solver, &singleton(1))
        );
    }

    #[test]
    fn refinement_sets_compare_order_insensitively() {
        let solver = &mut Solver::new();
        let a = Type::refined_one(Type::refined_one(int(), refined(1)), refined(2));
        let b = Type::refined_one(Type::refined_one(int(), refined(2)), refined(1));
        assert_eq!(spec_key(solver, &a), spec_key(solver, &b));
    }

    /// An under-determined position is one canonical value, not a fresh
    /// placeholder — two such uses must be able to share.
    #[test]
    fn under_determined_positions_are_canonical() {
        let solver = &mut Solver::new();
        assert_eq!(
            {
                let fresh = fresh_var(solver, 0);
                spec_key(solver, &fresh)
            },
            {
                let fresh = fresh_var(solver, 0);
                spec_key(solver, &fresh)
            }
        );
        assert_eq!(
            {
                let fresh = fresh_var(solver, 0);
                spec_key(solver, &fresh)
            },
            SpecKey::default()
        );
    }

    /// An argument's refinement reaches a domain variable as a **lower** bound, and
    /// a negative position meets it there (`src/ccl/design/type-inference.md`,
    /// "The collapse happens at the position"), so two calls differing only in that
    /// refinement resolve to different domains. The key must therefore keep them
    /// apart, which its dual read does — the *negative* root read follows the
    /// domain's lower bounds.
    #[test]
    fn lower_bound_refinement_is_visible_where_a_materialization_narrows() {
        let solver = &mut Solver::new();
        let mut keys = Vec::new();
        for n in [2, 5] {
            let dom = fresh_var(solver, 0);
            let mut cache = ConstrainCache::new();
            // The emit-time `arg <: domain` edge, for an argument carrying its
            // literal's singleton.
            constrain_subtype(solver, &singleton(n), &dom, &mut cache)
                .expect("arg flows into domain");
            // And the definition's demand, which settles the domain's shape.
            constrain_subtype(solver, &dom, &int(), &mut cache)
                .expect("domain meets the body's demand");
            keys.push(spec_key(solver, &Type::fun(dom, int())));
        }
        assert_ne!(
            keys[0], keys[1],
            "two calls whose only difference is an argument refinement on the \
             domain's lower bounds must not share a specialization"
        );
    }

    /// A cycle between two variables terminates, and the walk still collects what
    /// is reachable on the way rather than bailing out to the empty key. (`?a <:
    /// ?b` with `?b <: ?a` is the ordinary spurious cycle, not a recursive type.)
    #[test]
    fn mutually_constrained_vars_terminate() {
        let solver = &mut Solver::new();
        let a = fresh_var(solver, 0);
        let b = fresh_var(solver, 0);
        let mut cache = ConstrainCache::new();
        constrain_subtype(solver, &a, &b, &mut cache).expect("a <: b");
        constrain_subtype(solver, &b, &a, &mut cache).expect("b <: a");
        constrain_subtype(solver, &singleton(7), &a, &mut cache).expect("7 <: a");
        let k = spec_key(solver, &a);
        assert_ne!(k, SpecKey::default(), "the lower bound must be collected");
        assert_eq!(
            k,
            spec_key(solver, &a),
            "and the walk must be deterministic"
        );
        // The refinement is on `a`'s lower bounds, so it is the *positive* read that
        // carries it — the same asymmetry a domain position exploits in reverse.
        assert_eq!(k.positive, spec_key(solver, &singleton(7)).positive);
    }

    /// A key computed inside a cycle is final only once its component settles, so a later
    /// position that reaches the same variable from outside the cycle is served the
    /// complete view.
    ///
    /// The shape: `?a` and `?b` are mutually constrained and each carries a
    /// refinement of its own, so each one's *complete* view is both refinements.
    /// Reached from position 0, `?b` expands with `?a` already on the stack, and in the
    /// component's first round the back edge to `?a` reads nothing, so `?b` sees only its
    /// own `2`. Position 1 then asks for `?b` directly, where the answer is `{1, 2}`.
    /// Memoized from the first round, the `{2}` would be returned at position 1, and one
    /// type would have two different keys depending on where the walk met it.
    ///
    /// The cycle is built by **writing the bound lists directly** rather than
    /// through [`constrain_subtype`], and that is the point: `constrain_go` keeps
    /// the bound graph transitively closed, so a back-edge it recorded really does
    /// contribute nothing new and the guard never fires. This walk must not depend
    /// on that invariant — bounds also arrive carrying an edge substitution
    /// (`Bound::render_subst`), where the transitive copy and the direct one are not
    /// the same contribution.
    #[test]
    fn a_key_inside_a_cycle_is_memoized_once_its_component_settles() {
        let solver = &mut Solver::new();
        fn push_lower(solver: &mut Solver, var: &Type, ty: Type) {
            let Type::Infer(v) = var else {
                unreachable!("fresh_var yields Type::Infer");
            };
            v.bounds_mut(solver).lower_mut().push(Bound::conc(ty));
        }
        let a = fresh_var(solver, 0);
        let b = fresh_var(solver, 0);
        push_lower(solver, &a, singleton(1));
        push_lower(solver, &a, b.clone());
        push_lower(solver, &b, singleton(2));
        push_lower(solver, &b, a.clone());

        // Both variables reach both refinements, so both positions see both — no
        // matter which one the walk expands first.
        let both = spec_key(solver, &Type::Tuple(vec![a.clone(), b.clone()]));
        let (pos0, pos1) = (
            &both.positive.rec[&FieldKey::Index(0)],
            &both.positive.rec[&FieldKey::Index(1)],
        );
        assert_eq!(
            pos0, pos1,
            "the second position was served a view truncated while computing the \
             first: {pos0} vs {pos1}"
        );
        assert_eq!(
            pos0.refinements.len(),
            2,
            "both refinements, at both positions: {pos0}"
        );

        // And the whole key is independent of the order the walk meets them.
        assert_eq!(both, spec_key(solver, &Type::Tuple(vec![b, a])));
    }

    /// A variable reached along many paths under substitutions that act on nothing below
    /// it is expanded once: the memo keys on the part of the substitution the walk below
    /// could read, which here is the identity. Without that, a chain of variables each
    /// reaching the next along two bounds is expanded once per path, `2ⁿ` times.
    #[test]
    fn a_variable_reached_under_inert_substitutions_is_expanded_once() {
        let solver = &mut Solver::new();
        let depth = 16;
        let mut var = fresh_var(solver, 0);
        let Type::Infer(bottom) = &var else {
            unreachable!("fresh_var yields Type::Infer");
        };
        bottom
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(singleton(1)));
        for level in 0..depth {
            let above = fresh_var(solver, 0);
            let Type::Infer(v) = &above else {
                unreachable!("fresh_var yields Type::Infer");
            };
            for side in 0..2 {
                let inert = Subst::discharge(
                    format!("unread_{level}_{side}"),
                    TypedExpr::lit(Lit::int(0)).with_ty(int()),
                );
                let bound = Bound::with_subst(solver, var.clone(), inert);
                v.bounds_mut(solver).lower_mut().push(bound);
            }
            var = above;
        }
        let mut ctx = fresh_ctx();
        let view = key_go(solver, &var, true, &Subst::id(), &mut ctx);
        assert_eq!(
            view,
            key_go(solver, &singleton(1), true, &Subst::id(), &mut fresh_ctx())
        );
        assert!(
            ctx.visits <= depth + 1,
            "{} variables expanded for a chain of {}",
            ctx.visits,
            depth + 1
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
        let collection = crate::ccl::ty::HeldTerm::new(TypedExpr::var("xs"));
        let edge = Subst::kind_elim(&kind, &collection);
        let (root, nodes) =
            super::super::test_helpers::diamond_bound_graph(solver, 16, int(), &edge);
        let mut ctx = fresh_ctx();
        let result = key_go(solver, &root, true, &Subst::id(), &mut ctx);
        assert_eq!(
            result,
            key_go(solver, &int(), true, &Subst::id(), &mut fresh_ctx())
        );
        assert!(
            ctx.visits <= nodes,
            "{} expansions for {nodes} variables",
            ctx.visits
        );
    }

    #[test]
    fn equal_witness_operations_share_a_key_read() {
        use crate::ccl::ty::{FunKindVar, HeldTerm, TypeKind};

        let solver = &mut Solver::new();
        let kind = FunKindVar::fresh(solver, 0, &crate::ccl::infer_var::Telescope::empty());
        let collection = HeldTerm::new(TypedExpr::var("xs"));
        let edge = Subst::kind_elim(&kind, &collection);
        let leaf = Type::sum_over(
            TypeKind::Enumerated(vec![Type::UIntRange(3)]),
            crate::ccl::FunBinder::None,
            int(),
        );
        let (root, nodes) =
            super::super::test_helpers::diamond_bound_graph(solver, 8, leaf.clone(), &edge);
        let mut ctx = fresh_ctx();
        assert_eq!(
            key_go(solver, &root, true, &Subst::id(), &mut ctx),
            key_go(solver, &leaf, true, &edge, &mut fresh_ctx())
        );
        assert_eq!(ctx.visits, nodes);
    }

    /// A cycle of variables reached along many paths is expanded at most twice per variable,
    /// once in each round of its component: two variables per level, each bounded below by both
    /// variables of the level below and of the level above, reached along `2ⁿ` paths.
    #[test]
    fn a_cycle_reached_along_many_paths_is_expanded_at_most_twice_per_variable() {
        let solver = &mut Solver::new();
        let depth = 16;
        let levels: Vec<[Type; 2]> = (0..depth)
            .map(|_| [fresh_var(solver, 0), fresh_var(solver, 0)])
            .collect();
        let push_lower = |solver: &mut Solver, var: &Type, ty: &Type| {
            let Type::Infer(v) = var else {
                unreachable!("fresh_var yields Type::Infer");
            };
            v.bounds_mut(solver)
                .lower_mut()
                .push(Bound::conc(ty.clone()));
        };
        push_lower(solver, &levels[depth - 1][0], &singleton(1));
        for pair in levels.windows(2) {
            for above in &pair[0] {
                for below in &pair[1] {
                    push_lower(solver, above, below);
                    push_lower(solver, below, above);
                }
            }
        }
        let mut ctx = fresh_ctx();
        let one = key_go(solver, &singleton(1), true, &Subst::id(), &mut fresh_ctx());
        assert_eq!(
            key_go(solver, &levels[0][0], true, &Subst::id(), &mut ctx),
            one
        );
        for var in levels.iter().flatten() {
            assert_eq!(key_go(solver, var, true, &Subst::id(), &mut ctx), one);
        }
        assert!(
            ctx.visits <= 4 * depth,
            "{} variables expanded for a cycle of {}",
            ctx.visits,
            2 * depth
        );
    }

    /// [`KeyView::union`]'s structural merges: two bounds contributing *different*
    /// shapes at one position must merge positionwise rather than one winning.
    ///
    /// Only the variable arm ever calls `union` with two non-empty views, so these
    /// merges are unreachable except through a variable carrying several bounds —
    /// which is exactly the ordinary case for a use whose argument and whose
    /// definition-side demand both say something.
    #[test]
    fn several_bounds_at_one_position_merge_positionwise() {
        let solver = &mut Solver::new();
        // `?v` bounded below by two function types that differ only in their
        // codomain: the merged view must carry both codomain atoms, not the first.
        let v = fresh_var(solver, 0);
        let mut cache = ConstrainCache::new();
        for cod in [int(), Type::Base(BaseType::String)] {
            let f = Type::fun(singleton(1), cod);
            constrain_subtype(solver, &f, &v, &mut cache).expect("bound flows into v");
        }
        let k = spec_key(solver, &v);
        let (dom, cod) = k
            .positive
            .fun
            .values()
            .next()
            .expect("both bounds are functions, so the merged view has a function shape");
        assert_eq!(
            cod.atoms.len(),
            2,
            "a conflict at one position is recorded, not resolved: {cod}"
        );
        assert_eq!(
            dom.refinements.len(),
            1,
            "the shared domain refinement is deduplicated, not doubled: {dom}"
        );
    }

    /// A function's **kind** is part of its identity for the same reason a history's
    /// flavour is: `𝐷 ⇒ 𝑉` and `𝐷 ⤇ 𝑉` are one shape and compile to different code —
    /// a specialization pinned at `⤇` iterates a domain a `⇒` use does not supply — so
    /// a clone keyed on one must not serve a use of the other.
    ///
    /// The kind reaches the key through `KindPin::of`, so a concrete function keys by
    /// what it *is*. An unresolved `FunKind::Var` resolves from its bounds like any
    /// other position, which is what keeps two uses of one generic binding sharing a
    /// clone instead of splitting on a per-instantiation variable identity.
    #[test]
    fn fun_kind_is_part_of_the_key() {
        let solver = &mut Solver::new();
        assert_ne!(
            spec_key(solver, &Type::fun(int(), int())),
            spec_key(solver, &Type::data_fun(int(), int())),
            "a compute function and a collection of the same shape must not share a clone"
        );
        // An *unresolved* kind does not split: both uses read the same unpinned var,
        // which keys as the `Compute` default rather than as its own point.
        let unresolved = |solver: &mut Solver| Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: crate::ccl::ty::FunKind::fresh_var(
                solver,
                0,
                &crate::ccl::infer_var::Telescope::empty(),
            ),
            domain: Box::new(int()),
            codomain: Box::new(int()),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        let (first, second) = (unresolved(solver), unresolved(solver));
        assert_eq!(
            spec_key(solver, &first),
            spec_key(solver, &second),
            "two fresh kind vars are the same unresolved answer, not two identities"
        );
        let third = unresolved(solver);
        assert_eq!(
            spec_key(solver, &third),
            spec_key(solver, &Type::fun(int(), int())),
            "an unpinned kind is the compute-function default, so it shares a clone with \
             a concrete compute function rather than splitting off its own"
        );
        // And the merge keeps two concrete kinds apart rather than one shadowing the
        // other — what keying `fun` by `KindPin` buys, and why it needs `Ord`.
        let mut merged = key_go(
            solver,
            &Type::fun(int(), int()),
            true,
            &Subst::id(),
            &mut fresh_ctx(),
        );
        merged.union(key_go(
            solver,
            &Type::data_fun(int(), int()),
            true,
            &Subst::id(),
            &mut fresh_ctx(),
        ));
        assert_eq!(
            merged.fun.len(),
            2,
            "a compute and a data function at one position are distinct contributions: {merged}"
        );
    }

    /// A history's flavour is part of its identity: a `Mut(Int, Txn)` mutable variable and
    /// a `Feed(Int, Txn)` channel are the same `domain ⤇ value` shape and must not
    /// key alike, or a clone pinned to one would serve a use of the other.
    #[test]
    fn history_kind_is_part_of_the_key() {
        let solver = &mut Solver::new();
        let history =
            |history_kind| Type::history(Type::default_txn_for_tests(), int(), history_kind);
        assert_ne!(
            spec_key(solver, &history(HistoryKind::Overwrite)),
            spec_key(solver, &history(HistoryKind::Append))
        );
        // And the merge keeps them apart rather than one shadowing the other —
        // which is what the `history` map being keyed by kind buys, and why
        // `HistoryKind` needs `Ord`. Driven through `union` directly: `constrain`
        // reads an `Overwrite` place type *through* to its value type, so the two kinds
        // never reach one variable's bound list by way of a subtyping edge.
        let mut merged = key_go(
            solver,
            &history(HistoryKind::Overwrite),
            true,
            &Subst::id(),
            &mut fresh_ctx(),
        );
        merged.union(key_go(
            solver,
            &history(HistoryKind::Append),
            true,
            &Subst::id(),
            &mut fresh_ctx(),
        ));
        assert_eq!(
            merged.history.len(),
            2,
            "an Overwrite and an Append at one position are distinct contributions: {merged}"
        );
    }

    fn fresh_ctx() -> KeyCtx {
        KeyCtx {
            walk: ComponentWalk::new(COMPONENT_ROUNDS),
            #[cfg(debug_assertions)]
            visiting_scopes: HashMap::new(),
            visiting_barriers: HashMap::new(),
            memo: HashMap::new(),
            consulted: ConsultedNames::new(),
            chain_from: 0,
            scope: RefinementScope::default(),
            own_content: Default::default(),
            visits: 0,
        }
    }

    /// `?top :> ?v‹x ↦ 1›, ?v‹x ↦ 2›`, with `?v :> 𝐵` for a barrier `𝐵` whose lower
    /// `{Int | __elem == x} ⇒ Int` names `x` at a negative position. The walk reaches `?v`
    /// twice and reuses its key only where the second substitution acts on none of the names
    /// below it: those include the barrier's lowers, which the walk reads. Read past the
    /// barrier, the second reach would take the first's key, and `?top` would key as though
    /// both were `x ↦ 1`.
    #[test]
    fn a_memoized_variable_s_names_include_its_barrier_s_lowers() {
        use crate::ccl::Refinement;
        use crate::ccl::infer::solver::test_helpers::dep_pred;
        let solver = &mut Solver::new();
        // The barrier stands under `x`, which its lower bound names.
        let barrier = crate::ccl::InferVar::barrier(
            solver,
            0,
            &crate::ccl::infer_var::Telescope::empty().extended(crate::ccl::Name::raw("x")),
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
            &crate::ccl::infer_var::Telescope::empty().extended(crate::ccl::Name::raw("x")),
        ));
        constrain_subtype(solver, &b, &v, &mut cache).expect("the barrier flows into ?v");
        let mut above = |xs: &[i64]| {
            let top = fresh_var(solver, 0);
            let Type::Infer(state) = &top else {
                unreachable!()
            };
            for &x in xs {
                let at = Subst::discharge("x", TypedExpr::lit(Lit::int(x)).with_ty(int()));
                let bound = Bound::with_subst(solver, v.clone(), at);
                state.bounds_mut(solver).lower_mut().push(bound);
            }
            spec_key(solver, &top)
        };
        assert_ne!(above(&[1, 2]), above(&[1]));
        assert_eq!(above(&[1, 2]), above(&[2, 1]));
    }

    /// A barrier variable whose lower bound `Int ⇒ 𝐵` reaches `𝐵` again keys without
    /// recursing forever, as `compact_go` compacts it: the back-edge is cut.
    #[test]
    fn a_barrier_reaching_itself_through_its_lower_keys() {
        let solver = &mut Solver::new();
        let barrier =
            crate::ccl::infer_var::test_barrier(solver, Rc::from([]), Vec::new(), Vec::new());
        let b = Type::Infer(Rc::clone(&barrier));
        let lower = Type::fun(int(), b.clone());
        constrain_subtype(solver, &lower, &b, &mut ConstrainCache::new())
            .expect("the lower flows in");
        let _ = spec_key(solver, &b);
    }
}

#[cfg(test)]
mod refinement_closing_tests {
    use super::*;
    use crate::ccl::infer::solver::test_helpers::dep_pred;
    use crate::ccl::infer::solver::{ConstrainCache, constrain_subtype};
    use crate::ccl::ty::FunKind;
    use crate::ccl::{Name, Refinement};

    fn dep_fun(binder: &str) -> Type {
        Type::Fun {
            binder: crate::ccl::FunBinder::Whole(Name::raw(binder)),
            fun_kind: FunKind::Data(None),
            domain: Box::new(Type::UIntRange(3)),
            codomain: Box::new(Type::refined_one(
                Type::Base(crate::ccl::BaseType::Int),
                Refinement::born(dep_pred(binder)),
            )),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        }
    }

    /// **Acceptance: α-variant dependent instantiation types share a
    /// specialization.** The key's refinements land closed, so the binder spelling
    /// never reaches the key and two α-variant uses key together — where a
    /// name-spelled key split them into per-spelling clones.
    #[test]
    fn spec_key_shares_alpha_variant_dependent_types() {
        let solver = &mut Solver::new();
        let fx = dep_fun("x");
        let fy = dep_fun("y");
        // The relation reconciles the α-variants both ways…
        let mut c = ConstrainCache::new();
        assert!(constrain_subtype(solver, &fx, &fy, &mut c).is_ok());
        let mut c = ConstrainCache::new();
        assert!(constrain_subtype(solver, &fy, &fx, &mut c).is_ok());
        // …and the specialization key agrees.
        assert_eq!(
            spec_key(solver, &fx),
            spec_key(solver, &fy),
            "α-variant dependent instantiation types must share a specialization"
        );
    }

    /// **Acceptance: the key keeps distinct enclosing binders distinct.** The
    /// key does not carry the binder name (see [`SpecKey::fun`]); what records
    /// which binder a refinement referenced is the closed index itself, and a
    /// collapse here is an *under*-split — two uses sharing a specialization
    /// whose interior was resolved against the other's argument.
    #[test]
    fn spec_key_keeps_distinct_binders_distinct() {
        let solver = &mut Solver::new();
        let nested = |referenced: &str| Type::Fun {
            binder: crate::ccl::FunBinder::Whole(Name::raw("x")),
            fun_kind: FunKind::Data(None),
            domain: Box::new(Type::UIntRange(3)),
            codomain: Box::new(Type::Fun {
                binder: crate::ccl::FunBinder::Whole(Name::raw("y")),
                fun_kind: FunKind::Data(None),
                domain: Box::new(Type::UIntRange(4)),
                codomain: Box::new(Type::refined_one(
                    Type::Base(crate::ccl::BaseType::Int),
                    Refinement::born(dep_pred(referenced)),
                )),
                capabilities: crate::ccl::capabilities::Capabilities::none(),
            }),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        assert_ne!(
            spec_key(solver, &nested("y")),
            spec_key(solver, &nested("x")),
            "the key must not conflate the inner and outer Pi binders"
        );
        // A free name that binds to no enclosing function stays a name and stays
        // distinct from every index: distinct enclosing binders outside the
        // walked type key apart too.
        let free = Type::refined_one(
            Type::Base(crate::ccl::BaseType::Int),
            Refinement::born(dep_pred("outer")),
        );
        let bound = {
            let Type::Fun { codomain, .. } = dep_fun("x") else {
                unreachable!()
            };
            *codomain
        };
        assert_ne!(spec_key(solver, &free), spec_key(solver, &bound));
    }
}
