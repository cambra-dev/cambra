//! The derivative of a view's term under one entry write of one source cell, on the typed tree
//! after inlining.
//!
//! [`Derive::derive`] is one recursive walk over `TypedExprNode`. A node's change is computed
//! from its children's changes, so a chain of operators composes by recursion. A builtin or an
//! aggregate takes the row of its class ([`builtin_class`], [`aggregate_class`]); a node with no
//! rule for its children's changes yields [`Delta::Recompute`], which names the node and its
//! read. The cost judgement ([`cost`]) folds over the change: a recompute costs `∞`, and the
//! selection refuses the view at the recompute's node.
//!
//! | Node | Child's change | Change |
//! |---|---|---|
//! | `let 𝑥 ^= 𝑐`, the written cell | | the write's entry change |
//! | `𝑥 ▷ unbox`, `𝑥 ▷ box` (linear) | any | the child's |
//! | `λ 𝑟 : σ₁(𝑥) → 𝑏`, a data lambda, possibly cast onto `{σ₁(𝑥) \| 𝑝}` | an entry change of `𝑥` | the entry change of `𝑏` at the written position |
//! | `λ 𝑟 : 𝐾 → 𝑏` over keys, whose body reads the changed collection only in groups refined by `𝑘(𝑥) == 𝑟` | an entry change | the body's change at the position `𝑘` gives at the written entry, present where the group count is positive |
//! | `Sum(𝑥)` (aggregate over `(Int, +)`) | an entry change | `+ (new − old)` |
//! | `𝑎 + 𝑏`, `𝑎 - 𝑏` (linear) | additive | additive |
//! | `𝑎 * 𝑏` (bilinear) | one side additive | additive |
//! | any node | every child nil | nil |
//! | any node | otherwise | recompute, refused at the node |
//!
//! The rules are those of `src/ccl/design/incremental.md`, "The derivative", restricted as
//! `src/ccl/design/incremental.md`, "Where it departs" lists.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::ccl::nominal::NominalDecl;
use crate::ccl::ops::{ArithmeticKind, BinOpKind, CompareKind};
use crate::ccl::provenance::NodeId;
use crate::ccl::{
    AggregateKind, Builtin, Duplicate, Expr, Ids, Name, Type, TypedBinding, TypedExprNode, typed,
};

/// One side of an entry change: what the position holds before the write, or after it. Each term
/// is an atom of the derivative's [`Bindings`], except inside an [`Each`], whose sides read the
/// position each iteration binds.
pub(super) enum Side {
    /// No entry.
    Absent,
    /// The entry `value` where the `Bool` `guard` holds, and no entry where it fails.
    Present { guard: Box<Expr>, value: Box<Expr> },
    /// An `Option` of the entry.
    Maybe(Box<Expr>),
}

impl Side {
    pub(super) fn maybe(option: Expr) -> Self {
        Side::Maybe(Box::new(option))
    }

    pub(super) fn present(guard: Expr, value: Expr) -> Self {
        Side::Present {
            guard: Box::new(guard),
            value: Box::new(value),
        }
    }

    pub(super) fn duplicate(&self) -> Side {
        match self {
            Side::Absent => Side::Absent,
            Side::Present { guard, value } => Side::present(copy(guard), copy(value)),
            Side::Maybe(o) => Side::Maybe(Box::new(copy(o))),
        }
    }

    /// The side as an `Option` of a `ty`, where `known` decides which guards hold.
    pub(super) fn option(
        &self,
        ty: &Type,
        known: &dyn Fn(&Expr) -> bool,
        option: &Rc<NominalDecl>,
    ) -> Expr {
        match self {
            Side::Absent => typed::none(ty.clone(), option),
            Side::Present { guard, value } if known(guard) => typed::some(copy(value), option),
            Side::Present { guard, value } => typed::if_else(
                copy(guard),
                typed::some(copy(value), option),
                typed::none(ty.clone(), option),
            ),
            Side::Maybe(o) => copy(o),
        }
    }

    /// The side's `Int` value, `0` where it holds no entry.
    pub(super) fn or_zero(&self, known: &dyn Fn(&Expr) -> bool, option: &Rc<NominalDecl>) -> Expr {
        match self {
            Side::Absent => typed::int(0),
            Side::Present { guard, value } if known(guard) => copy(value),
            Side::Present { guard, value } => {
                typed::if_else(copy(guard), copy(value), typed::int(0))
            }
            Side::Maybe(o) => payload_or_zero(copy(o), option),
        }
    }
}

/// The entry change `⟨old ↦ new⟩` of a collection at the position `key`, whose entries are
/// values of `value_ty`.
pub(super) struct EntryChange {
    pub key: Expr,
    pub value_ty: Type,
    pub old: Side,
    pub new: Side,
}

/// How a value changes under the write. The structure is fixed by the value's type
/// (`src/ccl/design/incremental.md`, "The structure for each type former"): a collection by
/// entries, an `Int` additively.
#[expect(
    clippy::large_enum_variant,
    reason = "a `Delta` is one node's walk result, moved a few times and never stored in bulk"
)]
pub(super) enum Delta {
    /// The value is the same after the write.
    Nil,
    /// A collection changes at one position.
    Entry(Box<EntryChange>),
    /// A change at every position within a changed outer entry.
    Expand(Box<EntryChange>, Box<Expr>, Box<Expr>),
    /// An `Int` changes by the term's value.
    Add(Expr),
    /// A collection changes inside the value at no more than one position.
    At(Box<At>),
    /// An aggregate whose `post` reads its members: the change of the members' values, which
    /// the aggregate's state keeps by position.
    Aggregate(Box<AggregateChange>),
    /// A collection changes at each position of an index group: the lookup row of
    /// `src/ccl/design/incremental.md`, "Support".
    Each(Box<Each>),
    /// No rule applies, so the node would be computed again over stored state.
    Recompute(Recompute),
}

/// The change of a collection inside the value at `position`, an atom, where `guard` holds; the
/// write touches no position where it fails. The change is in the value there rather than a
/// replacement of it: a group's members, or an aggregate over them.
pub(super) struct At {
    pub position: Expr,
    pub guard: Expr,
    /// The change of the value at the position.
    pub inner: Delta,
    /// Whether the position holds an entry after the write.
    pub after: Expr,
}

/// The change of an aggregate `Agg(𝑥)` whose `post` reads its members' values rather than an
/// accumulator in a group (`Max`, `Min`): `members` is the entry change of the values `𝑥` holds
/// at the written position, which the aggregate's state follows.
pub(super) struct AggregateChange {
    pub kind: Reduction,
    pub members: EntryChange,
}

/// The fold read back from a member map. A tuple of folds shares the positions of its
/// members and folds each column by its own operation.
#[derive(Clone)]
pub(super) enum Reduction {
    One(AggregateKind),
    Tuple(Vec<AggregateKind>),
}

/// The change of a collection at every position an index group holds. `position` is free in
/// `entry`, whose sides are `Option` terms that state the change there; `group` is an `Option` of
/// the group, a map from the positions to `1`, none where the index holds no position for the
/// written key.
pub(super) struct Each {
    pub position: Name,
    pub position_ty: Type,
    pub group: Expr,
    pub entry: EntryChange,
}

/// An inverse index `𝐼[𝑐, 𝑘]` (`src/ccl/design/incremental.md`, "Indexes"): for each value of the
/// key `𝑘`, the positions of the source cell `𝑐` whose entry has it, each mapped to `1`. It is
/// state attached to the lookup it serves, kept in a hidden cell that every write of `𝑐`
/// maintains.
pub(super) struct Index {
    pub hidden: Name,
    pub history: Type,
    /// The cell whose positions are indexed.
    pub source: Name,
    /// The binder of the read of `source` that the key reads, which every index of `source`
    /// shares ([`Shared::over`]).
    pub over: Name,
    /// The key, a term over the position `__elem` that reads `over` at it.
    pub key: Expr,
}

impl Index {
    /// The index as a view of its source: `let 𝑥 ^= 𝑐 in groupby(𝑥, 𝑘, λ _ → 1)`, each group
    /// made a value by `collapse` and the groups boxed at `ty`. With each group boxed it is the
    /// index itself, and with each group summed it is the count of each key's positions.
    pub(super) fn definition(
        &self,
        source_history: &Type,
        collapse: impl FnOnce(Expr) -> Expr,
        ty: &Type,
    ) -> Expr {
        let over = typed::var(&self.over, source_history.read_value_type().clone());
        let groups = typed::groupby(&over, &copy(&self.key), |_| typed::int(1), collapse);
        typed::read_root_cell(
            &self.over,
            &self.source,
            source_history,
            typed::boxed(groups, ty.clone()),
        )
    }
}

/// What every derivation of one view shares: the source cells' history types, and the indexes
/// its lookups registered.
pub(super) struct Shared {
    pub view: smol_str::SmolStr,
    pub histories: HashMap<Name, Type>,
    pub indexes: RefCell<Vec<Index>>,
    /// For each source cell, the binder its indexes read it under.
    pub overs: RefCell<HashMap<Name, Name>>,
    /// The counts of image values that image memberships registered.
    pub counts: RefCell<Vec<Count>>,
}

/// The count of an image membership (`src/ccl/design/incremental.md`, "Counts"): for each value
/// of an image, the number of positions it holds, the group completion of `Drain`. The count of
/// an image inside a group is keyed by the group's key and the value together.
pub(super) struct Count {
    pub hidden: Name,
    pub history: Type,
    /// The count as a view of the sources: `groupby_values(𝑖, 𝑖(__elem), λ _ → 1, sum)` for the
    /// image `𝑖`, under the `let`s it reads.
    pub definition: Expr,
}

impl Shared {
    /// The binder every index of `source` reads it under, so that one key over two reads of
    /// `source` states one index.
    pub(super) fn over(&self, source: &Name) -> Name {
        self.overs
            .borrow_mut()
            .entry(source.clone())
            .or_insert_with(|| Name::fresh(format!("__view_over_{}", source.base())))
            .clone()
    }

    /// `key`, a lookup's key at `position` of the collection `src` binds a read of the cell
    /// `source` to, as an index states it: over the position `__elem` and [`Self::over`]. A
    /// filter or a group of the source read at the position is the source's entry there, so the
    /// index may hold more positions than the lookup reaches, never fewer. `None` where the key
    /// reads another name the part binds; `outside` holds the names bound outside the part.
    pub(super) fn index_key(
        &self,
        key: &Expr,
        position: &TypedBinding,
        src: &Name,
        source: &Name,
        outside: &HashSet<Name>,
    ) -> Option<Expr> {
        let elem = Name::elem();
        let over = self.over(source);
        let value_ty = self.histories.get(source)?.read_value_type().clone();
        // The position first: its type reads `src`, which the second step renames.
        let mut key = copy(key);
        if position.name != elem {
            let env = HashMap::from([(
                position.name.clone(),
                typed::var(&elem, position.ty.clone()),
            )]);
            key = crate::ccl::subst::Subst::discharge_env_in_place(key, &env, Ids::Fresh);
        }
        let env = HashMap::from([(src.clone(), typed::var(&over, value_ty))]);
        let key = crate::ccl::subst::Subst::discharge_env_in_place(key, &env, Ids::Fresh);
        let key = through_casts(beta(key));
        // The index includes positions a filter excludes. Only the read at the indexed
        // position is known present, so check the key on that entry before moving it.
        let entry_ty = self.histories[source]
            .read_value_type()
            .peel_refinements()
            .codomain()?;
        let entry = typed::var(&Name::fresh("__view_entry"), entry_ty);
        let at = typed::var(&elem, position.ty.clone());
        if !is_total(&beta(replace_position(
            key.duplicate(),
            &[(over.clone(), entry)],
            &elem,
            &at,
        ))) {
            return None;
        }
        crate::ccl::ccl_utils::free_names_in_value(&key)
            .iter()
            .all(|n| *n == elem || *n == over || outside.contains(n))
            .then_some(key)
    }

    /// The hidden cell and history type of the index of the positions of `source` by `key`, a
    /// key [`Self::index_key`] states, registered on first use.
    pub(super) fn index(&self, source: &Name, key: &Expr, position_ty: &Type) -> (Name, Type) {
        let mut indexes = self.indexes.borrow_mut();
        if let Some(i) = indexes
            .iter()
            .find(|i| &i.source == source && crate::ccl::ty::eq_term_modulo_ty_slots(&i.key, key))
        {
            return (i.hidden.clone(), i.history.clone());
        }
        let Some((domain, _, _)) = self.histories[source].history_parts() else {
            unreachable!("a cell's binder is a history")
        };
        let int = Type::Base(crate::ccl::BaseType::Int);
        let history = Type::mutable(
            domain.clone(),
            Type::map_of(
                key.ty.peel_refinements().clone(),
                Type::map_of(position_ty.clone(), int),
            ),
        );
        // Named by the source, and numbered after the first of a source: the commit store keys
        // a hidden cell by its name.
        let of_source = indexes.iter().filter(|i| &i.source == source).count();
        let hidden = Name::fresh(match of_source {
            0 => format!("{}'index_{}", self.view, source.base()),
            n => format!("{}'index_{}{n}", self.view, source.base()),
        });
        indexes.push(Index {
            hidden: hidden.clone(),
            history: history.clone(),
            source: source.clone(),
            over: self.over(source),
            key: key.duplicate(),
        });
        (hidden, history)
    }

    /// The hidden cell and history type of the count `definition`, a map from the counted key
    /// of type `key_ty` to `Int` maintained under writes of `cell`, registered on first use.
    /// `build` makes the definition at the count's map type.
    pub(super) fn count(
        &self,
        build: impl Fn(&Type) -> Expr,
        key_ty: &Type,
        cell: &Name,
    ) -> (Name, Type) {
        let int = Type::Base(crate::ccl::BaseType::Int);
        // Two definitions compare with their types left out, so any map type serves.
        let definition = build(&Type::map_of(key_ty.clone(), int.clone()));
        let mut counts = self.counts.borrow_mut();
        if let Some(c) = counts
            .iter()
            .find(|c| crate::ccl::ty::eq_term_modulo_ty_slots(&c.definition, &definition))
        {
            return (c.hidden.clone(), c.history.clone());
        }
        let Some((domain, _, _)) = self.histories[cell].history_parts() else {
            unreachable!("a cell's binder is a history")
        };
        let history = Type::mutable(domain.clone(), Type::map_of(key_ty.clone(), int));
        let hidden = Name::fresh(match counts.len() {
            0 => format!("{}'distinct", self.view),
            n => format!("{}'distinct{n}", self.view),
        });
        counts.push(Count {
            hidden: hidden.clone(),
            history: history.clone(),
            definition: build(history.read_value_type()),
        });
        (hidden, history)
    }

    /// The key type of the source cell `source`, a map.
    pub(super) fn position_ty(&self, source: &Name) -> Option<Type> {
        self.histories
            .get(source)?
            .read_value_type()
            .peel_refinements()
            .sum()
            .and_then(|w| match w.first()?.type_kind() {
                crate::ccl::TypeKind::LosslessSubtypesOf(k) => Some(*k),
                _ => None,
            })
    }
}

#[cfg(test)]
thread_local! {
    /// Whether this thread's compilations maintain a part by re-entry ([`reentry_allowed`]).
    static REENTRY: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Whether a part that a write reaches through lookups is maintained by re-entry: a loop in the
/// writing transaction over the positions an index group holds.
/// The grouped maximum in `reentered_harness` can exceed 16 GB. Selection refuses the part
/// at its lookups except in tests that lift the refusal (`lift_reentry_gate`).
pub(crate) fn reentry_allowed() -> bool {
    #[cfg(test)]
    {
        REENTRY.with(std::cell::Cell::get)
    }
    #[cfg(not(test))]
    {
        false
    }
}

/// While held, this thread's compilations maintain parts by re-entry.
#[cfg(test)]
pub(crate) struct LiftedReentryGate(());

#[cfg(test)]
impl Drop for LiftedReentryGate {
    fn drop(&mut self) {
        REENTRY.with(|r| r.set(false));
    }
}

/// Lift the refusal of re-entry on this thread until the guard drops.
#[cfg(test)]
pub(crate) fn lift_reentry_gate() -> LiftedReentryGate {
    REENTRY.with(|r| r.set(true));
    LiftedReentryGate(())
}

/// A node the derivative would compute again over stored state: the subterm, what it computes,
/// and the read that makes its cost `∞`.
#[derive(Clone, Debug)]
pub(super) struct Recompute {
    pub at: NodeId,
    /// The construct the node computes, as a refusal names it.
    pub what: String,
    /// The read the node makes at each write; `None` where no hidden cell can hold the node's
    /// state, whatever it reads.
    pub reads: Option<Reads>,
}

/// A read pattern of a derivative term beyond the entries the write touches.
#[derive(Clone, Debug)]
pub(super) enum Reads {
    /// Every entry of the cell: a scan, cost `∞`.
    Every(Name),
    /// Every position an index on a lookup of the cell holds for the written key, each changed in
    /// turn: cost `fan` of the index, but the maintenance needs a loop over the index group,
    /// which requires re-entry ([`reentry_allowed`]).
    IndexGroup(Name),
}

impl Recompute {
    /// The refusal's text, after the view's name.
    pub(super) fn message(&self) -> String {
        match &self.reads {
            None => self.what.clone(),
            Some(Reads::Every(cell)) => format!(
                "computes {}, again from every entry of `{}` at each write",
                self.what,
                cell.base()
            ),
            Some(Reads::IndexGroup(cell)) => format!(
                "computes {}, at every position an index on a lookup of `{}` holds for the written \
                 key, which needs a loop over an index group. This maintenance is disabled because \
                 some views require too much memory",
                self.what,
                cell.base()
            ),
        }
    }
}

/// The node a refusal at `e` names: the collection an aggregate or a `box` takes, where `e` is
/// one, through the `let`s around it. Each is the body of a library function (`sum`, `max`,
/// `box`) inlined at the call, so its own node lies in the library, and the collection it takes
/// is the program's.
pub(super) fn anchor(e: &Expr) -> NodeId {
    match &e.node {
        TypedExprNode::Aggregate { input, .. } => anchor(input),
        // The `let`s an inlined body binds its argument and result with.
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => match &body.node {
            TypedExprNode::Var(name) if name == &binding.name => anchor(bound_expr),
            _ => anchor(body),
        },
        TypedExprNode::Apply { function, argument }
            if matches!(
                function.node,
                TypedExprNode::Builtin(Builtin::Box | Builtin::Unbox)
            ) =>
        {
            anchor(argument)
        }
        _ => e.node_id(),
    }
}

/// The cost of a derivative term (`src/ccl/design/incremental.md`, "Cost"): finite, a product
/// of the changes and the fan-outs it iterates, or `∞` at the subterm that scans. The fan-out
/// factors are not reported.
pub(super) enum Cost {
    Finite,
    Infinite(Recompute),
}

/// `⊢ 𝒟⟦𝑡⟧ ⇓ 𝜅` over the change `delta`. An `At` costs its inner change at one position; an
/// aggregate's `post` reads its group's members, `fan` of the group; an `Each` iterates an
/// index group, `fan` of the index.
pub(super) fn cost(delta: &Delta) -> Cost {
    match delta {
        Delta::Nil
        | Delta::Entry(_)
        | Delta::Expand(..)
        | Delta::Add(_)
        | Delta::Aggregate(_)
        | Delta::Each(_) => Cost::Finite,
        Delta::At(at) => cost(&at.inner),
        Delta::Recompute(r) => Cost::Infinite(r.clone()),
    }
}

impl EntryChange {
    /// A copy to place again, its binders renamed.
    pub(super) fn duplicate(&self) -> EntryChange {
        EntryChange {
            key: copy(&self.key),
            value_ty: self.value_ty.clone(),
            old: self.old.duplicate(),
            new: self.new.duplicate(),
        }
    }
}

impl Delta {
    pub(super) fn duplicate(&self) -> Delta {
        match self {
            Delta::Nil => Delta::Nil,
            Delta::Entry(c) => Delta::Entry(Box::new(c.duplicate())),
            Delta::Expand(c, items, map) => Delta::Expand(
                Box::new(c.duplicate()),
                Box::new(copy(items)),
                Box::new(copy(map)),
            ),
            Delta::Add(d) => Delta::Add(copy(d)),
            Delta::At(a) => Delta::At(Box::new(At {
                position: copy(&a.position),
                guard: copy(&a.guard),
                inner: a.inner.duplicate(),
                after: copy(&a.after),
            })),
            Delta::Aggregate(a) => Delta::Aggregate(Box::new(AggregateChange {
                kind: a.kind.clone(),
                members: a.members.duplicate(),
            })),
            Delta::Each(e) => Delta::Each(Box::new(Each {
                position: e.position.clone(),
                position_ty: e.position_ty.clone(),
                group: copy(&e.group),
                entry: e.entry.duplicate(),
            })),
            Delta::Recompute(r) => Delta::Recompute(r.clone()),
        }
    }
}

/// The bindings of one phase's derivative, the `Let` rule of `src/ccl/design/incremental.md`,
/// "The generic rules": every base subterm and every change the walk computes is bound once,
/// under a name each later term reads. Every part of a view is derived over the same bindings,
/// so a term two parts compute (the written entry's position, a count read there, a filter's
/// test) is bound once and read by both.
///
/// Every binding is total and writes nothing, and the bindings precede every write
/// ([`Bindings::assemble`]), so each reads the state before the phase. A write is placed under
/// the guard of the change it follows; writes under one guard share one conditional.
#[derive(Default)]
pub(super) struct Bindings {
    lets: Vec<(TypedBinding, Expr)>,
    writes: Vec<(Expr, Expr)>,
}

/// Whether `e` is read where it stands rather than bound: a name, a literal, a field of a name,
/// or a constructor of one.
fn is_atom(e: &Expr) -> bool {
    match &e.node {
        TypedExprNode::Var(_) | TypedExprNode::Lit(_) => e.ty.history_parts().is_none(),
        TypedExprNode::NominalCtor { payload, .. } => is_atom(payload),
        TypedExprNode::Apply { function, argument } => {
            matches!(function.node, TypedExprNode::Proj(_)) && is_atom(argument)
        }
        _ => false,
    }
}

impl Bindings {
    /// A name bound to `e`, or `e` itself where it is an atom. A term equal to one bound before
    /// is read from that binding.
    pub(super) fn bind(&mut self, e: Expr) -> Expr {
        if is_atom(&e) {
            return e;
        }
        let ty = e.ty.read_value_type().clone();
        if let Some((binding, _)) = self
            .lets
            .iter()
            .find(|(_, b)| crate::ccl::ty::eq_term_modulo_ty_slots(b, &e))
        {
            return typed::var(&binding.name, ty);
        }
        let name = Name::fresh("__view_d");
        self.lets
            .push((typed::binding(name.clone(), ty.clone()), e));
        typed::var(&name, ty)
    }

    /// A name bound to `e`, which an entry's key needs: `e` itself where it is a name.
    pub(super) fn name(&mut self, e: Expr) -> Expr {
        if matches!(e.node, TypedExprNode::Var(_)) {
            return e;
        }
        let ty = e.ty.read_value_type().clone();
        if let Some((binding, _)) = self
            .lets
            .iter()
            .find(|(_, b)| crate::ccl::ty::eq_term_modulo_ty_slots(b, &e))
        {
            return typed::var(&binding.name, ty);
        }
        let name = Name::fresh("__view_d");
        self.lets
            .push((typed::binding(name.clone(), ty.clone()), e));
        typed::var(&name, ty)
    }

    /// Whether the bindings bind `name`.
    pub(super) fn binds(&self, name: &Name) -> bool {
        self.lets.iter().any(|(b, _)| &b.name == name)
    }

    /// `e` with a name bound to an atom read as that atom.
    fn resolve<'e>(&'e self, e: &'e Expr) -> &'e Expr {
        if let TypedExprNode::Var(n) = &e.node
            && let Some((_, bound)) = self.lets.iter().find(|(b, _)| &b.name == n)
            && is_atom(bound)
        {
            return self.resolve(bound);
        }
        e
    }

    /// Whether the atoms `a` and `b` are one value: one term once each bound name is read as
    /// the atom it binds.
    pub(super) fn same(&self, a: &Expr, b: &Expr) -> bool {
        crate::ccl::ty::eq_term_modulo_ty_slots(self.resolve(a), self.resolve(b))
    }

    /// Bind `binding` to `bound`, a `let` of the view's body, unless it is bound already.
    fn bind_named(&mut self, binding: &TypedBinding, bound: &Expr) {
        if !self.lets.iter().any(|(b, _)| b.name == binding.name) {
            self.lets.push((binding.duplicate(), bound.duplicate()));
        }
    }

    /// Place `write` where `guard`, a `Bool` atom, holds.
    pub(super) fn write(&mut self, guard: Expr, write: Expr) {
        self.writes.push((guard, write));
    }

    /// The phase: its bindings, then the writes, each guard's writes in one conditional in the
    /// order the first of them was placed.
    ///
    /// A hidden cell is written by one part, under one guard, and a write reads only the cell it
    /// writes or a cell its own part wrote before it under the same guard, so gathering each
    /// guard's writes keeps every read where it was placed relative to the writes of its cell.
    ///
    /// A binding read by one guard's writes alone is placed inside that guard's conditional, so a
    /// read of a hidden entry happens only where the guard holds: the read footprint is the
    /// entries the transaction's own write touches. It stays outside where a conditional placed
    /// before that guard's mentions a cell it reads, since inside it would read after that
    /// conditional's writes. A binding of a whole cell reads no entry and stays outside. A binding
    /// nothing reads is dropped.
    pub(super) fn assemble(self) -> Expr {
        let mut groups: Vec<(Expr, Vec<Expr>)> = Vec::new();
        for (guard, write) in self.writes {
            match groups
                .iter_mut()
                .find(|(g, _)| crate::ccl::ty::eq_term_modulo_ty_slots(g, &guard))
            {
                Some((_, writes)) => writes.push(write),
                None => groups.push((guard, vec![write])),
            }
        }
        let mut blocks: Vec<(Expr, Expr)> = groups
            .into_iter()
            .map(|(guard, writes)| (guard, sequence(writes)))
            .collect();
        let mut outside: Vec<(TypedBinding, Expr)> = Vec::new();
        for (binding, bound) in self.lets.into_iter().rev() {
            let reads = |e: &Expr| crate::ccl::ccl_utils::free_names(e).contains(&binding.name);
            let read_outside = outside.iter().any(|(_, b)| reads(b))
                || blocks.iter().any(|(guard, _)| reads(guard));
            let readers: Vec<usize> = (0..blocks.len()).filter(|&i| reads(&blocks[i].1)).collect();
            match readers.as_slice() {
                [] if !read_outside => {}
                [i] if !read_outside
                    && bound.ty.history_parts().is_none()
                    && !cells_mentioned(&bound).iter().any(|cell| {
                        blocks[..*i]
                            .iter()
                            .any(|(_, block)| cells_mentioned(block).contains(cell))
                    }) =>
                {
                    let block = std::mem::replace(&mut blocks[*i].1, typed::unit());
                    blocks[*i].1 =
                        Expr::let_in(binding, bound, block).absorbing_children_capabilities();
                }
                _ => outside.push((binding, bound)),
            }
        }
        let mut body = sequence(
            blocks
                .into_iter()
                .map(|(guard, block)| {
                    if matches!(guard.node, TypedExprNode::Lit(crate::ccl::Lit::Bool(true))) {
                        block
                    } else {
                        typed::if_else(guard, block, typed::unit())
                    }
                })
                .collect(),
        );
        for (binding, bound) in outside {
            body = Expr::let_in(binding, bound, body).absorbing_children_capabilities();
        }
        body
    }
}

/// The statements in order, as a chain that ends in `unit`.
fn sequence(statements: Vec<Expr>) -> Expr {
    statements
        .into_iter()
        .rev()
        .fold(typed::unit(), |rest, s| typed::then(s, rest))
}

/// The cells `e` names.
fn cells_mentioned(e: &Expr) -> HashSet<Name> {
    fn go(e: &Expr, out: &mut HashSet<Name>) {
        if let TypedExprNode::Var(name) = &e.node
            && e.ty.history_parts().is_some()
        {
            out.insert(name.clone());
        }
        e.walk_children(|c| go(c, out));
    }
    let mut out = HashSet::new();
    go(e, &mut out);
    out
}

/// The class of a primitive (`src/ccl/design/incremental.md`, "Primitive classes").
enum Class {
    /// `𝑝(𝑎 ⊕ d𝑎) = 𝑝(𝑎) ⊕ d𝑎`: the change passes through.
    Identity,
    /// A collection's positions, `map_domain`: an entry change at `𝑘` becomes `⟨𝑘 ↦ 𝑘⟩`,
    /// present where the entry is.
    Positions,
    /// An aggregate `post ∘ fold ∘ bag`, by the state its group completion needs.
    Aggregate(Completion),
    /// No stated rule: the generic rule, which recomputes.
    Fallback,
}

/// The group completion `𝐺(𝑀)` of an aggregate's monoid, which is the state it keeps.
enum Completion {
    /// `(Int, +)` is a group: no state beyond the output, and `post` is the identity.
    IntGroup,
    /// The completion is a bag of the members' values. Its state keeps the values by position,
    /// the entry changes `bag` forgets (`src/ccl/design/incremental.md`, "Entry changes rather
    /// than ℤ-sets"), and `post` reads them: the greatest or least value.
    Members,
    /// `Drain` yields `unit` over any members, so its value never changes. Whether its group is
    /// present, a set's element, is the group's count.
    Constant,
    /// The completion is a bag, which no hidden cell holds yet.
    NotStored,
}

fn builtin_class(builtin: &Builtin) -> Class {
    match builtin {
        Builtin::Box | Builtin::Unbox => Class::Identity,
        Builtin::MapDomain => Class::Positions,
        _ => Class::Fallback,
    }
}

fn aggregate_class(kind: AggregateKind) -> Class {
    match kind {
        AggregateKind::Sum => Class::Aggregate(Completion::IntGroup),
        AggregateKind::Max | AggregateKind::Min => Class::Aggregate(Completion::Members),
        AggregateKind::Drain => Class::Aggregate(Completion::Constant),
        AggregateKind::Sole => Class::Aggregate(Completion::NotStored),
    }
}

/// A copy of `e` to place beside it: its nodes recorded as copies and every binder it
/// introduces renamed, witnesses in its types included (`crate::ccl::scope::freshen_bound_names`).
pub(super) fn copy(e: &Expr) -> Expr {
    let mut copy = e.duplicate();
    crate::ccl::scope::freshen_bound_names(&mut copy, Ids::Fresh);
    copy
}

/// The integer literal `e` is, if any.
fn int_lit(e: &Expr) -> Option<&crate::ccl::Lit> {
    match &e.node {
        TypedExprNode::Lit(lit @ crate::ccl::Lit::Int(_)) => Some(lit),
        _ => None,
    }
}

/// Whether `e` is the integer literal `n`.
fn is_int(e: &Expr, n: i64) -> bool {
    matches!(int_lit(e), Some(crate::ccl::Lit::Int(m)) if m.to_i64() == Some(n))
}

/// `left op right` on `Int`s, with two literals folded by the constant folder, which computes
/// on integers of any size (`crate::ccl::constant::fold_binop`), and `0` and `1` dropped where
/// they are identities.
pub(super) fn arith(left: Expr, op: ArithmeticKind, right: Expr) -> Expr {
    if let (Some(a), Some(b)) = (int_lit(&left), int_lit(&right))
        && let Some(folded) = crate::ccl::constant::fold_binop(BinOpKind::Arithmetic(op), a, b)
    {
        return Expr::lit(folded).with_ty(Type::Base(crate::ccl::BaseType::Int));
    }
    match op {
        ArithmeticKind::Add | ArithmeticKind::Sub if is_int(&right, 0) => left,
        ArithmeticKind::Add if is_int(&left, 0) => right,
        ArithmeticKind::Mul if is_int(&left, 0) || is_int(&right, 0) => typed::int(0),
        ArithmeticKind::Mul if is_int(&left, 1) => right,
        ArithmeticKind::Mul if is_int(&right, 1) => left,
        _ => typed::arithmetic(left, op, right),
    }
}

/// Whether evaluating `e` cannot fault: it calls no aggregate but `sum`, divides by nothing, and
/// unwraps nothing. A value the derivative binds where its guard may fail is evaluated there
/// only when this holds.
fn is_total(e: &Expr) -> bool {
    let here = match &e.node {
        TypedExprNode::Aggregate { kind, .. } => *kind == AggregateKind::Sum,
        TypedExprNode::BinOp {
            op: BinOpKind::Arithmetic(kind),
            ..
        } => matches!(
            kind,
            ArithmeticKind::Add
                | ArithmeticKind::AddRefined
                | ArithmeticKind::Sub
                | ArithmeticKind::Mul
        ),
        // A call is total where its function is: a total builtin, a projection, or a compute
        // lambda whose body is (the body is a child, judged below). A collection read at a
        // position faults outside its domain, and any other function is not known total.
        TypedExprNode::Apply { function, .. } => match &function.node {
            TypedExprNode::Builtin(b) => matches!(
                b,
                Builtin::LookupChecked
                    | Builtin::Box
                    | Builtin::Unbox
                    | Builtin::BinOp(
                        BinOpKind::Compare(_) | BinOpKind::BoolLogic(_) | BinOpKind::Concat
                    )
                    | Builtin::Neg
                    | Builtin::NotFn
            ),
            TypedExprNode::Proj(_) => true,
            TypedExprNode::Lambda { .. } => !is_data(&function.ty),
            _ => false,
        },
        // A builtin is a function value; its application is judged at the `Apply`.
        TypedExprNode::Builtin(_)
        | TypedExprNode::Var(_)
        | TypedExprNode::Lit(_)
        | TypedExprNode::BinOp { .. }
        | TypedExprNode::UnaryOp(..)
        | TypedExprNode::Tuple(_)
        | TypedExprNode::Record(_)
        | TypedExprNode::NominalCtor { .. }
        | TypedExprNode::VariantCtor { .. }
        | TypedExprNode::Proj(_)
        | TypedExprNode::Case { .. }
        | TypedExprNode::Let { .. }
        | TypedExprNode::Lambda { .. }
        | TypedExprNode::Cast { .. } => true,
        _ => false,
    };
    here && !e.any_child(|c| !is_total(c))
}

/// `𝑎 == 𝑏` where `𝑎` and `𝑏` are one term, which holds.
fn is_reflexive(e: &Expr) -> bool {
    matches!(&e.node, TypedExprNode::BinOp {
        left,
        op: BinOpKind::Compare(CompareKind::Equals | CompareKind::SameValue),
        right,
        ..
    } if crate::ccl::ty::eq_term_modulo_ty_slots(left, right))
}

/// `guard and 𝑝`, with a conjunct that holds dropped.
fn and(guard: Expr, p: Expr) -> Expr {
    let holds = |e: &Expr| {
        matches!(e.node, TypedExprNode::Lit(crate::ccl::Lit::Bool(true))) || is_reflexive(e)
    };
    if holds(&p) || crate::ccl::ty::eq_term_modulo_ty_slots(&guard, &p) {
        return guard;
    }
    if holds(&guard) {
        return p;
    }
    typed::if_else(guard, p, typed::bool(false))
}

/// The walk: the written cell, the change of the entry written, what each name bound so far
/// changes by, and `std`'s `Option`.
pub(super) struct Derive<'a> {
    cell: &'a Name,
    written: EntryChange,
    option: &'a Rc<NominalDecl>,
    env: HashMap<Name, Delta>,
    /// The hidden cell counting the members of each group of the part derived, and its
    /// history type: the attached state of a group's presence (`src/ccl/design/incremental.md`,
    /// "The state rule").
    count: Option<(Name, Type)>,
    count_used: bool,
    /// Each binder of a cell read in scope, and the cell.
    reads: HashMap<Name, Name>,
    shared: &'a Shared,
    /// The guards that hold where the change derived is consumed: a touched position's, inside
    /// the change at that position.
    assumed: Vec<Expr>,
    bindings: Bindings,
    /// Each `let` the walk derived through, and whether its change is a recompute.
    lets_derived: Vec<(Name, bool)>,
    /// The positions of the groups the change derived lies in, innermost last.
    enclosing: Vec<Name>,
}

impl<'a> Derive<'a> {
    pub(super) fn new(
        cell: &'a Name,
        written: EntryChange,
        option: &'a Rc<NominalDecl>,
        shared: &'a Shared,
    ) -> Self {
        Derive {
            cell,
            written,
            option,
            env: HashMap::new(),
            count: None,
            count_used: false,
            reads: HashMap::new(),
            shared,
            assumed: Vec::new(),
            bindings: Bindings::default(),
            lets_derived: Vec::new(),
            enclosing: Vec::new(),
        }
    }

    /// Each `let` derived through so far, and whether its change is a recompute.
    pub(super) fn lets_derived(&self) -> &[(Name, bool)] {
        &self.lets_derived
    }

    /// The group count the parts derived next read.
    pub(super) fn set_count(&mut self, count: Option<(Name, Type)>) {
        self.count = count;
    }

    /// Whether a change derived so far reads the group count.
    pub(super) fn count_used(&self) -> bool {
        self.count_used
    }

    pub(super) fn bindings(&mut self) -> &mut Bindings {
        &mut self.bindings
    }

    pub(super) fn into_bindings(self) -> Bindings {
        self.bindings
    }

    /// The `let`s the change derived so far binds: each is evaluated where the change is.
    pub(super) fn bound_lets(&self) -> &[(TypedBinding, Expr)] {
        &self.bindings.lets
    }

    /// Whether `guard` holds wherever the change derived is consumed.
    fn known(&self, guard: &Expr) -> bool {
        matches!(guard.node, TypedExprNode::Lit(crate::ccl::Lit::Bool(true)))
            || self
                .assumed
                .iter()
                .any(|g| crate::ccl::ty::eq_term_modulo_ty_slots(g, guard))
    }

    fn bind_term(&mut self, e: Expr) -> Expr {
        self.bindings.bind(e)
    }

    /// The test `p`, bound where evaluating it cannot fault, with an equality between two terms
    /// bound to one name answered `true`: a group's membership at the position its key gives.
    fn condition(&mut self, p: Expr) -> Expr {
        if !is_total(&p) {
            return p;
        }
        if let TypedExprNode::BinOp {
            op: op @ BinOpKind::Compare(CompareKind::Equals | CompareKind::SameValue),
            ..
        } = &p.node
        {
            let op = *op;
            let TypedExprNode::BinOp { left, right, .. } = p.node else {
                unreachable!("matched a comparison")
            };
            let (left, right) = (self.bind_term(*left), self.bind_term(*right));
            if self.bindings.same(&left, &right) {
                return typed::bool(true);
            }
            let BinOpKind::Compare(kind) = op else {
                unreachable!("matched a comparison")
            };
            return self.bind_term(typed::compare(left, kind, right));
        }
        self.bind_term(p)
    }

    /// Bind `binding` to `bound` for the terms derived after it, as a `let` in scope does.
    pub(super) fn bind(&mut self, binding: &TypedBinding, bound: &Expr) {
        if self.env.contains_key(&binding.name) {
            return;
        }
        self.note_read(&binding.name, bound);
        let delta = self.bound(bound);
        self.bindings.bind_named(binding, bound);
        self.env.insert(binding.name.clone(), delta);
    }

    /// Record `name` as a read of a cell where `bound` is one.
    fn note_read(&mut self, name: &Name, bound: &Expr) {
        if let TypedExprNode::Var(cell) = &bound.node
            && bound.ty.history_parts().is_some()
        {
            self.reads.insert(name.clone(), cell.clone());
        }
    }

    /// The change of a `let`'s definiens: the write's own where it reads the written cell.
    fn bound(&mut self, bound: &Expr) -> Delta {
        match &bound.node {
            TypedExprNode::Var(read) if read == self.cell && bound.ty.history_parts().is_some() => {
                Delta::Entry(Box::new(self.written.duplicate()))
            }
            // A read of a cell the write leaves alone.
            TypedExprNode::Var(_) if bound.ty.history_parts().is_some() => Delta::Nil,
            _ => self.derive(bound),
        }
    }

    fn recompute(&self, at: &Expr, what: &str) -> Delta {
        Delta::Recompute(Recompute {
            at: anchor(at),
            what: what.to_owned(),
            reads: Some(Reads::Every(self.cell.clone())),
        })
    }

    /// The change of `e` under the write.
    pub(super) fn derive(&mut self, e: &Expr) -> Delta {
        match &e.node {
            TypedExprNode::Var(_) if e.ty.history_parts().is_some() => self.bound(e),
            TypedExprNode::Var(name) => self.env.get(name).map_or(Delta::Nil, Delta::duplicate),
            // `let 𝑥 = 𝑠 in let d𝑥 = 𝒟⟦𝑠⟧ in 𝒟⟦𝑏⟧`: the definiens is bound once, and the body's
            // change reads it by name.
            TypedExprNode::Let {
                binding,
                bound_expr,
                body,
            } => {
                self.note_read(&binding.name, bound_expr);
                let delta = self.bound(bound_expr);
                self.lets_derived
                    .push((binding.name.clone(), matches!(delta, Delta::Recompute(_))));
                self.bindings.bind_named(binding, bound_expr);
                let shadowed = self.env.insert(binding.name.clone(), delta);
                let out = self.derive(body);
                match shadowed {
                    Some(d) => self.env.insert(binding.name.clone(), d),
                    None => self.env.remove(&binding.name),
                };
                out
            }
            TypedExprNode::Apply { function, .. }
                if matches!(function.node, TypedExprNode::Builtin(Builtin::Uncurry(2)))
                    && let Some(f) = flatten(e)
                    && crate::ccl::ccl_utils::free_names(&f.map).is_empty() =>
            {
                match self.derive(&f.outer) {
                    Delta::Entry(c)
                        if !matches!(c.old, Side::Maybe(_)) && !matches!(c.new, Side::Maybe(_)) =>
                    {
                        Delta::Expand(c, Box::new(f.item_source), Box::new(f.map))
                    }
                    Delta::Nil => Delta::Nil,
                    _ => self.recompute(e, "a dependent generator"),
                }
            }
            TypedExprNode::Apply { function, argument } => match &function.node {
                TypedExprNode::Builtin(b) => match builtin_class(b) {
                    Class::Identity => self.derive(argument),
                    Class::Positions => match self.derive(argument) {
                        Delta::Entry(change) => {
                            let EntryChange { key, old, new, .. } = *change;
                            let key_ty = key.ty.clone();
                            let positions = |this: &mut Self, side: Side| match side {
                                Side::Absent => Side::Absent,
                                Side::Present { guard, .. } => Side::Present {
                                    guard,
                                    value: Box::new(copy(&key)),
                                },
                                Side::Maybe(o) => {
                                    let entry = Name::fresh("__view_entry");
                                    Side::maybe(this.bind_term(typed::match_option(
                                        *o,
                                        &entry,
                                        typed::some(copy(&key), this.option),
                                        typed::none(key_ty.clone(), this.option),
                                        this.option,
                                    )))
                                }
                            };
                            let old = positions(self, old);
                            let new = positions(self, new);
                            Delta::Entry(Box::new(EntryChange {
                                value_ty: key_ty.clone(),
                                key,
                                old,
                                new,
                            }))
                        }
                        Delta::Nil => Delta::Nil,
                        Delta::Recompute(r) => Delta::Recompute(r),
                        _ => self.recompute(e, "a call"),
                    },
                    _ => self.generic(e, "a call"),
                },
                _ => self.generic(e, "a call"),
            },
            TypedExprNode::Aggregate { input, kind } => {
                let what = aggregate_name(*kind);
                if *kind == AggregateKind::Sum
                    && let Some(change) = self.joined(input)
                {
                    return change;
                }
                // The fold is associative, so a sum over a flattened nest of two generators is
                // the sum of each outer position's sum: `Sum(𝑓 ▷ uncurry) = Sum(λ 𝑟 → Sum(𝑓(𝑟)))`.
                // The rules for the outer collection then apply.
                if *kind == AggregateKind::Sum
                    && let TypedExprNode::Apply { function, argument } = &input.node
                    && matches!(function.node, TypedExprNode::Builtin(Builtin::Uncurry(2)))
                {
                    // The nest is minted, so a refusal inside it names the comprehension.
                    return match summed_levels(argument) {
                        Some(levels) => {
                            match self.derive(&typed::aggregate(AggregateKind::Sum, levels)) {
                                Delta::Recompute(r) => Delta::Recompute(Recompute {
                                    at: anchor(input),
                                    ..r
                                }),
                                change => change,
                            }
                        }
                        None => self.recompute(e, what),
                    };
                }
                match aggregate_class(*kind) {
                    Class::Aggregate(Completion::IntGroup) => match self.derive(input) {
                        Delta::Nil => Delta::Nil,
                        Delta::Entry(change) => {
                            let known = |g: &Expr| self.known(g);
                            let new = change.new.or_zero(&known, self.option);
                            let old = change.old.or_zero(&known, self.option);
                            let d = arith(new, ArithmeticKind::Sub, old);
                            Delta::Add(self.bind_term(d))
                        }
                        // `match 𝐼[𝑠] { some(𝑔) → Σ_{𝑟 ∈ 𝑔} 𝑛(𝑟) − 𝑜(𝑟); none → 0 }`.
                        Delta::Each(each) => {
                            let Each {
                                position,
                                position_ty,
                                group,
                                entry,
                            } = *each;
                            let Some(group_ty) = group.ty.option_payload().cloned() else {
                                unreachable!("an index group is an `Option`")
                            };
                            let g = Name::fresh("__view_group");
                            let option = self.option;
                            let none = |_: &Expr| false;
                            let sum = typed::aggregate_over(
                                AggregateKind::Sum,
                                typed::var(&g, group_ty),
                                |r| {
                                    let new = entry.new.or_zero(&none, option);
                                    let old = entry.old.or_zero(&none, option);
                                    typed::let_at(
                                        &position,
                                        position_ty,
                                        r,
                                        typed::arithmetic(new, ArithmeticKind::Sub, old),
                                    )
                                },
                            );
                            let d = typed::match_option(group, &g, sum, typed::int(0), option);
                            Delta::Add(self.bind_term(d))
                        }
                        Delta::Recompute(r) => Delta::Recompute(r),
                        _ => self.recompute(e, what),
                    },
                    Class::Aggregate(Completion::Constant) => match self.derive(input) {
                        Delta::Recompute(r) => Delta::Recompute(r),
                        _ => Delta::Nil,
                    },
                    Class::Aggregate(Completion::Members) => match self.derive(input) {
                        Delta::Nil => Delta::Nil,
                        Delta::Entry(members) => Delta::Aggregate(Box::new(AggregateChange {
                            kind: Reduction::One(*kind),
                            members: *members,
                        })),
                        Delta::Recompute(r) => Delta::Recompute(r),
                        _ => self.recompute(e, what),
                    },
                    _ => match self.derive(input) {
                        Delta::Nil => Delta::Nil,
                        _ => self.recompute(e, what),
                    },
                }
            }
            TypedExprNode::Lambda { .. } if is_data(&e.ty) => self.data_lambda(e, e, None),
            TypedExprNode::Cast { value, target }
                if matches!(value.node, TypedExprNode::Lambda { .. }) && is_data(&value.ty) =>
            {
                self.data_lambda(e, value, target.domain())
            }
            TypedExprNode::BinOp {
                left, op, right, ..
            } => self.binop(e, left, *op, right),
            _ => self.generic(e, construct_name(&e.node)),
        }
    }

    /// Nil when every child is; else the first child's recompute, or this node's.
    fn generic(&mut self, e: &Expr, what: &str) -> Delta {
        let mut changes = Vec::new();
        e.walk_children(|child| changes.push(self.derive(child)));
        if changes.iter().all(|d| matches!(d, Delta::Nil)) {
            return Delta::Nil;
        }
        for change in changes {
            if let Delta::Recompute(r) = change {
                return Delta::Recompute(r);
            }
        }
        self.recompute(e, what)
    }

    fn binop(&mut self, e: &Expr, left: &Expr, op: BinOpKind, right: &Expr) -> Delta {
        let (dl, dr) = (self.derive(left), self.derive(right));
        let BinOpKind::Arithmetic(kind) = op else {
            return self.combine(e, dl, dr);
        };
        match (kind, dl, dr) {
            (_, Delta::Nil, Delta::Nil) => Delta::Nil,
            (_, Delta::Recompute(r), _) | (_, _, Delta::Recompute(r)) => Delta::Recompute(r),
            (ArithmeticKind::Add | ArithmeticKind::Sub, dl, dr) => {
                let side = |d: Delta| match d {
                    Delta::Add(d) => Some(d),
                    Delta::Nil => Some(typed::int(0)),
                    _ => None,
                };
                match (side(dl), side(dr)) {
                    (Some(l), Some(r)) => {
                        let d = arith(l, kind, r);
                        Delta::Add(self.bind_term(d))
                    }
                    _ => self.recompute(e, "an operator"),
                }
            }
            // Bilinear: with one side fixed, the product moves by the other's change times it,
            // the fixed side's base value bound once.
            (ArithmeticKind::Mul, Delta::Add(d), Delta::Nil) => {
                let fixed = self.bind_term(copy(right));
                let d = arith(d, ArithmeticKind::Mul, fixed);
                Delta::Add(self.bind_term(d))
            }
            (ArithmeticKind::Mul, Delta::Nil, Delta::Add(d)) => {
                let fixed = self.bind_term(copy(left));
                let d = arith(fixed, ArithmeticKind::Mul, d);
                Delta::Add(self.bind_term(d))
            }
            _ => self.recompute(e, "an operator"),
        }
    }

    fn combine(&self, e: &Expr, dl: Delta, dr: Delta) -> Delta {
        match (dl, dr) {
            (Delta::Nil, Delta::Nil) => Delta::Nil,
            (Delta::Recompute(r), _) | (_, Delta::Recompute(r)) => Delta::Recompute(r),
            _ => self.recompute(e, "an operator"),
        }
    }

    /// The data-function rule (`src/ccl/design/incremental.md`, "Data functions"), for a
    /// lambda `λ 𝑟 : 𝐷 → 𝑏` over the positions of the written collection, refined by
    /// `domain`'s predicate where a cast filters it. Each changed collection `𝑦` it reads holds
    /// an entry change at the written position. The support of `𝑏` is that position when `𝑏`
    /// and the predicate read each such `𝑦` only at their own position, so the lambda's change
    /// is `⟨𝑏(𝑜) ↦ 𝑏(𝑛)⟩` there, each side absent where an entry is absent or the predicate
    /// fails.
    fn data_lambda(&mut self, at: &Expr, lambda: &Expr, domain: Option<Type>) -> Delta {
        let TypedExprNode::Lambda { params, body } = &lambda.node else {
            unreachable!("matched a lambda")
        };
        let mut changed = Vec::new();
        for name in crate::ccl::ccl_utils::free_names(at) {
            if &name == self.cell {
                changed.push((name, self.written.duplicate()));
                continue;
            }
            match self.env.get(&name) {
                None | Some(Delta::Nil) => {}
                Some(Delta::Entry(change)) => changed.push((name, change.duplicate())),
                // The deepest refusal is the one that blocks: the collection read here.
                Some(Delta::Recompute(r)) => return Delta::Recompute(r.clone()),
                Some(Delta::At(_)) => {
                    return self.recompute(
                        at,
                        &format!(
                            "a comprehension over `{}`, whose entries change in place, which \
                             reads each changed entry's old value, and no hidden cell keeps \
                             `{}`",
                            name.base(),
                            name.base()
                        ),
                    );
                }
                Some(_) => return self.recompute(at, "a comprehension"),
            }
        }
        if changed.is_empty() {
            return Delta::Nil;
        }
        let [param] = params.as_slice() else {
            return self.recompute(at, "a comprehension");
        };
        let domain = domain.unwrap_or_else(|| param.ty.clone());
        // A domain refined several times is refined by their conjunction.
        let (base, predicates) = match &domain {
            Type::Refinement(base, refinements) => (
                (**base).clone(),
                refinements
                    .iter()
                    .map(|r| Rc::clone(&r.predicate))
                    .collect::<Vec<_>>(),
            ),
            other => (other.clone(), Vec::new()),
        };
        if !matches!(base.peel_refinements(), Type::WitnessProjection(p) if p.position == 0) {
            let [predicate] = predicates.as_slice() else {
                return self.recompute(at, "a comprehension");
            };
            return self.grouped(at, param, body, Some(predicate), &changed);
        }
        // Over the positions of a collection the write leaves alone, a changed collection is
        // read at a key each element computes: the lookup row.
        if let Type::WitnessProjection(p) = base.peel_refinements()
            && let TypedExprNode::Var(src) = &p.term.node
            && !changed.iter().any(|(n, _)| n == src)
        {
            let src = src.clone();
            return self.lookup_row(at, param, body, &predicates, &src, &changed);
        }
        let element = body.ty.peel_refinements().clone();
        let key = changed[0].1.key.duplicate();
        let old = match self.side_at(&changed, |c| &c.old, param, body, &predicates, &key) {
            Ok(old) => old,
            Err(refused) => return Delta::Recompute(refused),
        };
        let new = match self.side_at(&changed, |c| &c.new, param, body, &predicates, &key) {
            Ok(new) => new,
            Err(refused) => return Delta::Recompute(refused),
        };
        Delta::Entry(Box::new(EntryChange {
            key,
            value_ty: element,
            old,
            new,
        }))
    }

    /// The equi-join row of `src/ccl/design/incremental.md`, "Support", for a sum over two
    /// generators over the cells `𝐴` and `𝐵` whose filter holds `𝑒_𝐴(𝑎) == 𝑒_𝐵(𝑏)`:
    /// `Sum(cast(𝑓 ▷ uncurry, {(𝑖, 𝑗) | 𝑝(𝑖, 𝑗)}))`. A write of an entry `𝑥` of `𝐴` adds
    /// `Σ_{𝑟 ∈ 𝐼[𝐵, 𝑒_𝐵][𝑒_𝐴(𝑥)]} 𝑓(𝑥, 𝐵[𝑟])` over the positions of `𝐵` an index holds for the
    /// key `𝑥` computes, where the rest of `𝑝` holds; a write of `𝐵` adds the symmetric sum over
    /// an index of `𝐴`. Each side of the write is one such sum, and an entry write's removal and
    /// insertion phases each have one side, so two writes in one transaction compose: the second
    /// write's sum reads the first's entry. `None` where the input is not such a sum, or where the
    /// write reaches it other than through one of its two cells.
    fn joined(&mut self, input: &Expr) -> Option<Delta> {
        let JoinShape {
            i,
            j,
            body,
            filter,
            a,
            b,
            cell_a,
            cell_b,
        } = join_shape(input, &self.reads)?;
        let (i, j) = (&i, &j);
        let reads = |e: &Expr| crate::ccl::ccl_utils::free_names_in_value(e);
        let changed = |this: &Self, n: &Name| {
            n == this.cell || !matches!(this.env.get(n), None | Some(Delta::Nil))
        };
        // Only the two reads change, and a self-join, whose write reaches both, has no row.
        let others_change = reads(&body)
            .iter()
            .chain(reads(&filter).iter())
            .any(|n| *n != a && *n != b && changed(self, n));
        if others_change || cell_a == cell_b {
            return None;
        }
        let (written, other, cell_other) = match (&cell_a == self.cell, &cell_b == self.cell) {
            (false, false) => return Some(Delta::Nil),
            (true, false) => ((i, a), (j, b), cell_b),
            (false, true) => ((j, b), (i, a), cell_a),
            (true, true) => return None,
        };
        let change = self.written.duplicate();
        // The conjunct equating a term of the written element with a term of the other.
        let mut conjuncts = Vec::new();
        split_conjuncts(filter, &mut conjuncts);
        let mentions = |e: &Expr, n: &Name| crate::ccl::ccl_utils::free_names(e).contains(n);
        let at = conjuncts.iter().position(|c| {
            matches!(&c.node, TypedExprNode::BinOp {
                left, op: BinOpKind::Compare(CompareKind::Equals | CompareKind::SameValue), right, ..
            } if (mentions(left, &written.0.name) && !mentions(left, &other.0.name)
                    && mentions(right, &other.0.name) && !mentions(right, &written.0.name))
                || (mentions(right, &written.0.name) && !mentions(right, &other.0.name)
                    && mentions(left, &other.0.name) && !mentions(left, &written.0.name)))
        })?;
        let equality = conjuncts.remove(at);
        let TypedExprNode::BinOp { left, right, .. } = &equality.node else {
            unreachable!("matched a comparison")
        };
        let (key_written, key_other) = if mentions(left, &written.0.name) {
            (left.as_ref(), right.as_ref())
        } else {
            (right.as_ref(), left.as_ref())
        };
        let outside: HashSet<Name> = reads(input)
            .into_iter()
            .filter(|n| {
                !self.bindings.binds(n) && !self.env.contains_key(n) && !self.reads.contains_key(n)
            })
            .collect();
        // A probe runs before the remaining predicates, just as the reverse index does.
        self.shared
            .index_key(key_written, written.0, &written.1, self.cell, &outside)?;
        let index_key =
            self.shared
                .index_key(key_other, other.0, &other.1, &cell_other, &outside)?;
        let position_ty = self.shared.position_ty(&cell_other)?;
        let other_history = self.shared.histories[&cell_other].clone();
        let other_value_ty = other_history
            .read_value_type()
            .peel_refinements()
            .codomain()?;
        let (index, index_history) = self.shared.index(&cell_other, &index_key, &position_ty);
        let Some(group_ty) = index_history
            .read_value_type()
            .peel_refinements()
            .codomain()
        else {
            unreachable!("an index maps each key to a group")
        };
        let rest = conjuncts
            .into_iter()
            .reduce(and)
            .unwrap_or_else(|| typed::bool(true));
        // The sum over the other cell's matching positions for one side of the written entry.
        let side_sum = |this: &mut Self, side: &Side| -> Option<Expr> {
            let known = |g: &Expr| this.known(g);
            let opt = side.option(&change.value_ty, &known, this.option);
            let x = Name::fresh("__view_entry");
            let xv = typed::var(&x, change.value_ty.clone());
            let wkey = change.key.duplicate();
            let at_x = |e: &Expr| {
                this.at_position(
                    &[(written.1.clone(), xv.duplicate())],
                    &written.0.name,
                    e,
                    &wkey,
                )
                .ok()
            };
            let key = at_x(key_written)?;
            let body_x = at_x(&body)?;
            let rest_x = at_x(&rest)?;
            let r = Name::fresh("__view_position");
            let y = Name::fresh("__view_entry");
            let yv = typed::var(&y, other_value_ty.clone());
            let rv = typed::var(&r, position_ty.clone());
            let at_y = |e: &Expr| {
                this.at_position(&[(other.1.clone(), yv.duplicate())], &other.0.name, e, &rv)
                    .ok()
            };
            let term = at_y(&body_x)?;
            let holds = at_y(&rest_x)?;
            let option = this.option;
            let g = Name::fresh("__view_group");
            let k = Name::fresh("__view_join_key");
            let key_ty = key.ty.clone();
            let sum = typed::aggregate_over(
                AggregateKind::Sum,
                typed::var(&g, group_ty.clone()),
                |position| {
                    typed::let_at(
                        &r,
                        position_ty.clone(),
                        position,
                        typed::match_option(
                            typed::lookup_cell_entry(
                                &Name::fresh("__view_source"),
                                &cell_other,
                                &other_history,
                                rv.duplicate(),
                                option,
                            ),
                            &y,
                            typed::if_else(holds, term, typed::int(0)),
                            typed::int(0),
                            option,
                        ),
                    )
                },
            );
            let group = typed::lookup_cell_entry(
                &Name::fresh("__view_index"),
                &index,
                &index_history,
                typed::var(&k, key_ty.clone()),
                option,
            );
            let matched = typed::let_at(
                &k,
                key_ty,
                key,
                typed::match_option(group, &g, sum, typed::int(0), option),
            );
            Some(typed::match_option(opt, &x, matched, typed::int(0), option))
        };
        let (Some(new), Some(old)) = (side_sum(self, &change.new), side_sum(self, &change.old))
        else {
            return None;
        };
        let d = arith(new, ArithmeticKind::Sub, old);
        Some(Delta::Add(self.bind_term(d)))
    }

    /// One side of a data lambda's change at the written position `key`: the body `𝑏` and the
    /// domain's predicates at the side `pick` chooses of each changed collection.
    fn side_at(
        &mut self,
        changed: &[(Name, EntryChange)],
        pick: impl Fn(&EntryChange) -> &Side,
        param: &TypedBinding,
        body: &Expr,
        predicates: &[Rc<Expr>],
        key: &Expr,
    ) -> Result<Side, Recompute> {
        let element = body.ty.peel_refinements().clone();
        let elem = Name::elem();
        if changed.iter().any(|(_, c)| matches!(pick(c), Side::Absent)) {
            return Ok(Side::Absent);
        }
        if changed
            .iter()
            .all(|(_, c)| matches!(pick(c), Side::Present { .. }))
        {
            let mut guard = typed::bool(true);
            let mut sources = Vec::new();
            for (name, c) in changed {
                let Side::Present { guard: g, value } = pick(c) else {
                    unreachable!("every side is present")
                };
                guard = and(guard, copy(g));
                sources.push((name.clone(), copy(value)));
            }
            let value = self.at_position(&sources, &param.name, body, key)?;
            for p in predicates {
                let p = self.at_position(&sources, &elem, p, key)?;
                let p = self.condition(p);
                guard = and(guard, p);
            }
            let guard = self.bind_term(guard);
            // A value the definition computes only where the guard holds is computed here only
            // there, unless computing it cannot fault.
            if self.known(&guard) || is_total(&value) {
                let value = self.bind_term(value);
                return Ok(Side::present(guard, value));
            }
            let maybe = typed::if_else(
                guard,
                typed::some(value, self.option),
                typed::none(element, self.option),
            );
            return Ok(Side::maybe(self.bind_term(maybe)));
        }
        // Some side is an `Option`: `match 𝑜 { some(𝑥) → if 𝑝(𝑥) then some(𝑏(𝑥)) else none; … }`.
        let mut reads = Vec::new();
        for (name, c) in changed {
            let known = |g: &Expr| self.known(g);
            let side = pick(c);
            let opt = side.option(&c.value_ty, &known, self.option);
            let value = Name::fresh("__view_entry");
            reads.push((
                name.clone(),
                opt,
                typed::var(&value, c.value_ty.clone()),
                value,
            ));
        }
        let sources: Vec<(Name, Expr)> = reads
            .iter()
            .map(|(n, _, v, _)| (n.clone(), v.duplicate()))
            .collect();
        let present = self.at_position(&sources, &param.name, body, key)?;
        let mut out = typed::some(present, self.option);
        for p in predicates.iter().rev() {
            let p = self.at_position(&sources, &elem, p, key)?;
            out = typed::if_else(p, out, typed::none(element.clone(), self.option));
        }
        for (_, opt, _, value) in reads.into_iter().rev() {
            let absent = typed::none(element.clone(), self.option);
            out = typed::match_option(opt, &value, out, absent, self.option);
        }
        Ok(Side::maybe(self.bind_term(out)))
    }

    /// The lookup row of `src/ccl/design/incremental.md`, "Support", for a lambda
    /// `λ 𝑟 : σ₁(𝑥) → 𝑏` over the positions of `src`, a read of a cell the write leaves alone,
    /// whose body reads the written cell only by lookups `lookup?(𝑐, 𝑘(𝑟))` at one key `𝑘`. A
    /// write at `𝑠` reaches the positions `𝐼[𝑥, 𝑘](𝑠)` of an index the state keeps, and at each
    /// the change is `⟨𝑏(𝑟) ↦ 𝑏⁺(𝑟)⟩`, where `𝑏⁺` reads the written entry's new value at every
    /// lookup and `𝑏` its old one.
    fn lookup_row(
        &mut self,
        at: &Expr,
        param: &TypedBinding,
        body: &Expr,
        predicates: &[Rc<Expr>],
        src: &Name,
        changed: &[(Name, EntryChange)],
    ) -> Delta {
        let refuse = |this: &Self| {
            this.recompute(
                at,
                &format!(
                    "a comprehension that reads `{}` other than by lookups at one key its \
                     elements compute",
                    this.cell.base()
                ),
            )
        };
        if !matches!(changed, [(name, _)] if name == self.cell) {
            return refuse(self);
        }
        let Some(source) = self.reads.get(src).cloned() else {
            return refuse(self);
        };
        let body = beta(copy(body));
        let mut sites = Vec::new();
        if !lookups_of(
            &body,
            self.cell,
            &mut Vec::new(),
            &mut HashMap::new(),
            &mut sites,
        ) || predicates
            .iter()
            .any(|p| crate::ccl::ccl_utils::free_names(p).contains(self.cell))
        {
            return refuse(self);
        }
        let Some((_, key)) = sites.first() else {
            return refuse(self);
        };
        if sites
            .iter()
            .any(|(_, k)| !crate::ccl::ty::eq_term_modulo_ty_slots(k, key))
        {
            return self.recompute(
                at,
                &format!(
                    "a comprehension that looks `{}` up at several keys, which one index does \
                     not serve",
                    self.cell.base()
                ),
            );
        }
        // The key is a value of the position alone.
        let outside: HashSet<Name> = crate::ccl::ccl_utils::free_names_in_value(at)
            .into_iter()
            .filter(|n| {
                !self.bindings.binds(n) && !self.env.contains_key(n) && !self.reads.contains_key(n)
            })
            .collect();
        let Some(key) = self.shared.index_key(key, param, src, &source, &outside) else {
            return refuse(self);
        };
        let Some(position_ty) = self.shared.position_ty(&source) else {
            return refuse(self);
        };
        let source_history = &self.shared.histories[&source];
        let Some(value_ty) = source_history
            .read_value_type()
            .peel_refinements()
            .codomain()
        else {
            return refuse(self);
        };
        let index = self.shared.index(&source, &key, &position_ty);
        let position = Name::fresh("__view_position");
        let element = body.ty.peel_refinements().clone();
        let at_entry = |this: &Self, looked_up: Expr| -> Result<Expr, Recompute> {
            let read = Name::fresh("__view_entry");
            let sources = [(src.clone(), typed::var(&read, value_ty.clone()))];
            let position_read = typed::var(&position, position_ty.clone());
            let body =
                drop_unread_cell_reads(replace_lookups(body.duplicate(), this.cell, &looked_up));
            let mut out = typed::some(
                this.at_position(&sources, &param.name, &body, &position_read)?,
                this.option,
            );
            for p in predicates.iter().rev() {
                let p = this.at_position(&sources, &Name::elem(), p, &position_read)?;
                out = typed::if_else(p, out, typed::none(element.clone(), this.option));
            }
            Ok(typed::match_option(
                typed::lookup_cell_entry(
                    &Name::fresh("__view_source"),
                    &source,
                    source_history,
                    position_read.duplicate(),
                    this.option,
                ),
                &read,
                out,
                typed::none(element.clone(), this.option),
                this.option,
            ))
        };
        let known = |g: &Expr| self.known(g);
        let written_ty = self.written.value_ty.clone();
        let old = self.written.old.option(&written_ty, &known, self.option);
        let new = self.written.new.option(&written_ty, &known, self.option);
        let (old, new) = match (at_entry(self, old), at_entry(self, new)) {
            (Ok(old), Ok(new)) => (old, new),
            (Err(r), _) | (_, Err(r)) => return Delta::Recompute(r),
        };
        let group = typed::lookup_cell_entry(
            &Name::fresh("__view_index"),
            &index.0,
            &index.1,
            self.written.key.duplicate(),
            self.option,
        );
        let group = self.bind_term(group);
        Delta::Each(Box::new(Each {
            position: position.clone(),
            position_ty: position_ty.clone(),
            group,
            entry: EntryChange {
                key: typed::var(&position, position_ty),
                value_ty: element,
                old: Side::maybe(old),
                new: Side::maybe(new),
            },
        }))
    }

    /// The data-function rule for a lambda over keys rather than a source's positions: the
    /// groups of a `groupby` and the comprehensions over them. The body reads the changed
    /// source only in collections refined by `𝑘(𝑥) == 𝑟`, an equality with the lambda's
    /// position `𝑟`, so the write touches the position `𝑘` gives at the written entry (the
    /// third row of `src/ccl/design/incremental.md`, "Support"), where the entry is present.
    /// The change there is the body's at that position, derived where the entry's guard holds,
    /// and the domain's predicate, an image membership, says whether the position holds an
    /// entry after the write, from the group count.
    fn grouped(
        &mut self,
        at: &Expr,
        param: &TypedBinding,
        body: &Expr,
        predicate: Option<&Expr>,
        changed: &[(Name, EntryChange)],
    ) -> Delta {
        let several = &format!(
            "a comprehension over keys that reads `{}` other than in the groups of its own \
             entries",
            self.cell.base()
        );
        let unsubstituted = beta(copy(body));
        // The changed collection the groups are of. Another changed collection is read only
        // through it, in types.
        let Some((source, change, key_of)) = changed
            .iter()
            .find_map(|(n, c)| group_key(&unsubstituted, n, &param.name).map(|k| (n, c, k)))
        else {
            if let Some(predicate) = predicate
                && let Some(image) = key_image(predicate)
                && let Some(change) = self.moved(param, body, image, changed)
            {
                return change;
            }
            // A group whose members look the written cell up changes at every member the index
            // of that lookup holds, so one write moves several members, possibly between
            // groups. The rules here follow one member's change.
            let mut sites = Vec::new();
            if lookups_of(
                &unsubstituted,
                self.cell,
                &mut Vec::new(),
                &mut HashMap::new(),
                &mut sites,
            ) && !sites.is_empty()
            {
                return Delta::Recompute(Recompute {
                    at: anchor(at),
                    what: format!(
                        "groups whose members look `{}` up at a key each member computes",
                        self.cell.base()
                    ),
                    reads: Some(Reads::IndexGroup(self.cell.clone())),
                });
            }
            return self.recompute(at, several);
        };
        // The key reads the members' values from one changed collection over the source's
        // positions, the source itself or a filter of it; that collection's change at the
        // written position decides the group touched.
        let keyed = crate::ccl::ccl_utils::free_names_in_value(&key_of);
        let (read, change) = changed
            .iter()
            .find(|(n, _)| keyed.contains(n))
            .map_or((source, change), |(n, c)| (n, c));
        let key_ty = param.ty.peel_refinements().clone();
        // A phase's change is an insertion or a removal, so one side at most is present.
        let (guard, value) = match (&change.old, &change.new) {
            (Side::Absent, Side::Absent) => return Delta::Nil,
            (Side::Present { guard, value }, Side::Absent)
            | (Side::Absent, Side::Present { guard, value }) => (copy(guard), copy(value)),
            _ => {
                return self.recompute(
                    at,
                    "groups of an entry whose side is not known present or absent",
                );
            }
        };
        let sources = [(read.clone(), value)];
        let key = match self.at_position(&sources, &Name::elem(), &key_of, &change.key) {
            Ok(key) => key.with_ty(key_ty.clone()),
            Err(refused) => return Delta::Recompute(refused),
        };
        let position = self.bindings.name(key);
        let TypedExprNode::Var(position_name) = &position.node else {
            unreachable!("a position is named")
        };
        let position_name = position_name.clone();
        // The copy renames the body's binders, so none shadows the parameter in a type.
        let body = beta(crate::ccl::inline::substitute_argument(
            copy(body),
            param.duplicate(),
            position.duplicate(),
        ));
        // Every changed collection holds its change at the written position, so a group reads
        // each at its members' own positions.
        let names: Vec<&Name> = changed.iter().map(|(n, _)| n).collect();
        if reads_outside_groups(&body, source, &names, &position_name) {
            return self.recompute(at, several);
        }
        self.assumed.push(guard.duplicate());
        self.enclosing.push(position_name.clone());
        let inner = if let Some((kinds, input)) = tuple_members(&body) {
            match self.derive(&input) {
                Delta::Entry(members) => Delta::Aggregate(Box::new(AggregateChange {
                    kind: Reduction::Tuple(kinds),
                    members: *members,
                })),
                Delta::Recompute(r) => Delta::Recompute(r),
                _ => self.recompute(at, "a tuple of aggregates"),
            }
        } else {
            self.derive(&body)
        };
        self.enclosing.pop();
        let after = match (&inner, predicate) {
            (Delta::Recompute(_), _) => Ok(typed::bool(true)),
            (_, None) => Ok(typed::bool(true)),
            (_, Some(p)) => self.presence(at, p, &position),
        };
        self.assumed.pop();
        if let Delta::Recompute(r) = inner {
            return Delta::Recompute(r);
        }
        let after = match after {
            Ok(after) => after,
            Err(refused) => return Delta::Recompute(refused),
        };
        Delta::At(Box::new(At {
            position,
            guard,
            inner,
            after,
        }))
    }

    /// The `Cast` rule for a domain refined by an image membership `__elem ▷ (𝑖 ▷
    /// collection_contains)` whose body `𝑏` reads no changed collection: a comprehension over the
    /// elements of a `set(…)`. The domain's moved positions are the image's values at the written
    /// entry, and each is a member before the write where its count is positive and after it
    /// where its count moved by the write's sign is (`src/ccl/design/incremental.md`, "Distinct
    /// counts"). The change at the value `𝑣` is `⟨[before] 𝑏(𝑣) ↦ [after] 𝑏(𝑣)⟩`. An image inside
    /// a group, refined by an equality with an enclosing group's position `𝑟`, is counted by
    /// `(𝑟, 𝑣)`. `None` where the rule does not apply.
    fn moved(
        &mut self,
        param: &TypedBinding,
        body: &Expr,
        image: &Expr,
        changed: &[(Name, EntryChange)],
    ) -> Option<Delta> {
        // A body that reads the set's own entry, `unit`, and drops it reads nothing.
        let body = &beta(copy(body));
        let read = crate::ccl::ccl_utils::free_names_in_value(body);
        if read.contains(self.cell) || changed.iter().any(|(n, _)| read.contains(n)) {
            return None;
        }
        // The image as a data lambda over the positions of a collection, and its predicates.
        let lambda = match &image.node {
            TypedExprNode::Var(n) => self
                .bindings
                .lets
                .iter()
                .rev()
                .find(|(b, _)| &b.name == n)
                .map(|(_, bound)| bound.duplicate())?,
            _ => image.duplicate(),
        };
        let (base, predicates) = match refined_domain(&lambda) {
            Some((base, predicates)) => (
                base.clone(),
                predicates.into_iter().map(Expr::duplicate).collect(),
            ),
            None => match &lambda_of(&lambda).node {
                TypedExprNode::Lambda { params, .. } if params.len() == 1 => {
                    (params[0].ty.clone(), Vec::new())
                }
                _ => return None,
            },
        };
        let TypedExprNode::Lambda {
            params: image_params,
            body: image_body,
        } = &lambda_of(&lambda).node
        else {
            return None;
        };
        let [member] = image_params.as_slice() else {
            return None;
        };
        // The equality with an enclosing group's position, if any.
        let mut enclosing = None;
        let mut kept = Vec::new();
        for p in predicates {
            let found = self
                .enclosing
                .iter()
                .rev()
                .find_map(|pos| equated_with(&p, pos).map(|k| (pos.clone(), k.duplicate())));
            match found {
                Some(found) if enclosing.is_none() => enclosing = Some(found),
                _ => kept.push(p),
            }
        }
        let Delta::Entry(change) = self.derive(image) else {
            return None;
        };
        // One side of a phase's image change is present: its value and the guard it holds under.
        let (sign, guard, value) = match (&change.old, &change.new) {
            (Side::Present { guard, value }, Side::Absent) => (-1, copy(guard), copy(value)),
            (Side::Absent, Side::Present { guard, value }) => (1, copy(guard), copy(value)),
            (Side::Absent, Side::Absent) => return Some(Delta::Nil),
            _ => return None,
        };
        // The counted key over a member `𝑗`: the image's value, paired with the enclosing key.
        let elem = Name::elem();
        let member_var = typed::var(&member.name, member.ty.clone());
        let member_value = through_casts(beta((**image_body).duplicate()));
        let (counted, position) = match &enclosing {
            None => (member_value, value.duplicate()),
            Some((pos, key)) => {
                let env = HashMap::from([(elem.clone(), member_var.duplicate())]);
                let key = crate::ccl::subst::Subst::discharge_env_in_place(
                    through_casts(beta(key.duplicate())),
                    &env,
                    Ids::Fresh,
                );
                let pos_ty = key.ty.peel_refinements().clone();
                (
                    typed::tuple(vec![key, member_value]),
                    typed::tuple(vec![typed::var(pos, pos_ty), value.duplicate()]),
                )
            }
        };
        if crate::ccl::ccl_utils::free_names_in_value(&counted)
            .iter()
            .any(|n| self.enclosing.contains(n))
        {
            return None;
        }
        let key_ty = counted.ty.peel_refinements().clone();
        // A filter that reads the members through the group, whose type states the group, does
        // not describe the members of the count of every group.
        let enclosing_names: HashSet<Name> = enclosing.iter().map(|(p, _)| p.clone()).collect();
        if kept.iter().any(|p| types_read(p, &enclosing_names)) {
            return None;
        }
        let mut domain = base.peel_refinements().clone();
        for p in &kept {
            domain = crate::ccl::ccl_utils::refine_with_bare(domain, p);
        }
        let members_ty = Type::data_fun(domain.clone(), key_ty.clone());
        let members = typed::data_lambda_of(
            typed::binding(member.name.clone(), domain),
            counted,
            members_ty,
        );
        // A type that states the enclosing group no longer describes a member: the count holds
        // every group. Its values read no group.
        let closed = |ty: &Type| {
            let mut definition = self.closed(count_definition(copy(&members), ty));
            crate::ccl::subst::forget_reads_in_types(&mut definition, &enclosing_names);
            definition
        };
        let any_map = Type::map_of(key_ty.clone(), Type::Base(crate::ccl::BaseType::Int));
        if crate::ccl::ccl_utils::free_names_in_value(&closed(&any_map))
            .iter()
            .any(|n| self.enclosing.contains(n))
        {
            return None;
        }
        let (count, history) = self.shared.count(closed, &key_ty, self.cell);
        let position = self.bindings.name(position);
        let current = self.count_at(&count, &history, &position);
        let moved = typed::if_else(guard, typed::int(sign), typed::int(0));
        let next = self.bind_term(arith(current.duplicate(), ArithmeticKind::Add, moved));
        let before = self.bind_term(typed::compare(current, CompareKind::Greater, typed::int(0)));
        let after = self.bind_term(typed::compare(next, CompareKind::Greater, typed::int(0)));
        let at_value = beta(crate::ccl::inline::substitute_argument(
            copy(body),
            param.duplicate(),
            value.duplicate(),
        ));
        let at_value = self.bind_term(at_value);
        Some(Delta::Entry(Box::new(EntryChange {
            key: value,
            value_ty: body.ty.peel_refinements().clone(),
            old: Side::present(before, at_value.duplicate()),
            new: Side::present(after, at_value),
        })))
    }

    /// `e` under the `let`s of the view it reads, outermost first: a view of the sources that
    /// names no binding of the derivative.
    fn closed(&self, e: Expr) -> Expr {
        let mut needed: HashSet<Name> = crate::ccl::ccl_utils::free_names(&e).into_iter().collect();
        let mut kept = Vec::new();
        for (binding, bound) in self.bindings.lets.iter().rev() {
            if needed.contains(&binding.name) && !binding.name.base().starts_with("__view_d") {
                needed.extend(crate::ccl::ccl_utils::free_names(bound));
                kept.push((binding, bound));
            }
        }
        let mut out = e;
        for (binding, bound) in kept {
            out = Expr::let_in(binding.duplicate(), bound.duplicate(), out)
                .absorbing_children_capabilities();
        }
        copy(&out)
    }

    /// Whether `position` is in a domain refined by `predicate` after the write. The predicate is
    /// an image membership `__elem ▷ (𝑖 ▷ collection_contains)`, whose completion is a count per
    /// key (`src/ccl/design/incremental.md`, "Aggregates"): the count at the position before the
    /// write, moved by the image's change.
    fn presence(
        &mut self,
        at: &Expr,
        predicate: &Expr,
        position: &Expr,
    ) -> Result<Expr, Recompute> {
        let refuse = |this: &Self, what: &str| match this.recompute(at, what) {
            Delta::Recompute(r) => r,
            _ => unreachable!("a recompute"),
        };
        let TypedExprNode::Apply { function, argument } = &predicate.node else {
            return Err(refuse(self, "a domain"));
        };
        let image = match (&argument.node, &function.node) {
            (
                TypedExprNode::Var(e),
                TypedExprNode::Apply {
                    function,
                    argument: image,
                },
            ) if *e == Name::elem()
                && matches!(
                    function.node,
                    TypedExprNode::Builtin(Builtin::CollectionContains)
                ) =>
            {
                image
            }
            _ => return Err(refuse(self, "a domain")),
        };
        let Delta::Entry(change) = self.derive(image) else {
            return Err(refuse(self, "a group's key"));
        };
        let Some((count, history)) = self.count.clone() else {
            return Err(refuse(
                self,
                "whether a group is present, which needs a count",
            ));
        };
        self.count_used = true;
        // `1` where the image holds the position on this side, else `0`.
        let holds = |this: &Self, side: &Side| match side {
            Side::Absent => typed::int(0),
            Side::Present { guard, value } => {
                let hit = if this.bindings.same(value, position) {
                    typed::bool(true)
                } else {
                    typed::compare(copy(value), CompareKind::Equals, copy(position))
                };
                let hit = and(copy(guard), hit);
                if this.known(&hit) {
                    typed::int(1)
                } else {
                    typed::if_else(hit, typed::int(1), typed::int(0))
                }
            }
            Side::Maybe(o) => {
                let value = Name::fresh("__view_image");
                let equal = typed::compare(
                    typed::var(&value, change.value_ty.clone()),
                    CompareKind::Equals,
                    copy(position),
                );
                let one = typed::if_else(equal, typed::int(1), typed::int(0));
                typed::match_option(copy(o), &value, one, typed::int(0), this.option)
            }
        };
        let moved = arith(
            holds(self, &change.new),
            ArithmeticKind::Sub,
            holds(self, &change.old),
        );
        let current = self.count_at(&count, &history, position);
        let next = self.bind_term(arith(current, ArithmeticKind::Add, moved));
        Ok(self.bind_term(typed::compare(next, CompareKind::Greater, typed::int(0))))
    }

    /// The entry of the count `count` at `position`, `0` where it holds none, bound.
    fn count_at(&mut self, count: &Name, history: &Type, position: &Expr) -> Expr {
        let read = Name::fresh("__view_count");
        let current = payload_or_zero(
            typed::lookup_cell_entry(&read, count, history, position.duplicate(), self.option),
            self.option,
        );
        self.bind_term(current)
    }

    /// A copy of `term`, a body or a predicate over the position `position`, with each read
    /// `position ▷ 𝑦` or `position ▷ (𝑦 ▷ unbox)` of a collection `𝑦` of `sources` replaced by
    /// its value there, and each other read of the position by `key`. `Err` when the copy still
    /// reads a changed name: the support is then more than the written position.
    fn at_position(
        &self,
        sources: &[(Name, Expr)],
        position: &Name,
        term: &Expr,
        key: &Expr,
    ) -> Result<Expr, Recompute> {
        let replaced = beta(replace_position(term.duplicate(), sources, position, key));
        // Types may still name a source's witness; a value read is what the support counts.
        let still = crate::ccl::ccl_utils::free_names_in_value(&replaced)
            .into_iter()
            .any(|n| &n == self.cell || !matches!(self.env.get(&n), None | Some(Delta::Nil)));
        if still {
            return Err(Recompute {
                at: term.node_id(),
                what: format!(
                    "a comprehension whose element or guard reads `{}`, and so is not computed \
                     from one element alone",
                    self.cell.base()
                ),
                reads: Some(Reads::Every(self.cell.clone())),
            });
        }
        let mut replaced = replaced;
        crate::ccl::scope::freshen_bound_names(&mut replaced, Ids::Fresh);
        Ok(replaced)
    }
}

/// The domain refinement of a data lambda or cast: its base and its predicates, which hold
/// together.
fn refined_domain(e: &Expr) -> Option<(&Type, Vec<&Expr>)> {
    let ty = match &e.node {
        TypedExprNode::Lambda { params, .. } if is_data(&e.ty) && params.len() == 1 => {
            &params[0].ty
        }
        TypedExprNode::Cast {
            target: Type::Fun { domain, .. },
            ..
        } => domain.as_ref(),
        _ => return None,
    };
    match ty {
        Type::Refinement(base, refinements) => Some((
            base.as_ref(),
            refinements.iter().map(|r| r.predicate.as_ref()).collect(),
        )),
        _ => None,
    }
}

/// `𝑘` where `predicate` is `𝑘 == position` or `position == 𝑘`.
fn equated_with<'e>(predicate: &'e Expr, position: &Name) -> Option<&'e Expr> {
    let TypedExprNode::BinOp {
        left, op, right, ..
    } = &predicate.node
    else {
        return None;
    };
    if !matches!(
        op,
        BinOpKind::Compare(CompareKind::Equals | CompareKind::SameValue)
    ) {
        return None;
    }
    let is_position = |e: &Expr| matches!(&e.node, TypedExprNode::Var(n) if n == position);
    match (is_position(left), is_position(right)) {
        (false, true) => Some(left),
        (true, false) => Some(right),
        _ => None,
    }
}

/// Whether `domain` is the positions of `source`, refined by `𝑘 == position`.
fn group_of<'e>(e: &'e Expr, source: &Name, position: &Name) -> Option<&'e Expr> {
    let (base, predicates) = refined_domain(e)?;
    let Type::WitnessProjection(p) = base.peel_refinements() else {
        return None;
    };
    if p.position != 0 || !matches!(&p.term.node, TypedExprNode::Var(n) if n == source) {
        return None;
    }
    predicates
        .into_iter()
        .find_map(|p| equated_with(p, position))
}

/// The key `𝑘` of the first collection in `body` over the positions of `source` refined by
/// `𝑘 == position`.
fn group_key(body: &Expr, source: &Name, position: &Name) -> Option<Expr> {
    fn go(e: &Expr, source: &Name, position: &Name, out: &mut Option<Expr>) {
        if out.is_some() {
            return;
        }
        if let Some(key) = group_of(e, source, position) {
            *out = Some(key.duplicate());
            return;
        }
        e.walk_children(|c| go(c, source, position, out));
    }
    let mut out = None;
    go(body, source, position, &mut out);
    out
}

/// Whether `body` reads one of `changed` outside the collections over `source`'s positions
/// refined by an equality with `position`: elsewhere a write reaches other positions than the
/// touched one.
fn reads_outside_groups(body: &Expr, source: &Name, changed: &[&Name], position: &Name) -> bool {
    fn go(e: &Expr, source: &Name, changed: &[&Name], position: &Name) -> bool {
        if group_of(e, source, position).is_some() {
            return false;
        }
        if matches!(&e.node, TypedExprNode::Var(n) if changed.contains(&n)) {
            return true;
        }
        let mut found = false;
        e.walk_children(|c| found = found || go(c, source, changed, position));
        found
    }
    go(body, source, changed, position)
}

/// The count of each group of `part`, a collection of groups over keys, as a view of its own:
/// the group-by of the image its keys range over, by the image's value, each group summing `1`
/// per member (`src/ccl/design/incremental.md`, "The state rule"). The image is bound by name, so
/// its change at the written position is the group's member change. `ty` is the count's map type.
/// `None` where `part` is not a collection of groups.
pub(super) fn count_view(part: &Expr, ty: &Type) -> Option<Expr> {
    /// The image the keys of the collection of groups in `e` range over, with the `let`s in
    /// scope there.
    fn image_of<'e>(e: &'e Expr, lets: &mut Vec<&'e Expr>) -> Option<&'e Expr> {
        match &e.node {
            TypedExprNode::Lambda { params, .. } if is_data(&e.ty) => {
                let [param] = params.as_slice() else {
                    return None;
                };
                let Type::Refinement(_, refinements) = &param.ty else {
                    return None;
                };
                refinements.iter().find_map(|r| key_image(&r.predicate))
            }
            TypedExprNode::Let {
                bound_expr, body, ..
            } => image_of(bound_expr, lets).or_else(|| {
                lets.push(e);
                let found = image_of(body, lets);
                if found.is_none() {
                    lets.pop();
                }
                found
            }),
            TypedExprNode::Apply { function, argument } => {
                image_of(argument, lets).or_else(|| image_of(function, lets))
            }
            TypedExprNode::Cast { value, .. } => image_of(value, lets),
            _ => None,
        }
    }
    let mut lets = Vec::new();
    let image = image_of(part, &mut lets)?;
    let name = Name::fresh("__view_image");
    let values = typed::var(&name, image.ty.clone());
    let key = typed::apply(
        typed::var(&Name::elem(), image.ty.domain()?),
        values.duplicate(),
    );
    let groups = typed::groupby_values(
        values,
        &key,
        |_| typed::int(1),
        |group| typed::aggregate(AggregateKind::Sum, group),
    );
    let mut out = typed::let_(&name, copy(image), typed::boxed(groups, ty.clone()));
    for e in lets.into_iter().rev() {
        let TypedExprNode::Let {
            binding,
            bound_expr,
            ..
        } = &e.node
        else {
            unreachable!("collected a let")
        };
        out = Expr::let_in(binding.duplicate(), (**bound_expr).duplicate(), out)
            .absorbing_children_capabilities();
    }
    Some(copy(&out))
}

/// The count of each value of `members`, a collection of keys of type `key_ty`, as a map:
/// `let 𝑖 = members in box(groupby_values(𝑖, 𝑖(__elem), λ _ → 1, sum))`. The image is bound by
/// name, so its change at the written position is the group's member change.
fn count_definition(members: Expr, ty: &Type) -> Expr {
    let name = Name::fresh("__view_image");
    let values = typed::var(&name, members.ty.clone());
    let Some(positions) = members.ty.domain() else {
        unreachable!("a collection has a domain")
    };
    let key = typed::apply(typed::var(&Name::elem(), positions), values.duplicate());
    let groups = typed::groupby_values(
        values,
        &key,
        |_| typed::int(1),
        |group| typed::aggregate(AggregateKind::Sum, group),
    );
    typed::let_(&name, members, typed::boxed(groups, ty.clone()))
}

/// The image `𝑖` of a keys predicate `__elem ▷ (𝑖 ▷ collection_contains)`.
fn key_image(predicate: &Expr) -> Option<&Expr> {
    let TypedExprNode::Apply { function, argument } = &predicate.node else {
        return None;
    };
    let TypedExprNode::Var(e) = &argument.node else {
        return None;
    };
    let TypedExprNode::Apply {
        function: contains,
        argument: image,
    } = &function.node
    else {
        return None;
    };
    (*e == Name::elem()
        && matches!(
            contains.node,
            TypedExprNode::Builtin(Builtin::CollectionContains)
        ))
    .then_some(&**image)
}

/// `(𝐴₀(𝑓₀), …, 𝐴ₙ(𝑓ₙ))` over one domain as the folds and their common input
/// `λ 𝑖 → (𝑓₀(𝑖), …, 𝑓ₙ(𝑖))`. Equality of the domains includes the group and all filters.
fn tuple_members(e: &Expr) -> Option<(Vec<AggregateKind>, Expr)> {
    if !matches!(e.ty.peel_refinements(), Type::Tuple(_)) {
        return None;
    }
    let mut term = copy(e);
    while let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = term.node
    {
        term = crate::ccl::subst::Subst::discharge_env_in_place(
            *body,
            &HashMap::from([(binding.name, *bound_expr)]),
            Ids::Fresh,
        );
    }
    let TypedExprNode::Tuple(fields) = term.node else {
        return None;
    };
    let mut kinds = Vec::new();
    let mut members = Vec::new();
    let index = Name::fresh("__view_member");
    let mut domain = None;
    for field in fields {
        let TypedExprNode::Aggregate { kind, input } = field.node else {
            return None;
        };
        if !matches!(
            kind,
            AggregateKind::Max | AggregateKind::Min | AggregateKind::Sum
        ) {
            return None;
        }
        let TypedExprNode::Lambda { params, body } = &input.node else {
            return None;
        };
        let [p] = params.as_slice() else { return None };
        if domain.get_or_insert_with(|| p.ty.clone()) != &p.ty {
            return None;
        }
        kinds.push(kind);
        members.push(beta(crate::ccl::inline::substitute_argument(
            (**body).duplicate(),
            p.duplicate(),
            typed::var(&index, p.ty.clone()),
        )));
    }
    let domain = domain?;
    let values = typed::tuple(members);
    let ty = Type::data_fun(domain.clone(), values.ty.clone());
    Some((
        kinds,
        typed::data_lambda_of(typed::binding(index, domain), values, ty),
    ))
}

/// `𝑛` where `opt` is `some(𝑛)`, else `0`.
/// The members of each group of `part`'s `Max` or `Min` over groups, by their positions: the
/// view `groupby(𝑥, 𝑘, λ 𝑖 → 𝑏(𝑖))`, boxed at `ty`, where the aggregate is `Agg(λ 𝑖 → 𝑏(𝑖))`
/// over the group of the positions of `𝑥` refined by `𝑘 == 𝑟`. This is the aggregate's attached
/// state (`src/ccl/design/incremental.md`, "The state rule"), a view of the sources the same
/// walk maintains. `None` when `part` has no such aggregate, or when its members' values read
/// the group's key.
pub(super) fn members_term(part: &Expr, ty: &Type) -> Option<Expr> {
    /// The first data lambda over keys, its parameter and its body, and the `let`s around it.
    fn keys_lambda<'e>(
        e: &'e Expr,
        lets: &mut Vec<(&'e TypedBinding, &'e Expr)>,
    ) -> Option<(&'e TypedBinding, &'e Expr)> {
        if let TypedExprNode::Lambda { params, body } = &e.node
            && is_data(&e.ty)
            && let [param] = params.as_slice()
            && !matches!(param.ty.peel_refinements(), Type::WitnessProjection(_))
        {
            return Some((param, body));
        }
        if let TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } = &e.node
        {
            if let Some(found) = keys_lambda(bound_expr, lets) {
                return Some(found);
            }
            lets.push((binding, bound_expr));
            if let Some(found) = keys_lambda(body, lets) {
                return Some(found);
            }
            lets.pop();
            return None;
        }
        let mut found = None;
        e.walk_children(|c| {
            if found.is_none() {
                found = keys_lambda(c, lets);
            }
        });
        found
    }
    /// The first `Max` or `Min` over a group refined by an equality with `position`.
    fn extreme<'e>(e: &'e Expr, position: &Name) -> Option<(&'e Expr, &'e Expr)> {
        if let TypedExprNode::Aggregate {
            input,
            kind: AggregateKind::Max | AggregateKind::Min,
        } = &e.node
            && let Some((_, predicates)) = refined_domain(lambda_of(input))
            && let Some(key) = predicates.iter().find_map(|q| equated_with(q, position))
        {
            return Some((key, lambda_of(input)));
        }
        let mut found = None;
        e.walk_children(|c| {
            if found.is_none() {
                found = extreme(c, position);
            }
        });
        found
    }
    let part = beta(copy(part));
    // The `let`s around the groups, which the members read as the part does.
    let mut lets = Vec::new();
    let (param, body) = keys_lambda(&part, &mut lets)?;
    let combined = tuple_members(body);
    let (key, input) = if let Some((_, input)) = &combined {
        let (_, predicates) = refined_domain(input)?;
        (
            predicates
                .into_iter()
                .find_map(|p| equated_with(p, &param.name))?,
            input,
        )
    } else {
        extreme(body, &param.name)?
    };
    let (Some((base, _)), TypedExprNode::Lambda { params, body }) =
        (refined_domain(input), &input.node)
    else {
        return None;
    };
    if !matches!(base.peel_refinements(), Type::WitnessProjection(_)) {
        return None;
    }
    // The collection grouped is the one the key reads at the member's position: the source, or
    // a filter of it, whose domain refines the source's positions.
    let source = key_source(key)?;
    let [member] = params.as_slice() else {
        return None;
    };
    // The member's own type names the group's key, which the position read in its place does not.
    let value = through_casts((**body).duplicate());
    if crate::ccl::ccl_utils::free_names_in_value(&value).contains(&param.name) {
        return None;
    }
    let group_ty = ty.peel_refinements().codomain()?;
    let members = typed::groupby(
        &source,
        key,
        |position| {
            beta(crate::ccl::inline::substitute_argument(
                value,
                member.duplicate(),
                position,
            ))
        },
        |group| typed::boxed(group, group_ty),
    );
    let mut members = typed::boxed(members, ty.clone());
    for (binding, bound) in lets.into_iter().rev() {
        if crate::ccl::ccl_utils::free_names(&members).contains(&binding.name) {
            members = Expr::let_in(binding.duplicate(), bound.duplicate(), members)
                .absorbing_children_capabilities();
        }
    }
    Some(members)
}

/// The collection `𝑦` that `key` reads at `__elem`, as `__elem ▷ 𝑦` or `__elem ▷ (𝑦 ▷ unbox)`.
fn key_source(key: &Expr) -> Option<Expr> {
    if let TypedExprNode::Apply { function, argument } = &key.node
        && matches!(&argument.node, TypedExprNode::Var(n) if n.is_elem())
    {
        return match &function.node {
            TypedExprNode::Var(_) => Some((**function).duplicate()),
            TypedExprNode::Apply {
                function: unbox,
                argument: y,
            } if matches!(unbox.node, TypedExprNode::Builtin(Builtin::Unbox))
                && matches!(y.node, TypedExprNode::Var(_)) =>
            {
                Some((**y).duplicate())
            }
            _ => None,
        };
    }
    let mut found = None;
    key.walk_children(|c| {
        if found.is_none() {
            found = key_source(c);
        }
    });
    found
}

/// `term` with each `𝑖 ▷ cast(λ 𝑗 → 𝑒)` at a variable `𝑖` reduced to `𝑒[𝑗 := 𝑖]`: a group's
/// member read at its position.
fn through_casts(term: Expr) -> Expr {
    let mut term = term;
    term.map_children(through_casts);
    match term.node {
        TypedExprNode::Apply { function, argument }
            if matches!(argument.node, TypedExprNode::Var(_))
                && matches!(&function.node, TypedExprNode::Cast { value, .. }
                    if matches!(&value.node, TypedExprNode::Lambda { params, .. } if params.len() == 1)) =>
        {
            let TypedExprNode::Cast { value, .. } = function.node else {
                unreachable!("matched a cast")
            };
            let TypedExprNode::Lambda { mut params, body } = value.node else {
                unreachable!("matched a lambda")
            };
            let param = params.pop().expect("one parameter");
            through_casts(crate::ccl::inline::substitute_argument(
                *body, param, *argument,
            ))
        }
        node => {
            term.node = node;
            term.absorbing_children_capabilities()
        }
    }
}

pub(super) fn payload_or_zero(opt: Expr, option: &Rc<NominalDecl>) -> Expr {
    let n = Name::fresh("__view_n");
    let int = Type::Base(crate::ccl::BaseType::Int);
    typed::match_option(opt, &n, typed::var(&n, int), typed::int(0), option)
}

/// Whether `ty` is a data function, the type of a collection.
fn is_data(ty: &Type) -> bool {
    matches!(
        ty.peel_refinements(),
        Type::Fun {
            fun_kind: crate::ccl::FunKind::Data(_),
            ..
        }
    )
}

/// `term` with each `position ▷ 𝑦` and `position ▷ (𝑦 ▷ unbox)`, for `(𝑦, 𝑣)` in `sources`,
/// replaced by `𝑣`, and each remaining `position` by `key`.
fn replace_position(term: Expr, sources: &[(Name, Expr)], position: &Name, key: &Expr) -> Expr {
    let source_read = |f: &Expr| -> Option<&Expr> {
        let read = match &f.node {
            TypedExprNode::Var(y) => y,
            TypedExprNode::Apply { function, argument }
                if matches!(function.node, TypedExprNode::Builtin(Builtin::Unbox)) =>
            {
                match &argument.node {
                    TypedExprNode::Var(y) => y,
                    _ => return None,
                }
            }
            _ => return None,
        };
        sources.iter().find(|(y, _)| y == read).map(|(_, v)| v)
    };
    match &term.node {
        TypedExprNode::Apply { function, argument }
            if matches!(&argument.node, TypedExprNode::Var(r) if r == position)
                && source_read(function).is_some() =>
        {
            source_read(function)
                .expect("matched a source read")
                .duplicate()
        }
        TypedExprNode::Var(r) if r == position => key.duplicate(),
        // A changed collection's positions read at this one: the position itself, present
        // where the collection's entry is, which the side's match on that entry decides.
        TypedExprNode::Apply { function, argument }
            if matches!(&argument.node, TypedExprNode::Var(r) if r == position)
                && matches!(&function.node, TypedExprNode::Apply { function: positions, argument: of }
                    if matches!(positions.node, TypedExprNode::Builtin(Builtin::MapDomain))
                        && source_read(of).is_some()) =>
        {
            key.duplicate()
        }
        // A data lambda over the same positions read at this one, as a nested comprehension's
        // inner collection or a group's members are: its body at the position.
        TypedExprNode::Apply { function, argument }
            if is_data(&function.ty)
                && matches!(&lambda_of(function).node, TypedExprNode::Lambda { params, .. } if params.len() == 1)
                && matches!(&argument.node, TypedExprNode::Var(r) if r == position) =>
        {
            let TypedExprNode::Apply { function, .. } = term.node else {
                unreachable!("matched an application")
            };
            let function = match function.node {
                TypedExprNode::Cast { value, .. } => value,
                _ => function,
            };
            let TypedExprNode::Lambda { params, body } = function.node else {
                unreachable!("matched a lambda")
            };
            replace_position(*body, sources, &params[0].name, key)
        }
        _ => {
            let mut term = term;
            term.map_children(|c| replace_position(c, sources, position, key));
            term.absorbing_children_capabilities()
        }
    }
}

/// Whether `e` reads `cell` only by lookups `(𝑎, 𝑘) ▷ lookup?` of binders `𝑎` of reads of it,
/// pushing each lookup's node and its key, with the `let`s in scope around it substituted.
/// `binders` holds the binders of reads of `cell` in scope, and `defs` the definitions of the
/// other `let`s.
fn lookups_of(
    e: &Expr,
    cell: &Name,
    binders: &mut Vec<Name>,
    defs: &mut HashMap<Name, Expr>,
    out: &mut Vec<(NodeId, Expr)>,
) -> bool {
    match &e.node {
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => {
            let reads_cell = matches!(&bound_expr.node, TypedExprNode::Var(c) if c == cell);
            if reads_cell {
                binders.push(binding.name.clone());
            } else {
                if !lookups_of(bound_expr, cell, binders, defs, out) {
                    return false;
                }
                let def = crate::ccl::subst::Subst::discharge_env_in_place(
                    (**bound_expr).duplicate(),
                    defs,
                    Ids::Fresh,
                );
                defs.insert(binding.name.clone(), def);
            }
            let ok = lookups_of(body, cell, binders, defs, out);
            if reads_cell {
                binders.pop();
            } else {
                defs.remove(&binding.name);
            }
            ok
        }
        TypedExprNode::Apply { function, argument }
            if matches!(
                function.node,
                TypedExprNode::Builtin(Builtin::LookupChecked)
            ) =>
        {
            if let TypedExprNode::Tuple(parts) = &argument.node
                && let [collection, key] = parts.as_slice()
                && matches!(&collection.node, TypedExprNode::Var(a) if binders.contains(a))
            {
                if !lookups_of(key, cell, binders, defs, out) {
                    return false;
                }
                let key = crate::ccl::subst::Subst::discharge_env_in_place(
                    key.duplicate(),
                    defs,
                    Ids::Fresh,
                );
                out.push((e.node_id(), key));
                return true;
            }
            let mut ok = true;
            e.walk_children(|c| ok = ok && lookups_of(c, cell, binders, defs, out));
            ok
        }
        TypedExprNode::Var(n) if n == cell || binders.contains(n) => false,
        _ => {
            let mut ok = true;
            e.walk_children(|c| ok = ok && lookups_of(c, cell, binders, defs, out));
            ok
        }
    }
}

/// A lookup of a cell at a key that a position of another cell's collection computes: the
/// second row of `src/ccl/design/incremental.md`, "Support".
pub(super) struct LookupSite {
    /// The cell whose positions compute the key.
    pub source: Name,
    /// The key, as [`Shared::index_key`] states it.
    pub key: Expr,
}

/// Each lookup of `cell` in `part`, with the `let`s of `scope` around it, where the part reads
/// `cell` only by lookups at keys that positions of another cell's collection compute: in the
/// body of a data lambda over those positions, or in a predicate refining them. The part's value
/// then depends on `cell` only at those keys, so a write of `cell` at `𝑠` changes it only at the
/// positions an index by each key holds for `𝑠`. `None` where the part reads `cell` otherwise.
pub(super) fn lookup_sites(
    part: &Expr,
    scope: &[(TypedBinding, Expr)],
    cell: &Name,
    shared: &Shared,
) -> Option<Vec<LookupSite>> {
    struct Walk<'a> {
        cell: &'a Name,
        shared: &'a Shared,
        /// The binders of reads of `cell`.
        looked_up: Vec<Name>,
        /// The binders of reads of other cells, and the cell each reads.
        reads: HashMap<Name, Name>,
        /// The definitions of the other `let`s, which a key is read through.
        defs: HashMap<Name, Expr>,
        /// The positions in scope, innermost last: each binder and the read binder of the cell
        /// whose positions it ranges over.
        positions: Vec<(TypedBinding, Name)>,
        outside: HashSet<Name>,
        sites: Vec<LookupSite>,
    }
    impl Walk<'_> {
        /// The read binder of the cell whose positions `ty` ranges over, if any.
        fn positions_of(&self, ty: &Type) -> Option<Name> {
            match ty.peel_refinements() {
                Type::WitnessProjection(p) if p.position == 0 => match &p.term.node {
                    TypedExprNode::Var(src) if self.reads.contains_key(src) => Some(src.clone()),
                    _ => None,
                },
                _ => None,
            }
        }

        /// The predicates refining the domain `ty`, each walked with `__elem` the position
        /// where the domain ranges over a cell's positions.
        fn domain(&mut self, ty: &Type) -> bool {
            let Type::Refinement(_, refinements) = ty else {
                return true;
            };
            let src = self.positions_of(ty);
            for r in refinements.iter() {
                if let Some(src) = &src {
                    self.positions
                        .push((typed::binding(Name::elem(), ty.clone()), src.clone()));
                }
                let ok = self.go(&beta(copy(&r.predicate)));
                if src.is_some() {
                    self.positions.pop();
                }
                if !ok {
                    return false;
                }
            }
            true
        }

        fn let_(&mut self, binding: &TypedBinding, bound: &Expr) -> bool {
            match &bound.node {
                TypedExprNode::Var(c) if bound.ty.history_parts().is_some() => {
                    if c == self.cell {
                        self.looked_up.push(binding.name.clone());
                    } else {
                        self.reads.insert(binding.name.clone(), c.clone());
                    }
                    true
                }
                _ => {
                    if !self.go(bound) {
                        return false;
                    }
                    let def = crate::ccl::subst::Subst::discharge_env_in_place(
                        bound.duplicate(),
                        &self.defs,
                        Ids::Fresh,
                    );
                    self.defs.insert(binding.name.clone(), def);
                    true
                }
            }
        }

        fn go(&mut self, e: &Expr) -> bool {
            match &e.node {
                TypedExprNode::Let {
                    binding,
                    bound_expr,
                    body,
                } => self.let_(binding, bound_expr) && self.go(body),
                TypedExprNode::Lambda { params, body } if is_data(&e.ty) => {
                    let [param] = params.as_slice() else {
                        return self.children(e);
                    };
                    if !self.domain(&param.ty) {
                        return false;
                    }
                    let src = self.positions_of(&param.ty);
                    if let Some(src) = &src {
                        self.positions.push((param.duplicate(), src.clone()));
                    }
                    let ok = self.go(body);
                    if src.is_some() {
                        self.positions.pop();
                    }
                    ok
                }
                TypedExprNode::Cast { value, target } => {
                    target.domain().is_none_or(|d| self.domain(&d)) && self.go(value)
                }
                TypedExprNode::Apply { function, argument }
                    if matches!(
                        function.node,
                        TypedExprNode::Builtin(Builtin::LookupChecked)
                    ) && let TypedExprNode::Tuple(parts) = &argument.node
                        && let [collection, key] = parts.as_slice()
                        && matches!(&collection.node, TypedExprNode::Var(a) if self.looked_up.contains(a)) =>
                {
                    if !self.go(key) {
                        return false;
                    }
                    let Some((position, src)) = self.positions.last() else {
                        return false;
                    };
                    let key = crate::ccl::subst::Subst::discharge_env_in_place(
                        key.duplicate(),
                        &self.defs,
                        Ids::Fresh,
                    );
                    let source = self.reads[src].clone();
                    let Some(key) =
                        self.shared
                            .index_key(&key, position, src, &source, &self.outside)
                    else {
                        return false;
                    };
                    if !self.sites.iter().any(|s| {
                        s.source == source && crate::ccl::ty::eq_term_modulo_ty_slots(&s.key, &key)
                    }) {
                        self.sites.push(LookupSite { source, key });
                    }
                    true
                }
                TypedExprNode::Var(n) => n != self.cell && !self.looked_up.contains(n),
                _ => self.children(e),
            }
        }

        fn children(&mut self, e: &Expr) -> bool {
            let mut ok = true;
            e.walk_children(|c| ok = ok && self.go(c));
            ok
        }
    }
    let bound_in_scope: HashSet<&Name> = scope.iter().map(|(b, _)| &b.name).collect();
    let outside = crate::ccl::ccl_utils::free_names(part)
        .into_iter()
        .filter(|n| !bound_in_scope.contains(n) && !shared.histories.contains_key(n))
        .collect();
    let mut walk = Walk {
        cell,
        shared,
        looked_up: Vec::new(),
        reads: HashMap::new(),
        defs: HashMap::new(),
        positions: Vec::new(),
        outside,
        sites: Vec::new(),
    };
    // The `let`s the part reads, through one another.
    let mut needed: HashSet<Name> = crate::ccl::ccl_utils::free_names(part)
        .into_iter()
        .collect();
    let mut read = vec![false; scope.len()];
    for (i, (binding, bound)) in scope.iter().enumerate().rev() {
        if needed.contains(&binding.name) {
            needed.extend(crate::ccl::ccl_utils::free_names(bound));
            read[i] = true;
        }
    }
    for ((binding, bound), read) in scope.iter().zip(read) {
        if read && !walk.let_(binding, bound) {
            return None;
        }
    }
    walk.go(&beta(copy(part))).then_some(walk.sites)
}

/// `e` with each lookup `(𝑎, 𝑘) ▷ lookup?` of a binder `𝑎` of a read of `cell` replaced by
/// `entry`.
fn replace_lookups(e: Expr, cell: &Name, entry: &Expr) -> Expr {
    fn go(e: Expr, cell: &Name, binders: &mut Vec<Name>, entry: &Expr) -> Expr {
        if let TypedExprNode::Apply { function, argument } = &e.node
            && matches!(
                function.node,
                TypedExprNode::Builtin(Builtin::LookupChecked)
            )
            && let TypedExprNode::Tuple(parts) = &argument.node
            && matches!(parts.first().map(|c| &c.node), Some(TypedExprNode::Var(a)) if binders.contains(a))
        {
            return copy(entry);
        }
        let mut e = e;
        let pushed = match &e.node {
            TypedExprNode::Let {
                binding,
                bound_expr,
                ..
            } if matches!(&bound_expr.node, TypedExprNode::Var(c) if c == cell) => {
                binders.push(binding.name.clone());
                true
            }
            _ => false,
        };
        e.map_children(|c| go(c, cell, binders, entry));
        if pushed && let Some(binder) = binders.pop() {
            // A type that stated a fact about a replaced lookup no longer describes the term.
            crate::ccl::subst::forget_in_types(&mut e, &HashSet::from([binder]));
        }
        e.absorbing_children_capabilities()
    }
    go(e, cell, &mut Vec::new(), entry)
}

/// `e` without each `let 𝑥 ^= 𝑐` of a cell whose binder its body no longer reads.
pub(super) fn drop_unread_cell_reads(e: Expr) -> Expr {
    let mut e = e;
    e.map_children(drop_unread_cell_reads);
    if let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = &e.node
        && matches!(bound_expr.node, TypedExprNode::Var(_))
        && bound_expr.ty.history_parts().is_some()
        && !crate::ccl::ccl_utils::free_names(body).contains(&binding.name)
    {
        let TypedExprNode::Let { body, .. } = e.node else {
            unreachable!("matched a `let`")
        };
        return *body;
    }
    e.absorbing_children_capabilities()
}

/// `λ 𝑟 : 𝐷 → Sum(𝑏)` for a curried collection `λ 𝑟 : 𝐷 → 𝑏`, or the same cast of it where a
/// guard on the outer generator casts it.
fn summed_levels(curried: &Expr) -> Option<Expr> {
    match &curried.node {
        TypedExprNode::Lambda { params, body } if is_data(&curried.ty) && params.len() == 1 => {
            if !is_data(body.ty.peel_refinements()) {
                return None;
            }
            let inner = typed::aggregate(AggregateKind::Sum, (**body).duplicate());
            let ty = Type::data_fun(params[0].ty.clone(), inner.ty.clone());
            Some(typed::data_lambda_of(params[0].duplicate(), inner, ty))
        }
        TypedExprNode::Cast { value, target } => {
            let levels = summed_levels(value)?;
            let domain = target.domain()?;
            let Some(value_ty) = levels.ty.peel_refinements().codomain() else {
                unreachable!("a data lambda has a codomain")
            };
            let target = Type::data_fun(domain, value_ty);
            Some(
                Expr::cast(levels, target.clone())
                    .with_ty(target)
                    .absorbing_children_capabilities(),
            )
        }
        _ => None,
    }
}

/// A sum over two generators over the reads `a` of `cell_a` and `b` of `cell_b`: the outer
/// position `i`, the inner position `j`, the element `body` and the `filter`, each over `i` and
/// `j`.
struct JoinShape {
    i: TypedBinding,
    j: TypedBinding,
    body: Expr,
    filter: Expr,
    a: Name,
    b: Name,
    cell_a: Name,
    cell_b: Name,
}

/// The [`JoinShape`] of the input of a `Sum`, in either form lowering gives a sum over two
/// generators: the flattened nest `cast(𝑓 ▷ uncurry, {(𝑖, 𝑗) | 𝑝(𝑖, 𝑗)})`, or a sum per outer
/// element, `λ 𝑖 → Sum(cast(λ 𝑗 → 𝑓, {𝑗 | 𝑝(𝑖, 𝑗)}))`, whose domains may each be filtered.
/// `reads` names the cell each read in scope reads; a read bound inside the outer element is
/// found there.
fn join_shape(input: &Expr, reads: &HashMap<Name, Name>) -> Option<JoinShape> {
    let source_of = |param: &TypedBinding| match param.ty.peel_refinements() {
        Type::WitnessProjection(w) if w.position == 0 => match &w.term.node {
            TypedExprNode::Var(src) => Some(src.clone()),
            _ => None,
        },
        _ => None,
    };
    let at = |predicate: &Expr, position: &TypedBinding| {
        beta(crate::ccl::inline::substitute_argument(
            copy(predicate),
            typed::binding(Name::elem(), position.ty.clone()),
            typed::var(&position.name, position.ty.clone()),
        ))
    };
    let conjunction = |predicates: Vec<Expr>| {
        predicates
            .into_iter()
            .reduce(and)
            .unwrap_or_else(|| typed::bool(true))
    };
    let mut local = HashMap::new();
    let (i, j, body, filter) = match &input.node {
        TypedExprNode::Cast { value, .. }
            if matches!(&value.node, TypedExprNode::Apply { function, .. }
                if matches!(function.node, TypedExprNode::Builtin(Builtin::Uncurry(2)))) =>
        {
            let TypedExprNode::Apply { argument, .. } = &value.node else {
                unreachable!("matched an application")
            };
            let (_, predicates) = refined_domain(input)?;
            let [predicate] = predicates.as_slice() else {
                return None;
            };
            let f = beta(copy(argument));
            let p = beta(uncurried_body(predicate)?);
            let (i, j, body) = two_levels(&f)?;
            let (pi, pj, filter) = two_levels(&p)?;
            let filter = crate::ccl::inline::substitute_argument(
                crate::ccl::inline::substitute_argument(
                    filter.duplicate(),
                    pi.duplicate(),
                    typed::var(&i.name, i.ty.clone()),
                ),
                pj.duplicate(),
                typed::var(&j.name, j.ty.clone()),
            );
            (i.duplicate(), j.duplicate(), body.duplicate(), filter)
        }
        _ => {
            let outer = beta(copy(lambda_of(input)));
            let TypedExprNode::Lambda { params, body } = &outer.node else {
                return None;
            };
            let [i] = params.as_slice() else {
                return None;
            };
            let mut outer_filter: Vec<Expr> = refined_domain(input)
                .map(|(_, ps)| ps.into_iter().map(|p| at(p, i)).collect())
                .unwrap_or_default();
            // The reads of cells the outer element binds, and the `let`s naming its value,
            // which the element and the filter read in their place.
            let mut inner = body.as_ref();
            let mut values = Vec::new();
            while let TypedExprNode::Let {
                binding,
                bound_expr,
                body,
            } = &inner.node
            {
                match &bound_expr.node {
                    TypedExprNode::Var(cell) if bound_expr.ty.history_parts().is_some() => {
                        local.insert(binding.name.clone(), cell.clone());
                    }
                    _ => values.push((binding, bound_expr)),
                }
                inner = body;
            }
            let TypedExprNode::Aggregate {
                input: inner_input,
                kind: AggregateKind::Sum,
            } = &inner.node
            else {
                return None;
            };
            let TypedExprNode::Lambda { params, body } = &lambda_of(inner_input).node else {
                return None;
            };
            let [j] = params.as_slice() else {
                return None;
            };
            if let Some((_, ps)) = refined_domain(inner_input) {
                outer_filter.extend(ps.into_iter().map(|p| at(p, j)));
            }
            let read_values = |mut term: Expr| {
                for (binding, bound) in values.iter().rev() {
                    term = crate::ccl::inline::substitute_argument(
                        term,
                        binding.duplicate(),
                        copy(bound),
                    );
                }
                term
            };
            (
                i.duplicate(),
                j.duplicate(),
                read_values(beta(copy(body))),
                beta(read_values(conjunction(outer_filter))),
            )
        }
    };
    let (a, b) = (source_of(&i)?, source_of(&j)?);
    let cell = |n: &Name| reads.get(n).or_else(|| local.get(n)).cloned();
    let (cell_a, cell_b) = (cell(&a)?, cell(&b)?);
    Some(JoinShape {
        i,
        j,
        body,
        filter,
        a,
        b,
        cell_a,
        cell_b,
    })
}

/// The pair predicate `𝑔` of a predicate `__elem ▷ (𝑔 ▷ uncurry)` over a nest's pairs.
fn uncurried_body(predicate: &Expr) -> Option<Expr> {
    let TypedExprNode::Apply { function, argument } = &predicate.node else {
        return None;
    };
    if !matches!(&argument.node, TypedExprNode::Var(n) if n.is_elem()) {
        return None;
    }
    let TypedExprNode::Apply {
        function: uncurry,
        argument: g,
    } = &function.node
    else {
        return None;
    };
    matches!(uncurry.node, TypedExprNode::Builtin(Builtin::Uncurry(2))).then(|| copy(g))
}

/// The parameters and body of `λ 𝑖 → λ 𝑗 → body`, each lambda over one parameter.
fn two_levels(e: &Expr) -> Option<(&TypedBinding, &TypedBinding, &Expr)> {
    let TypedExprNode::Lambda { params, body } = &e.node else {
        return None;
    };
    let [i] = params.as_slice() else {
        return None;
    };
    let TypedExprNode::Lambda { params, body } = &body.node else {
        return None;
    };
    let [j] = params.as_slice() else {
        return None;
    };
    Some((i, j, body))
}

/// Whether a type in `e` reads one of `names`.
fn types_read(e: &Expr, names: &HashSet<Name>) -> bool {
    let mut found = false;
    e.walk_type_slots(|ty| {
        found = found
            || crate::ccl::subst::type_free_vars(ty)
                .iter()
                .any(|n| names.contains(n))
    });
    found || e.any_child(|c| types_read(c, names))
}

/// The conjuncts of `p`, a tree of `and`s and of conditionals `{ 𝑐 → 𝑥; true → false }`, the
/// form a filter conjoined with a domain's predicate takes. A `let` around a conjunction is
/// substituted into it.
fn split_conjuncts(p: Expr, out: &mut Vec<Expr>) {
    let is_bool = |e: &Expr, b: bool| matches!(&e.node, TypedExprNode::Lit(crate::ccl::Lit::Bool(v)) if *v == b);
    if let TypedExprNode::Case {
        scrutinee: None,
        branches,
        ..
    } = &p.node
        && let [first, rest] = branches.as_slice()
        && first.pattern.is_none()
        && rest.pattern.is_none()
        && is_bool(&rest.guard, true)
        && is_bool(&rest.body, false)
    {
        split_conjuncts(first.guard.duplicate(), out);
        split_conjuncts(first.body.duplicate(), out);
        return;
    }
    if let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = p.node
    {
        let env = HashMap::from([(binding.name, *bound_expr)]);
        let body = crate::ccl::subst::Subst::discharge_env_in_place(*body, &env, Ids::Fresh);
        split_conjuncts(beta(body), out);
        return;
    }
    match p.node {
        TypedExprNode::BinOp {
            left,
            op:
                BinOpKind::BoolLogic(
                    crate::ccl::ops::LogicKind::And | crate::ccl::ops::LogicKind::AndRefined,
                ),
            right,
            ..
        } => {
            split_conjuncts(*left, out);
            split_conjuncts(*right, out);
        }
        node => out.push(Expr { node, ..p }),
    }
}

/// The lambda a cast re-views, or `e` itself.
fn lambda_of(e: &Expr) -> &Expr {
    match &e.node {
        TypedExprNode::Cast { value, .. } => value,
        _ => e,
    }
}

/// `term` with each compute lambda applied to an argument reduced: the element function of a
/// comprehension applied to the entry's value, whose parameter's type names the source's
/// positions, which the value does not have.
fn beta(term: Expr) -> Expr {
    let mut term = term;
    term.map_children(beta);
    match term.node {
        TypedExprNode::Apply { function, argument }
            if (!is_data(&function.ty) || matches!(argument.node, TypedExprNode::Var(_)))
                && matches!(&function.node, TypedExprNode::Lambda { params, .. } if params.len() == 1) =>
        {
            let TypedExprNode::Lambda { mut params, body } = function.node else {
                unreachable!("matched a lambda")
            };
            let param = params.pop().expect("one parameter");
            beta(crate::ccl::inline::substitute_argument(
                *body, param, *argument,
            ))
        }
        node => {
            term.node = node;
            term.absorbing_children_capabilities()
        }
    }
}

/// How a diagnostic names an aggregate.
pub(super) fn aggregate_name(kind: AggregateKind) -> &'static str {
    match kind {
        AggregateKind::Sum => "`sum`",
        AggregateKind::Max => "`max`",
        AggregateKind::Min => "`min`",
        AggregateKind::Drain => "a set's deduplication",
        AggregateKind::Sole => "a map's construction",
    }
}

/// How a diagnostic names a node.
pub(super) fn construct_name(node: &TypedExprNode) -> &'static str {
    match node {
        TypedExprNode::MutWrite { .. } | TypedExprNode::ExprStmt { .. } => "a statement",
        TypedExprNode::Lambda { .. } => "a function",
        TypedExprNode::Case { .. } => "a conditional",
        TypedExprNode::BinOp { .. } | TypedExprNode::UnaryOp(..) => "an operator",
        TypedExprNode::Record(_) | TypedExprNode::Tuple(_) => "a record",
        TypedExprNode::List(_) => "a list",
        TypedExprNode::Cast { .. } => "a comprehension",
        TypedExprNode::Apply { .. } => "a call",
        TypedExprNode::Aggregate { .. } => "an aggregate",
        _ => "an expression",
    }
}

/// Two generators whose inner collection is a field of the outer element. The
/// collection of pairs is independent of any lookups in the element expression.
pub(super) struct Flatten {
    pub outer: Expr,
    pub item_source: Expr,
    pub pairs: Expr,
    pub key_ty: Type,
    pub map: Expr,
}

/// Separate the enumeration from the element function in
/// `uncurry(λ 𝑖 → 𝑖 ▷ 𝑚 ▷ (λ 𝑥 → let 𝑡 = 𝑔(𝑥) in λ 𝑗 → 𝑗 ▷ unbox(𝑡) ▷ (λ 𝑦 → 𝑓(𝑥, 𝑦))))`.
/// The item source depends only on the outer element. Each generator ranges over all
/// positions of the collection it reads.
pub(super) fn flatten(e: &Expr) -> Option<Flatten> {
    fn bound(d: &Type) -> Option<Type> {
        let Type::WitnessProjection(p) = d.peel_refinements() else {
            return None;
        };
        match p.witness()?.type_kind() {
            crate::ccl::TypeKind::LosslessSubtypesOf(t) => Some(*t),
            crate::ccl::TypeKind::UIntRanges => Some(Type::Base(crate::ccl::BaseType::Int)),
            _ => None,
        }
    }
    let TypedExprNode::Apply { function, argument } = &e.node else {
        return None;
    };
    if !matches!(function.node, TypedExprNode::Builtin(Builtin::Uncurry(2))) {
        return None;
    }
    let domain = e.ty.domain()?;
    let Type::DepTuple(levels) = &domain else {
        return None;
    };
    let [(_, first), (_, second)] = levels.as_slice() else {
        return None;
    };
    let key_ty = Type::tuple(vec![bound(first)?, bound(second)?]);
    let TypedExprNode::Lambda { params, body } = &argument.node else {
        return None;
    };
    let [i] = params.as_slice() else { return None };
    // Naming the outer element before applying its mapper has no effect on its positions.
    let outer_value_ty = body.ty.clone();
    let mut call = (**body).duplicate();
    while let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = call.node
    {
        call = crate::ccl::subst::Subst::discharge_env_in_place(
            *body,
            &HashMap::from([(binding.name, *bound_expr)]),
            Ids::Fresh,
        );
    }
    let TypedExprNode::Apply {
        function: outer_map,
        argument: element,
    } = call.node
    else {
        return None;
    };
    let TypedExprNode::Apply {
        function: outer,
        argument: position,
    } = &element.node
    else {
        return None;
    };
    if !matches!(&position.node,TypedExprNode::Var(n) if n==&i.name) || outer.ty.domain()? != i.ty {
        return None;
    }
    let outer = (**outer).duplicate();
    let TypedExprNode::Lambda { params, body } = &outer_map.node else {
        return None;
    };
    let inner_ty = body.ty.clone();
    let [x] = params.as_slice() else { return None };
    let TypedExprNode::Let {
        binding: items,
        bound_expr: source,
        body: inner,
    } = &body.node
    else {
        return None;
    };
    if !is_total(source)
        || crate::ccl::ccl_utils::free_names(source)
            != std::collections::BTreeSet::from([x.name.clone()])
    {
        return None;
    }
    let TypedExprNode::Lambda { params, body } = &inner.node else {
        return None;
    };
    let [j] = params.as_slice() else { return None };
    let TypedExprNode::Apply {
        function: inner_map,
        argument: item,
    } = &body.node
    else {
        return None;
    };
    let TypedExprNode::Lambda {
        params,
        body: value,
    } = &inner_map.node
    else {
        return None;
    };
    let [y] = params.as_slice() else { return None };
    // The value function receives only the elements. A reference to either
    // position or the local collection would escape its binder on extraction.
    if [&i.name, &items.name, &j.name]
        .into_iter()
        .any(|n| crate::ccl::ccl_utils::is_free(n, value))
    {
        return None;
    }
    let expected = typed::unbox(typed::var(&items.name, items.ty.clone()));
    if j.ty != expected.ty.domain()?
        || !crate::ccl::ty::eq_term_modulo_ty_slots(
            item,
            &typed::apply(typed::var(&j.name, j.ty.clone()), expected),
        )
    {
        return None;
    }
    let pair = typed::tuple(vec![
        typed::var(&x.name, x.ty.clone()),
        typed::var(&y.name, y.ty.clone()),
    ]);
    let pair_ty = pair.ty.clone();
    let row = Name::fresh("__view_pair");
    let env = HashMap::from([
        (x.name.clone(), Expr::projection(&row, &pair_ty, 0)),
        (y.name.clone(), Expr::projection(&row, &pair_ty, 1)),
    ]);
    let element_fn =
        crate::ccl::subst::Subst::discharge_env_in_place((**value).duplicate(), &env, Ids::Fresh);
    let map = typed::lambda(vec![(row, pair_ty.clone())], element_fn);
    let item_source = typed::lambda(vec![(x.name.clone(), x.ty.clone())], (**source).duplicate());
    // Retain each dependent domain in the family. The new codomain is closed.
    let inner_element = typed::apply(
        (**item).duplicate(),
        typed::lambda(vec![(y.name.clone(), y.ty.clone())], pair),
    );
    let inner_values = typed::data_lambda_of(
        j.duplicate(),
        inner_element,
        Type::data_fun(j.ty.clone(), pair_ty.clone()),
    );
    let replace =
        |ty: &Type| Type::fun_like(ty, ty.domain().expect("a collection"), pair_ty.clone());
    let inner_values =
        typed::let_(&items.name, (**source).duplicate(), inner_values).with_ty(replace(&inner_ty));
    let element = typed::apply(
        *element,
        typed::dependent_lambda(x.duplicate(), inner_values),
    );
    let element = element.with_ty(replace(&outer_value_ty));
    let family_ty = Type::fun_like(
        &argument.ty,
        i.ty.clone(),
        replace(&argument.ty.codomain()?),
    );
    let family = typed::data_lambda_of(i.duplicate(), element, family_ty);
    let pairs = typed::uncurry_pair(family, domain);
    Some(Flatten {
        outer,
        item_source,
        pairs,
        key_ty,
        map,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The rendered integer literal `e` is.
    fn literal(e: &Expr) -> String {
        match int_lit(e) {
            Some(crate::ccl::Lit::Int(n)) => n.to_string(),
            _ => panic!("expected an integer literal"),
        }
    }

    /// Two literals fold to the exact `Int`, past `i64`'s range in either direction.
    #[test]
    fn literals_fold_past_i64() {
        let max = || typed::int(i64::MAX);
        let min = || typed::int(i64::MIN);
        assert_eq!(
            literal(&arith(max(), ArithmeticKind::Add, typed::int(1))),
            "9223372036854775808"
        );
        assert_eq!(
            literal(&arith(min(), ArithmeticKind::Sub, typed::int(1))),
            "-9223372036854775809"
        );
        assert_eq!(
            literal(&arith(max(), ArithmeticKind::Mul, typed::int(2))),
            "18446744073709551614"
        );
        assert_eq!(literal(&arith(max(), ArithmeticKind::Sub, max())), "0");
    }
}
