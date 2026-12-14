//! CCL's binding structure, in one place.
//!
//! Every scope-aware pass — free-variable counting, capture-avoiding
//! substitution, α-uniquification, inference's scope check — needs the same
//! answer to one question: *which binders scope over which of a node's
//! children?* [`for_each_scoped_item`] is the single place that answers it. Its
//! `match` is **exhaustive with no wildcard arm**, deliberately: a new
//! [`TypedExprNode`] variant must declare its scope here before the crate
//! compiles, instead of falling into a `_ => walk_children(..)` catch-all in
//! five separate passes and silently getting the wrong one.
//!
//! Design of record: `src/ccl/design/ir.md`, "Binding structure lives in one
//! place".
//!
//! # The rules
//!
//! - [`Lambda`](TypedExprNode::Lambda) — its params scope over `body`, and each over the
//!   later params' types.
//! - [`Let`](TypedExprNode::Let) — `binding` scopes over `body` **only**;
//!   `bound_expr` sits outside it (CCL's `let` is non-recursive).
//! - [`MutDecl`](TypedExprNode::MutDecl) — `binding` scopes over `body`; `init`
//!   sits outside it (a mutable variable's seed cannot reference the mutable variable).
//! - [`LetType`](TypedExprNode::LetType) — introduces **no** binder: it binds a
//!   type, which lowering has already expanded at every use, and its `body` is
//!   in the node's own scope.
//! - [`LetRec`](TypedExprNode::LetRec) — *every* group binder scopes over
//!   *every* binding's definition and over `body` (mutual recursion).
//! - [`For`](TypedExprNode::For) — `position` and `target` scope over `body`,
//!   and `position` over `target`'s type; `iter` sits outside.
//! - [`Case`](TypedExprNode::Case) — each branch's `pattern.binding` scopes
//!   over that branch's `guard` and `body`, and nothing else; the scrutinee and
//!   the other branches are outside it.
//! - [`Try`](TypedExprNode::Try) — each clause's `binding` scopes over that clause's
//!   `body`, and nothing else; the `try`'s own body and the other clauses are outside it.
//! - [`Comprehension`](TypedExprNode::Comprehension) — each generator's
//!   `target` scopes over its own `guards`, every later generator, and
//!   `element`; its own `iter` sits outside it. The covering scope is therefore
//!   a generator *prefix* ([`Binders::Generators`]), and the prefixes nest, so
//!   one binder appears in several of a comprehension's scopes.
//! - [`Feed`](TypedExprNode::Feed) / [`Define`](TypedExprNode::Define) /
//!   [`MutWrite`](TypedExprNode::MutWrite) — the `name` field is a *use* of the
//!   feed place / mutable variable bound elsewhere, not a binder. It is
//!   surfaced as a [`ScopedItem::VarRef`].
//! - [`Transact`](TypedExprNode::Transact) — its `keys` name mutable variable fields of the
//!   record the node denotes, and a writer's `read_keys`/`write_keys` are references to
//!   those fields; they are labels, not variable occurrences, so they are surfaced as
//!   [`ScopedItem::KeyRef`] — distinct from `VarRef` precisely so a
//!   free-*variable* analysis can skip them while a consumer that cares about
//!   every name a node mentions still folds them in. Its only binders are a writer's
//!   `fed_back` names, which scope over that writer's `source` ([`Binders::Fed`]).
//!
//! Every other variant introduces no binder and makes no name reference: its
//! children are yielded in the node's own scope.
//!
//! # Invariants
//!
//! - **Child order matches [`TypedExpr::walk_children`]** — the `Child` items
//!   are yielded in exactly that order. [`for_each_scoped_item_mut`] relies on
//!   it to pair scopes with a `&mut` traversal, and the corpus test in this
//!   module checks it pointer-for-pointer over every variant.
//! - **A scope's children are consecutive, and a scope is entered once** — all
//!   children under one binder list are yielded together, and a binder-
//!   introducing scope, once left, is never re-entered. (The node's *own* scope
//!   — [`Binders::Ambient`] — recurs freely: it is the ambient scope, not a
//!   scope this node opens. A `Case` alternates between the two as its branches
//!   do or do not bind a payload.) A consumer may therefore carry per-scope
//!   state — a shadowed substitution, a pushed environment frame — across a run
//!   of children and rebuild it only when the scope changes; the `&mut` walk
//!   hands it the change point directly, as a [`ScopedItemMut::Scope`] item.
//! - **Binders are innermost-last** within a scope — the order a consumer that
//!   maintains a De Bruijn environment needs to push them in.
//! - **A scope lists every binder covering its children**, including ones an
//!   earlier scope of the same node already listed. A `Comprehension` is the
//!   one node whose scopes nest: each extends the one before it, and its last
//!   scope lists exactly [`TypedExpr::walk_bound_names`]. Every other node's scopes
//!   are disjoint, and their concatenation is `walk_bound_names`.
//!
//! # What does *not* live here
//!
//! Type slots in the node's own scope. A node's `ty`, its `user_annotation`, a
//! `Cast`'s `target`, a binder's type and the refinement predicates they carry
//! are reached by the type walks each pass owns (`hash_type`, …). The binders
//! inside a type, and which names a type reads free, are
//! [`crate::ccl::free_names`]'s, which asks whether to read type slots at all:
//! `count_free` counts occurrences in predicates, `is_free_in_value` deliberately
//! does not. Those slots are [`TypedExpr::walk_ambient_type_slots`]'s. A slot that
//! a binder of the node scopes over, a `For` target's type under the position, is
//! yielded here as a [`ScopedItem::TypeSlot`], so a walk reading names in types
//! reads it under that binder. Every other item is about the *term* spine's
//! binding structure, matching `walk_children`.

use super::{Generator, Label, Name, Type, TypedBinding, TypedExpr, TypedExprNode};
use crate::ccl::ccl_utils::PredMemo;
use crate::ccl::place::Place;
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

/// The binders a node puts in scope over one of its children.
///
/// A type rather than a slice of binder references, for two reasons.
///
/// It borrows the node's binder slots **in place**, so the walk allocates
/// nothing. [`for_each_scoped_item`] sits under
/// [`is_free`](crate::ccl::ccl_utils::is_free), which capture-avoiding
/// substitution consults once per mapped binder per node, so collecting a
/// `LetRec` group into a `Vec` would be an allocation per group *per query*.
///
/// And it owns [`shadows`](Self::shadows) — "does this scope shadow this
/// name?", which is the question every consumer of the walk actually asks.
/// Answering it here is what keeps it from being re-spelled as
/// `binders.iter().any(|b| &b.name == name)` once per fold.
#[derive(Clone, Copy)]
pub enum Binders<'a> {
    /// No binder: the child sits in the node's own scope.
    Ambient,
    /// A single binder — a [`Let`](TypedExprNode::Let) binding, a
    /// [`Case`](TypedExprNode::Case) branch's payload.
    One(&'a TypedBinding),
    /// A prefix of a [`Lambda`](TypedExprNode::Lambda)'s parameters: all of them over the
    /// body, and the ones before it over a later parameter's type.
    Params(&'a [TypedBinding]),
    /// A [`For`](TypedExprNode::For)'s position and target, the position outer: what its body
    /// sits under.
    Loop(&'a Name, &'a TypedBinding),
    /// A [`For`](TypedExprNode::For)'s position alone: what its target's type sits under.
    Position(&'a Name),
    /// A whole mutually-recursive group: every member scopes over every child
    /// the group covers (see [`LetRec`](TypedExprNode::LetRec)).
    Group(&'a [(TypedBinding, TypedExpr)]),
    /// The targets of a **prefix** of a
    /// [`Comprehension`](TypedExprNode::Comprehension)'s generators: the
    /// generators whose binders are already open at the child's position.
    ///
    /// A prefix rather than a flat set because a comprehension's binders come
    /// into scope one generator at a time — `[e for x in xs for y in f(x)]`
    /// has `f(x)` under `x` and `e` under both — and slicing the generator list
    /// is what states that without copying the binders out of it.
    Generators(&'a [Generator]),
    /// The names a [`Transact`](TypedExprNode::Transact) writer's source reads earlier
    /// writers' item taps through ([`WriterSite::fed_back`](crate::ccl::WriterSite::fed_back)).
    Fed(&'a [(TypedBinding, Label)]),
}

impl<'a> Binders<'a> {
    /// Does this scope shadow `name`? A child under a scope that shadows it
    /// contributes no *free* occurrence of it.
    pub fn shadows(self, name: &Name) -> bool {
        match self {
            Binders::Ambient => false,
            Binders::One(b) => &b.name == name,
            Binders::Params(ps) => ps.iter().any(|b| &b.name == name),
            Binders::Loop(p, b) => p == name || &b.name == name,
            Binders::Position(p) => p == name,
            Binders::Group(g) => g.iter().any(|(b, _)| &b.name == name),
            Binders::Generators(gs) => gs.iter().any(|g| &g.target.name == name),
            Binders::Fed(fed) => fed.iter().any(|(b, _)| &b.name == name),
        }
    }

    /// The names bound, innermost last — the order a consumer maintaining an
    /// environment stack pushes them in.
    pub fn names(self) -> impl Iterator<Item = &'a Name> {
        const EMPTY: &[(TypedBinding, TypedExpr)] = &[];
        const NO_GENERATORS: &[Generator] = &[];
        const NO_FED: &[(TypedBinding, Label)] = &[];
        const NO_PARAMS: &[TypedBinding] = &[];
        let (position, one, params, group, generators, fed) = match self {
            Binders::Ambient => (None, None, NO_PARAMS, EMPTY, NO_GENERATORS, NO_FED),
            Binders::One(b) => (None, Some(b), NO_PARAMS, EMPTY, NO_GENERATORS, NO_FED),
            Binders::Params(ps) => (None, None, ps, EMPTY, NO_GENERATORS, NO_FED),
            Binders::Loop(p, b) => (Some(p), Some(b), NO_PARAMS, EMPTY, NO_GENERATORS, NO_FED),
            Binders::Position(p) => (Some(p), None, NO_PARAMS, EMPTY, NO_GENERATORS, NO_FED),
            Binders::Group(g) => (None, None, NO_PARAMS, g, NO_GENERATORS, NO_FED),
            Binders::Generators(gs) => (None, None, NO_PARAMS, EMPTY, gs, NO_FED),
            Binders::Fed(fed) => (None, None, NO_PARAMS, EMPTY, NO_GENERATORS, fed),
        };
        position
            .into_iter()
            .chain(one.map(|b| &b.name))
            .chain(params.iter().map(|b| &b.name))
            .chain(group.iter().map(|(b, _)| &b.name))
            .chain(generators.iter().map(|g| &g.target.name))
            .chain(fed.iter().map(|(b, _)| &b.name))
    }

    /// Does this scope introduce nothing? True for [`Binders::Ambient`] — the
    /// node's own scope, which is not a scope the node opens — and for the
    /// degenerate empty `Group`. The question a consumer asks when it only needs
    /// to know whether crossing to this child changes anything: pushing an
    /// environment frame, restricting a substitution, recording that a subtree
    /// binds new names.
    pub fn is_empty(self) -> bool {
        match self {
            Binders::Ambient => true,
            Binders::One(_) | Binders::Loop(..) | Binders::Position(_) => false,
            Binders::Params(ps) => ps.is_empty(),
            Binders::Group(g) => g.is_empty(),
            Binders::Generators(gs) => gs.is_empty(),
            Binders::Fed(fed) => fed.is_empty(),
        }
    }

    /// Are these the *same* scope — the same binder slots of the same node?
    ///
    /// Compared by slot identity rather than by name, because that is what
    /// "same scope" means: two `Case` branches binding a payload spelled the
    /// same way are two scopes, and a consumer that reused one branch's
    /// environment frame for the other would be right only by accident.
    /// Consecutive children under one scope compare equal here, which is what
    /// lets [`for_each_scoped_item_mut`] group them into runs.
    pub fn is_same_scope(self, other: Binders<'_>) -> bool {
        match (self, other) {
            (Binders::Ambient, Binders::Ambient) => true,
            (Binders::One(a), Binders::One(b)) => std::ptr::eq(a, b),
            (Binders::Params(a), Binders::Params(b)) => {
                a.as_ptr() == b.as_ptr() && a.len() == b.len()
            }
            (Binders::Loop(a0, a1), Binders::Loop(b0, b1)) => {
                std::ptr::eq(a0, b0) && std::ptr::eq(a1, b1)
            }
            (Binders::Position(a), Binders::Position(b)) => std::ptr::eq(a, b),
            (Binders::Group(a), Binders::Group(b)) => {
                a.as_ptr() == b.as_ptr() && a.len() == b.len()
            }
            (Binders::Generators(a), Binders::Generators(b)) => {
                a.as_ptr() == b.as_ptr() && a.len() == b.len()
            }
            (Binders::Fed(a), Binders::Fed(b)) => a.as_ptr() == b.as_ptr() && a.len() == b.len(),
            _ => false,
        }
    }
}

/// One item of a node's scope structure, as yielded by
/// [`for_each_scoped_item`].
pub enum ScopedItem<'a> {
    /// A direct child expression together with the binders that scope over it.
    Child {
        /// The child term.
        expr: &'a TypedExpr,
        /// The binders this node puts in scope over `expr`.
        binders: Binders<'a>,
    },
    /// A *variable* occurrence the node makes itself: a
    /// [`Var`](TypedExprNode::Var), the write target of a `Feed`/`Define`/`MutWrite`, or the
    /// root of a [`Borrow`](TypedExprNode::Borrow). Free-variable analyses count these, except
    /// that a reads-only analysis ([`free_names`](crate::ccl::free_names)) skips a borrow root.
    VarRef(&'a Name),
    /// A variable-key *label* occurrence — a [`Transact`](TypedExprNode::Transact)
    /// key or writer footprint entry. Not a variable use: it names a field of
    /// the history record the node denotes, so free-variable analyses skip it
    /// while a consumer that cares about every name a node mentions folds it in.
    KeyRef(&'a Name),
    /// A type slot of the node that `binders`, binders of the node itself, scope over: a
    /// [`For`](TypedExprNode::For) target's type and annotation, under the position. The
    /// node's other slots are [`TypedExpr::walk_ambient_type_slots`]'s, and the two
    /// enumerations together are [`TypedExpr::walk_type_slots`].
    TypeSlot {
        /// The slot.
        ty: &'a Type,
        /// The binders of the node that scope over it.
        binders: Binders<'a>,
    },
}

/// Visit each direct child of `e` together with the binders that scope over it,
/// plus the name occurrences `e` makes itself.
///
/// **The single source of truth for CCL's binding structure** — see the module
/// docs for the rules and the invariants callers may rely on. Every scope-aware
/// walk in the crate is a fold over this one.
///
/// Generic in the callback rather than taking `&mut dyn FnMut`: this walk sits
/// under [`crate::ccl::ccl_utils::is_free`], which substitution consults once
/// per mapped binder per node, so the fold body wants to inline. It is not
/// itself recursive — the recursion lives in each consumer, which contributes a
/// single closure type — so monomorphization stays flat.
pub fn for_each_scoped_item<'a, F>(e: &'a TypedExpr, f: &mut F)
where
    F: FnMut(ScopedItem<'a>) + ?Sized,
{
    crate::util::ensure_sufficient_stack(|| {
        use TypedExprNode as N;

        /// Yield a child in the node's own scope (no binder introduced).
        fn open<'a, F: FnMut(ScopedItem<'a>) + ?Sized>(f: &mut F, expr: &'a TypedExpr) {
            f(ScopedItem::Child {
                expr,
                binders: Binders::Ambient,
            });
        }
        /// Yield a child scoped by `binders`.
        fn under<'a, F: FnMut(ScopedItem<'a>) + ?Sized>(
            f: &mut F,
            expr: &'a TypedExpr,
            binders: Binders<'a>,
        ) {
            f(ScopedItem::Child { expr, binders });
        }

        /// Yield a comprehension child under the targets of `open_generators`, or
        /// in the node's own scope when no generator is open yet.
        fn comp_child<'a, F: FnMut(ScopedItem<'a>) + ?Sized>(
            f: &mut F,
            expr: &'a TypedExpr,
            open_generators: &'a [Generator],
        ) {
            if open_generators.is_empty() {
                open(f, expr);
            } else {
                under(f, expr, Binders::Generators(open_generators));
            }
        }

        match &e.node {
            // A generator's target scopes over its own guards, every later
            // generator, and the element; its own `iter` sits outside it. So
            // generator 𝑘's `iter` is under the first 𝑘 targets, its guards under
            // the first 𝑘 + 1, and the element under all of them. A generator's
            // guards share a scope with the next generator's `iter`, and the last
            // generator's guards with the element.
            N::Comprehension {
                generators,
                element,
            } => {
                for (k, g) in generators.iter().enumerate() {
                    comp_child(f, &g.iter, &generators[..k]);
                    for guard in &g.guards {
                        comp_child(f, guard, &generators[..=k]);
                    }
                }
                comp_child(f, element, generators);
            }
            // ---- Leaves ---------------------------------------------------------
            // `LoadFrom` is a leaf here, not a `VarRef`. Its name addresses a variable the
            // *retired* version declared, so it is the source's own spelling and stays
            // that: resolving it against this version's scope would rename it to a binder
            // it does not refer to, and the version that retires the variable has no such
            // binder at all.
            N::Lit(_)
            | N::Builtin(_)
            | N::TraitFn { .. }
            | N::Proj(_)
            | N::Source(..)
            | N::LoadFrom(_)
            | N::Reading(_)
            | N::Defer
            | N::Abstract
            | N::Error => {}
            N::Var(n) => f(ScopedItem::VarRef(n)),

            // ---- Non-binding interior nodes -------------------------------------
            N::Apply { function, argument } => {
                open(f, function);
                open(f, argument);
            }
            // `target` is a type; its refinement predicate is reached by the
            // caller's type walk, not here (see the module docs).
            N::Cast { value, .. } => open(f, value),
            N::BinOp { left, right, .. } => {
                open(f, left);
                open(f, right);
            }
            N::UnaryOp(_, inner, _) => open(f, inner),
            N::Borrow(place) => {
                f(ScopedItem::VarRef(&place.root));
                for key in place.indices() {
                    open(f, key);
                }
            }
            N::Aggregate { input, .. } => open(f, input),
            N::VariantCtor { payload, .. } | N::NominalCtor { payload, .. } => open(f, payload),
            N::Method { candidates, .. } => {
                for c in candidates {
                    open(f, &c.function);
                }
            }
            N::List(elts)
            | N::Tuple(elts)
            | N::Arguments(elts)
            | N::Compose(elts)
            | N::Copair(elts)
            | N::DisjointJoin(elts)
            | N::Realized { legs: elts, .. } => {
                for c in elts {
                    open(f, c);
                }
            }
            N::Record(fields) => {
                for entry in fields {
                    open(f, &entry.value);
                }
            }
            N::ExprStmt { expr, body } => {
                open(f, expr);
                open(f, body);
            }
            // A block's transaction reads and writes the variables the block's capabilities name,
            // through a call too.
            N::Begin { body, .. } => {
                for n in e
                    .capabilities
                    .known_set()
                    .into_iter()
                    .flat_map(|set| set.names())
                {
                    f(ScopedItem::VarRef(n));
                }
                open(f, body);
            }
            // A type alias binds no value; its type is a type slot, reached by the
            // caller's type walk.
            N::LetType { body, .. } | N::Run { body, .. } => open(f, body),

            // The write target is a *use* of the binder that introduced the feed
            // place / mutable variable, so it resolves like any variable.
            N::Feed {
                name_occurrence: _,
                name,
                value,
                row: _,
                site: _,
            }
            | N::Define {
                name_occurrence: _,
                name,
                value,
            } => {
                f(ScopedItem::VarRef(name));
                open(f, value);
            }

            // As above, plus the key: a keyed write's key is an ordinary expression
            // evaluated in the enclosing scope, so its free variables are uses too.
            N::MutWrite { place, value } => {
                f(ScopedItem::VarRef(&place.root));
                for key in place.indices() {
                    open(f, key);
                }
                open(f, value);
            }

            // ---- Binding nodes --------------------------------------------------
            // A later parameter's type reads the parameters before it, and the body reads them
            // all.
            N::Lambda { params, body } => {
                for (i, param) in params.iter().enumerate().skip(1) {
                    for ty in std::iter::once(&param.ty).chain(param.annotation_ty()) {
                        f(ScopedItem::TypeSlot {
                            ty,
                            binders: Binders::Params(&params[..i]),
                        });
                    }
                }
                under(f, body, Binders::Params(params));
            }

            // `bound_expr` or `init` sits outside the binder's scope; the binder scopes over
            // `body`. A `MutDecl`'s seed cannot reference the variable it seeds.
            N::Let {
                binding,
                bound_expr: e,
                body,
            }
            | N::MutDecl {
                binding,
                init: e,
                body,
                ..
            } => {
                open(f, e);
                under(f, body, Binders::One(binding));
            }

            // Mutual recursion: the whole group is in scope throughout the group.
            N::LetRec { bindings, body } | N::DefGroup { bindings, body } => {
                let group = Binders::Group(bindings);
                for (_, def) in bindings {
                    under(f, def, group);
                }
                under(f, body, group);
            }

            // The source sits outside the loop; the position and target scope over `body`.
            N::For {
                position,
                target,
                iter,
                body,
            } => {
                for ty in std::iter::once(&target.ty).chain(target.annotation_ty()) {
                    f(ScopedItem::TypeSlot {
                        ty,
                        binders: Binders::Position(position),
                    });
                }
                open(f, iter);
                under(f, body, Binders::Loop(position, target));
            }

            N::Case {
                scrutinee,
                branches,
                ..
            } => {
                if let Some(s) = scrutinee {
                    open(f, s);
                }
                for b in branches {
                    match &b.pattern {
                        Some(p) => {
                            let bound = Binders::One(&p.binding);
                            under(f, &b.guard, bound);
                            under(f, &b.body, bound);
                        }
                        None => {
                            open(f, &b.guard);
                            open(f, &b.body);
                        }
                    }
                }
            }

            N::Raise { value } => open(f, value),
            N::Try { body, handlers } => {
                open(f, body);
                for h in handlers {
                    under(f, &h.body, Binders::One(&h.binding));
                }
            }

            // Post-planning `Transact`. A writer body is already point-free and receives its
            // mutable variable snapshots positionally, so the keys are field labels rather than
            // binders (see the module docs). A writer's source is under the names it reads
            // earlier writers' item taps through.
            N::Transact { keys, writers, .. } => {
                for k in keys {
                    f(ScopedItem::KeyRef(&k.name));
                    open(f, &k.init);
                }
                for w in writers {
                    for k in w.read_keys.iter().chain(&w.write_keys) {
                        f(ScopedItem::KeyRef(k));
                    }
                    if w.fed_back.is_empty() {
                        open(f, &w.source);
                    } else {
                        under(f, &w.source, Binders::Fed(&w.fed_back));
                    }
                    open(f, &w.body);
                }
            }
        }
    })
}

/// One item of a node's scope structure, mutably — the `&mut` counterpart of
/// [`ScopedItem`], as yielded by [`for_each_scoped_item_mut`].
pub enum ScopedItemMut<'a> {
    /// Opens the scope that the `Child` items following it sit in, until the
    /// next `Scope`. Every `Child` is preceded by the scope it sits in, and a
    /// scope is opened **once** (the consecutiveness invariant), so a consumer
    /// builds per-scope state here — a shadowed substitution, a capture check —
    /// and reuses it across the whole run.
    ///
    /// Binder *names*, not `&mut TypedBinding`s: a `&mut` walk cannot hand out a
    /// borrow into the node whose children it is also handing out.
    Scope(&'a [Name]),
    /// A direct child, in the scope most recently opened.
    Child(&'a mut TypedExpr),
    /// A variable occurrence the node makes itself — see [`ScopedItem::VarRef`].
    /// Yielded before any `Scope`, since a node's own occurrences are resolved
    /// in the node's own scope, not under a binder it introduces.
    VarRef(&'a mut Name),
    /// A place use, after its index children. A substitution may prefix its path.
    PlaceRef(&'a mut Place),
    /// A variable-key label occurrence — see [`ScopedItem::KeyRef`]. Every
    /// occurrence of a key is yielded (the `keys` entry and each writer
    /// footprint mention), so a consumer that rewrites one can keep them in
    /// step.
    KeyRef(&'a mut Name),
}

/// In-place counterpart of [`for_each_scoped_item`]: visit `e`'s own name
/// occurrences and each of its direct children mutably, the children grouped
/// into the scopes that cover them. A place use follows its index children so
/// a substitution can prefix the already-transported path without traversing the prefix.
///
/// Derived from [`for_each_scoped_item`], so the scoping rules stay stated once.
/// A `&mut` walk cannot hold borrows into the node it is mutating, so the binder
/// *names* are cloned up front — once per scope, not once per child — and the
/// children are then enumerated by [`TypedExpr::walk_children_mut`]; only
/// binder-introducing nodes pay for that pass at all. The two enumerations
/// agreeing is the invariant this pairing rests on: it is documented on
/// [`for_each_scoped_item`], checked pointer-for-pointer by this module's corpus
/// test, and its arity half is asserted here.
pub fn for_each_scoped_item_mut<F>(e: &mut TypedExpr, f: &mut F)
where
    F: FnMut(ScopedItemMut<'_>) + ?Sized,
{
    for_each_name_mut(e, f);

    // A node that declares no binder scopes every child in its own scope, so
    // there is nothing to collect and nothing to group — go straight to the
    // mutable child walk. This is the overwhelmingly common node, and skipping
    // the collection pass is what keeps the adapter from costing every node in
    // the tree a second traversal and a `Vec`. `binds_any` is `walk_bound_names`,
    // whose agreement with the scoping rules is
    // `declared_binders_match_walk_bound_names` below.
    if !e.binds_any() {
        let mut opened = false;
        e.walk_children_mut(|c| {
            if !opened {
                f(ScopedItemMut::Scope(&[]));
                opened = true;
            }
            f(ScopedItemMut::Child(c));
        });
        match &mut e.node {
            TypedExprNode::Borrow(place) | TypedExprNode::MutWrite { place, .. } => {
                f(ScopedItemMut::PlaceRef(place));
            }
            _ => {}
        }
        return;
    }

    // The scope runs, in child order: each run's first-child index and the
    // binder names it introduces. Children under one scope share an entry —
    // which is what keeps a `LetRec` group's names to a single clone rather than
    // one per child, and is what makes the per-scope `Scope` item expressible at
    // all. Sound because a scope's children are consecutive.
    let mut runs: Vec<(usize, Vec<Name>)> = Vec::new();
    let mut children = 0usize;
    {
        let mut prev: Option<Binders<'_>> = None;
        for_each_scoped_item(&*e, &mut |item| {
            if let ScopedItem::Child { binders, .. } = item {
                if !prev.is_some_and(|p| p.is_same_scope(binders)) {
                    runs.push((children, binders.names().cloned().collect()));
                    prev = Some(binders);
                }
                children += 1;
            }
        });
    }

    let mut i = 0usize;
    let mut next_run = 0usize;
    e.walk_children_mut(|c| {
        if let Some((start, names)) = runs.get(next_run)
            && *start == i
        {
            f(ScopedItemMut::Scope(names));
            next_run += 1;
        }
        i += 1;
        f(ScopedItemMut::Child(c));
    });
    debug_assert_eq!(
        i, children,
        "`walk_children_mut` and `for_each_scoped_item` must enumerate the same children — \
         the scope runs are paired with the child sequence by position"
    );
    debug_assert_eq!(
        next_run,
        runs.len(),
        "every scope run must be reached: run starts are strictly increasing child indices, \
         which is what lets one forward pass pair them with the children"
    );
}

/// [`freshen_bound_names`] for each definition a module's statement chain holds, leaving the
/// chain's own binders as they are. A run copies its module's chain, and the names a definition
/// introduces are the module's, the same in every copy. The chain's binders are renamed per run by
/// its uniquify scope, which the names spelled through the run's qualifier are resolved against.
pub(crate) fn freshen_definitions(chain: &mut TypedExpr, ids: crate::ccl::Ids) {
    let mut at = chain;
    loop {
        let continues = matches!(
            at.node,
            TypedExprNode::Let { .. }
                | TypedExprNode::LetRec { .. }
                | TypedExprNode::DefGroup { .. }
                | TypedExprNode::MutDecl { .. }
                | TypedExprNode::ExprStmt { .. }
                | TypedExprNode::Run { .. }
                | TypedExprNode::LetType { .. }
        );
        if !continues {
            freshen_bound_names(at, ids);
            return;
        }
        match &mut at.node {
            TypedExprNode::Let {
                bound_expr, body, ..
            } => {
                freshen_bound_names(bound_expr, ids);
                at = body;
            }
            TypedExprNode::LetRec { bindings, body }
            | TypedExprNode::DefGroup { bindings, body } => {
                for (_, definition) in bindings.iter_mut() {
                    freshen_bound_names(definition, ids);
                }
                at = body;
            }
            TypedExprNode::MutDecl { init, body, .. } => {
                freshen_bound_names(init, ids);
                at = body;
            }
            TypedExprNode::ExprStmt { expr, body } => {
                freshen_bound_names(expr, ids);
                at = body;
            }
            TypedExprNode::Run { body, .. } | TypedExprNode::LetType { body, .. } => at = body,
            _ => unreachable!("a chain statement continues"),
        }
    }
}

/// Panic unless each name `e` binds is bound at one site (`src/ccl/design/type-inference.md`,
/// "Every binder is bound in one place"). A held term shared by allocation is one binding site
/// wherever it rides.
#[cfg(debug_assertions)]
pub(crate) fn assert_binders_unique(e: &TypedExpr) {
    fn walk(
        e: &TypedExpr,
        bound: &mut HashMap<Name, crate::ccl::provenance::NodeId>,
        held: &mut std::collections::HashSet<*const TypedExpr>,
    ) {
        let mut own = Vec::new();
        each_bound_name(e, |n| {
            if !own.contains(n) {
                own.push(n.clone());
            }
        });
        for n in own {
            if let Some(other) = bound.insert(n.clone(), e.node_id()) {
                panic!(
                    "`{n}` is bound at node {other:?} and again at node {:?}: every binder is \
                     bound in one place",
                    e.node_id()
                );
            }
        }
        e.walk_type_slots(|t| {
            t.walk_held_terms(&mut |q| {
                if held.insert(std::ptr::from_ref::<TypedExpr>(q)) {
                    walk(q, bound, held);
                }
            });
        });
        e.walk_children(|c| walk(c, bound, held));
    }
    walk(
        e,
        &mut HashMap::new(),
        &mut std::collections::HashSet::new(),
    );
}

/// Give every binder `e` introduces a fresh name, and retarget each reference bound by one.
///
/// A term placed at a second position is a second binding of every name it binds, so a copy
/// renames them (`src/ccl/design/type-inference.md`, "Every binder is bound in one place").
/// The term's binding sites must already have distinct names. The copy gives each name a fresh
/// identity.
///
/// A value reference is resolved by scope: it takes the new name of the binder it resolves to,
/// and a reference to a binder outside `e` is left alone, even where a binder inside `e` spells
/// the same name. Types and capability sets are renamed in the scope of the node holding them,
/// where a function type's binder and a dependent tuple's component names bind as they do in a
/// term. They also name binders outside those binders' scopes: an effect on a feed handle reaches
/// the nodes above its `let`, and a type stamped from a body names what the body binds. Such a
/// mention takes the binder's new name, unless `e` reads that name as a value from outside, in
/// which case it means the outer binder and is left alone.
///
/// A held term in one of `e`'s types is one binding site wherever its `Rc` rides, so it keeps
/// its allocation unless it reads a renamed binder. A held term that reads one is rebuilt, with
/// `ids` choosing whether the rebuild keeps its ids, and the rebuilt copy renames the binders it
/// introduces in turn.
///
/// Return the renames so inference can read shared variables under the same names.
pub(crate) fn freshen_bound_names(e: &mut TypedExpr, ids: crate::ccl::Ids) -> Renames {
    freshen_bound_names_with(e, &RenameWork::new(ids))
}

/// Give a rewritten held term its own binders once its type slots have no shared
/// inference variables. Those variables still read the binders of the original.
pub(super) fn freshen_rewritten_binders(e: &mut TypedExpr, work: &RenameWork) {
    if !holds_infer_var(e) {
        freshen_bound_names_with(e, work);
    }
}

/// Whether a type slot of `e` or of a node below it holds an inference variable, a held
/// term's slots included. A held term shared by allocation is walked once.
fn holds_infer_var(e: &TypedExpr) -> bool {
    holds_infer_var_in(e, &mut std::collections::HashSet::new())
}

fn holds_infer_var_in(
    e: &TypedExpr,
    seen: &mut std::collections::HashSet<*const TypedExpr>,
) -> bool {
    let mut found = false;
    e.walk_type_slots(|t| {
        if found || t.holds_type(&|t| matches!(t, Type::Infer(_))) {
            found = true;
            return;
        }
        t.walk_held_terms(&mut |q| {
            found = found
                || (seen.insert(std::ptr::from_ref::<TypedExpr>(q)) && holds_infer_var_in(q, seen));
        });
    });
    found || e.any_child(|c| holds_infer_var_in(c, seen))
}

fn freshen_bound_names_with(e: &mut TypedExpr, work: &RenameWork) -> Renames {
    let mut fresh = Renames::new();
    collect_bound_names(e, &mut fresh);
    if fresh.is_empty() {
        return fresh;
    }
    let read_from_outside = crate::ccl::free_names::names(e, crate::ccl::free_names::VALUE_READS);
    let escaped: Renames = fresh
        .iter()
        .filter(|(from, _)| !read_from_outside.contains(*from))
        .map(|(from, to)| (from.clone(), to.clone()))
        .collect();
    rename(e, Some(&fresh), Renames::new(), &escaped, work);
    fresh
}

/// Rename each binder `renames` maps, at every site `e` binds it, and retarget each reference
/// bound by one, as [`freshen_bound_names`] does for every binder. Every other binder keeps its
/// name.
pub(crate) fn rename_binders(e: &mut TypedExpr, renames: &Renames, ids: crate::ccl::Ids) {
    let mut fresh = Renames::new();
    collect_bound_names_by(e, &mut fresh, &|n| {
        renames.get(n).cloned().unwrap_or_else(|| n.clone())
    });
    let read_from_outside = crate::ccl::free_names::names(e, crate::ccl::free_names::VALUE_READS);
    let escaped: Renames = renames
        .iter()
        .filter(|(from, _)| !read_from_outside.contains(*from))
        .map(|(from, to)| (from.clone(), to.clone()))
        .collect();
    rename(
        e,
        Some(&fresh),
        Renames::new(),
        &escaped,
        &RenameWork::new(ids),
    );
}

/// Retarget every mention in `ty` of a name `renames` maps: a free reference, a function type's
/// binder, a dependent tuple's component. Each binder is bound in one place, so every mention of
/// such a name means that binder, and the rename needs no scope. A held term that reads a
/// renamed name is rebuilt as [`rename_binders`] rebuilds one; `ids` chooses whether it keeps its
/// ids. Whether anything changed.
pub(crate) fn rename_names_in_type(ty: &mut Type, renames: &Renames, ids: crate::ccl::Ids) -> bool {
    RenameWork::new(ids).rename_type(ty, renames)
}

/// Give each binder of a copied source type a fresh identity and retarget its reads.
/// Free names retain their identities. The copy does not hold live solver variables.
pub(crate) fn freshen_type_binders(ty: &mut Type, ids: crate::ccl::Ids) {
    RenameWork::new(ids).type_in_scope(ty, None);
}

/// [`rename_names_in_type`] for a term: every mention of a name `renames` maps, a binder the term
/// introduces included, in the term and in its types.
pub(crate) fn rename_names_in_term(e: &mut TypedExpr, renames: &Renames, ids: crate::ccl::Ids) {
    RenameWork::new(ids).rename_term(e, renames);
}

/// Each name a reference or a key label in `e` spells, under `e`'s own binders too.
fn spelled_names<'e>(e: &'e TypedExpr, out: &mut std::collections::HashSet<&'e Name>) {
    for_each_scoped_item(e, &mut |item| match item {
        ScopedItem::VarRef(n) | ScopedItem::KeyRef(n) => {
            out.insert(n);
        }
        ScopedItem::Child { expr, .. } => spelled_names(expr, out),
        ScopedItem::TypeSlot { .. } => {}
    });
}

/// Every binder `e` introduces, its held terms' aside.
pub(crate) fn bound_names(e: &TypedExpr) -> Vec<Name> {
    let mut renames = Renames::new();
    collect_bound_names_by(e, &mut renames, &|n| n.clone());
    renames.into_keys().collect()
}

/// The binders `e`'s own nodes introduce, each mapped to what `to` gives it. Held terms are
/// not entered.
fn collect_bound_names_by(e: &TypedExpr, renames: &mut Renames, to: &dyn Fn(&Name) -> Name) {
    each_bound_name(e, |n| {
        renames.entry(n.clone()).or_insert_with(|| to(n));
    });
    e.walk_children(|c| collect_bound_names_by(c, renames, to));
}

/// The binders `e`'s own nodes introduce, each mapped to a fresh name. Held terms are not
/// entered: each is a binding site of its own.
fn collect_bound_names(e: &TypedExpr, renames: &mut Renames) {
    let mut own = Vec::new();
    each_bound_name(e, |n| {
        if !own.contains(n) {
            own.push(n.clone());
        }
    });
    for n in own {
        assert!(
            !renames.contains_key(&n),
            "freshening a copied term requires one binding site for each name: {n:?}"
        );
        renames.insert(n.clone(), Name::fresh_like(&n));
    }
    e.walk_children(|child| collect_bound_names(child, renames));
}

/// Rename `e`: each binder to the name `fresh` gives it, or kept where `fresh` is `None`; each
/// reference in `scoped` to its new name; each mention in a type or capability set outside its
/// binder's scope by `escaped`. Whether anything changed.
fn rename(
    e: &mut TypedExpr,
    fresh: Option<&Renames>,
    scoped: Renames,
    escaped: &Renames,
    work: &RenameWork,
) -> bool {
    let mut renamer = Renamer {
        fresh,
        scoped,
        escaped,
        work,
    };
    renamer.term(e)
}

/// Each name `e`'s own node binds: its binders, and a `For`'s position, which binds in the body
/// with no binder of its own.
fn each_bound_name(e: &TypedExpr, mut f: impl FnMut(&Name)) {
    e.walk_binders(|b| f(&b.name));
    if let TypedExprNode::For { position, .. } = &e.node {
        f(position);
    }
}

/// Binder renames: each name to its new name.
pub(crate) type Renames = HashMap<Name, Name>;

/// A rename shares every rebuilt term across the scopes that give its reads the same names.
/// Keep the source allocation alive while it keys a name query or a rebuilt term.
pub(crate) struct RenameWork {
    held: PredMemo<Vec<(Name, Name)>>,
    reads: RefCell<crate::ccl::free_names::HeldNames>,
}

impl RenameWork {
    pub(crate) fn new(ids: crate::ccl::Ids) -> Self {
        Self {
            held: PredMemo::copying(ids),
            reads: RefCell::default(),
        }
    }

    pub(crate) fn rename_term(&self, e: &mut TypedExpr, renames: &Renames) -> bool {
        let mut fresh = Renames::new();
        collect_bound_names_by(e, &mut fresh, &|n| {
            renames.get(n).cloned().unwrap_or_else(|| n.clone())
        });
        // `scoped` starts with the renames of the names `e` spells rather than all of `renames`: a
        // copy's `renames` holds every binder of the copy, and it renames each term the copy holds.
        let mut spelled = std::collections::HashSet::new();
        spelled_names(e, &mut spelled);
        let scoped: Renames = spelled
            .into_iter()
            .filter_map(|n| renames.get(n).map(|to| (n.clone(), to.clone())))
            .collect();
        rename(e, Some(&fresh), scoped, renames, self)
    }

    pub(crate) fn rename_type(&self, ty: &mut Type, renames: &Renames) -> bool {
        self.type_in_scope(ty, Some(renames))
    }

    fn type_in_scope(&self, ty: &mut Type, renames: Option<&Renames>) -> bool {
        let empty = Renames::new();
        let escaped = renames.unwrap_or(&empty);
        let mut renamer = Renamer {
            fresh: None,
            scoped: Renames::new(),
            escaped,
            work: self,
        };
        let mut slots = SlotScope {
            within: Vec::new(),
            local: &empty,
            scoped: &empty,
            escaped,
            mint_binders: renames.is_none(),
        };
        renamer.ty(ty, &mut slots)
    }
}

/// One rename, with the renames of the binders in scope kept in one map that each scope extends
/// on entry and restores on exit.
struct Renamer<'m> {
    fresh: Option<&'m Renames>,
    scoped: Renames,
    escaped: &'m Renames,
    work: &'m RenameWork,
}

/// Where a type slot's names resolve: the binders a type binds within itself, then the node's
/// own binders, then the binders in scope, then the escaped mentions.
struct SlotScope<'a> {
    within: Vec<(Name, Name)>,
    local: &'a Renames,
    scoped: &'a Renames,
    escaped: &'a Renames,
    mint_binders: bool,
}

impl SlotScope<'_> {
    fn get(&self, n: &Name) -> Option<&Name> {
        self.within
            .iter()
            .rev()
            .find(|(from, _)| from == n)
            .map(|(_, to)| to)
            .or_else(|| self.local.get(n))
            .or_else(|| self.scoped.get(n))
            .or_else(|| self.escaped.get(n))
    }

    fn retarget(&self, n: &mut Name) -> bool {
        match self.get(n) {
            Some(to) if to != n => {
                *n = to.clone();
                true
            }
            _ => false,
        }
    }

    fn renames_any<'n>(&self, mut names: impl Iterator<Item = &'n Name>) -> bool {
        names.any(|n| self.get(n).is_some_and(|to| to != n))
    }

    fn bind(&mut self, name: &Name) -> Name {
        let to = if self.mint_binders {
            Name::fresh_like(name)
        } else {
            self.get(name).cloned().unwrap_or_else(|| name.clone())
        };
        self.within.push((name.clone(), to.clone()));
        to
    }
}

impl Renamer<'_> {
    /// Rename `e` under the binders in scope; whether anything changed.
    fn term(&mut self, e: &mut TypedExpr) -> bool {
        let mut local = Renames::new();
        each_bound_name(e, |n| {
            let to = match self.fresh {
                Some(fresh) => fresh[n].clone(),
                None => n.clone(),
            };
            local.entry(n.clone()).or_insert(to);
        });
        let mut changed = false;
        // The scope entries the current run of children has replaced, to restore after it.
        let mut restore: Vec<(Name, Option<Name>)> = Vec::new();
        for_each_scoped_item_mut(e, &mut |item| match item {
            ScopedItemMut::VarRef(n) | ScopedItemMut::KeyRef(n) => {
                changed |= retarget(&self.scoped, n);
            }
            ScopedItemMut::PlaceRef(place) => {
                changed |= retarget(&self.scoped, &mut place.root);
            }
            ScopedItemMut::Scope(names) => {
                for (n, old) in restore.drain(..).rev() {
                    match old {
                        Some(old) => self.scoped.insert(n, old),
                        None => self.scoped.remove(&n),
                    };
                }
                for n in names {
                    let old = self.scoped.insert(n.clone(), local[n].clone());
                    restore.push((n.clone(), old));
                }
            }
            ScopedItemMut::Child(c) => changed |= self.term(c),
        });
        for (n, old) in restore.into_iter().rev() {
            match old {
                Some(old) => self.scoped.insert(n, old),
                None => self.scoped.remove(&n),
            };
        }
        e.walk_binders_mut(|b| {
            if let Some(to) = local.get(&b.name)
                && *to != b.name
            {
                b.name = to.clone();
                changed = true;
            }
        });
        if let TypedExprNode::For { position, .. } = &mut e.node
            && let Some(to) = local.get(&**position)
            && **position != *to
        {
            **position = to.clone();
            changed = true;
        }
        // The node's slots read its binders as well as the scope around it: a function type names
        // its binder after the parameter, a feed handle's type names its own channel. A slot
        // reading an outer binder that the node's own binder shadows under another name has no
        // spelling here, and is refused.
        for (from, to) in &local {
            let outer = self.scoped.get(from).or_else(|| self.escaped.get(from));
            if outer.is_some_and(|outer| outer != to) {
                let mut reads = false;
                e.walk_type_slots(|ty| {
                    reads |= crate::ccl::free_names::names_in_type(ty).contains(from);
                });
                assert!(
                    !reads,
                    "a node binds `{from:?}` and a type of it may read the outer binder of that name"
                );
            }
        }
        let escaped = self.escaped;
        let scoped = std::mem::take(&mut self.scoped);
        let mut slots = SlotScope {
            within: Vec::new(),
            local: &local,
            scoped: &scoped,
            escaped,
            mint_binders: false,
        };
        e.walk_type_slots_mut(|ty| changed |= self.ty(ty, &mut slots));
        changed |= rename_capability_names(&mut e.own_capabilities, &slots);
        changed |= rename_capability_names(&mut e.capabilities, &slots);
        self.scoped = scoped;
        changed
    }

    /// Rename `ty` in `slots`. A function type's binder and a dependent tuple's component names
    /// take the name the scope gives them and bind it over what follows, as a term's binder does.
    fn ty(&mut self, ty: &mut Type, slots: &mut SlotScope<'_>) -> bool {
        let mut changed = false;
        match ty {
            Type::Refinement(_, refinements) => refinements.rewrite_each(|_, refinement| {
                changed |= self.retarget_held(refinement, slots);
            }),
            _ => {
                for held in ty.held_terms_mut() {
                    changed |= self.retarget_held(held, slots);
                }
            }
        }
        match ty {
            Type::ChanDom(name, _) => changed |= slots.retarget(name),
            Type::BarrierHole(names) if slots.renames_any(names.iter()) => {
                for name in Rc::make_mut(names) {
                    changed |= slots.retarget(name);
                }
            }
            Type::Fun {
                binder,
                fun_kind,
                domain,
                codomain,
                capabilities,
            } => {
                // A witness's kind is written outside the function's binder.
                for w in fun_kind.witnesses_mut() {
                    for t in w.types_mut() {
                        changed |= self.ty(t, slots);
                    }
                }
                changed |= self.ty(domain, slots);
                let depth = slots.within.len();
                let mut renamed = false;
                let retargeted = binder.map_names(|n| {
                    let to = slots.bind(n);
                    renamed |= to != *n;
                    to
                });
                if renamed {
                    *binder = retargeted;
                    changed = true;
                }
                changed |= rename_capability_names(capabilities, slots);
                changed |= self.ty(codomain, slots);
                slots.within.truncate(depth);
                return changed;
            }
            Type::DepTuple(components) => {
                let depth = slots.within.len();
                for (n, component) in components.iter_mut() {
                    changed |= self.ty(component, slots);
                    if let Some(n) = n {
                        let to = slots.bind(n);
                        if to != *n {
                            *n = to;
                            changed = true;
                        }
                    }
                }
                slots.within.truncate(depth);
                return changed;
            }
            Type::Family { binders, body } => {
                let depth = slots.within.len();
                for (name, domain) in binders.iter_mut() {
                    changed |= self.ty(domain, slots);
                    if let Some(name) = name {
                        let to = slots.bind(name);
                        if to != *name {
                            *name = to;
                            changed = true;
                        }
                    }
                }
                changed |= self.ty(body, slots);
                slots.within.truncate(depth);
                return changed;
            }
            // A type `let`'s binder is bound over its body alone; its definition, renamed with
            // the held terms above, reads the scope around the `let`.
            Type::Let(l) => {
                let l = Rc::make_mut(l);
                let depth = slots.within.len();
                let to = slots.bind(&l.name);
                if to != l.name {
                    l.name = to;
                    changed = true;
                }
                changed |= self.ty(&mut l.body, slots);
                slots.within.truncate(depth);
                return changed;
            }
            _ => {}
        }
        ty.walk_children_mut(|t| changed |= self.ty(t, slots));
        changed
    }

    /// Retarget a held term's references by `slots`, keeping the binders that its shared
    /// inference variables still read.
    fn retarget_held(
        &self,
        term: &mut dyn crate::ccl::ty::TermHolder,
        slots: &SlotScope<'_>,
    ) -> bool {
        if slots.within.is_empty()
            && slots.local.is_empty()
            && slots.scoped.is_empty()
            && slots.escaped.is_empty()
        {
            return false;
        }
        let context: Vec<_> = self
            .work
            .reads
            .borrow_mut()
            .read(term.held(), crate::ccl::free_names::EVERY_READ)
            .iter()
            .filter_map(|name| {
                let to = slots.get(name)?;
                (to != name).then(|| (name.clone(), to.clone()))
            })
            .collect();
        if context.is_empty() {
            return false;
        }
        let source = Rc::as_ptr(term.held());
        self.work.held.rebuild(term, &context, |term| {
            let scoped = context.iter().cloned().collect();
            let changed = rename(term, None, scoped, &Renames::new(), self.work);
            if changed {
                freshen_rewritten_binders(term, self.work);
            }
            changed
        });
        source != Rc::as_ptr(term.held())
    }
}

/// Retarget `n` by `renames`; whether it changed.
fn retarget(renames: &Renames, n: &mut Name) -> bool {
    match renames.get(n) {
        Some(to) if to != n => {
            *n = to.clone();
            true
        }
        _ => false,
    }
}

fn rename_capability_names(
    capabilities: &mut crate::ccl::capabilities::Capabilities,
    slots: &SlotScope<'_>,
) -> bool {
    let Some(clause) = capabilities.clause() else {
        return false;
    };
    if !slots.renames_any(clause.set.names().into_iter())
        && !clause
            .set
            .any_key(|name| slots.get(name).is_some_and(|to| to != name))
    {
        return false;
    }
    let renamed = |n: &Name| slots.get(n).cloned().unwrap_or_else(|| n.clone());
    *capabilities = capabilities.mapped(&|n: &Name| Some(renamed(n).into()), &|n: &Name| {
        Some(crate::ccl::place::EvaluatedKey::Value(renamed(n)))
    });
    true
}

/// The name occurrences `e` makes itself, mutably — the `&mut` half of
/// [`ScopedItem::VarRef`] / [`ScopedItem::KeyRef`].
///
/// Exhaustive with no wildcard arm for the same reason [`for_each_scoped_item`]
/// is: which names a node mentions of its own is part of its binding structure,
/// and a wildcard here would let a new name-mentioning node be silently skipped
/// by the rename that has to retarget it. `mut_walk_surfaces_the_same_names`
/// checks this against the immutable walk over the whole corpus.
fn for_each_name_mut<F>(e: &mut TypedExpr, f: &mut F)
where
    F: FnMut(ScopedItemMut<'_>) + ?Sized,
{
    use TypedExprNode as N;
    match &mut e.node {
        N::Var(n) => f(ScopedItemMut::VarRef(n)),
        N::Borrow(_) | N::MutWrite { .. } => {}
        N::Feed { name, .. } | N::Define { name, .. } => {
            f(ScopedItemMut::VarRef(name));
        }
        N::Begin { .. } => {
            if e.capabilities.known_set().is_some() {
                e.capabilities = e.capabilities.map_known_names(|n| {
                    let mut n = n.clone();
                    f(ScopedItemMut::VarRef(&mut n));
                    n
                });
            }
        }
        N::Transact { keys, writers, .. } => {
            for k in keys {
                f(ScopedItemMut::KeyRef(&mut k.name));
            }
            for w in writers {
                for k in w.read_keys.iter_mut().chain(&mut w.write_keys) {
                    f(ScopedItemMut::KeyRef(k));
                }
            }
        }
        // Mentions no name of its own. Enumerated rather than wildcarded — see
        // above.
        N::Lit(_)
        | N::Builtin(_)
        | N::TraitFn { .. }
        | N::Proj(_)
        | N::Source(..)
        | N::LoadFrom(_)
        | N::Reading(_)
        | N::Defer
        | N::Abstract
        | N::Error
        | N::Apply { .. }
        | N::Cast { .. }
        | N::BinOp { .. }
        | N::UnaryOp(..)
        | N::Aggregate { .. }
        | N::VariantCtor { .. }
        | N::NominalCtor { .. }
        | N::Method { .. }
        | N::List(_)
        | N::Tuple(_)
        | N::Arguments(_)
        | N::Record(_)
        | N::Compose(_)
        | N::Copair(_)
        | N::DisjointJoin(_)
        | N::Realized { .. }
        | N::ExprStmt { .. }
        | N::Lambda { .. }
        | N::Let { .. }
        | N::LetType { .. }
        | N::Run { .. }
        | N::MutDecl { .. }
        | N::LetRec { .. }
        | N::DefGroup { .. }
        | N::For { .. }
        | N::Case { .. }
        | N::Raise { .. }
        | N::Try { .. }
        | N::Comprehension { .. } => {}
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn copied_type_binders_keep_their_reads_and_share_only_free_names() {
        let index = Name::fresh("index");
        let dependent = Name::fresh("dependent");
        let captured = Name::fresh("captured");
        let int = Type::Base(crate::ccl::BaseType::Int);
        let read = |name: &Name| {
            Type::refined_one(
                int.clone(),
                crate::ccl::Refinement::born(crate::ccl::ty::HeldTerm::new(TypedExpr::var(
                    name.clone(),
                ))),
            )
        };
        let template = Type::Family {
            binders: vec![
                (Some(index.clone()), read(&captured)),
                (Some(dependent.clone()), read(&index)),
            ],
            body: Box::new(read(&dependent)),
        };
        let mut copy = Type::Tuple(vec![template.clone(), template]);
        freshen_type_binders(&mut copy, crate::ccl::Ids::Fresh);
        let Type::Tuple(parts) = &copy else {
            panic!("a tuple of copied families");
        };
        let names: Vec<_> = parts
            .iter()
            .map(|family| {
                let Type::Family { binders, body } = family else {
                    panic!("a copied family");
                };
                let [(Some(copied), _), (Some(copied_dependent), domain)] = binders.as_slice()
                else {
                    panic!("two named indices");
                };
                assert_ne!(copied, &index);
                assert_ne!(copied_dependent, &dependent);
                assert_eq!(
                    crate::ccl::free_names::names_in_type(domain),
                    [copied.clone()].into()
                );
                assert_eq!(
                    crate::ccl::free_names::names_in_type(body),
                    [copied_dependent.clone()].into()
                );
                copied
            })
            .collect();
        assert_ne!(names[0], names[1]);
        assert_eq!(
            crate::ccl::free_names::names_in_type(&copy),
            [captured].into()
        );
    }

    #[test]
    fn renaming_keeps_nested_terms_shared_under_equal_names() {
        use crate::ccl::ty::HeldTerm;
        use crate::ccl::{BaseType, Refinement};

        let from = Name::fresh("from");
        let to = Name::fresh_like(&from);
        let refined = |e| {
            let predicate = Refinement::born(HeldTerm::new(e));
            Type::refined_one(Type::Base(BaseType::Int), predicate)
        };
        let inner = refined(TypedExpr::var(from.clone()));
        let mut ty = Type::Tuple(vec![
            refined(TypedExpr::var(from.clone()).with_ty(inner.clone())),
            refined(TypedExpr::var(from.clone()).with_ty(inner)),
        ]);
        let renames = Renames::from([(from, to.clone())]);
        assert!(rename_names_in_type(
            &mut ty,
            &renames,
            crate::ccl::Ids::Fresh
        ));

        let Type::Tuple(parts) = ty else {
            unreachable!()
        };
        let nested: Vec<_> = parts
            .iter()
            .map(|part| &part.refinements()[0].predicate.ty.refinements()[0].predicate)
            .collect();
        assert!(Rc::ptr_eq(nested[0], nested[1]));
        assert!(matches!(&nested[0].node, N::Var(name) if *name == to));
    }

    #[test]
    #[should_panic(expected = "freshening a copied term requires one binding site for each name")]
    fn a_copied_term_must_have_distinct_binding_sites() {
        let x = Name::fresh("x");
        let lambda = || {
            TypedExpr::lambda(
                x.clone(),
                Occurrence::mint(),
                Type::Hole,
                TypedExpr::var(x.clone()),
            )
        };
        let mut e = TypedExpr::tuple(vec![lambda(), lambda()]);
        freshen_bound_names(&mut e, crate::ccl::Ids::Fresh);
    }

    use super::*;
    use crate::ccl::Occurrence;
    use crate::ccl::RecordEntry;
    use crate::ccl::{
        Branch, Builtin, Generator, Lit, Pattern, ProjKey, Type, TypedBinding, TypedExprNode as N,
        WriterSite,
    };

    fn var(n: &str) -> TypedExpr {
        TypedExpr::var(n)
    }
    fn int(n: i64) -> TypedExpr {
        TypedExpr::lit(Lit::int(n))
    }
    fn bind(n: &str) -> TypedBinding {
        TypedBinding::new_unannotated(n, Occurrence::mint())
    }
    fn node(n: N) -> TypedExpr {
        TypedExpr::new(n)
    }

    /// One instance of **every** [`TypedExprNode`] variant.
    ///
    /// Completeness is *checked*, not merely prompted — see
    /// [`corpus_covers_every_variant`].
    fn corpus() -> Vec<TypedExpr> {
        vec![
            int(1),
            var("x"),
            node(N::Builtin(Builtin::Id)),
            TypedExpr::apply(var("f"), var("a")),
            node(N::Cast {
                value: Box::new(var("v")),
                target: Type::Hole,
            }),
            comprehension_two_guarded_generators(),
            TypedExpr::binop(
                var("l"),
                crate::ccl::BinOpKind::Arithmetic(crate::ccl::ArithmeticKind::Add),
                var("r"),
            ),
            node(N::UnaryOp(
                crate::ccl::UnaryOpKind::Neg,
                Box::new(var("u")),
                Default::default(),
            )),
            TypedExpr::borrow(Place::whole("borrowed", Occurrence::mint())),
            TypedExpr::lambda("p", Occurrence::mint(), Type::Hole, var("p")),
            node(N::Aggregate {
                input: Box::new(var("agg")),
                kind: crate::ccl::AggregateKind::Sum,
            }),
            TypedExpr::let_bind("l", Occurrence::mint(), var("bound"), var("l")),
            TypedExpr::let_type(
                "Alias",
                crate::ccl::module_type::AliasType::Type(Type::Hole),
                var("aliased"),
            ),
            node(N::Run {
                name: "eu".into(),
                module: chl_parser::ModulePath::new(["shop".into()]),
                statement: chl_parser::ast::Span::new(chl_parser::FileId::ROOT, 0, 0),
                arguments: Vec::new(),
                modules: Vec::new(),
                types: Vec::new(),
                consts: Vec::new(),
                body: Box::new(var("rest")),
            }),
            TypedExpr::mut_decl(
                "md",
                Occurrence::mint(),
                Type::mutable(Type::Hole, Type::Hole),
                var("seed"),
                var("md"),
            ),
            node(N::List(vec![var("e0"), var("e1")])),
            case_with_two_branches(),
            TypedExpr::variant_ctor("T", Occurrence::mint(), var("pl")),
            TypedExpr::nominal_ctor(
                crate::ccl::nominal::NominalDecl::declared(
                    "N".into(),
                    Vec::new(),
                    chl_parser::ast::Span::new(chl_parser::FileId::ROOT, 0, 0),
                    false,
                ),
                "c",
                var("pl"),
            ),
            node(N::TraitFn {
                trait_: Rc::new(crate::ccl::lower::std_instances())
                    .std_trait(crate::ccl::infer::solver::traits::StdTrait::Addable),
                function: "add".into(),
                operands: vec![Type::Hole],
                assoc: Vec::new(),
                obligation: Default::default(),
            }),
            node(N::Method {
                name: "m".into(),
                args: 0,
                candidates: vec![crate::ccl::MethodCandidate {
                    decl: crate::ccl::nominal::NominalDecl::declared(
                        "N".into(),
                        Vec::new(),
                        chl_parser::ast::Span::new(chl_parser::FileId::ROOT, 0, 0),
                        false,
                    ),
                    params: 0,
                    function: var("N::m"),
                    copy: false,
                }],
                obligation: Default::default(),
            }),
            transact_one_key_one_writer(),
            TypedExpr::letrec(vec![(bind("f"), var("g")), (bind("g"), var("f"))], var("f")),
            TypedExpr::def_group(vec![(bind("f"), var("g")), (bind("g"), var("a"))], var("f")),
            node(N::For {
                position: Box::new(Name::raw("q")),
                target: bind("t"),
                iter: Box::new(var("xs")),
                body: Box::new(var("t")),
            }),
            TypedExpr::tuple(vec![var("t0"), var("t1")]),
            TypedExpr::arguments(vec![var("a0"), var("a1")]),
            node(N::Record(vec![
                RecordEntry::new("a", Occurrence::mint(), var("ra")),
                RecordEntry::new("b", Occurrence::mint(), var("rb")),
            ])),
            node(N::Compose(vec![var("c0"), var("c1")])),
            TypedExpr::copair(vec![var("cp0"), var("cp1")]),
            TypedExpr::disjoint_join(vec![var("dj0"), var("dj1")]),
            node(N::Realized {
                legs: vec![var("r0"), var("r1")],
                staged: Rc::new(var("r")),
            }),
            TypedExpr::expr_stmt(var("stmt"), var("rest")),
            node(N::Begin {
                domain: Type::default_txn_for_tests(),
                body: Box::new(var("bg")),
                commits_on: None,
            }),
            TypedExpr::feed("d", Occurrence::mint(), var("fv")),
            node(N::Define {
                name_occurrence: Occurrence::mint(),
                name: Name::raw("d"),
                value: Box::new(var("dv")),
            }),
            node(N::MutWrite {
                place: Place::whole(Name::raw("m"), Occurrence::mint()),
                value: Box::new(var("mv")),
            }),
            node(N::Proj(ProjKey::Index(0))),
            node(N::Source("src".into(), Vec::new())),
            node(N::LoadFrom("load_from_var".into())),
            node(N::Reading(crate::ccl::Reading {
                kind: crate::ccl::ReadingKind::Clock,
                site: crate::ccl::site::root_site(crate::ccl::site::PlaceKind::Builtin, "clock", 0),
            })),
            node(N::Raise {
                value: Box::new(var("raised")),
            }),
            node(N::Try {
                body: Box::new(var("tried")),
                handlers: vec![crate::ccl::expr::Handler {
                    catches: Type::Hole,
                    binding: bind("caught"),
                    body: var("caught"),
                }],
            }),
            node(N::Defer),
            node(N::Abstract),
            node(N::Error),
        ]
    }

    /// `[ce for ct1 in cxs1 if cg1 for ct2 in cxs2 if cg2]` — the node whose
    /// scopes *nest*: `cxs1` sits outside every target, `cg1` and `cxs2` under
    /// `ct1` alone, and `cg2` and the element under both.
    fn comprehension_two_guarded_generators() -> TypedExpr {
        node(N::Comprehension {
            generators: vec![
                Generator {
                    target: bind("ct1"),
                    iter: var("cxs1"),
                    guards: vec![var("cg1")],
                },
                Generator {
                    target: bind("ct2"),
                    iter: var("cxs2"),
                    guards: vec![var("cg2")],
                },
            ],
            element: Box::new(var("ce")),
        })
    }

    /// A payload-binding branch followed by a payload-free one: the node that
    /// alternates between a real scope and the ambient one.
    fn case_with_two_branches() -> TypedExpr {
        node(N::Case {
            scrutinee: Some(Box::new(var("s"))),
            branches: vec![
                Branch {
                    pattern: Some(Pattern {
                        head_occurrence: Occurrence::mint(),
                        head: crate::ccl::PatternHead::Tag("T".into()),
                        binding: bind("payload"),
                        empty_payload: false,
                    }),
                    guard: var("g0"),
                    body: var("payload"),
                },
                Branch {
                    pattern: None,
                    guard: var("g1"),
                    body: var("b1"),
                },
            ],
            refuted: Vec::new(),
        })
    }

    fn transact_one_key_one_writer() -> TypedExpr {
        node(N::Transact {
            keys: vec![crate::ccl::TransactKey {
                name: Name::raw("k"),
                init: int(0),
                site: None,
            }],
            writers: vec![WriterSite {
                read_keys: vec![Name::raw("k")],
                write_keys: vec![Name::raw("k")],
                source: var("src"),
                body: var("wbody"),
                fed_back: Vec::new(),
            }],
            domain: Type::default_txn_for_tests(),
            parameter: None,
        })
    }

    /// Declares `variant_name` and derives `VARIANT_COUNT` from the *same* arm
    /// list, which is what turns corpus completeness from a prompt into a check:
    /// a new [`TypedExprNode`] variant makes the match non-exhaustive, adding
    /// the arm bumps the count, and the bumped count fails
    /// [`corpus_covers_every_variant`] until [`corpus`] gains an instance.
    macro_rules! variants {
        ($($pat:pat => $name:literal),+ $(,)?) => {
            /// Labels a node for the assertion messages below.
            fn variant_name(node: &TypedExprNode) -> &'static str {
                match node { $($pat => $name),+ }
            }
            /// The number of [`TypedExprNode`] variants, derived from the arm
            /// list above rather than declared independently of it.
            const VARIANT_COUNT: usize = [$($name),+].len();
        };
    }

    variants! {
        N::Lit(_) => "Lit",
        N::Var(_) => "Var",
        N::Borrow(_) => "Borrow",
        N::Builtin(_) => "Builtin",
        N::Apply { .. } => "Apply",
        N::Cast { .. } => "Cast",
        N::Comprehension { .. } => "Comprehension",
        N::BinOp { .. } => "BinOp",
        N::UnaryOp(..) => "UnaryOp",
        N::Lambda { .. } => "Lambda",
        N::Aggregate { .. } => "Aggregate",
        N::Let { .. } => "Let",
        N::LetType { .. } => "LetType",
        N::Run { .. } => "Run",
        N::MutDecl { .. } => "MutDecl",
        N::List(_) => "List",
        N::Case { .. } => "Case",
        N::Raise { .. } => "Raise",
        N::Try { .. } => "Try",
        N::VariantCtor { .. } => "VariantCtor",
        N::NominalCtor { .. } => "NominalCtor",
        N::Method { .. } => "Method",
        N::TraitFn { .. } => "TraitFn",
        N::Transact { .. } => "Transact",
        N::LetRec { .. } => "LetRec",
        N::DefGroup { .. } => "DefGroup",
        N::For { .. } => "For",
        N::Tuple(_) => "Tuple",
        N::Arguments(_) => "Arguments",
        N::Record(_) => "Record",
        N::Compose(_) => "Compose",
        N::Copair(_) => "Copair",
        N::DisjointJoin(_) => "DisjointJoin",
        N::Realized { .. } => "Realized",
        N::ExprStmt { .. } => "ExprStmt",
        N::Begin { .. } => "Begin",
        N::Feed { .. } => "Feed",
        N::Define { .. } => "Define",
        N::MutWrite { .. } => "MutWrite",
        N::Proj(_) => "Proj",
        N::Source(..) => "Source",
        N::LoadFrom(_) => "LoadFrom",
        N::Reading(_) => "Reading",
        N::Defer => "Defer",
        N::Abstract => "Abstract",
        N::Error => "Error",
    }

    /// Every consistency check below is only as good as the corpus, so the
    /// corpus is checked too: one instance per variant, no duplicates (a second
    /// `Apply` would otherwise mask a missing `Begin`).
    #[test]
    fn corpus_covers_every_variant() {
        let mut names: Vec<&str> = corpus().iter().map(|e| variant_name(&e.node)).collect();
        let instances = names.len();
        names.sort_unstable();
        names.dedup();
        assert_eq!(
            names.len(),
            instances,
            "the corpus has two instances of one variant, which would mask a missing one"
        );
        assert_eq!(
            instances, VARIANT_COUNT,
            "the corpus is missing a `TypedExprNode` variant — every variant needs an instance \
             for the walk-consistency checks in this module to cover it"
        );
    }

    /// The invariant [`for_each_scoped_item_mut`] rests on: the scoped walk
    /// yields exactly `walk_children`'s children, in order.
    #[test]
    fn child_enumeration_matches_walk_children() {
        for e in corpus() {
            let mut walked: Vec<*const TypedExpr> = Vec::new();
            e.walk_children(|c| walked.push(c));
            let mut scoped: Vec<*const TypedExpr> = Vec::new();
            for_each_scoped_item(&e, &mut |item| {
                if let ScopedItem::Child { expr, .. } = item {
                    scoped.push(expr);
                }
            });
            assert_eq!(
                walked,
                scoped,
                "child enumeration diverged for `{}`",
                variant_name(&e.node)
            );
        }
    }

    /// The scoped walk and [`TypedExpr::walk_bound_names`] must agree on which
    /// bindings a node declares — the former by scope, the latter by slot.
    ///
    /// A node's scopes are disjoint, and their concatenation is `walk_bound_names`,
    /// except a `Comprehension`'s: its binders come into scope one generator at
    /// a time, so each scope extends the one before it and the last one is
    /// `walk_bound_names`. Checking the concatenation everywhere else is what
    /// catches a binder slot listed in two scopes that should be disjoint, such
    /// as a `Case` payload leaking into a sibling branch.
    #[test]
    fn declared_binders_match_walk_bound_names() {
        fn ptrs(b: Binders<'_>) -> Vec<*const Name> {
            b.names().map(|n| n as *const _).collect()
        }
        for e in corpus() {
            let mut declared: Vec<*const Name> = Vec::new();
            e.walk_bound_names(|n| declared.push(n));

            let runs = scope_runs(&e);
            let scoped: Vec<*const Name> = if matches!(e.node, N::Comprehension { .. }) {
                for w in runs.windows(2) {
                    assert!(
                        ptrs(w[1]).starts_with(&ptrs(w[0])),
                        "a comprehension's scopes must each extend the one before"
                    );
                }
                runs.last().map(|r| ptrs(*r)).unwrap_or_default()
            } else {
                runs.iter().flat_map(|r| ptrs(*r)).collect()
            };
            assert_eq!(
                declared,
                scoped,
                "binder declaration diverged for `{}`",
                variant_name(&e.node)
            );
        }
    }

    /// The type slots the scoped walk yields under a node's binders and the ones in the node's
    /// own scope are, together, every slot [`TypedExpr::walk_type_slots`] reaches, each once.
    #[test]
    fn type_slots_split_between_the_scopes() {
        for e in corpus() {
            let mut every: Vec<*const Type> = Vec::new();
            e.walk_type_slots(|t| every.push(t));
            let mut split: Vec<*const Type> = Vec::new();
            e.walk_ambient_type_slots(|t| split.push(t));
            for_each_scoped_item(&e, &mut |item| {
                if let ScopedItem::TypeSlot { ty, binders } = item {
                    assert!(
                        !binders.is_empty(),
                        "a scoped type slot of `{}` sits under no binder",
                        variant_name(&e.node)
                    );
                    split.push(ty);
                }
            });
            every.sort();
            split.sort();
            assert_eq!(
                every,
                split,
                "type slots diverged for `{}`",
                variant_name(&e.node)
            );
        }
    }

    /// The scopes a node opens, in child order, with each run collapsed to one
    /// entry — the same grouping [`for_each_scoped_item_mut`] performs, and
    /// well-defined only because a scope's children are consecutive.
    fn scope_runs(e: &TypedExpr) -> Vec<Binders<'_>> {
        let mut runs: Vec<Binders<'_>> = Vec::new();
        for_each_scoped_item(e, &mut |item| {
            if let ScopedItem::Child { binders, .. } = item
                && !runs.last().is_some_and(|p| p.is_same_scope(binders))
            {
                runs.push(binders);
            }
        });
        runs
    }

    /// The consecutiveness invariant, which two things rest on:
    /// [`scope_runs`] recovers each scope by collapsing *adjacent* children, and
    /// a consumer that carries per-scope state rebuilds it only when the scope
    /// changes. A node that interleaved two scopes would break both. The
    /// ambient scope is exempt — it is not a scope the node opens, and a `Case`
    /// returns to it whenever a branch binds no payload.
    #[test]
    fn scopes_are_consecutive_and_entered_once() {
        for e in corpus() {
            let opened: Vec<Vec<*const Name>> = scope_runs(&e)
                .into_iter()
                .filter(|s| !s.is_empty())
                .map(|s| s.names().map(|n| n as *const _).collect())
                .collect();
            let entered = opened.len();
            let mut distinct = opened;
            distinct.sort();
            distinct.dedup();
            assert_eq!(
                entered,
                distinct.len(),
                "a scope was re-entered after being left in `{}`",
                variant_name(&e.node)
            );
        }
    }

    /// The mutable walk must hand each child the same binder names the
    /// immutable walk scopes over it — the positional pairing both rest on.
    #[test]
    fn mut_walk_pairs_the_same_binders() {
        for e in corpus() {
            let expected: Vec<Vec<Name>> = {
                let mut v = Vec::new();
                for_each_scoped_item(&e, &mut |item| {
                    if let ScopedItem::Child { binders, .. } = item {
                        v.push(binders.names().cloned().collect());
                    }
                });
                v
            };
            let mut actual: Vec<Vec<Name>> = Vec::new();
            let mut scope: Vec<Name> = Vec::new();
            let mut e = e;
            for_each_scoped_item_mut(&mut e, &mut |item| match item {
                ScopedItemMut::Scope(names) => scope = names.to_vec(),
                ScopedItemMut::Child(_) => actual.push(scope.clone()),
                ScopedItemMut::VarRef(_)
                | ScopedItemMut::KeyRef(_)
                | ScopedItemMut::PlaceRef(_) => {}
            });
            assert_eq!(
                expected,
                actual,
                "mut walk diverged for `{}`",
                variant_name(&e.node)
            );
        }
    }

    /// A `Scope` item per *scope*, not per child. This is what lets a consumer
    /// pay for a scope crossing once — substitution's Barendregt check walks
    /// every replacement term, so per-child would make a `LetRec` group
    /// quadratic in its width.
    #[test]
    fn one_scope_item_per_scope_run() {
        for e in corpus() {
            let expected = scope_runs(&e).len();
            let mut opened = 0usize;
            let mut e = e;
            for_each_scoped_item_mut(&mut e, &mut |item| {
                if matches!(item, ScopedItemMut::Scope(_)) {
                    opened += 1;
                }
            });
            assert_eq!(
                expected,
                opened,
                "`{}` opened {opened} scopes for {expected} runs",
                variant_name(&e.node)
            );
        }
    }

    /// The mutable walk's own exhaustive name match must surface exactly the
    /// occurrences the immutable one declares — the agreement that lets
    /// substitution retarget a renamed handle by folding over the walk instead
    /// of re-deriving the set behind a wildcard.
    #[test]
    fn mut_walk_surfaces_the_same_names() {
        for e in corpus() {
            let mut expected: Vec<(&str, Name)> = Vec::new();
            for_each_scoped_item(&e, &mut |item| match item {
                ScopedItem::VarRef(n) => expected.push(("var", n.clone())),
                ScopedItem::KeyRef(n) => expected.push(("key", n.clone())),
                ScopedItem::Child { .. } | ScopedItem::TypeSlot { .. } => {}
            });
            let mut actual: Vec<(&str, Name)> = Vec::new();
            let mut e = e;
            for_each_scoped_item_mut(&mut e, &mut |item| match item {
                ScopedItemMut::VarRef(n) => actual.push(("var", n.clone())),
                ScopedItemMut::PlaceRef(place) => actual.push(("var", place.root.clone())),
                ScopedItemMut::KeyRef(n) => actual.push(("key", n.clone())),
                ScopedItemMut::Scope(_) | ScopedItemMut::Child(_) => {}
            });
            assert_eq!(
                expected,
                actual,
                "name occurrences diverged for `{}`",
                variant_name(&e.node)
            );
        }
    }

    /// Spot-check the rules that are easy to get backwards.
    #[test]
    fn the_scoping_rules() {
        let binders_of = |e: &TypedExpr| -> Vec<Vec<String>> {
            let mut v = Vec::new();
            for_each_scoped_item(e, &mut |item| {
                if let ScopedItem::Child { binders, .. } = item {
                    v.push(binders.names().map(|n| n.base().to_string()).collect());
                }
            });
            v
        };

        // Let: `bound_expr` outside, `body` inside.
        assert_eq!(
            binders_of(&TypedExpr::let_bind(
                "l",
                Occurrence::mint(),
                var("a"),
                var("b")
            )),
            vec![Vec::<String>::new(), vec!["l".to_string()]],
        );
        // Lambda: the one child is under the param.
        assert_eq!(
            binders_of(&TypedExpr::lambda(
                "p",
                Occurrence::mint(),
                Type::Hole,
                var("p")
            )),
            vec![vec!["p".to_string()]],
        );
        // For: `iter` outside, `body` under the position and the target.
        assert_eq!(
            binders_of(&node(N::For {
                position: Box::new(Name::raw("q")),
                target: bind("t"),
                iter: Box::new(var("xs")),
                body: Box::new(var("t")),
            })),
            vec![Vec::<String>::new(), vec!["q".to_string(), "t".to_string()]],
        );
        // LetRec: the whole group over every definition and the body.
        let group = vec!["f".to_string(), "g".to_string()];
        assert_eq!(
            binders_of(&TypedExpr::letrec(
                vec![(bind("f"), var("g")), (bind("g"), var("f"))],
                var("f"),
            )),
            vec![group.clone(), group.clone(), group],
        );
        // Case: the pattern binder covers its own branch only.
        assert_eq!(
            binders_of(&case_with_two_branches()),
            vec![
                Vec::<String>::new(),
                vec!["payload".to_string()],
                vec!["payload".to_string()],
                Vec::<String>::new(),
                Vec::<String>::new(),
            ],
        );
    }

    /// A `Feed` target is a variable use; a `Transact` key is a label. Both are
    /// name occurrences, and the distinction is exactly what lets a
    /// free-variable walker skip the latter.
    #[test]
    fn name_occurrences_are_classified() {
        let mut vars = Vec::new();
        let mut keys = Vec::new();
        let mut record = |e: &TypedExpr| {
            for_each_scoped_item(e, &mut |item| match item {
                ScopedItem::VarRef(n) => vars.push(n.base().to_string()),
                ScopedItem::KeyRef(n) => keys.push(n.base().to_string()),
                ScopedItem::Child { .. } | ScopedItem::TypeSlot { .. } => {}
            });
        };
        record(&TypedExpr::feed("d", Occurrence::mint(), var("v")));
        record(&transact_one_key_one_writer());
        assert_eq!(vars, vec!["d".to_string()]);
        assert_eq!(
            keys,
            vec!["k".to_string(), "k".to_string(), "k".to_string()]
        );
    }
}
