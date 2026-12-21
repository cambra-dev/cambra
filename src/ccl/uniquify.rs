//! α-uniquification at lowering: the minting pass of the Barendregt
//! convention.
//!
//! Lowering builds most of the tree with raw names — spellings straight from the
//! source program, where two distinct binders can share one spelling (Python
//! reassignment lowers to a shadowing `let`). This pass walks the lowered
//! tree once, mints a fresh [`Name`] uid at every binding site, and rewrites
//! each bound variable reference to the name of the binder that lexically
//! binds it. After it runs, two binders are equal iff they are the *same*
//! binder. Structural equality coincides with α-equivalence only for terms
//! copied from one minted term: copies keep their uids, so downstream
//! equality-mediated decisions (refinement dedup, demand satisfaction,
//! structural reconciles) compare names without a scope analysis. Two
//! independently minted α-equivalent terms carry different uids and compare
//! unequal. See `src/ccl/design/ir.md`,
//! "Structured names and α-uniquification (Barendregt convention)".
//!
//! The convention this establishes (see `src/ccl/names.rs`): **unique binding
//! sites at lowering; copying preserves uids; no pass mints fresh uids on an
//! equality-mediated path.** Downstream passes that duplicate terms
//! (discharges, `let`-closing, monomorphization splices) copy minted names
//! verbatim, so copies compare equal by construction.
//!
//! Scope rules are the ones declared in [`crate::ccl::scope`]: lambda params,
//! `let` bindings (non-recursive: the bound expression sees the outer scope),
//! loop accumulators, `letrec` groups, and case-pattern payloads bind;
//! `Feed`/`Define`/`MutWrite` target names are *uses* of the binder they name.
//!
//! This is the one scope-aware pass that does **not** fold over
//! [`crate::ccl::scope::for_each_scoped_item`], and the reason is that it does
//! not merely *observe* binders — it mints them. A scoped walk hands out the
//! binders covering each child; this pass needs `&mut` access to the binding
//! *slot* in order to rewrite the name, has to mint before descending anywhere
//! it scopes over (`LetRec` must mint the whole group before walking any
//! definition), and must unwind its environment stack in step. What it can and
//! does share is the binder *enumeration*: [`assert_all_binders_minted`] checks
//! its output through [`crate::ccl::TypedExpr::walk_binders`], which is
//! exhaustive over [`crate::ccl::TypedExprNode`] for exactly this reason — so a
//! binding form this pass forgets to mint cannot be invisible to the post-pass
//! assertion, and fails it rather than passing silently. (That the enumeration
//! and the scoping rules agree on the declaration set is a test in
//! `crate::ccl::scope`.)
//!
//! Type-borne refinement predicates are full terms and are walked under the
//! environment of their syntactic origin (a `Cast` target, a user annotation,
//! or a type alias's [`LetType`](crate::ccl::TypedExprNode::LetType) —
//! pre-inference, predicates exist nowhere else): their free variables resolve
//! against that origin's lexical scope, and binders *inside* a predicate mint
//! like any other. The pass removes each `LetType`, which has no job left once
//! its predicates are resolved. The reserved [`crate::ccl::REFINEMENT_BINDER`] is
//! bound by the refinement itself, never enters the environment, and stays
//! raw — one shared name per refinement depth (see [`crate::ccl::Refinement`]).
//! Predicates are immutable `Rc<TypedExpr>`, so uniquifying one **rebuilds**
//! it. A predicate term shared by `Rc` across occurrences (lowering's clones
//! share predicate terms deliberately) is rebuilt **once** — keyed by
//! [`crate::ccl::PredicateId`] in `memo` — and every occurrence is re-pointed at the same
//! rebuilt `Rc`, preserving the sharing.
//!
//! A variable that resolves to no binder is left raw — it is either a
//! reference inference will reject as unbound, or a reserved name resolved
//! by other means.
//!
//! **Mint before copy.** Lowering places some terms at several positions: a
//! chained comparison places its middle operand twice, and a group-by places its
//! collection and key function in its key domain and its partition. A
//! refinement nested in such a term is one shared `Rc` across the copies, which
//! `memo` rebuilds once, against whichever copy's binders it meets first, so a
//! copy of a raw term would leave the others' nested refinements naming a
//! binder they do not have. Lowering therefore places these terms through
//! `MintedTerm` (`lower/exprs.rs`), which runs this pass on the term before
//! taking any copy, and each copy then renames the binders it introduces,
//! rebuilding the nested refinements that read them
//! (`src/ccl/design/type-inference.md`, "Every binder is bound in one place").
//! [`crate::ccl::comprehension`] runs after this pass and renames its filter
//! copies the same way. This pass treats minted names as settled: minted
//! binding sites are not re-minted and push nothing on the environment (their
//! bound variables are already resolved; their free variables are still raw
//! and resolve against the environment at the position of each copy), which
//! makes the pass idempotent. A uid occurs at several binding sites only where
//! one predicate shared by `Rc` rides several type slots, so the checked
//! invariant here is "every binding site is minted"; inference types each such
//! occurrence under names of its own.

use std::collections::HashMap;

use crate::ccl::ccl_utils::PredMemo;
use crate::ccl::names::Home;
use crate::ccl::{Expr, Name, Type, TypedBinding, TypedExprNode};
#[cfg(debug_assertions)]
use crate::ccl::{PredicateId, Refinement};
use std::sync::Arc;

/// Every **distinct** refinement-predicate term reachable from `expr`, as a
/// multiset of their id-sets, deduped by `Rc` pointer.
///
/// One predicate term riding many type slots is one term; two entries here mean
/// two genuinely different `Rc`s. Used to assert uniquify's predicate handling is
/// **1:1** — see the tripwire in [`run`].
#[cfg(debug_assertions)]
fn distinct_predicate_terms(expr: &Expr) -> Vec<Vec<crate::ccl::provenance::NodeId>> {
    use crate::ccl::provenance::NodeId;
    use std::collections::{HashMap, HashSet};

    fn ids_of(e: &Expr, out: &mut Vec<NodeId>) {
        e.for_each_own_id(|id| out.push(id));
        e.walk_children(|c| ids_of(c, out));
    }
    fn from_ty(t: &Type, acc: &mut HashMap<usize, Vec<NodeId>>, seen: &mut HashSet<usize>) {
        if let Type::Refinement(_, rs) = t {
            for r in rs.iter() {
                let key = std::rc::Rc::as_ptr(&r.predicate) as usize;
                if seen.insert(key) {
                    let mut v = Vec::new();
                    ids_of(&r.predicate, &mut v);
                    v.sort_unstable();
                    acc.insert(key, v);
                    from_expr(&r.predicate, acc, seen);
                }
            }
        }
        t.walk_children(|c| from_ty(c, acc, seen));
    }
    fn from_expr(e: &Expr, acc: &mut HashMap<usize, Vec<NodeId>>, seen: &mut HashSet<usize>) {
        // Uniquify removes a `LetType`, so a predicate only its type holds, that of an
        // alias with no use, exists before the pass and not after. The predicates of
        // a used alias ride its uses, and count there.
        if let TypedExprNode::LetType { body, .. } = &e.node {
            return from_expr(body, acc, seen);
        }
        // Every type slot, including a binder's: uniquify rebuilds the predicates on
        // a binder's type and annotation too (`binding_tys`).
        e.walk_type_slots(|t| from_ty(t, acc, seen));
        e.walk_children(|c| from_expr(c, acc, seen));
    }
    let mut acc = HashMap::new();
    let mut seen = HashSet::new();
    from_expr(expr, &mut acc, &mut seen);
    let mut out: Vec<Vec<NodeId>> = acc.into_values().collect();
    out.sort();
    out
}

/// α-uniquify every binder in `expr` (see module docs). Lowering runs it on
/// each module's tree, and the pipeline runs it again on the linked program
/// before channelization. The pass is idempotent, so the second run changes
/// nothing lowering minted.
pub fn run(expr: Expr) -> Expr {
    run_in(expr, &HashMap::new(), None)
}

/// [`run`] on the tree of one module, with `scope` beneath every binder of
/// `expr`: a raw reference that no binder of `expr` binds resolves to the name
/// `scope` maps its spelling to. A run's references to other modules' members,
/// `m::f`, and its module's `use` names enter its tree this way
/// (`docs/modules.md`, "A module lowers once").
///
/// `home` is the imported module or the run whose top-level binders are minted
/// with it as their [`Name::home`]. A top-level binder is one on the module's
/// spine, the chain of `let`, `MutDecl`, statement, `LetType`, and `DefGroup`
/// bodies from the root of `expr`.
pub fn run_in(mut expr: Expr, scope: &HashMap<String, Name>, home: Option<Home>) -> Expr {
    debug_assert!(
        scope.values().all(|name| !name.is_raw()),
        "uniquify: a scope entry is a minted name"
    );
    // Snapshot every node's `NodeId` before the rename so we can assert
    // it survives unchanged (collected only under debug_assertions).
    #[cfg(debug_assertions)]
    let before_ids = collect_node_ids(&expr);
    // The **1:1 predicate** precondition. Uniquify cannot mutate through a
    // predicate's `Rc`, so it rebuilds each one and repoints the refinement it
    // was handed. That is only a *replacement* — and preserving the ids only
    // honest — if the walk reaches every occurrence, so that no original term
    // survives beside its rebuild. Asserted rather than assumed: N distinct
    // predicate terms in, N distinct terms out, carrying the same ids.
    #[cfg(debug_assertions)]
    let before_preds = distinct_predicate_terms(&expr);

    let mut u = Uniquifier {
        home: home.map(Arc::new),
        top_level: true,
        env: scope
            .iter()
            .map(|(spelling, name)| (spelling.clone(), vec![name.clone()]))
            .collect(),
        // Replacing, not deriving: this walk reaches every occurrence of every
        // predicate it rebuilds, so no original survives beside its rebuild. The
        // tripwire below asserts that 1:1 correspondence on every compile.
        memo: PredMemo::replacing(),
        #[cfg(debug_assertions)]
        undeclared_aliases: alias_predicates(&expr),
    };
    u.expr(&mut expr);
    debug_assert!(
        u.env
            .iter()
            .all(|(spelling, stack)| stack.len() == usize::from(scope.contains_key(spelling))),
        "uniquify: environment must be fully unwound after the walk"
    );
    #[cfg(debug_assertions)]
    assert_all_binders_minted(&expr);
    #[cfg(debug_assertions)]
    {
        let after_ids = collect_node_ids(&expr);
        debug_assert_eq!(
            before_ids, after_ids,
            "uniquify must preserve every NodeId but a removed `LetType`'s (1:1 in-place \
             rename); provenance ids are stable across this pass"
        );
        let after_preds = distinct_predicate_terms(&expr);
        debug_assert_eq!(
            before_preds.len(),
            after_preds.len(),
            "uniquify must be 1:1 on predicate terms: {} distinct terms in, {} out. \
             A mismatch means the walk missed an occurrence, so an original term \
             survives beside its rebuild — and then preserving their ids puts one \
             id-set on two live terms.",
            before_preds.len(),
            after_preds.len(),
        );
        debug_assert_eq!(
            before_preds, after_preds,
            "uniquify's rebuilt predicate terms must carry the same ids as the \
             terms they replace",
        );
    }
    expr
}

struct Uniquifier {
    /// The imported module or run whose top-level binders this pass mints
    /// ([`run_in`]).
    home: Option<Arc<Home>>,
    /// Whether the node being entered is on the module's spine, the chain of
    /// `let`, `MutDecl`, statement, `LetType`, and `DefGroup` bodies from the
    /// root, where a `let`, a `MutDecl` or a `DefGroup` binds a member of the
    /// module. Each node clears it on
    /// entry, and a top-level one of those sets it again for its body.
    top_level: bool,
    /// Lexical environment: source spelling → stack of minted names, the
    /// innermost binder last. Raw `Var`s resolve to the top of their
    /// spelling's stack.
    env: HashMap<String, Vec<Name>>,
    /// Predicates already rewritten in this run, mapped to a `(keepalive,
    /// rebuilt)` pair. A predicate term shared across occurrences is
    /// uniquified once, and every occurrence is re-pointed at the same
    /// rebuilt term.
    ///
    /// Uniquification is a predicate-*rebuilding* pass like every other, so it
    /// memoizes with the shared [`PredMemo`] — including its keepalive
    /// discipline, without which overwriting `r.predicate` could free an address
    /// a later `Rc::new` in the same walk reclaims, colliding an unrelated
    /// predicate with this entry.
    ///
    /// **Why reusing an entry is sound here**, given that the transform resolves
    /// free variables against `env` — context the memo key does not name (see
    /// [`PredMemo`]'s note on key-determined transforms). Lowering shares a
    /// predicate `Rc` across slots only by *copying one refinement*, so every
    /// occurrence sharing an `Rc` sits in one scope, or is a use of a type alias.
    /// A type alias's uses share its predicates across scopes, and its `LetType`
    /// is walked before any of them, since every use lies in the `LetType`'s body
    /// (`docs/chl-spec.md`, "6.7 Type-alias statements"); the entry made there is
    /// the declaration's resolution. A use outside the body resolves each free
    /// name as the `LetType` does ([`Self::undeclared_aliases`]). Two occurrences that *should* uniquify
    /// differently — the same predicate spelling under two different bindings —
    /// arrive as distinct `Rc`s, which is what the scope-blind-equality test at the
    /// bottom of this file pins.
    memo: PredMemo,
    /// The predicates of the type aliases whose `LetType` the walk has not reached,
    /// each with what its free names resolved to at the first use reached, if one
    /// was. That use fills [`Self::memo`] with the resolution in its own scope, and
    /// every later occurrence takes it, so the `LetType` asserts that it resolves
    /// each name the same way. A nominal constructor's parameter type is such a use
    /// (`src/ccl/design/ir.md`, "Type aliases resolve where they are declared").
    #[cfg(debug_assertions)]
    undeclared_aliases: HashMap<PredicateId, EarlyResolution>,
}

impl Uniquifier {
    fn expr(&mut self, e: &mut Expr) {
        let top_level = std::mem::replace(&mut self.top_level, false);
        let group = matches!(e.node, TypedExprNode::DefGroup { .. });
        // Anchor-borne types first: `ty` is a lowering `Hole` almost
        // everywhere, but user annotations (and a few stamped types) can
        // carry refinement predicates whose free variables live in the
        // *enclosing* scope — the scope as of this node, before any binder
        // this node introduces.
        //
        // **A lambda's own function type is the exception, by the same rule.**
        // [`crate::ccl::TypedExpr::lambda`] sets the node's type to
        // `param_ty ⇒ body_ty`, so its codomain is a copy of the body's type and belongs
        // to the *binder's* scope rather than this one. Its arm walks the two halves each
        // at its own scope.
        let lambda = matches!(&e.node, TypedExprNode::Lambda { .. });
        // Taken out and put back: the arm below matches `e.node` mutably, and the two
        // halves are walked around the mint that sits between them.
        let mut e_ty = if lambda {
            std::mem::replace(&mut e.ty, Type::Hole)
        } else {
            self.ty(&mut e.ty);
            Type::Hole
        };
        if let Some(ann) = &mut e.user_annotation {
            self.ty(ann);
        }
        match &mut e.node {
            TypedExprNode::Var(n) => {
                if let Some(m) = self.resolve(n) {
                    *n = m;
                }
            }

            // The target name is a use of the feed-place binder
            // (Feed/Define) or of the mutable variable's `let` (MutWrite).
            TypedExprNode::Feed {
                name_occurrence: _,
                name,
                value,
                row: _,
                site: _,
            }
            | TypedExprNode::Define {
                name_occurrence: _,
                name,
                value,
            } => {
                if let Some(m) = self.resolve(name) {
                    *name = m;
                }
                self.expr(value);
            }

            TypedExprNode::Borrow(place) => {
                if let Some(name) = place.binding_mut()
                    && let Some(m) = self.resolve(name)
                {
                    *name = m;
                }
                for key in place.operands_mut() {
                    self.expr(key);
                }
            }
            TypedExprNode::MutWrite { place, value, .. } => {
                if let Some(name) = place.binding_mut()
                    && let Some(m) = self.resolve(name)
                {
                    *name = m;
                }
                for key in place.operands_mut() {
                    self.expr(key);
                }
                self.expr(value);
            }

            TypedExprNode::Lambda { params, body } => {
                // The domain half is the param's declared type, so it resolves against the
                // enclosing scope, alongside `binding_tys`. The codomain half is the body's
                // type and resolves under the binder. Walking the whole function type before the
                // mint decides the codomain's names in the wrong scope — and a predicate is
                // rebuilt **once**, with every occurrence re-pointed at that rebuild, so a
                // decision made here is the one the copies visited later under the binder
                // get too.
                //
                // A later parameter's type reads the earlier ones, so each parameter's types
                // resolve with the parameters before it bound.
                if let Type::Fun { domain, .. } = &mut e_ty {
                    self.ty(domain);
                }
                let bases: Vec<_> = params
                    .iter_mut()
                    .map(|param| {
                        self.binding_tys(param);
                        self.bind(param)
                    })
                    .collect();
                if let Type::Fun { codomain, .. } = &mut e_ty {
                    self.ty(codomain);
                }
                self.expr(body);
                bases.into_iter().rev().for_each(|base| self.unbind(base));
            }

            // The loop's position and target bind only in the body; the source
            // sees the outer scope.
            TypedExprNode::For {
                position,
                target,
                iter,
                body,
            } => {
                self.expr(iter);
                let outer = self.bind_name(position, None);
                self.binding_tys(target);
                let inner = self.bind(target);
                self.expr(body);
                self.unbind(inner);
                self.unbind(outer);
            }

            // Non-recursive: the bound expression or seed is walked in the outer scope, then
            // the name is minted over the body. A mutable variable's `MutWrite`s and reads
            // live in that body and resolve to the α-unique name the write-target map keys on.
            TypedExprNode::Let {
                binding,
                bound_expr: e,
                body,
            }
            | TypedExprNode::MutDecl {
                binding,
                init: e,
                body,
                ..
            } => {
                self.expr(e);
                self.binding_tys(binding);
                let home = if top_level { self.home.clone() } else { None };
                let base = self.bind_in(binding, home);
                self.top_level = top_level;
                self.expr(body);
                self.unbind(base);
            }

            // A statement at a module's top level leaves the statements below it
            // top-level.
            TypedExprNode::ExprStmt { expr, body } => {
                self.expr(expr);
                self.top_level = top_level;
                self.expr(body);
            }

            // Mutual recursion: mint *all* group binders before walking any
            // binding body, so a reference to any group name — in any body or
            // in the letrec body — resolves to its group binder.
            //
            // An `impl` or `instance` block's group stands on its module's spine, so at the
            // top level its functions are members of the module and take its home.
            TypedExprNode::LetRec { bindings, body }
            | TypedExprNode::DefGroup { bindings, body } => {
                let home = if group && top_level {
                    self.home.clone()
                } else {
                    None
                };
                let bases: Vec<Option<String>> = bindings
                    .iter_mut()
                    .map(|(b, _)| {
                        self.binding_tys(b);
                        self.bind_in(b, home.clone())
                    })
                    .collect();
                for (_, def) in bindings.iter_mut() {
                    self.expr(def);
                }
                self.top_level = group && top_level;
                self.expr(body);
                for base in bases.into_iter().rev() {
                    self.unbind(base);
                }
            }

            TypedExprNode::Case {
                scrutinee,
                branches,
                ..
            } => {
                if let Some(s) = scrutinee {
                    self.expr(s);
                }
                for b in branches {
                    match &mut b.pattern {
                        Some(p) => {
                            self.binding_tys(&mut p.binding);
                            let base = self.bind(&mut p.binding);
                            self.expr(&mut b.guard);
                            self.expr(&mut b.body);
                            self.unbind(base);
                        }
                        None => {
                            self.expr(&mut b.guard);
                            self.expr(&mut b.body);
                        }
                    }
                }
            }

            // A generator's target is minted before its guards, the generators
            // after it, and the element are walked; its own `iter` is walked
            // before the mint. The scoping is `crate::ccl::scope`'s, stated there.
            TypedExprNode::Comprehension {
                generators,
                element,
            } => {
                let mut bases: Vec<Option<String>> = Vec::new();
                for g in generators.iter_mut() {
                    self.expr(&mut g.iter);
                    self.binding_tys(&mut g.target);
                    bases.push(self.bind(&mut g.target));
                    for guard in &mut g.guards {
                        self.expr(guard);
                    }
                }
                self.expr(element);
                for base in bases.into_iter().rev() {
                    self.unbind(base);
                }
            }

            // A type alias's predicates resolve here, in the scope its declaration
            // sees. Every use of the alias shares these predicate terms, and a
            // predicate is rebuilt once, so the uses get this resolution. The node
            // then gives way to its body below. An alias statement among a module's
            // top-level statements leaves the statements below it top-level.
            TypedExprNode::LetType { ty, body, .. } => {
                #[cfg(debug_assertions)]
                ty.walk_types(&mut |ty| {
                    for_each_predicate(ty, &mut |r| self.assert_resolved_as_declared(r))
                });
                ty.walk_types_mut(&mut |ty| self.ty(ty));
                self.top_level = top_level;
                self.expr(body);
            }

            // The cast target is a type slot `walk_children_mut` skips; its
            // refinement predicate is the main anchor lowering emits.
            TypedExprNode::Cast { value, target } => {
                self.ty(target);
                self.expr(value);
            }

            // Each clause's binder scopes over its own body only, as a `Case` pattern's does.
            TypedExprNode::Try { body, handlers } => {
                self.expr(body);
                for h in handlers.iter_mut() {
                    self.ty(&mut h.catches);
                    self.binding_tys(&mut h.binding);
                    let base = self.bind(&mut h.binding);
                    self.expr(&mut h.body);
                    self.unbind(base);
                }
            }

            // Everything else introduces no binders and no type anchors of
            // its own: plain structural recursion.
            _ => e.walk_children_mut(|c| self.expr(c)),
        }
        if lambda {
            e.ty = e_ty;
        }
        if let TypedExprNode::LetType { body, .. } = &mut e.node {
            *e = std::mem::take(body.as_mut());
        }
    }

    /// Walk a refinement-bearing type, uniquifying each predicate under the
    /// current environment by rebuilding it — once per shared predicate term
    /// (see module docs), with every occurrence re-pointed at the rebuilt `Rc`
    /// via `memo`.
    fn ty(&mut self, t: &mut Type) {
        // A written clause's variables resolve here, as a predicate's free variables do: in
        // the scope the clause is written in (`docs/chl-spec.md`, "Writing requirements and
        // effects"). A name that resolves to no binder stays raw, and inference refuses it.
        if let Type::Fun { capabilities, .. } = t
            && let crate::ccl::capabilities::Repr::Written(written) = capabilities.repr()
        {
            let resolved = written.map_names(|n| self.resolve(n).unwrap_or_else(|| n.clone()));
            *capabilities = crate::ccl::capabilities::Capabilities::written(resolved);
        }
        if let Type::Refinement(_, refinements) = t {
            // A handle clone, so `self` stays freely borrowable for the rebuild —
            // which re-enters this same memo through `self.expr` → `self.ty`.
            let memo = self.memo.clone();
            refinements.rewrite_each(|_, r| {
                #[cfg(debug_assertions)]
                self.record_early_resolution(r);
                memo.rebuild(r, &(), |pred| {
                    self.expr(pred);
                    true
                });
            });
        }
        t.walk_children_mut(|c| self.ty(c));
    }

    /// Record what `r`'s free names resolve to here, when `r` is a type alias's
    /// predicate that no use has reached before and whose `LetType` the walk has
    /// not reached ([`Self::undeclared_aliases`]).
    #[cfg(debug_assertions)]
    fn record_early_resolution(&mut self, r: &Refinement) {
        if let Some(None) = self.undeclared_aliases.get(&r.predicate_id()) {
            let resolved = crate::ccl::subst::refinement_free_vars(r)
                .into_iter()
                .map(|raw| {
                    let at_use = self.resolve(&raw);
                    (raw, at_use)
                })
                .collect();
            self.undeclared_aliases
                .insert(r.predicate_id(), Some(resolved));
        }
    }

    /// Assert, at `r`'s `LetType`, that a use of the alias reached before it
    /// resolved each of `r`'s free names as this scope does
    /// ([`Self::undeclared_aliases`]).
    #[cfg(debug_assertions)]
    fn assert_resolved_as_declared(&mut self, r: &Refinement) {
        let Some(Some(resolved)) = self.undeclared_aliases.remove(&r.predicate_id()) else {
            return;
        };
        for (raw, at_use) in resolved {
            let declared = self.resolve(&raw);
            assert_eq!(
                at_use, declared,
                "uniquify: a use of a type alias reached before the alias's `LetType` \
                 resolves `{raw}` in its own scope, not as the declaration does"
            );
        }
    }

    /// Walk the type slots riding a binding site itself. These are in the
    /// scope *outside* the binder (a binding's annotation cannot reference
    /// the binding).
    fn binding_tys(&mut self, b: &mut TypedBinding) {
        self.ty(&mut b.ty);
        if let Some(ann) = &mut b.user_annotation {
            self.ty(&mut ann.ty);
        }
    }

    /// Mint a fresh uid for this binding site and push it on its spelling's
    /// scope stack. Returns the spelling for the matching [`Self::unbind`].
    /// An already-minted binder (a pre-minted, lowering-copied subtree — see
    /// module docs) is left as-is and binds nothing: its bound variables were
    /// resolved when it was minted.
    fn bind(&mut self, b: &mut TypedBinding) -> Option<String> {
        self.bind_name(&mut b.name, None)
    }

    /// [`Self::bind`], minting the binder with `home` as its [`Name::home`].
    fn bind_in(&mut self, b: &mut TypedBinding, home: Option<Arc<Home>>) -> Option<String> {
        self.bind_name(&mut b.name, home)
    }

    /// [`Self::bind_in`] for a binder that is a name alone, a `For`'s position.
    fn bind_name(&mut self, name: &mut Name, home: Option<Arc<Home>>) -> Option<String> {
        if !name.is_raw() {
            return None;
        }
        let base = name.base().to_string();
        let fresh = Name::fresh_in(&base, home);
        self.env
            .entry(base.clone())
            .or_default()
            .push(fresh.clone());
        *name = fresh;
        Some(base)
    }

    fn unbind(&mut self, base: Option<String>) {
        let Some(base) = base else { return };
        self.env
            .get_mut(&base)
            .expect("uniquify: unbind of never-bound spelling")
            .pop()
            .expect("uniquify: scope stack underflow");
    }

    /// The minted name a raw variable reference resolves to, if any. Minted
    /// names pass through untouched; unresolved raw names stay raw.
    fn resolve(&self, n: &Name) -> Option<Name> {
        if !n.is_raw() {
            return None;
        }
        self.env.get(n.base()).and_then(|s| s.last()).cloned()
    }
}

/// What the free names of a type alias's predicate resolve to at the first use
/// uniquify reaches above the alias's `LetType`, or `None` until one is reached
/// ([`Uniquifier::undeclared_aliases`]).
#[cfg(debug_assertions)]
type EarlyResolution = Option<Vec<(Name, Option<Name>)>>;

/// The predicates the `LetType`s in `expr` hold, none reached by a use yet
/// ([`Uniquifier::undeclared_aliases`]).
#[cfg(debug_assertions)]
fn alias_predicates(expr: &Expr) -> HashMap<PredicateId, EarlyResolution> {
    fn go(e: &Expr, out: &mut HashMap<PredicateId, EarlyResolution>) {
        if let TypedExprNode::LetType { ty, .. } = &e.node {
            ty.walk_types(&mut |ty| {
                for_each_predicate(ty, &mut |r| {
                    out.insert(r.predicate_id(), None);
                })
            });
        }
        e.walk_children(|c| go(c, out));
    }
    let mut out = HashMap::new();
    go(expr, &mut out);
    out
}

/// Call `f` on each refinement in `ty` and the types inside it, not descending into
/// a predicate.
#[cfg(debug_assertions)]
fn for_each_predicate(ty: &Type, f: &mut impl FnMut(&Refinement)) {
    ty.refinements().iter().for_each(&mut *f);
    ty.walk_children(|c| for_each_predicate(c, f));
}

/// Collect the sorted multiset of every node's [`NodeId`](crate::ccl::provenance::NodeId) reachable from
/// `expr`, covering every node [`Uniquifier::expr`] visits — the main
/// expression tree *and* the [`TypedExpr`](crate::ccl::TypedExpr)s living inside the refinement
/// predicates of every slot [`TypedExpr::walk_type_slots`](crate::ccl::TypedExpr::walk_type_slots) reaches (which
/// uniquify rebuilds in place). Sorting makes the
/// result order-independent so the before/after comparison checks set identity
/// with 1:1 multiplicity, not traversal order.
///
/// This domain is **broader than the uniqueness walk**'s `walk_children` node-set
/// (see `design/provenance.md`, "Walking the ids"): the
/// property checked here is not uniqueness but preservation, and predicate
/// interiors are in scope precisely because uniquify rebuilds those terms through
/// a [`PredMemo`], which is where a rebuild could drop or re-mint an id. Do not
/// narrow it to match the freshen walks — they are checking different things.
/// (Likewise no [`PredicateId`](crate::ccl::PredicateId) dedup: a term shared by
/// `Rc` across N slots contributes its ids N times, on both sides of the
/// comparison.)
///
/// Compiled under `debug_assertions`
/// (where `run` asserts with it) or `test` (where the preservation tests call
/// it); a release build with neither pays nothing.
#[cfg(any(debug_assertions, test))]
fn collect_node_ids(expr: &Expr) -> Vec<crate::ccl::provenance::NodeId> {
    use crate::ccl::provenance::NodeId;

    fn from_ty(t: &Type, out: &mut Vec<NodeId>) {
        for r in t.refinements() {
            from_expr(&r.predicate, out);
        }
        t.walk_children(|c| from_ty(c, out));
    }

    fn from_expr(e: &Expr, out: &mut Vec<NodeId>) {
        // Uniquify removes a `LetType`, so neither its id nor its type survives the
        // pass. The predicates of that type ride the alias's uses too, and those
        // occurrences are counted where they stand.
        if let TypedExprNode::LetType { body, .. } = &e.node {
            return from_expr(body, out);
        }
        e.for_each_own_id(|id| out.push(id));
        // Every type slot, including a binder's: uniquify rebuilds the predicates
        // on a binder's type and annotation too (`binding_tys`). A slot it does
        // not rebuild keeps its ids, so it counts alike on both sides.
        e.walk_type_slots(|t| from_ty(t, out));
        e.walk_children(|c| from_expr(c, out));
    }

    let mut out = Vec::new();
    from_expr(expr, &mut out);
    out.sort_unstable();
    out
}

/// The checked Barendregt invariant at the minting boundary: right after
/// uniquification every binding site is a [`Name::Unique`], or an A-normalization
/// temp lowering binds a group-by's collection to, which is minted fresh.
/// Other `Synthetic` binders don't exist yet (later passes mint them) and the
/// element binder is never a binding site, so the check is exact here — which is the whole point
/// of keeping the variants distinct. Global binder *uniqueness* is deliberately
/// not asserted — lowering copies pre-minted subtrees (see module docs), so a
/// uid may occur at several binding sites; the convention is "distinct
/// derivations get distinct uids, copies share," which is not a tree-checkable
/// property.
#[cfg(debug_assertions)]
fn assert_all_binders_minted(expr: &Expr) {
    fn go(e: &Expr) {
        // `walk_bound_names` is the exhaustive enumeration of binding *slots* (kept
        // in step with `crate::ccl::scope`'s scoping rules by that module's
        // corpus test), so this check covers a newly-added binding form for
        // free — it cannot fall through a wildcard arm.
        e.walk_bound_names(|name| {
            assert!(
                matches!(name, Name::Unique { .. }) || name.is_anf_temp() || name.is_maintenance(),
                "uniquify must mint every binding site to a Unique name; `{name:?}` is not",
            );
        });
        e.walk_children(go);
    }
    go(expr);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::Duplicate;
    use crate::ccl::Occurrence;
    use crate::ccl::{Expr, Lit, Refinement};
    use crate::chl_parser::ModulePath;

    /// Parse and lower a CHL program, *without* uniquifying.
    fn lower_only(code: &str) -> Expr {
        let module = chl_parser::parse_module(chl_parser::FileId::ROOT, code)
            .into_result()
            .expect("parse failed");
        let lowered = crate::ccl::lower::test_helpers::lower_stmts(
            &module,
            &mut crate::ccl::lower::test_helpers::std_context(),
        );
        assert!(lowered.errors.is_empty(), "{:?}", lowered.errors);
        lowered.value.expect("lowering produced no value")
    }

    /// Parse, lower, uniquify, and lower the comprehensions of a CHL program.
    ///
    /// The comprehension phase is what *builds* a filter refinement, out of the
    /// guard this pass has already resolved, so a test about predicate identity
    /// needs it to have run. It mints no binder this pass is responsible for —
    /// its `__iter_record` is a [`crate::ccl::names::SyntheticKind::IterRecord`]
    /// — and it renames nothing.
    fn pipeline_front(code: &str) -> Expr {
        let mut holes = crate::ccl::SharedHoleMint::default();
        crate::ccl::comprehension::run(run(lower_only(code)), &mut holes)
    }

    /// Every refinement reachable from `e`'s types (Cast targets,
    /// annotations, ty slots), in walk order — including refinements nested
    /// inside other refinements' predicate expressions.
    fn collect_refinements(e: &Expr, out: &mut Vec<Refinement>) {
        fn from_ty(t: &Type, out: &mut Vec<Refinement>) {
            for r in t.refinements() {
                out.push(r.clone());
                collect_refinements(&r.predicate, out);
            }
            t.walk_children(|c| from_ty(c, out));
        }
        from_ty(&e.ty, out);
        if let Some(ann) = &e.user_annotation {
            from_ty(ann, out);
        }
        if let TypedExprNode::Cast { target, .. } = &e.node {
            from_ty(target, out);
        }
        e.walk_children(|c| collect_refinements(c, out));
    }

    /// All `Let` binders named (by base) `base`, in walk order.
    fn let_binders(e: &Expr, base: &str, out: &mut Vec<Name>) {
        if let TypedExprNode::Let { binding, .. } = &e.node
            && binding.name.base() == base
        {
            out.push(binding.name.clone());
        }
        e.walk_children(|c| let_binders(c, base, out));
    }

    // The scope-blind-equality hazard, closed: the same predicate spelling
    // under two different `k` bindings (Python reassignment lowers to a
    // shadowing `let`) yields *distinct* refinements.
    #[test]
    fn shadowed_scope_twins_are_distinct_refinements() {
        let expr = pipeline_front(indoc::indoc! {r#"
                k = 1
                a = [x for x in [1, 2, 3] if x > k]
                k = 2
                b = [x for x in [1, 2, 3] if x > k]
                (a, b)
                "#});
        let mut ks = Vec::new();
        let_binders(&expr, "k", &mut ks);
        assert_eq!(ks.len(), 2, "two shadowing k bindings");
        assert_ne!(ks[0], ks[1], "shadowing binders must mint distinct uids");

        let mut refinements = Vec::new();
        collect_refinements(&expr, &mut refinements);
        assert_eq!(refinements.len(), 2, "one refinement per filter");
        assert_ne!(
            refinements[0], refinements[1],
            "`x > k` under different k bindings must be distinct refinements"
        );
    }

    // Control for the twins test: *copies of one derivation* still compare
    // equal. A filtered outer comprehension clones its (filtered) generator
    // source into the loop-join predicate — mint-before-copy makes the
    // body-side and predicate-side copies of the inner refinement share
    // uids, so the tag dedup that collapses them keeps working. (Two
    // *separately written* identical comprehensions are independent
    // derivations and deliberately do NOT compare equal under uid naming.)
    #[test]
    fn copies_of_one_derivation_compare_equal() {
        let expr = pipeline_front("[x for x in [y for y in [1, 2, 3] if y < 3] if x < 2]\n");
        let mut refinements = Vec::new();
        collect_refinements(&expr, &mut refinements);
        // The inner `y < 3` refinement appears at several anchors (the inner
        // comprehension's cast in the body chain and its clone in the
        // loop-join predicate). Those copies must land in one equality
        // class — partition the collected refinements by `==` and check a
        // multi-member class exists.
        let mut classes: Vec<(Refinement, usize)> = Vec::new();
        for r in refinements {
            match classes.iter_mut().find(|(rep, _)| *rep == r) {
                Some((_, n)) => *n += 1,
                None => classes.push((r, 1)),
            }
        }
        assert!(
            classes.iter().any(|(_, n)| *n >= 2),
            "expected a refinement anchored at multiple copies to compare \
             equal across them; classes: {:?}",
            classes.iter().map(|(_, n)| *n).collect::<Vec<_>>()
        );
    }

    #[test]
    fn shadowing_resolves_to_innermost_binder() {
        let expr = pipeline_front(indoc::indoc! {r#"
            k = 1
            k = 2
            k
            "#});
        let mut ks = Vec::new();
        let_binders(&expr, "k", &mut ks);
        assert_eq!(ks.len(), 2);
        // The terminal `k` reference resolves to the inner (second) binder.
        fn find_var(e: &Expr, base: &str, out: &mut Vec<Name>) {
            if let TypedExprNode::Var(n) = &e.node
                && n.base() == base
            {
                out.push(n.clone());
            }
            e.walk_children(|c| find_var(c, base, out));
        }
        let mut uses = Vec::new();
        find_var(&expr, "k", &mut uses);
        assert!(!uses.is_empty());
        assert!(
            uses.iter().all(|u| *u == ks[1]),
            "every free k use sits under the inner binder"
        );
    }

    // The refinement's reserved element binder is never minted; the
    // predicate's free program variables resolve to the enclosing binder.
    #[test]
    fn predicate_vars_resolve_at_their_anchor() {
        let expr = pipeline_front(indoc::indoc! {r#"
            k = 1
            [x for x in [1, 2, 3] if x > k]
            "#});
        let mut ks = Vec::new();
        let_binders(&expr, "k", &mut ks);
        assert_eq!(ks.len(), 1);
        let mut refinements = Vec::new();
        collect_refinements(&expr, &mut refinements);
        assert_eq!(refinements.len(), 1);
        let pred = &*refinements[0].predicate;
        fn vars(e: &Expr, out: &mut Vec<Name>) {
            if let TypedExprNode::Var(n) = &e.node {
                out.push(n.clone());
            }
            e.walk_children(|c| vars(c, out));
        }
        let mut vs = Vec::new();
        vars(pred, &mut vs);
        assert!(
            vs.iter().any(|v| v.is_elem()),
            "the element binder stays the raw reserved name"
        );
        assert!(
            vs.iter().any(|v| *v == ks[0]),
            "the predicate's k resolves to the enclosing binder"
        );
    }

    // Feed/Define target names are uses of the feed-place binder.
    #[test]
    fn feed_target_resolves_to_defer_binder() {
        let inner = Expr::expr_stmt(
            Expr::feed("d", Occurrence::mint(), Expr::lit(Lit::int(1))),
            Expr::var("d"),
        );
        let expr = run(Expr::let_bind(
            "d",
            Occurrence::mint(),
            Expr::new(TypedExprNode::Defer),
            inner,
        ));
        let TypedExprNode::Let { binding, body, .. } = &expr.node else {
            panic!("expected let");
        };
        assert!(!binding.name.is_raw());
        let TypedExprNode::ExprStmt { expr: fed, body } = &body.node else {
            panic!("expected expr_stmt");
        };
        let TypedExprNode::Feed { name, .. } = &fed.node else {
            panic!("expected feed");
        };
        assert_eq!(name, &binding.name, "feed target follows the binder");
        let TypedExprNode::Var(v) = &body.node else {
            panic!("expected var");
        };
        assert_eq!(v, &binding.name);
    }

    // A second run leaves a minted tree untouched, including the copy lowering
    // takes before this pass: a chained comparison clones its middle operand,
    // here an aggregate over a comprehension, which binds `x`.
    #[test]
    fn idempotent_on_minted_trees() {
        let expr = run(lower_only(indoc::indoc! {r#"
            k = 1
            0 < sum([x + k for x in [1, 2]]) < 5
            "#}));
        // The second run must see the same nodes, not a freshened copy of them.
        let again = run(expr.clone_preserving_ids());
        assert_eq!(expr, again, "uniquify must be idempotent");
    }

    // uniquify is a 1:1 in-place rename, so it must preserve every node's
    // provenance `NodeId` — none added, dropped, or changed. Mirrors the
    // before/after set checked by the in-pass debug_assert in `run`.
    #[test]
    fn uniquify_preserves_every_node_id() {
        use crate::ccl::provenance::NodeId;
        use std::collections::HashSet;

        // `let x = 1 in let x = x in x` — two shadowing `x` binders plus uses,
        // so the rename actually rewrites `Var` names. Lower *without*
        // uniquifying so we capture ids before the rename.
        let expr = lower_only(indoc::indoc! {r#"
            x = 1
            x = x
            x
            "#});

        let before: HashSet<NodeId> = collect_node_ids(&expr).into_iter().collect();
        // Pin a known structural position: the id of the root `Let` node.
        assert!(
            matches!(expr.node, TypedExprNode::Let { .. }),
            "expected a root Let"
        );
        let root_id = expr.node_id();

        let after_expr = run(expr);
        let after: HashSet<NodeId> = collect_node_ids(&after_expr).into_iter().collect();

        assert_eq!(
            before, after,
            "uniquify must preserve the exact set of NodeIds (none added, dropped, or changed)"
        );
        assert_eq!(
            after_expr.node_id(),
            root_id,
            "the root Let's NodeId is unchanged across the rename"
        );
    }

    // Both of `run_in`'s checks reach the predicate on a binder's annotation, a slot
    // uniquify rebuilds through `binding_tys`. Without the preservation check, an id
    // dropped or re-minted there goes unnoticed; without the 1:1 check, an original
    // surviving there beside its rebuild does.
    #[test]
    fn id_walks_reach_binder_annotation_predicates() {
        use crate::ccl::provenance::NodeId;
        use std::collections::HashSet;

        fn ids_of(e: &Expr, out: &mut Vec<NodeId>) {
            out.push(e.node_id());
            e.walk_children(|c| ids_of(c, out));
        }
        fn binder_predicate_ids(e: &Expr, out: &mut Vec<NodeId>) {
            e.walk_binders(|b| {
                for r in b.annotation_ty().into_iter().flat_map(Type::refinements) {
                    ids_of(&r.predicate, out);
                }
            });
            e.walk_children(|c| binder_predicate_ids(c, out));
        }

        let expr = lower_only(indoc::indoc! {r#"
            x: {Int where _ > 0} = 5
            x
            "#});
        let mut predicate_ids = Vec::new();
        binder_predicate_ids(&expr, &mut predicate_ids);
        assert!(
            !predicate_ids.is_empty(),
            "the annotation lowers onto the binder"
        );
        let collected: HashSet<NodeId> = collect_node_ids(&expr).into_iter().collect();
        for id in &predicate_ids {
            assert!(
                collected.contains(id),
                "{id:?}, inside the binder's annotation, is missing from collect_node_ids"
            );
        }
        #[cfg(debug_assertions)]
        {
            predicate_ids.sort_unstable();
            assert!(
                distinct_predicate_terms(&expr).contains(&predicate_ids),
                "the binder annotation's predicate is missing from distinct_predicate_terms"
            );
        }
    }

    #[test]
    fn unbound_references_stay_raw() {
        let expr = run(Expr::var("never_bound"));
        let TypedExprNode::Var(n) = &expr.node else {
            panic!("expected var")
        };
        assert!(n.is_raw());
        assert_eq!(n.base(), "never_bound");
    }

    /// A module's top-level `let`s, the chain of `let` bodies from the root, are
    /// minted with the module as their home, and every other binder without one.
    #[test]
    fn top_level_binders_are_minted_with_their_home() {
        let catalog = Home::Import(crate::ccl::SharedImport::of(ModulePath::new([
            "catalog".into()
        ])));
        // let a = (let b = 1 in b) in let f = λ x → x in f
        let expr = run_in(
            Expr::let_bind(
                "a",
                Occurrence::mint(),
                Expr::let_bind(
                    "b",
                    Occurrence::mint(),
                    Expr::lit(Lit::int(1)),
                    Expr::var("b"),
                ),
                Expr::let_bind(
                    "f",
                    Occurrence::mint(),
                    Expr::lambda("x", Occurrence::mint(), Type::Hole, Expr::var("x")),
                    Expr::var("f"),
                ),
            ),
            &HashMap::new(),
            Some(catalog.clone()),
        );
        let mut homes = Vec::new();
        fn collect(e: &Expr, out: &mut Vec<(String, Option<Home>)>) {
            e.walk_binders(|b| out.push((b.name.base().to_string(), b.name.home().cloned())));
            e.walk_children(|c| collect(c, out));
        }
        collect(&expr, &mut homes);
        homes.sort_by(|l, r| l.0.cmp(&r.0));
        let at_home = |base: &str| homes.iter().find(|(b, _)| b == base).unwrap().1.clone();
        assert_eq!(at_home("a"), Some(catalog.clone()));
        assert_eq!(at_home("f"), Some(catalog));
        assert_eq!(at_home("b"), None);
        assert_eq!(at_home("x"), None);
    }

    /// A scope entry sits beneath every binder: a free reference resolves to it,
    /// and a binder of the same spelling shadows it.
    #[test]
    fn a_scope_entry_resolves_free_references_beneath_binders() {
        let member = Name::fresh("f");
        let scope = HashMap::from([("f".to_string(), member.clone())]);
        // (f, λ f → f)
        let expr = run_in(
            Expr::tuple(vec![
                Expr::var("f"),
                Expr::lambda("f", Occurrence::mint(), Type::Hole, Expr::var("f")),
            ]),
            &scope,
            None,
        );
        let TypedExprNode::Tuple(items) = &expr.node else {
            panic!("expected a tuple");
        };
        let TypedExprNode::Var(free) = &items[0].node else {
            panic!("expected a var");
        };
        assert_eq!(*free, member);
        let TypedExprNode::Lambda { params, body } = &items[1].node else {
            panic!("expected a lambda");
        };
        let TypedExprNode::Var(bound) = &body.node else {
            panic!("expected a var");
        };
        assert_eq!(bound, &params[0].name);
        assert_ne!(*bound, member);
    }

    // LetRec α-renames without capture: the group binders shadow an outer
    // same-spelling binder across every binding body and the letrec body,
    // and mutual references resolve to the *group* binders (all minted
    // before any body is walked). Constructed directly — nothing lowers to
    // LetRec yet.
    #[test]
    fn letrec_group_binders_shadow_and_resolve_mutually() {
        use crate::ccl::TypedBinding;
        // let f = 1 in
        // letrec f = g ▷ f; g = λ x → f in f
        let expr = run(Expr::let_bind(
            "f",
            Occurrence::mint(),
            Expr::lit(Lit::int(1)),
            Expr::letrec(
                vec![
                    (
                        TypedBinding::new_unannotated("f", Occurrence::mint()),
                        Expr::apply(Expr::var("g"), Expr::var("f")),
                    ),
                    (
                        TypedBinding::new_unannotated("g", Occurrence::mint()),
                        Expr::lambda("x", Occurrence::mint(), Type::Hole, Expr::var("f")),
                    ),
                ],
                Expr::var("f"),
            ),
        ));
        let TypedExprNode::Let { binding, body, .. } = &expr.node else {
            panic!("expected outer let");
        };
        let outer_f = binding.name.clone();
        let TypedExprNode::LetRec {
            bindings,
            body: rec_body,
        } = &body.node
        else {
            panic!("expected letrec");
        };
        let (f_rec, g_rec) = (&bindings[0].0.name, &bindings[1].0.name);
        assert!(!f_rec.is_raw() && !g_rec.is_raw(), "group binders minted");
        assert_ne!(
            *f_rec, outer_f,
            "letrec's f is a fresh binder, not the outer let's"
        );
        // f's def `g ▷ f`: both references resolve to *group* binders — g
        // forward-references the later binding, f self-references, and
        // neither is captured by the outer let's f.
        let TypedExprNode::Apply { function, argument } = &bindings[0].1.node else {
            panic!("expected apply in f's def");
        };
        assert_eq!(function.node, TypedExprNode::Var(f_rec.clone()));
        assert_eq!(argument.node, TypedExprNode::Var(g_rec.clone()));
        // g's def `λ x → f`: the reference under an inner binder still
        // resolves to the group's f.
        let TypedExprNode::Lambda {
            body: lambda_body, ..
        } = &bindings[1].1.node
        else {
            panic!("expected lambda in g's def");
        };
        assert_eq!(lambda_body.node, TypedExprNode::Var(f_rec.clone()));
        // The letrec body's f is the group's, shadowing the outer let.
        assert_eq!(rec_body.node, TypedExprNode::Var(f_rec.clone()));
    }

    /// A use of a type alias that uniquify reaches above the alias's `LetType`
    /// resolves the alias's predicate in the use's scope, so a debug build refuses
    /// one that resolves a name differently from the declaration.
    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "resolves `k` in its own scope, not as the declaration does")]
    fn an_alias_use_above_its_let_type_resolving_a_name_differently_is_refused() {
        let expr = lower_only(indoc::indoc! {"
            k = 0
            Pos = {Int where _ > k}
            x: Pos = 1
            x
        "});
        fn alias_type(e: &Expr) -> Option<Type> {
            if let TypedExprNode::LetType {
                ty: crate::ccl::module_type::AliasType::Type(ty),
                ..
            } = &e.node
            {
                return Some(ty.clone());
            }
            let mut found = None;
            e.walk_children(|c| found = found.take().or_else(|| alias_type(c)));
            found
        }
        let ty = alias_type(&expr).expect("the alias lowers to a `LetType`");
        let above = TypedBinding::new_annotated(
            "y",
            Occurrence::mint(),
            crate::ccl::Annotation::new(ty, Occurrence::mint()),
        );
        run(Expr::let_in(above, Expr::lit(Lit::int(1)), expr));
    }
}
