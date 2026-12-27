//! CCC simplification pass for CCL.
//!
//! Applies algebraic rewrite rules to a point-free CCL expression until no
//! further changes occur (fixed-point iteration).  All rules are
//! equationally valid in any Cartesian Closed Category.
//!
//! # Entry point
//!
//! [`simplify`] runs the rule set to a fixed point and is safe at any point
//! in the pipeline.  There is no mode: the structural-discard rules
//! self-guard on [`is_iteration`], so they fire on pure CCC morphisms but
//! never drop an `Apply(_, Iterate)` iteration source.  Before
//! `crate::ccl::planning::insert_iterate_markers` no `iterate` exists (every
//! rule fires); afterwards the always-safe rules still absorb the `id` /
//! nested-`Compose` leftovers from the hash-join rewrite.
//!
//! # Rule summary
//!
//! Rules that match a compose pattern operate *pairwise*: they scan every
//! consecutive `(elts[i], elts[i+1])` pair inside an n-ary
//! [`TypedExprNode::Compose`] and fire on the first matching pair.
//!
//! The **Iteration-guarded?** column flags whether a rule is gated on
//! [`is_iteration`]. An unguarded rule (✓) preserves every `iterate` source.
//! A rule can discard a sub-expression after establishing it contains no source.
//! A guarded rule (✗) drops or relocates a
//! sub-expression whose purity it cannot verify; it must not fire on a
//! sub-tree containing an `iterate`, because an `Apply(_, Iterate)` at a
//! chain head *is* the iteration source for everything downstream — dropping
//! it strands the chain (op-conversion then errors).  A `restrict` filter is
//! always applied to an iterate-bearing upstream, so this single guard
//! protects it transitively; it needs no check of its own.
//!
//! | Rule | Pattern | Reduction | Iteration-guarded? |
//! |------|---------|-----------|-----------------|
//! | Compose identity | `… ≫ id ≫ …` / `… ≫ id ≫ …` | remove `id` | ✓ |
//! | Unread binding | `let x = e in b`, `b` reading no `x`, `e` holding no recurrence | `b` | ✗ (drops `e`) |
//! | Const reduce | `f ≫ g ▷ const` | `g ▷ const` | ✗ (drops `f`) |
//! | Product beta | `⟨f₀, …, fₙ⟩ ≫ .i`, `(k₀: f₀, …) ▷ zip ≫ .kᵢ` (the other components keep the keys) | `fᵢ` | ✗ (drops siblings) |
//! | Binding split | `let r = e in body`, `body` reading `r` only as `r ≫ .kᵢ ≫ …` | `let rᵢ = e ≫ .kᵢ in body[r ≫ .kᵢ ↦ rᵢ]` | ✗ (copies `e`) |
//! | Eliminator into a let | `(let x = m in b) ≫ g`, `g` a projection or `variant_project`, `b` building what `g` eliminates; `let x = m in x` | `let x = m in (b ≫ g)`; `m` | ✗ (restructures) |
//! | Project into a join | `(a₀ ⊔ … ⊔ aₙ) ≫ variant_project(c)`, the join a compute morphism | `(a₀ ≫ variant_project(c)) ⊔ …` | ✗ (copies the projection) |
//! | Variant beta | `variant_wrap(c) ≫ variant_project(c)`; a join's arm wrapping `c` and projecting `d ≠ c` | `id`; the arm dropped | ✗ (drops arms) |
//! | Literal tuple projection | `(e₀, …, eₙ).i` | `eᵢ` | ✗ (drops siblings) |
//! | CCC universal | `⟨.1, .0 ≫ curry(f)⟩ ≫ apply` | `f` | ✗ (drops structure) |
//! | Exponential beta | `⟨g, curry(h)⟩ ≫ apply` | `⟨id, g⟩ ≫ h` | ✗ (restructures) |
//! | Exponential eta | `curry(⟨.1, .0 ≫ f⟩ ≫ apply ≫ g)`, `f` a chain | `f ≫ map(g)` | ✗ (drops structure) |
//! | Const-apply | `⟨f, const(g)⟩ ≫ apply` | `f ≫ g` | ✗ (drops `const` wrap) |
//! | Apply-compose | `⟨x, ⟨F, G⟩ ≫ compose⟩ ≫ apply` | `⟨⟨x, F⟩ ≫ apply, G⟩ ≫ apply` | ✗ (restructures) |
//! | Apply-zip | `⟨x, ⟨F, G⟩ ≫ zip⟩ ≫ apply` | `⟨⟨x, F⟩ ≫ apply, ⟨x, G⟩ ≫ apply⟩` | ✗ (duplicates `x`) |
//! | Apply-constant-valued | `⟨x, h ≫ const⟩ ≫ apply` | `h` | ✗ (drops `x`) |
//! | Product eta | `⟨f ≫ .0, f ≫ .1⟩` | `f` | ✗ (collapses) |
//! | Flatten compose | `Compose([…, Compose([…]), …])` | `Compose([…flat…])` | ✓ |
//! | Zip distribute | `⟨f0, f1⟩ ≫ ⟨g, h⟩` (if g,h will simplify), zips of any arity | `⟨⟨f0, f1⟩ ≫ g, ⟨f0, f1⟩ ≫ h⟩` | ✗ (restructures) |
//! | Uncurry of a nest | `(s ≫ curry(g)) ▷ uncurry(n)` and the forms in [`try_uncurry_curried`] | `⟨⟨.0 ≫ s, .1⟩, .2, …⟩ ≫ (g ▷ uncurry(n − 1))` | ✗ (drops structure) |
//! | ANF morphism binding | `let x = 𝑚 in 𝑏` (`x` an ANF temp, `𝑚` a morphism, used once) | `𝑏[x := 𝑚]` | ✓ |

use crate::ccl::Duplicate;
use crate::ccl::ccl_utils::{
    PredMemo, apply_primitive, chain_typed, count_free, is_builtin, walk_held_terms_mut,
};
use crate::ccl::infer::solver::Closed;
use crate::ccl::lambda_elim::{id, strength_over, zip_of, zip_pair};
use crate::ccl::ty::FunKind;
use crate::ccl::{Builtin, Expr, Name, ProjKey, Type, TypedExpr, TypedExprNode};

// ---------------------------------------------------------------------------
// Simplification pass
// ---------------------------------------------------------------------------

/// Returns `true` if `expr` is *itself* an iteration source — an
/// `Apply(_, Iterate)` chain head.  This is the per-node test only; the
/// subtree-wide "contains an iteration" property is accumulated bottom-up in
/// [`simplify_once`] (OR-ing this node's result with its children's) and
/// threaded to the discard-rule guard in [`apply_simplification_rules`], so
/// the subtree is never re-scanned at every node.
///
/// `iterate`, emitted by `crate::ccl::planning::insert_iterate_markers`, is
/// *not* a pure CCC morphism: it is the iteration source for everything
/// downstream, so dropping it strands the chain (op-conversion errors).  The
/// structural-discard / restructure rewrite rules are equationally valid only
/// on pure morphisms, so they consult the accumulated guard and refuse to fire
/// on any sub-tree that contains an `iterate`.  That makes the rule set correct
/// at any point in the pipeline — before *or* after iterate insertion — which
/// is why [`simplify`] needs no mode parameter.
///
/// **Only `iterate` needs guarding.**  A `restrict` filter
/// (`Apply(upstream, Apply(p, Restrict))`) is always emitted *applied to* an
/// iterate-bearing upstream (see `crate::ccl::planning`), so it is never
/// separable from its iteration source: any discard rule that would drop a
/// `restrict` also drops the `iterate` in its upstream, which this guard
/// already catches.  Guarding `iterate` therefore protects `restrict`
/// transitively — there is no need to flag `restrict` (or any other filter)
/// directly.
///
/// **Why `cast` is deliberately *not* guarded here.** A
/// [`TypedExprNode::Cast`] carries a domain refinement (a filter) on its type,
/// so it is tempting to protect it the same way — dropping a cast looks like a
/// "filter silently dropped" hazard.  It is not, and adding the guard
/// regresses real reductions (refinement: `test_new_compile::case_27` in
/// `tests/it/compilation_pipeline.rs`).  No rule matches a `Cast` node (the
/// simplify rules operate on `Apply`/`Compose`), so none collapses `cast(v)`
/// to `v` directly; a rule only *drops a sub-tree containing a cast* when that
/// sub-tree is extensionally dead — a tuple arm a later `Proj` discards
/// (`⟨a, b ▷ cast⟩ ≫ .0 ⟹ a`), or the input of a `const` that ignores it.  A
/// dead cast carries a dead filter, so pruning it is sound; a cast feeding a
/// *consumed* collection (the `filter_and_aggregate` case) sits in a live
/// position no discard rule touches, and casts are freely duplicated, so a
/// live occurrence survives even when a dead duplicate is pruned.  The one
/// drop rule that keeps a refinement-bearing position alive,
/// `try_const_reduce`, re-stamps the dropped operand's *domain* — refinement
/// included — onto the rewritten `const`, so planning still sees the filter.
fn is_iteration(expr: &Expr) -> bool {
    matches!(
        &expr.node,
        TypedExprNode::Apply { function, .. }
            if matches!(&function.node, TypedExprNode::Builtin(Builtin::Iterate))
    )
}

/// Apply the CCC simplification rule set to `expr` until no further changes
/// occur (bottom-up fixed-point iteration).
///
/// Safe to run at any point in the pipeline.  The structural-discard rules
/// self-guard on [`is_iteration`], so they fire on pure CCC morphisms —
/// pre-iterate-insertion CCL, or iteration-free sub-trees of post-insertion
/// CCL — but never drop an `iterate` source.  (Before
/// `crate::ccl::planning::insert_iterate_markers` no `iterate` exists, so
/// every rule fires; afterwards the always-safe rules still absorb the `id` /
/// nested-`Compose` leftovers from the hash-join rewrite's
/// `replace_tuple_project_with_id`.)
pub fn simplify(mut expr: Expr) -> Expr {
    // One [`PredMemo`] per `simplify_once` tree-walk (fresh each iteration, since
    // the previous iteration's rebuilds are this one's origins): every
    // occurrence of a shared predicate `Rc` in the tree simplifies once and
    // stays shared. A memo per node would re-share only within a node and split
    // the sharing across the tree.
    loop {
        let memo = PredMemo::new();
        if !simplify_once(&mut expr, &memo).0 {
            break;
        }
    }
    expr
}

/// One bottom-up simplification pass over the subtree at `expr`.
///
/// Returns `(changed, contains_iteration)`:
/// - `changed` — whether any rule fired anywhere in the subtree.
/// - `contains_iteration` — whether the subtree contains an `iterate` source
///   ([`is_iteration`]).  Computed bottom-up: OR the children's results (from
///   [`recurse_simplify`]) with whether this node is itself an `iterate`.
///   Passing it to [`apply_simplification_rules`] lets the discard-rule guard
///   read it in O(1) instead of re-scanning the whole subtree at every node —
///   the re-scan was O(n²) over the long compose chains planning emits.
fn simplify_once(expr: &mut Expr, memo: &PredMemo) -> (bool, bool) {
    let mut changed = false;
    // A refinement's predicate is itself an immutable `Expr`; simplify *every*
    // predicate reachable from this node's type, rebuilding each as a fresh
    // `Rc`. With immutable predicates each occurrence is a distinct `Rc`, so
    // simplifying only the `Fun`-domain refinement would leave a sibling
    // occurrence (a `Cast` target, a consumer's contract) un-simplified and
    // break the post-pass typecheck's structural match. The memo re-points
    // occurrences that shared a predicate term. A predicate's own iteration-containment is
    // irrelevant to the term-tree guard (`iterate` sources live in the term
    // tree, never inside predicates), so the iteration bit is discarded here.
    // Take the *combinator's* answer, not just the callback's: a rule firing
    // inside a predicate is one way this changed something, and the memo
    // re-pointing a slot is another that the callback cannot observe (see
    // `walk_refined_predicates_mut`). Feeding only the callback's bit into the
    // fixpoint would let a re-pointing go unnoticed for an iteration.
    // Every type slot the node carries, like the other rewriting passes. `expr.ty`
    // alone is not enough: a `Let` binding's declared type routinely carries a
    // literal singleton (`x := 0` gives `let x : 0 = 0`), and an unvisited
    // occurrence keeps its origin `Rc` while a visited sibling moves to the
    // rebuild — a split, in the pass whose output the post-pass `typecheck`
    // compares by structural refinement equality.
    let mut slot_changed = false;
    expr.walk_type_slots_mut(|ty| {
        slot_changed |= walk_held_terms_mut(ty, memo, &(), &mut |pred, memo| {
            // Reporting "unchanged" keeps the origin `Rc` in the slot, so a
            // predicate simplify has nothing to say about stays pointer-shared with
            // every other occurrence — including ones in nodes this walk never
            // reaches.
            simplify_once(pred, memo).0
        });
    });
    changed |= slot_changed;
    let (children_changed, children_have_iteration) = recurse_simplify(expr, memo);
    changed |= children_changed;
    let contains_iteration = children_have_iteration || is_iteration(expr);
    changed |= apply_simplification_rules(expr, contains_iteration);
    (changed, contains_iteration)
}

/// Recursively apply [`simplify_once`] to all child expressions (bottom-up).
///
/// Returns `(changed, contains_iteration)`: whether any child was modified,
/// and whether any child's subtree contains an `iterate` source (OR-ed up so
/// the parent need not re-scan its descendants).
fn recurse_simplify(expr: &mut Expr, memo: &PredMemo) -> (bool, bool) {
    let (changed, has_iteration) = expr.fold_children_mut((false, false), |(c, it), e| {
        let (child_changed, child_has_iteration) = simplify_once(e, memo);
        (c | child_changed, it | child_has_iteration)
    });
    // NB: simplify is **type-preserving** — no rule changes what a node's type says — so a
    // `Let`'s recorded type (already closed over its binder by inference's
    // let-closing) stays valid and needs no re-sync here. Product β respells types after a
    // dependent projection it removes, since they read that projection's binder, but the
    // respelled type denotes the same set (`product_beta_rebinding`). A former propagation
    // re-derived `Let.ty` from `body.ty` (for a since-removed union-flatten rule
    // that changed body types); it also *downgraded* a let-bound-source
    // comprehension's kind `⤇ → ⇒` and re-discharged marker-bearing sources into
    // predicates. Both are bugs, so it is gone; the marker-free predicate
    // invariant is upheld at the substitution boundary instead
    // (`ccl_utils::strip_iterate_markers`).
    (changed, has_iteration)
}

/// Temporarily take ownership of `expr`, leaving a cheap placeholder.
///
/// The caller **must** write a valid expression back to `*expr` before
/// returning; the placeholder is never externally observable.
///
/// `mem::take` rather than a literal, because `Default for TypedExpr` builds at
/// [`NodeId::PLACEHOLDER`](crate::ccl::provenance::NodeId::PLACEHOLDER) without
/// going through `Expr::new`. Minting one here would fire `on_mint` inside
/// whichever rule is recording and claim parentage for a node no tree ever
/// holds — a spent id and a row no query reaches, once per rule firing, and
/// `simplify` runs to fixpoint.
fn take(expr: &mut Expr) -> Expr {
    std::mem::take(expr)
}

/// Apply all simplification rules at the root of `expr`.
///
/// Rules are tried in a fixed order; each pass may enable earlier rules in the
/// next fixed-point iteration. Key ordering constraints:
/// - Product beta before product eta (eta needs reduced arms).
/// - Exponential eta before zip-beta (beta patterns may expose eta redexes).
///
/// Note: `curry_compose` (`curry(f ≫ g) ⟹ curry(f) ≫ map(g)`) is intentionally
/// omitted. Splitting a curry prevents `exponential_beta` from recognising the
/// `curry(h)` right-arm of a zip in multi-generator comprehension contexts.
/// [`try_exponential_eta`] fires its composite with eta instead, which discharges
/// the curry rather than splitting it.
///
/// Returns `true` if any rule fired.
fn apply_simplification_rules(expr: &mut Expr, contains_iteration: bool) -> bool {
    let mut changed = false;
    // Always-safe rules: none drops or relocates an `iterate` source, so each fires whether or
    // not the subtree holds one. Each preserves the subtree's iteration set, which keeps
    // `contains_iteration`, computed before they run, accurate at the guard below. A rule here
    // drops a sub-expression only after checking that it holds no iteration, as
    // `try_map_domain_of_iteration` does for the steps after its source.
    changed |= ruled_keeping_iteration("simplify.compose_identity", expr, try_compose_identity);
    changed |= ruled_keeping_iteration("simplify.flatten_compose", expr, try_flatten_compose);
    changed |= ruled_keeping_iteration("simplify.partial_lookup", expr, try_partial_lookup);
    changed |= ruled_keeping_iteration(
        "simplify.compose_constant_function",
        expr,
        try_compose_constant_function,
    );
    changed |= ruled_keeping_iteration(
        "simplify.let_morphism_inline",
        expr,
        try_let_morphism_inline,
    );
    changed |= ruled_keeping_iteration(
        "simplify.compose_with_strength",
        expr,
        try_compose_with_strength,
    );
    changed |= ruled_keeping_iteration(
        "simplify.map_domain_of_iteration",
        expr,
        try_map_domain_of_iteration,
    );
    // Rules that may discard or restructure sub-expressions.  Equationally
    // valid only on pure CCC morphisms, so they must not touch a sub-tree
    // containing an `iterate` source (dropping it strands the iteration — a
    // correctness bug; see [`is_iteration`]).  `contains_iteration` is
    // accumulated bottom-up by [`simplify_once`], so this guard is O(1) here
    // rather than a fresh subtree scan.  Guarding on iteration-freeness is
    // what lets the rule set run correctly at any point in the pipeline — the
    // invariant is a property of the *nodes*, not of pass timing.
    if !contains_iteration {
        changed |= ruled("simplify.unread_binding", expr, try_unread_binding);
        changed |= ruled("simplify.const_reduce", expr, try_const_reduce);
        changed |= ruled("simplify.product_beta", expr, try_product_beta);
        changed |= ruled(
            "simplify.split_projected_binding",
            expr,
            try_split_projected_binding,
        );
        changed |= ruled(
            "simplify.eliminator_into_let",
            expr,
            try_eliminator_into_let,
        );
        changed |= ruled("simplify.project_into_join", expr, try_project_into_join);
        changed |= ruled("simplify.variant_beta", expr, try_variant_beta);
        changed |= ruled(
            "simplify.literal_tuple_projection",
            expr,
            try_literal_tuple_projection,
        );
        changed |= ruled("simplify.uncurry_curried", expr, try_uncurry_curried);
        changed |= ruled("simplify.ccc_universal", expr, try_ccc_universal);
        changed |= ruled("simplify.exponential_beta", expr, try_exponential_beta);
        changed |= ruled("simplify.exponential_eta", expr, try_exponential_eta);
        changed |= ruled("simplify.const_apply", expr, try_const_apply);
        changed |= ruled("simplify.apply_compose", expr, try_apply_compose);
        changed |= ruled("simplify.apply_zip", expr, try_apply_zip);
        changed |= ruled(
            "simplify.apply_constant_valued",
            expr,
            try_apply_constant_valued,
        );
        changed |= ruled("simplify.product_eta", expr, try_product_eta);
        changed |= ruled(
            "simplify.zip_distribute_compose",
            expr,
            try_zip_distribute_compose,
        );
    }

    changed
}

/// Run one rewrite rule under a recording ([`provenance::enter`](crate::ccl::provenance::enter))
/// keyed on the node the rule is about to rewrite.
///
/// This is the whole of simplify's provenance instrumentation: **one combinator,
/// applied uniformly to every rule**, and no rule body changes at all.
/// That is possible because a recording declares nothing — it names the node in
/// the slot and lets the construction hooks report the rest. In particular:
///
/// * A rule that does not fire mints nothing and the recording is a **preserve**:
///   it records nothing, so wrapping every *attempt* rather than every *firing*
///   costs one push/pop and no log entry. Nothing here needs to know whether the
///   rule fired, which is why the `bool` return is not consulted.
/// * A rule that mutates a node in place without minting is likewise a preserve —
///   the node keeps its identity, so its provenance is the self-edge it already had.
/// * A rule that replaces the slot wholesale (`*expr = Expr::compose(flat)`)
///   mints, and those mints record `expr`'s pre-rule id as their parent.
/// * A rule that promotes an existing child into the slot
///   (`*expr = elts.swap_remove(i)`) mints nothing and copies nothing: a
///   preserve again, and correctly so — the promoted node keeps its own id and
///   is its own self-edge, while the discarded siblings are dead by the live-set
///   difference at the boundary. No site says so.
///
/// `Nature::Machinery`: an algebraic simplification has no source counterpart.
fn ruled(
    label: crate::ccl::provenance::RewriteLabel,
    expr: &mut Expr,
    rule: impl FnOnce(&mut Expr) -> bool,
) -> bool {
    let _g = crate::ccl::provenance::enter(
        expr.node_id(),
        label,
        crate::ccl::provenance::Nature::Machinery,
    );
    rule(expr)
}

/// [`ruled`] for an always-safe rule: a rule that fires leaves the `iterate` sources inside
/// `expr` exactly as they were.
///
/// The comment on [`apply_simplification_rules`] states this for the group. Each rule checks
/// it for itself, so a rule added to the group without the check would strand an iteration
/// without a test noticing. With debug assertions on, this makes the statement a check every
/// test runs. A rule that duplicates, drops or re-mints an `iterate` node changes the set of
/// ids and fails it.
fn ruled_keeping_iteration(
    label: crate::ccl::provenance::RewriteLabel,
    expr: &mut Expr,
    rule: impl FnOnce(&mut Expr) -> bool,
) -> bool {
    let before = if cfg!(debug_assertions) {
        iteration_ids(expr)
    } else {
        Vec::new()
    };
    let fired = ruled(label, expr, rule);
    if fired {
        debug_assert_eq!(
            iteration_ids(expr),
            before,
            "an always-safe rule must leave the `iterate` sources of the subtree it rewrote \
             as they were: {label}",
        );
    }
    fired
}

/// The ids of the `iterate` sources inside `expr`, in sorted order.
fn iteration_ids(expr: &Expr) -> Vec<crate::ccl::provenance::NodeId> {
    fn collect(expr: &Expr, ids: &mut Vec<crate::ccl::provenance::NodeId>) {
        if is_iteration(expr) {
            ids.push(expr.node_id());
        }
        expr.any_child(|child| {
            collect(child, ids);
            false
        });
    }
    let mut ids = Vec::new();
    collect(expr, &mut ids);
    ids.sort_unstable();
    ids
}

// ---------------------------------------------------------------------------
// Flatten-compose helpers
// ---------------------------------------------------------------------------

// ---------------------------------------------------------------------------
// Pattern-matching helpers for zip / curry / const
// ---------------------------------------------------------------------------

/// Returns `(f, g)` if `expr` is `zip_pair(f, g)` i.e.
/// `Apply { argument: Tuple([f, g]), function: Builtin(Zip) }`.
fn as_zip(expr: &Expr) -> Option<(&Expr, &Expr)> {
    if let TypedExprNode::Apply { argument, function } = &expr.node
        && is_builtin(function, Builtin::Zip)
        && let TypedExprNode::Tuple(elts) = &argument.node
        && elts.len() == 2
    {
        return Some((&elts[0], &elts[1]));
    }
    None
}

/// The arms of `expr` if it is a zip of any arity, `(𝑓₀, …, 𝑓ₙ) ▷ zip`.
fn as_zip_arms(expr: &Expr) -> Option<&[Expr]> {
    if let TypedExprNode::Apply { argument, function } = &expr.node
        && is_builtin(function, Builtin::Zip)
        && let TypedExprNode::Tuple(elts) = &argument.node
        && elts.len() >= 2
    {
        return Some(elts);
    }
    None
}

/// Takes a zip [`as_zip_arms`] accepted apart into its arms.
fn into_zip_arms(expr: Expr) -> Vec<Expr> {
    let TypedExprNode::Apply { argument, .. } = expr.node else {
        unreachable!("into_zip_arms takes a zip")
    };
    let TypedExprNode::Tuple(elts) = argument.node else {
        unreachable!("a zip's argument is a tuple")
    };
    elts
}

/// Returns the inner `f` if `expr` is `curry(f)` i.e.
/// `Apply { argument: f, function: Builtin(Curry) }`.
fn as_curry(expr: &Expr) -> Option<&Expr> {
    if let TypedExprNode::Apply { argument, function } = &expr.node
        && is_builtin(function, Builtin::Curry)
    {
        return Some(argument);
    }
    None
}

/// Returns the inner `c` if `expr` is `const_(c)` i.e.
/// `Apply { argument: c, function: Builtin(Const) }`.
fn as_const(expr: &Expr) -> Option<&Expr> {
    if let TypedExprNode::Apply { argument, function } = &expr.node
        && is_builtin(function, Builtin::Const)
    {
        return Some(argument);
    }
    None
}

/// Takes `zip_pair(f, g)` apart into `(f, g)`.
///
/// The by-value counterpart of [`as_zip`]: callers pass a term [`as_zip`] accepted, and any
/// other term is unreachable.
fn into_zip(expr: Expr) -> (Expr, Expr) {
    debug_assert!(
        as_zip(&expr).is_some(),
        "into_zip takes a term as_zip accepted"
    );
    let TypedExprNode::Tuple(elts) = into_argument(expr).node else {
        unreachable!("as_zip accepted the term, so the zip's argument is a tuple")
    };
    let Ok([f, g]) = <[Expr; 2]>::try_from(elts) else {
        unreachable!("as_zip accepted the term, so the zip's tuple has two elements")
    };
    (f, g)
}

/// Takes the argument `x` out of an application such as `curry(x)`, `const_(x)` or
/// `zip_pair(f, g)`.
///
/// The by-value counterpart of [`as_curry`] and [`as_const`]: callers pass a term one of them
/// accepted, and any term other than an [`TypedExprNode::Apply`] is unreachable. The builtin
/// applied is the caller's matcher's to check.
fn into_argument(expr: Expr) -> Expr {
    let TypedExprNode::Apply { argument, .. } = expr.node else {
        unreachable!("the caller's matcher accepted an application")
    };
    *argument
}

/// Returns `(left, right)` if `expr` is a two-element [`TypedExprNode::Compose`].
///
/// Used for inner sub-composes that are always binary (e.g. `.0 ≫ curry(f)`).
/// Top-level compose patterns use [`try_pairwise_in_compose`] instead.
fn as_compose(expr: &Expr) -> Option<(&Expr, &Expr)> {
    if let TypedExprNode::Compose(elts) = &expr.node
        && let [left, right] = elts.as_slice()
    {
        return Some((left, right));
    }
    None
}

/// Takes the elements out of an n-ary [`TypedExprNode::Compose`].
///
/// The by-value counterpart of [`as_compose`] and [`compose_split_last`]: callers pass a term
/// their matcher accepted as a compose, and any other term is unreachable.
fn into_compose(expr: Expr) -> Vec<Expr> {
    let TypedExprNode::Compose(elts) = expr.node else {
        unreachable!("the caller's matcher accepted a compose")
    };
    elts
}

/// Returns `true` if `expr` is the `id` built-in.
fn is_id(expr: &Expr) -> bool {
    is_builtin(expr, Builtin::Id)
}

/// Returns `true` if `expr` is `Proj(Index(n))` for the given `n`.
fn is_proj_idx(expr: &Expr, n: usize) -> bool {
    matches!(&expr.node, TypedExprNode::Proj(ProjKey::Index(m)) if *m == n)
}

/// Returns `true` if `expr` is the second arm of an exponential-eta zip: `.0`,
/// or `.0 ≫ 𝑓₁ ≫ … ≫ 𝑓ₙ`.
///
/// The arm carries the curried function into `apply`. A bare projection carries
/// it unchanged (`𝑓 = id`); see [`try_exponential_eta`].
fn is_eta_apply_arm(expr: &Expr) -> bool {
    is_proj_idx(expr, 0)
        || matches!(&expr.node, TypedExprNode::Compose(elts)
            if elts.len() >= 2 && is_proj_idx(&elts[0], 0))
}

/// Collapse a non-empty morphism list into one expression: the element itself
/// when there is one, otherwise their composition typed
/// `first.domain ⇒ last.codomain` at `first`'s kind, which the chain spans.
fn collapse_compose(mut elts: Vec<Expr>) -> Expr {
    debug_assert!(
        !elts.is_empty(),
        "collapse_compose needs at least one morphism"
    );
    if elts.len() == 1 {
        return elts.pop().unwrap();
    }
    // The chain's type by the one rule for chains ([`crate::ccl::ccl_utils::chain_type`]): a
    // last morphism whose codomain reads its own binder is read at each position.
    let ty = match (
        elts.first().map(|e| e.ty.clone()),
        elts.last().and_then(|e| e.ty.codomain()),
    ) {
        (Some(head), Some(codomain)) => match (head.domain(), head.fun_kind()) {
            (Some(domain), Some(fun_kind))
                if !domain.is_unresolved() && !codomain.is_unresolved() =>
            {
                crate::ccl::ccl_utils::chain_type(&elts, fun_kind.clone())
            }
            _ => Type::Hole,
        },
        _ => Type::Hole,
    };
    Expr::compose(elts).with_ty(ty)
}

/// Split a [`TypedExprNode::Compose`] into `(prefix, last)` if it has ≥ 2 elements.
///
/// Used by [`try_product_eta`] to match n-ary compose arms like `[f, .0]`.
fn compose_split_last(expr: &Expr) -> Option<(&[Expr], &Expr)> {
    if let TypedExprNode::Compose(elts) = &expr.node
        && let Some((last, prefix)) = elts.split_last()
        && !prefix.is_empty()
    {
        return Some((prefix, last));
    }
    None
}

// ---------------------------------------------------------------------------
// Pairwise compose helper
// ---------------------------------------------------------------------------

/// Try a pairwise rewrite rule on consecutive elements of an n-ary [`TypedExprNode::Compose`].
///
/// Iterates over consecutive pairs `(elts[i], elts[i+1])` calling `detect`.
/// On the first match, takes ownership of the compose, removes those two
/// elements, calls `apply(left, right, mint_kind)` to produce replacement
/// elements, and splices them back.  A single-element result is unwrapped to a
/// bare expression. Returns `true` if a rule fired.
///
/// `mint_kind` is the [`FunKind`] a rule should give a morphism it *mints* (as
/// opposed to one it destructured out and returns unchanged). A replacement takes
/// `left`'s domain, so at the **head** of the chain it spans the chain's own
/// domain and is a collection exactly when the chain is; deeper in, it spans
/// `left`'s and takes `left`'s kind.
///
/// The head case is the one that matters: `left` there is routinely `id`, the unit
/// of composition, which contributes no kind of its own (`id ≫ xs` is `xs`, a
/// collection). Reading the kind off `id` is what flattens a comprehension's
/// columns to compute functions.
fn try_pairwise_in_compose(
    expr: &mut Expr,
    detect: impl Fn(&Expr, &Expr) -> bool,
    apply: impl FnOnce(Expr, Expr, &FunKind) -> Vec<Expr>,
) -> bool {
    let TypedExprNode::Compose(elts) = &expr.node else {
        return false;
    };
    let Some(i) = elts.windows(2).position(|w| detect(&w[0], &w[1])) else {
        return false;
    };
    let TypedExpr {
        node: TypedExprNode::Compose(mut elts),
        ty,
        user_annotation,
        ..
    } = take(expr)
    else {
        unreachable!()
    };
    let right = elts.remove(i + 1);
    let left = elts.remove(i);
    let fun_kind_of = |t: &Type| match t {
        Type::Fun { fun_kind, .. } => fun_kind.clone(),
        _ => FunKind::Compute,
    };
    let mint_kind = if i == 0 {
        fun_kind_of(&ty)
    } else {
        fun_kind_of(&left.ty)
    };
    let mut replacements = apply(left, right, &mint_kind);
    for (j, r) in replacements.drain(..).enumerate() {
        elts.insert(i + j, r);
    }
    let collapsed = elts.len() == 1;
    *expr = if collapsed {
        elts.pop().unwrap()
    } else {
        Expr::compose(elts)
    };
    // A collapse survivor that is a **sum** keeps its own type: the chain's recorded
    // type is the plain function the elimination built (the sum read as one step of the
    // composition), and stamping it over the element would strip the binders — the
    // free-witness spelling this design does not have (`src/ccl/design/type-inference.md`,
    // "Subtyping for sums"). The two agree on domain and codomain, which is all the
    // enclosing chain reads.
    // Not [`Type::sum_like`]: that restores a recorded sum onto a *reconstruction's* ends,
    // and here the survivor's ends are the ones to keep — the chain's were derived for a
    // composition this node is no longer part of.
    if !(collapsed && expr.ty.sum().is_some() && ty.sum().is_none()) {
        expr.ty = ty;
        // A collapsed constant `𝑔 ▷ const` takes the chain's type, which may be a collection
        // where the step it was reduced in was a compute function, and `const`'s own stamp is read
        // off the application it heads.
        if collapsed
            && let TypedExprNode::Apply { argument, function } = &mut expr.node
            && is_builtin(function, Builtin::Const)
        {
            function.ty = Type::compute_fun_or_hole(&argument.ty, &expr.ty);
        }
    }
    // A chain's domain is its **head's**, and a rewrite can put a term there that was typed
    // at an unnarrowed element — the projection a predicate compiled at a narrowed base
    // carries, whose own type inference stamped before the narrowing existed. Restoring the
    // chain's recorded domain therefore has to reach the head as well, or the node
    // contradicts its own first step: harmless while the domain was a compute function's and
    // contravariant, reported at the next wall once it is a collection's and invariant.
    if let (TypedExprNode::Compose(elts), Some(chain_dom)) = (&mut expr.node, expr.ty.domain())
        && let Some(head) = elts.first_mut()
        && let Some(head_dom) = head.ty.domain()
        && head_dom != chain_dom
        && crate::ccl::ccl_utils::strip_refinements(&head_dom)
            == crate::ccl::ccl_utils::strip_refinements(&chain_dom)
        && let Some(head_cod) = head.ty.codomain()
    {
        head.ty = Type::fun_like(&head.ty, chain_dom, head_cod);
    }
    // Nor may the collapsed node inherit the chain's interface type wholesale: a
    // cast's refinements are term-determined (its type is the value's domain refinements ∪
    // the target's born refinements), while the chain's recorded type was derived from
    // neighbour types — which can be route-dependent where inference left
    // route-dependent slots. Keep the chain's shape and bases, restore the
    // term-determined refinements, reading a `target` whose kind now matches.
    if let TypedExprNode::Cast { value, target } = &expr.node {
        let view = expr.ty.clone();
        expr.ty = crate::ccl::ccl_utils::canonical_cast_ty(
            &mut Closed::default(),
            target,
            Some(&value.ty),
            view,
        );
    }
    expr.user_annotation = user_annotation;
    true
}

// ---------------------------------------------------------------------------
// Individual simplification rules
// ---------------------------------------------------------------------------

/// [`try_pairwise_in_compose`] for a rule that moves the window's right step into its left.
/// The rewrite keeps the chain's type, except where the window ends the chain and its right step
/// is generalized (`src/ccl/design/type-parameters.md`, "Generalized types"): the chain is
/// recorded at that step's parameters, which the step that replaces it instantiates, so the
/// chain is retyped from its elements. Any other chain keeps the type stated for it, which a
/// rebuild from its elements' types would lose where a step still names the parameter that
/// elimination removed.
fn try_pairwise_at_the_end(
    expr: &mut Expr,
    detect: impl Fn(&Expr, &Expr) -> bool,
    apply: impl FnOnce(Expr, Expr, &FunKind) -> Vec<Expr>,
) -> bool {
    let at_the_end = matches!(&expr.node, TypedExprNode::Compose(elts)
        if elts.windows(2).position(|w| detect(&w[0], &w[1])) == Some(elts.len() - 2)
            && matches!(&elts[elts.len() - 1].ty, Type::Poly(p) if p.is_generalized()));
    let kind = crate::ccl::generalize::opened(&expr.ty)
        .fun_kind()
        .cloned()
        .unwrap_or(FunKind::Compute);
    let survivor = std::cell::RefCell::new(None);
    let fired = try_pairwise_in_compose(expr, detect, |left, right, mint_kind| {
        let replacements = apply(left, right, mint_kind);
        if let [only] = replacements.as_slice() {
            *survivor.borrow_mut() = Some(only.ty.clone());
        }
        replacements
    });
    if fired && at_the_end {
        match &expr.node {
            TypedExprNode::Compose(elts) => {
                expr.ty = crate::ccl::ccl_utils::chain_type(elts, kind);
            }
            _ => {
                if let Some(ty) = survivor.into_inner() {
                    expr.ty = ty;
                }
            }
        }
    }
    fired
}

/// Compose identity: `… ≫ id ≫ …  ⟹  …` (removes `id` from any position in a compose chain)
fn try_compose_identity(expr: &mut Expr) -> bool {
    try_pairwise_in_compose(
        expr,
        |left, right| is_id(left) || is_id(right),
        |left, right, _mint_kind| {
            if is_id(&left) {
                vec![right]
            } else {
                vec![left]
            }
        },
    )
}

/// Whether `source` is a generator's source as `compose_sum_generators` leaves it: a morphism
/// to a sum, or one ending in `unbox`, whose collection is over the witness the sum projects
/// (`σ₁(𝑐)`). The second is read from the term rather than from the projected domain, because a
/// history over a projected domain has that type too and is not a generator's source. A `map`
/// after the `unbox`, which a filter on the generator leaves, keeps its keys. A collection whose
/// domain the enclosing scope refines, as a group's, is the third such source
/// ([`over_a_refined_domain`]), and a dependent collection, as a group-by, is the fourth
/// ([`to_a_dependent_collection`]).
fn a_generator_source(source: &Expr) -> bool {
    let is_map = |e: &Expr| matches!(&e.node, TypedExprNode::Apply { function, .. } if is_builtin(function, Builtin::Map));
    let ends_in_unbox = match &source.node {
        TypedExprNode::Compose(elts) => elts
            .iter()
            .rev()
            .find(|e| !is_map(e))
            .is_some_and(|e| is_builtin(e, Builtin::Unbox)),
        _ => is_builtin(source, Builtin::Unbox),
    };
    ends_in_unbox
        || source.ty.codomain().is_some_and(|c| c.sum().is_some())
        || over_a_refined_domain(source)
        || to_a_dependent_collection(source)
}

/// Whether `source` is a morphism to a dependent collection, `𝐴 ⇒ ((b : 𝐷) ⤇ 𝑇(b))`, as a
/// group-by is: the source `lambda_elim::compose_dependent_generator` composes a generator with.
/// It is read or constant, as [`over_a_refined_domain`]'s source is: a variable, a projection,
/// `id`, a field of a read (`p ▷ .0`) or a chain of them, or the `const` of one of those or of a
/// term that reads no variable in its value or its types, as a group-by of a literal is. Any other
/// combinator builds its collection and keeps the form planning reads.
fn to_a_dependent_collection(source: &Expr) -> bool {
    fn read(e: &Expr) -> bool {
        match &e.node {
            TypedExprNode::Var(_) | TypedExprNode::Proj(_) => true,
            TypedExprNode::Builtin(Builtin::Id) => true,
            TypedExprNode::Compose(elems) => elems.iter().all(read),
            TypedExprNode::Apply { argument, function } => {
                matches!(function.node, TypedExprNode::Proj(_)) && read(argument)
            }
            _ => false,
        }
    }
    let constant = matches!(&source.node, TypedExprNode::Apply { argument, function }
        if is_builtin(function, Builtin::Const)
            && (read(argument) || crate::ccl::ccl_utils::free_names(argument).is_empty()));
    (read(source) || constant)
        && source.ty.codomain().is_some_and(|collection| {
            let opened = crate::ccl::generalize::opened(&collection);
            matches!(
                opened,
                Type::Fun {
                    fun_kind: FunKind::Data(_),
                    ..
                }
            ) && crate::ccl::subst::is_dependent(opened)
        })
}

/// Whether `source` is a collection `compose_sum_generators` composes a generator with where the
/// generator's key ranges over the source's own domain: one whose domain a refinement reading the
/// enclosing scope narrows, as a group's is by the group's key, and that the term reads rather
/// than builds. A variable, a projection, `id`, or a `const` of one is read. A read followed by
/// `id ▷ map` is a source too: a filter on the generator leaves that `map` after the read, with
/// the filter on its codomain (`lambda_elim::split_filtered_generator`). A correlated site or any
/// other combinator builds its collection, and keeps the form planning reads.
fn over_a_refined_domain(source: &Expr) -> bool {
    fn read(e: &Expr) -> bool {
        match &e.node {
            TypedExprNode::Var(_) | TypedExprNode::Proj(_) => true,
            TypedExprNode::Builtin(Builtin::Id) => true,
            TypedExprNode::Compose(elems) => elems.iter().all(read),
            TypedExprNode::Apply { argument, function } => {
                is_builtin(function, Builtin::Const) && read(argument)
            }
            _ => false,
        }
    }
    let filter_map = |e: &Expr| {
        matches!(&e.node, TypedExprNode::Apply { argument, function }
            if is_builtin(function, Builtin::Map) && is_builtin(argument, Builtin::Id))
    };
    let read_then_filter = match &source.node {
        TypedExprNode::Compose(elems) => match elems.split_last() {
            Some((last, rest)) if filter_map(last) => !rest.is_empty() && rest.iter().all(read),
            _ => read(source),
        },
        _ => read(source),
    };
    read_then_filter
        && source
            .ty
            .codomain()
            .map(|c| crate::ccl::subst::open_codomain(&source.ty, &c))
            .and_then(|c| c.domain())
            .is_some_and(|d| crate::ccl::ccl_utils::refinement_reads_its_scope(&d))
}

/// Composition with a constant function: `⟨𝑆, 𝑓 ▷ const⟩ ≫ compose  ⟹  𝑆 ≫ map(𝑓)`,
/// and `⟹  𝑆` where `𝑓` is `id`.
///
/// At each input `𝑥` the left side is `𝑆(𝑥) ≫ 𝑓`, which is `𝑆(𝑥)` post-composed with a
/// function that does not read `𝑥`. `lambda_elim` leaves this shape for a generator over a sum
/// whose element function reads nothing from the enclosing scope (`compose_sum_generators`).
/// Both sides keep `𝑆` and `𝑓`, so the rule relocates no iteration source.
///
/// Scoped to a generator's source ([`a_generator_source`]), the shape the generator rewrite
/// produces, and to `id`, where the collection is the chain's input: lambda elimination leaves
/// `⟨id, 𝑓 ▷ const⟩` for a body that maps a collection bound by a `let`. Planning's letrec
/// recognition reads a history through the unrewritten form, so the rule leaves every other `𝑆`
/// alone; with `id`, whatever produces the collection stays its own element of the chain.
///
/// A curried function of the enclosing value, `curry(𝑔)`, is no history either: lambda
/// elimination leaves `⟨curry(𝑔), 𝑓 ▷ const⟩` for a loop over the outer element's row whose body
/// maps each element by `𝑓`.
fn try_compose_constant_function(expr: &mut Expr) -> bool {
    fn constant_function(left: &Expr) -> Option<(&Expr, &Expr)> {
        let (source, lifted) = as_zip(left)?;
        if !a_generator_source(source) && !is_id(source) && as_curry(source).is_none() {
            return None;
        }
        Some((source, as_const(lifted)?))
    }
    try_pairwise_in_compose(
        expr,
        |left, right| is_builtin(right, Builtin::Compose) && constant_function(left).is_some(),
        |left, _right, _mint_kind| {
            let (source, lifted) = into_zip(left);
            let f = into_argument(lifted);
            if is_id(&f) {
                return vec![source];
            }
            // A collection whose keys read the input reads it by the source's binder, the name
            // the chain gives that position.
            let collection = source
                .ty
                .codomain()
                .map(|c| crate::ccl::subst::open_codomain(&source.ty, &c));
            // A function whose result reads its input, as `unbox`'s keys read the sum it
            // unboxes, maps each value to its own result type: `map(𝑓)` takes the collection
            // `𝑐` to the collection whose value at `𝑎` has `𝑓`'s codomain at `𝑎 ▷ 𝑐`.
            let mapped_ty = match collection {
                Some(collection) => match (collection.domain(), f.ty.peel_refinements()) {
                    (
                        Some(domain),
                        Type::Fun {
                            binder: crate::ccl::FunBinder::Whole(input),
                            codomain,
                            ..
                        },
                    ) if crate::ccl::subst::codomain_depends_on(input, codomain) => {
                        let c = Name::fresh("__mapped");
                        let a = Name::fresh("__key");
                        let value = collection.codomain().unwrap_or(Type::Hole);
                        let at = Expr::apply(
                            Expr::var(&a).with_ty(domain.clone()),
                            Expr::var(&c).with_ty(collection.clone()),
                        )
                        .with_ty(value);
                        let result = crate::ccl::subst::discharge_codomain(input, &at, codomain);
                        let kind = collection
                            .fun_kind()
                            .cloned()
                            .unwrap_or(FunKind::Data(None));
                        Type::pi(
                            c,
                            collection.clone(),
                            Type::pi_kinded(a, domain, result, kind),
                        )
                    }
                    (Some(domain), _) => match f.ty.codomain() {
                        Some(codomain) => Type::fun(
                            collection.clone(),
                            Type::fun_like(&collection, domain, codomain),
                        ),
                        None => Type::Hole,
                    },
                    _ => Type::Hole,
                },
                None => Type::Hole,
            };
            vec![source, apply_primitive(f, Builtin::Map, mapped_ty)]
        },
    )
}

/// Composition with a curried function of the enclosing value, through **strength**:
/// `⟨𝑆, curry(𝑔)⟩ ≫ compose  ⟹  𝑆 ▷ strength_over ≫ map(𝑔)`.
///
/// At each input `𝑥` the left side is `𝑆(𝑥) ≫ (𝑣 ↦ 𝑔(𝑥, 𝑣))`. The right side pairs `𝑥` with
/// each value of `𝑆(𝑥)` under that value's own key ([`Builtin::StrengthOver`]) and maps `𝑔` over
/// the pairs, which is the same collection. `lambda_elim` leaves the left side for a generator
/// over a sum whose element function reads the enclosing scope (`compose_sum_generators`), the
/// counterpart of [`try_compose_constant_function`]'s shape where the function reads nothing.
/// Conversion has no operator for a bare `compose`, and the right side is combinators it
/// compiles.
///
/// Scoped as [`try_compose_constant_function`] is, to a generator's source.
fn try_compose_with_strength(expr: &mut Expr) -> bool {
    fn curried_function(left: &Expr) -> Option<(&Expr, &Expr)> {
        let (source, curried) = as_zip(left)?;
        if !a_generator_source(source) {
            return None;
        }
        Some((source, as_curry(curried)?))
    }
    try_pairwise_in_compose(
        expr,
        |left, right| is_builtin(right, Builtin::Compose) && curried_function(left).is_some(),
        |left, _right, _mint_kind| {
            let Type::Fun {
                fun_kind,
                domain: enclosing,
                ..
            } = &left.ty
            else {
                unreachable!("a zip of two functions is a function")
            };
            let (fun_kind, enclosing) = (fun_kind.clone(), (**enclosing).clone());
            let (source, curried) = into_zip(left);
            let g = into_argument(curried);
            // A collection whose keys read the input reads it by the source's binder, which
            // `strength_over` keeps: the name the chain gives that position.
            let collection = source
                .ty
                .codomain()
                .map(|c| crate::ccl::subst::open_codomain(&source.ty, &c))
                .expect("the source is a function to a collection");
            let (Some(keys), Some(values), Some(result)) =
                (collection.domain(), collection.codomain(), g.ty.codomain())
            else {
                unreachable!("a sum is a collection, and `𝑔` a function")
            };
            let paired = Type::Tuple(vec![enclosing.clone(), values.clone()]);
            let strengthened = Type::fun_like(&collection, keys.clone(), paired);
            let mapped = Type::fun_like(&collection, keys.clone(), result.clone());
            let strength = strength_over(source, &fun_kind);
            let map = apply_primitive(g, Builtin::Map, Type::fun(strengthened, mapped));
            vec![strength, map]
        },
    )
}

/// Whether `expr` **narrows the domain at runtime, leaving no refinement behind**.
///
/// Two compose elements do this, and they are the two const-reduce must never
/// collapse past:
///
/// - `filter_values(p)` — a value predicate, applied to its predicate
///   (`Apply(p, filter_values)`).
/// - `variant_project(c)` — a tag restriction, which names its tag in the builtin
///   and consumes the fed stream, so it appears **bare**.
///
/// What unites them, and separates both from `restrict`, is that the narrowing
/// leaves no domain refinement for planning to re-materialise: once the element is
/// gone nothing downstream can reconstruct which positions survived. Collapsing
/// `left ≫ const(g)` past one would apply `g` at *every* position instead of only
/// the surviving ones — and for a tag fan-out that means the arms overlap, which
/// the flat merge relies on not happening.
///
/// Only a compose *element* is in scope. A projection nested inside a `zip` (the
/// outer-binder arm `⟨id, s ≫ variant_project(c)⟩ ≫ eᵢ`) is not one; [`narrows_keys`]
/// finds it there.
fn narrows_domain_irrecoverably(expr: &Expr) -> bool {
    match &expr.node {
        TypedExprNode::Apply { function, .. } => is_builtin(function, Builtin::FilterValues),
        TypedExprNode::Builtin(Builtin::VariantProject(_)) => !projects_only_constructor(expr),
        _ => false,
    }
}

/// Extracting the payload of the only possible constructor preserves every input key.
pub(crate) fn projects_only_constructor(expr: &Expr) -> bool {
    let TypedExprNode::Builtin(Builtin::VariantProject(crate::ccl::FieldKey::Name(tag))) =
        &expr.node
    else {
        return false;
    };
    expr.ty.domain().is_some_and(|domain| {
        matches!(domain.peel_refinements(), Type::Nominal(decl, _)
            if decl.ctor_count() == 1 && decl.ctor(tag.name()).is_some())
    })
}

/// Whether `expr`'s domain is one whose keys only a collection holds: a projected witness,
/// which no extent enumerates, or a membership in a collection
/// (`{𝐾 | __elem ▷ (𝑚 ▷ collection_contains)}`), whose keys are the image of `𝑚`. Collapsing
/// `expr ≫ const(𝑔)` would keep the domain as a type and lose the keys. Once planning has
/// marked the site, `expr` is the iteration source that enumerates them (`m ▷ converse ▷
/// map_domain`), and nothing after marking rebuilds a source from a type.
fn keys_only_in_the_data(expr: &Expr) -> bool {
    fn in_the_data(ty: &Type) -> bool {
        ty.refinements()
            .iter()
            .any(|r| r.membership_collection().is_some())
            || match ty.peel_refinements() {
                Type::WitnessProjection(_) => true,
                Type::Tuple(cs) => cs.iter().any(in_the_data),
                _ => false,
            }
    }
    expr.ty.domain().is_some_and(|d| in_the_data(&d))
}

/// Whether the morphism `expr`, composed after a collection, drops some of its keys: a
/// [`narrows_domain_irrecoverably`] step, a `restrict`, an [`applies_a_collection`] step, or a
/// chain, a `zip` or a `let` body holding one. A `zip` intersects its arms' keys, so one
/// narrowing arm narrows the pair: `⟨id, 𝑠 ≫ variant_project(𝑐)⟩` holds only the positions
/// tagged `𝑐`.
pub(crate) fn narrows_keys(expr: &Expr) -> bool {
    if narrows_domain_irrecoverably(expr) || applies_a_collection(expr) {
        return true;
    }
    match &expr.node {
        TypedExprNode::Apply { function, argument } => {
            if is_builtin(function, Builtin::Restrict) {
                return true;
            }
            if !is_builtin(function, Builtin::Zip) {
                return false;
            }
            match &argument.node {
                TypedExprNode::Tuple(arms) => arms.iter().any(narrows_keys),
                TypedExprNode::Record(fields) => {
                    fields.iter().any(|entry| narrows_keys(&entry.value))
                }
                _ => false,
            }
        }
        TypedExprNode::Compose(steps) => steps.iter().any(narrows_keys),
        // Each operand holds the keys of its own arm of the sum, so one that drops some of them
        // drops them from the copair.
        TypedExprNode::Copair(operands) => operands.iter().any(narrows_keys),
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => match &body.node {
            TypedExprNode::Var(n) if *n == binding.name => narrows_keys(bound_expr),
            _ => narrows_keys(body),
        },
        TypedExprNode::LetRec { bindings, body } => match &body.node {
            TypedExprNode::Var(n) => bindings
                .iter()
                .find(|(b, _)| b.name == *n)
                .is_some_and(|(_, value)| narrows_keys(value)),
            _ => narrows_keys(body),
        },
        _ => false,
    }
}

/// Whether `expr` is an `apply` step, `⟨𝑥, 𝑓⟩ ≫ apply`, whose function `𝑓` is not a compute
/// function. Such an `𝑓` is a collection, and applying it looks `𝑥` up in its keys, so the
/// position drops where `𝑥` is not one of them: `⟨.1, curry(.0 ≫ .0) ≫
/// map(variant_project(𝑐))⟩ ≫ apply` holds only where `.0` is tagged `𝑐`. An `𝑓` whose type
/// does not show a compute function counts as a collection.
fn applies_a_collection(expr: &Expr) -> bool {
    is_builtin(expr, Builtin::Apply)
        && !matches!(
            expr.ty.domain().as_ref().map(Type::peel_refinements),
            Some(Type::Tuple(parts))
                if matches!(parts.get(1).and_then(Type::fun_kind), Some(FunKind::Compute))
        )
}

/// Whether the morphism `expr`, composed after a collection, leaves that collection's keys as
/// they were: no key is dropped and none is added.
///
/// An allow-list: a form it does not name is a form the caller leaves alone. It recurses
/// through compose elements and `zip` arms, because a `zip` inner-joins its arms on their keys
/// (`src/interpreter/design-operators.md`, "Tile Operators", on a scrutinee `Case`'s outer-binder
/// arms): one arm that narrows narrows the pair, as `⟨id, s ≫ variant_project(c)⟩` holds
/// only the positions tagged `c`. The literals, projections and lookups it accepts are
/// functions of the key that hold at every key the collection has. An `apply` step that looks
/// its argument up in a collection is not one ([`applies_a_collection`]).
/// [`builtin_preserves_domain`] decides every builtin, with no wildcard, so a new builtin needs
/// a decision here.
fn preserves_domain(expr: &Expr) -> bool {
    match &expr.node {
        TypedExprNode::Compose(steps) => steps.iter().all(preserves_domain),
        TypedExprNode::Tuple(items) => items.iter().all(preserves_domain),
        TypedExprNode::Record(fields) => fields.iter().all(|entry| preserves_domain(&entry.value)),
        TypedExprNode::Apply { function, argument } => match &function.node {
            // `𝑐 ▷ const` returns `𝑐` at every key, and `ℎ ▷ map` maps the values and keeps
            // the keys; neither reads the keys, so what the argument holds is not their concern.
            TypedExprNode::Builtin(Builtin::Const | Builtin::Map) => true,
            TypedExprNode::Builtin(builtin) => {
                builtin_preserves_domain(builtin) && preserves_domain(argument)
            }
            _ => false,
        },
        TypedExprNode::Builtin(builtin) => {
            builtin_preserves_domain(builtin) && !applies_a_collection(expr)
        }
        TypedExprNode::Proj(_)
        | TypedExprNode::Lit(_)
        | TypedExprNode::List(_)
        | TypedExprNode::Source(..)
        | TypedExprNode::Var(_) => true,
        _ => false,
    }
}

/// Whether the builtin, as a step after a collection or as the function a step applies, keeps
/// the collection's keys. `true` is a pointwise function of the value or a zip's own arms
/// (`Zip` recurses through [`preserves_domain`] at its argument); anything that narrows,
/// joins, regroups, aggregates, reads a store, or whose effect on the keys is not stated here
/// is `false`.
fn builtin_preserves_domain(builtin: &Builtin) -> bool {
    match builtin {
        Builtin::Id
        | Builtin::Box
        | Builtin::Unbox
        | Builtin::Const
        | Builtin::Zip
        | Builtin::Apply
        | Builtin::Map
        | Builtin::BinOp(_)
        | Builtin::Neg
        | Builtin::NotFn
        | Builtin::Primitive(_)
        | Builtin::CtorIs(_)
        | Builtin::CtorPayload(_)
        | Builtin::VariantWrap(_)
        | Builtin::VariantIs(_)
        | Builtin::Reading(_)
        | Builtin::CollectionContains => true,
        Builtin::EmptyMap
        | Builtin::Curry
        | Builtin::CurryOver
        | Builtin::StrengthOver
        | Builtin::MapDomain
        | Builtin::Compose
        | Builtin::Converse
        | Builtin::Uncurry(_)
        | Builtin::DropUnitLevel
        | Builtin::Restrict
        | Builtin::Iterate
        | Builtin::PermuteDomain
        | Builtin::FlattenDomain
        | Builtin::FilterValues
        | Builtin::Sum
        | Builtin::Max
        | Builtin::Min
        | Builtin::Drain
        | Builtin::Sole
        | Builtin::FinalOrDefault
        | Builtin::GetPrevSeq
        | Builtin::GetPrevTxn
        | Builtin::BeginTxn { .. }
        | Builtin::AwaitFinal
        | Builtin::CellRef(_)
        | Builtin::CellAddress(_)
        | Builtin::CellDeref(_)
        | Builtin::Copair
        | Builtin::FinalRead
        | Builtin::VariantProject(_)
        | Builtin::LookupChecked
        | Builtin::Insert => false,
    }
}

/// Whether `expr` holds an `iterate` source anywhere inside it.
fn holds_iteration(expr: &Expr) -> bool {
    is_iteration(expr) || expr.any_child(holds_iteration)
}

/// Map-domain of an iteration: `(iterate ≫ h) ▷ map_domain  ⟹  iterate`.
///
/// `iterate` is the identity collection on its extent, `D ⤇ D`, so its values already are its
/// keys and `map_domain`, which replaces each value by its key, returns it unchanged. A
/// morphism `h` composed after it changes the values and nothing else, and `map_domain`
/// discards the values, so the steps after the source are dead too.
///
/// Guards, each of which the rewrite needs to stay sound:
///
/// * **The keys survive `h`.** Every step after the source must satisfy [`preserves_domain`].
///   The rewrite is type-preserving, so the source's own type then equals the type of the
///   whole term, which is asserted rather than tested: a restriction or a refinement on the
///   chain is a step `preserves_domain` declines.
/// * **Nothing iterates in the dropped steps.** Dropping an `iterate` strands its iteration
///   (see [`is_iteration`]). The source itself is kept, so this rule belongs with the always-safe
///   rules and checks its own tail instead of relying on `contains_iteration`.
fn try_map_domain_of_iteration(expr: &mut Expr) -> bool {
    let TypedExprNode::Apply { argument, function } = &expr.node else {
        return false;
    };
    if !is_builtin(function, Builtin::MapDomain) {
        return false;
    }
    let (source, tail): (&Expr, &[Expr]) = match &argument.node {
        TypedExprNode::Compose(elts) => match elts.split_first() {
            Some((first, rest)) => (first, rest),
            None => return false,
        },
        _ => (&**argument, &[]),
    };
    if !is_iteration(source)
        || tail
            .iter()
            .any(|step| !preserves_domain(step) || holds_iteration(step))
    {
        return false;
    }
    debug_assert!(
        source.ty == expr.ty,
        "the steps after an iteration preserve its keys, so the iteration has the type of the \
         whole term: {} vs {}",
        source.ty,
        expr.ty,
    );
    let TypedExprNode::Apply { argument, .. } = take(expr).node else {
        unreachable!("matched as an application above")
    };
    *expr = match argument.node {
        TypedExprNode::Compose(mut elts) => elts.swap_remove(0),
        _ => *argument,
    };
    true
}

/// Const reduce: `f ≫ g ▷ const  ⟹  g ▷ const` (with updated type)
///
/// When composing with a lifted constant, the constant discards its input and
/// returns the constant value. Therefore, any preceding function `f` has no effect.
/// The type of the resulting `g ▷ const` changes from `codomain(f) → codomain(g)`
/// to `domain(f) → codomain(g)`.
///
/// Operates pairwise in an n-ary compose; trailing elements are preserved.
fn try_const_reduce(expr: &mut Expr) -> bool {
    try_pairwise_in_compose(
        expr,
        // A `left ≫ const(g)` collapses to `const(g)` carrying `left`'s *type*
        // domain — sound only when `left` keeps every key, which `narrows_keys` rules
        // on. An outer-binder arm `⟨id, 𝑠 ≫ variant_project(𝑐)⟩ ≫ 𝑒` whose `𝑒` reads only
        // the pair's first half simplifies to `⟨id, 𝑠 ≫ variant_project(𝑐)⟩ ≫ const(𝑔)`, and
        // the `zip` is the arm's gate.
        //
        // A dependent `const(g)`, `(𝑘: 𝐾) ⇒ 𝐶[𝑘]`, is constant in value but not in type: its
        // codomain reads the input `left` delivers, and the rest of the chain speaks that
        // input by `𝑘`'s name. Collapsed, nothing would bind `𝑘`, so it stays a step.
        |left, right| {
            as_const(right).is_some()
                && !narrows_keys(left)
                && !keys_only_in_the_data(left)
                && !crate::ccl::subst::is_dependent(&right.ty)
        },
        |left, right, mint_kind| {
            // The collapsed constant takes `left`'s domain (see
            // `try_pairwise_in_compose` for which kind that makes it).
            let new_const_ty = match (left.ty.domain(), right.ty.codomain()) {
                (Some(dom), Some(cod)) => Type::Fun {
                    binder: crate::ccl::FunBinder::None,
                    fun_kind: mint_kind.clone(),
                    domain: Box::new(dom),
                    codomain: Box::new(cod),
                    capabilities: crate::ccl::capabilities::Capabilities::none(),
                },
                _ => Type::Hole,
            };
            let g = into_argument(right);
            let const_var_ty = Type::compute_fun_or_hole(&g.ty, &new_const_ty);
            let const_var = Expr::builtin(Builtin::Const).with_ty(const_var_ty);
            let new_const = Expr::apply(g, const_var).with_ty(new_const_ty);
            vec![new_const]
        },
    )
}

/// The pairing a product-β rule at `index` removes, as the binder its projection binds and
/// the components the pairing builds — `Some(None)` where the projection binds nothing the
/// chain after it reads, `None` where it does and the pairing names no input to state the
/// components in, so the rule must not fire.
///
/// A dependent projection `.𝑘 : (𝑥 : 𝑃) ⇒ 𝐶(𝑥)` binds `𝑥` over the chain after it, whose
/// types may read `𝑥`. The rule removes both the projection and the pairing, so `𝑥` is bound
/// nowhere after it, and the types that read it read the pairing's value instead
/// ([`crate::ccl::subst::rewrite_pairing_projections`]): simplify keeps each node's type,
/// and a type naming a binder no node binds is not one.
type Rebinding = Option<(Name, Vec<Expr>)>;

/// Whether `left ≫ right` is `⟨𝑓₀, …, 𝑓ₙ⟩ ≫ .𝑖` with `𝑖 ≤ 𝑛`, or a record product followed by
/// the projection of one of its fields, the window product beta rewrites.
///
/// The components the projection drops must not narrow the keys ([`narrows_keys`]): the
/// product holds only the keys every component holds, so `⟨id, 𝑠 ≫ variant_project(𝑐)⟩ ≫ .0`
/// is the input at the positions tagged `𝑐`, not the whole input.
fn is_product_beta_window(left: &Expr, right: &Expr) -> bool {
    let TypedExprNode::Proj(key) = &right.node else {
        return false;
    };
    product_arms(left).is_some_and(|arms| {
        product_arm_index(left, key).is_some_and(|i| {
            arms.iter()
                .enumerate()
                .all(|(j, arm)| j == i || !narrows_keys(arm))
        })
    })
}

/// The arms of a product, `(𝑓₀, …, 𝑓ₙ) ▷ zip` or `(𝑘₀: 𝑓₀, …, 𝑘ₙ: 𝑓ₙ) ▷ zip`, in order.
fn product_arms(expr: &Expr) -> Option<Vec<&Expr>> {
    if let Some(arms) = as_zip_arms(expr) {
        return Some(arms.iter().collect());
    }
    match &expr.node {
        TypedExprNode::Apply { argument, function } if is_builtin(function, Builtin::Zip) => {
            match &argument.node {
                TypedExprNode::Record(entries) => Some(entries.iter().map(|e| &e.value).collect()),
                _ => None,
            }
        }
        _ => None,
    }
}

/// The position among [`product_arms`] of the arm the projection `key` selects: a tuple's
/// component at an index, a record's at a field.
fn product_arm_index(product: &Expr, key: &ProjKey) -> Option<usize> {
    let TypedExprNode::Apply { argument, .. } = &product.node else {
        return None;
    };
    match (&argument.node, key) {
        (TypedExprNode::Tuple(arms), ProjKey::Index(i)) => (*i < arms.len()).then_some(*i),
        (TypedExprNode::Record(entries), ProjKey::Field(label)) => {
            entries.iter().position(|e| e.label == *label)
        }
        _ => None,
    }
}

/// Takes a product [`product_arms`] accepted apart into its arms.
fn into_product_arms(expr: Expr) -> Vec<Expr> {
    let TypedExprNode::Apply { argument, .. } = expr.node else {
        unreachable!("into_product_arms takes a zip")
    };
    match argument.node {
        TypedExprNode::Tuple(arms) => arms,
        TypedExprNode::Record(entries) => entries.into_iter().map(|e| e.value).collect(),
        _ => unreachable!("a product's argument is a tuple or a record"),
    }
}

fn product_beta_rebinding(expr: &Expr) -> Option<(usize, Rebinding)> {
    let TypedExprNode::Compose(elts) = &expr.node else {
        return None;
    };
    let i = elts
        .windows(2)
        .position(|w| is_product_beta_window(&w[0], &w[1]))?;
    match elts[i + 1].ty.peel_refinements() {
        Type::Fun {
            binder: crate::ccl::FunBinder::Whole(x),
            codomain,
            ..
        } if crate::ccl::subst::codomain_depends_on(x, codomain) => {
            let components = crate::ccl::lambda_elim::pairing_components(&elts[i])?;
            Some((i, Some((x.clone(), components))))
        }
        _ => Some((i, None)),
    }
}

/// Rewrite the types of the chain elements after position `from` through `rebinding`.
fn rebind_after(expr: &mut Expr, from: usize, rebinding: Rebinding) {
    let Some((x, components)) = rebinding else {
        return;
    };
    fn in_expr(e: &mut Expr, x: &Name, components: &[Expr], memo: &PredMemo) {
        e.walk_type_slots_mut(|t| {
            crate::ccl::subst::rewrite_pairing_projections_memo(x, components, t, memo);
        });
        e.walk_children_mut(|c| in_expr(c, x, components, memo));
    }
    let memo = PredMemo::new();
    if let TypedExprNode::Compose(elts) = &mut expr.node {
        for e in elts.iter_mut().skip(from) {
            in_expr(e, &x, &components, &memo);
        }
    }
}

/// Product beta: `⟨f₀, f₁, …⟩ ≫ .i  ⟹  fᵢ`, and `(k₀: f₀, k₁: f₁, …) ▷ zip ≫ .kᵢ  ⟹  fᵢ`
/// for a record, at the first window of the chain that is one. The rule and
/// [`product_beta_rebinding`] find that window by the same test, so the chain after it is
/// rebound exactly when the rule fires there.
fn try_product_beta(expr: &mut Expr) -> bool {
    let Some((i, rebinding)) = product_beta_rebinding(expr) else {
        return false;
    };
    let fired = try_pairwise_in_compose(expr, is_product_beta_window, |left, proj, _mint_kind| {
        let TypedExprNode::Proj(key) = &proj.node else {
            unreachable!("the window ends in a projection")
        };
        let index = product_arm_index(&left, key).expect("the window selects an arm");
        vec![into_product_arms(left).swap_remove(index)]
    });
    if fired {
        rebind_after(expr, i + 1, rebinding);
    }
    fired
}

/// Binding split: `let 𝑟 = 𝑒 in body  ⟹  let 𝑟₁ = 𝑒 ≫ .𝑘₁ in … let 𝑟ₙ = 𝑒 ≫ .𝑘ₙ in
/// body[𝑟 ≫ .𝑘ᵢ ↦ 𝑟ᵢ]`, where `body` reads `𝑟` only at the head of a chain whose next step
/// projects one component, `𝑟 ≫ .𝑘ᵢ ≫ …`, and in no type. There is one binding per component
/// read, in the order of the first reads, so a component read twice stays bound once.
///
/// The split brings each projection to the product `𝑒` builds, which [`try_product_beta`]
/// reduces to the component alone. Each binder is an A-normalization temp, so a component read
/// once moves to its read ([`try_let_morphism_inline`]). A loop with no store binds its
/// decisions this way, `let __hist = 𝑠 ≫ (writes: …, __to_𝑓: …) ▷ zip`, and each feed reads
/// one field (`src/ccl/design/optimization.md`, "A map's decision record").
///
/// Each binding holds a copy of `𝑒`, so what `𝑒` computes for two components is computed once
/// for each. A binding stays where the split would copy or drop a recurrence or a source
/// ([`split_loses_state`]), and where a consumer recognizes it by the binding
/// ([`recognized_by_its_binding`]): a recurrence's guard, a recurrence, a source.
fn try_split_projected_binding(expr: &mut Expr) -> bool {
    let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = &expr.node
    else {
        return false;
    };
    if binding.transparency != crate::ccl::BindingTransparency::Transparent
        || !matches!(bound_expr.ty.peel_refinements(), Type::Fun { .. })
    {
        return false;
    }
    let Some(keys) = projected_heads(&binding.name, body) else {
        return false;
    };
    let read: Vec<ProjKey> = keys.iter().map(|(key, _)| key.clone()).collect();
    if recognized_by_its_binding(bound_expr) || split_loses_state(bound_expr, &read) {
        return false;
    }
    let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = take(expr).node
    else {
        unreachable!("matched as a `let`")
    };
    let kind = match bound_expr.ty.peel_refinements() {
        Type::Fun { fun_kind, .. } => fun_kind.clone(),
        _ => unreachable!("checked as a function above"),
    };
    let mut copies: Vec<Expr> = (1..keys.len()).map(|_| (*bound_expr).duplicate()).collect();
    copies.insert(0, *bound_expr);
    let components: Vec<(ProjKey, crate::ccl::TypedBinding, Expr)> = keys
        .into_iter()
        .zip(copies)
        .map(|((key, proj), mut copy)| {
            // Each component is read off the binder's type, which binds the position a dependent
            // definition's codomain reads (`src/ccl/design/ir.md`, "Every stored type is
            // well-scoped"). The definition's own type is the one elimination rebuilt from its
            // structure, and the projection's reads the position by the name of the lambda that
            // elimination removed, so neither has the binder to restate.
            copy.ty = binding.ty.clone();
            let ty = component_of_function(&binding.ty, &key);
            let elts = vec![copy, proj];
            let ty = ty.unwrap_or_else(|| crate::ccl::ccl_utils::chain_type(&elts, kind.clone()));
            let component = crate::ccl::TypedBinding {
                parameter_mode: Default::default(),
                name: Name::anf_temp(),
                occurrence: crate::ccl::Occurrence::mint(),
                ty: ty.clone(),
                user_annotation: None,
                transparency: binding.transparency,
                site: None,
            };
            (key, component, Expr::compose(elts).with_ty(ty))
        })
        .collect();
    let mut body = *body;
    read_components(&mut body, &binding.name, &components);
    *expr = components
        .into_iter()
        .rev()
        .fold(body, |body, (_, component, value)| {
            Expr::let_in(component, value, body)
        });
    true
}

/// Whether splitting the binding of `𝑒` into the components `read` copies or drops a recurrence
/// or a source ([`holds_recurrence_or_source`]). Where `𝑒` ends in a product, [`try_product_beta`]
/// reduces each component's binding to the arm it reads, so an arm no key reads is dropped, and
/// where two or more keys are read, each binding holds a copy of the steps before the product.
/// Where `𝑒` ends in no product, each binding holds a copy of all of it.
fn split_loses_state(e: &Expr, read: &[ProjKey]) -> bool {
    let copies = read.len() > 1;
    let (prefix, product) = match &e.node {
        TypedExprNode::Compose(elts) => match elts.split_last() {
            Some((last, prefix)) if product_arms(last).is_some() => (prefix, last),
            _ => return copies && holds_recurrence_or_source(e),
        },
        _ if product_arms(e).is_some() => (&[][..], e),
        _ => return copies && holds_recurrence_or_source(e),
    };
    if copies && prefix.iter().any(holds_recurrence_or_source) {
        return true;
    }
    let arms = product_arms(product).expect("matched as a product above");
    arms.iter().enumerate().any(|(i, arm)| {
        holds_recurrence_or_source(arm)
            && !read
                .iter()
                .any(|key| product_arm_index(product, key) == Some(i))
    })
}

/// The type of `𝑒 ≫ .𝑘` read off the type of `𝑒`, `(𝑏: 𝐷) ⤇ 𝑅`: `(𝑏: 𝐷) ⤇ 𝑅.𝑘`, under the same
/// binder, which is dropped where `𝑅.𝑘` does not read it. A component of a record or a plain
/// tuple sits where the record or the tuple sat, so a read of `𝑏` in it, by name or by index,
/// reads the same binder. `None` where `𝑅` is neither, or `ty` is refined.
fn component_of_function(ty: &Type, key: &ProjKey) -> Option<Type> {
    let Type::Fun {
        binder,
        fun_kind,
        domain,
        codomain,
        capabilities,
    } = ty
    else {
        return None;
    };
    let component = match (&**codomain, key) {
        (Type::Record(fields), ProjKey::Field(label)) => {
            fields.iter().find(|(l, _)| l == label)?.1.clone()
        }
        (Type::Tuple(components), ProjKey::Index(i)) => components.get(*i)?.clone(),
        _ => return None,
    };
    let binder = match binder.whole() {
        Some(b) if !crate::ccl::subst::codomain_depends_on(b, &component) => {
            crate::ccl::FunBinder::None
        }
        _ => binder.clone(),
    };
    Some(Type::Fun {
        binder,
        fun_kind: fun_kind.clone(),
        domain: domain.clone(),
        codomain: Box::new(component),
        capabilities: capabilities.clone(),
    })
}

/// The types of `𝑒 ≫ 𝑔` and of `𝑔`, for an eliminator `𝑔` read where `𝑒 : (𝑏: 𝐷) ⇒ 𝑅` outputs:
/// `(𝑏: 𝐷) ⇒ 𝑅.𝑘` under the same binder, dropped where `𝑅.𝑘` does not read it, and
/// `𝑅 ⇒ 𝑅.𝑘` with `𝑏` read by name, as a chain's elements read its input. `𝑔` is a projection
/// of a record's field or a tuple's component, or a `variant_project` of a sum's arm. `None`
/// where `𝑅` has no such component, or `ty` is refined.
fn eliminated_function(ty: &Type, eliminator: &Expr) -> Option<(Type, Type)> {
    let Type::Fun {
        binder,
        fun_kind,
        domain,
        codomain,
        capabilities,
    } = ty
    else {
        return None;
    };
    let component = |of: &Type| -> Option<Type> {
        match (of, &eliminator.node) {
            (Type::Record(fields), TypedExprNode::Proj(ProjKey::Field(label))) => fields
                .iter()
                .find(|(l, _)| l == label)
                .map(|(_, t)| t.clone()),
            (Type::Tuple(components), TypedExprNode::Proj(ProjKey::Index(i))) => {
                components.get(*i).cloned()
            }
            (Type::Variant(arms, _), TypedExprNode::Builtin(Builtin::VariantProject(tag))) => {
                arms.iter().find(|(t, _)| t == tag).map(|(_, p)| p.clone())
            }
            _ => None,
        }
    };
    let chained = component(codomain)?;
    let opened = crate::ccl::subst::open_codomain(ty, codomain);
    let eliminator_ty = Type::fun(opened.clone(), component(&opened)?);
    let binder = match binder.whole() {
        Some(b) if !crate::ccl::subst::codomain_depends_on(b, &chained) => {
            crate::ccl::FunBinder::None
        }
        _ => binder.clone(),
    };
    let chain_ty = Type::Fun {
        binder,
        fun_kind: fun_kind.clone(),
        domain: domain.clone(),
        codomain: Box::new(chained),
        capabilities: capabilities.clone(),
    };
    Some((chain_ty, eliminator_ty))
}

/// The components `body` reads of `name`, each with the projection that first reads it, in
/// the order of the first reads, where every read of `name` heads a chain whose next step
/// projects ([`try_split_projected_binding`]). `None` where some read does not, or a type reads
/// `name`.
fn projected_heads(name: &Name, body: &Expr) -> Option<Vec<(ProjKey, Expr)>> {
    fn collect(name: &Name, e: &Expr, heads: &mut Vec<(ProjKey, Expr)>, count: &mut usize) {
        if let TypedExprNode::Compose(elts) = &e.node
            && let [head, proj, ..] = elts.as_slice()
            && matches!(&head.node, TypedExprNode::Var(n) if n == name)
            && let TypedExprNode::Proj(key) = &proj.node
        {
            *count += 1;
            if !heads.iter().any(|(k, _)| k == key) {
                heads.push((key.clone(), proj.clone_preserving_ids()));
            }
        }
        e.walk_children(|c| collect(name, c, heads, count));
    }
    let mut heads = Vec::new();
    let mut count = 0;
    collect(name, body, &mut heads, &mut count);
    (count > 0 && count == count_free(name, body)).then_some(heads)
}

/// Rewrite each read `name ≫ .𝑘 ≫ rest` in `e` to `𝑟ₖ ≫ rest`, `𝑟ₖ` the binder of the component
/// `𝑘` in `components`.
fn read_components(
    e: &mut Expr,
    name: &Name,
    components: &[(ProjKey, crate::ccl::TypedBinding, Expr)],
) {
    if let TypedExprNode::Compose(elts) = &mut e.node
        && let [head, proj, ..] = elts.as_slice()
        && matches!(&head.node, TypedExprNode::Var(n) if n == name)
        && let TypedExprNode::Proj(key) = &proj.node
    {
        let (_, component, _) = components
            .iter()
            .find(|(k, _, _)| k == key)
            .expect("every component read has a binding");
        let read = Expr::var(&component.name).with_ty(component.ty.clone());
        elts.splice(0..2, [read]);
        // A chain that was the read alone is the component's binder.
        if elts.len() == 1 {
            let TypedExprNode::Compose(mut elts) = take(e).node else {
                unreachable!("matched as a chain")
            };
            *e = elts.pop().expect("one element left");
        }
        // The rest of the chain holds no read of `name`: each read heads its own chain.
        return;
    }
    e.walk_children_mut(|c| read_components(c, name, components));
}

/// Whether a binding of `e` is one a consumer recognizes by the binding, so that a rule must not
/// substitute it away or rebind it: `e` is a recurrence (`LetRec`, `Transact`) or a source, or it
/// holds a causal read of a history (`get_prev_seq`, `get_prev_txn`), which only a recurrence's
/// guard holds. Letrec recognition reads the guard as `let __prev = ⟨guard⟩ in …`
/// (`planning::loops`).
fn recognized_by_its_binding(e: &Expr) -> bool {
    fn reads_history_causally(e: &Expr) -> bool {
        matches!(
            e.node,
            TypedExprNode::Builtin(Builtin::GetPrevSeq | Builtin::GetPrevTxn)
        ) || e.any_child(reads_history_causally)
    }
    matches!(
        e.node,
        TypedExprNode::LetRec { .. } | TypedExprNode::Transact { .. } | TypedExprNode::Source(..)
    ) || reads_history_causally(e)
}

/// Whether `e` holds a recurrence (`LetRec`, `Transact`) or a source, of which a copy of `e`
/// would hold a second one.
fn holds_recurrence_or_source(e: &Expr) -> bool {
    matches!(e.node, TypedExprNode::Source(..))
        || holds_recurrence(e)
        || e.any_child(holds_recurrence_or_source)
}

/// Whether `e` holds a recurrence: a `LetRec` or a `Transact`.
fn holds_recurrence(e: &Expr) -> bool {
    matches!(
        e.node,
        TypedExprNode::LetRec { .. } | TypedExprNode::Transact { .. }
    ) || e.any_child(holds_recurrence)
}

/// An eliminator moves into a `let` to meet what the `let`'s body builds:
/// `(let 𝑥 = 𝑚 in 𝑏) ≫ 𝑔  ⟹  let 𝑥 = 𝑚 in (𝑏 ≫ 𝑔)`, where `𝑔` is a projection or a
/// `variant_project`, and `𝑏` ends in a product, a disjoint join or a `variant_wrap`.
/// `𝑔` reads no binder of the chain, so the `let` scopes over it as it scoped over `𝑏`.
///
/// Also `let 𝑥 = 𝑚 in 𝑥  ⟹  𝑚`, for a compute morphism `𝑚` whose binding no consumer recognizes
/// ([`recognized_by_its_binding`]): the binding is read once, by the body that is its read. A
/// binding of a compute morphism has no compiled form ([`try_let_morphism_inline`]); a
/// collection's binding does, and stays.
fn try_eliminator_into_let(expr: &mut Expr) -> bool {
    if let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = &expr.node
        && matches!(&body.node, TypedExprNode::Var(n) if *n == binding.name)
        && matches!(
            bound_expr.ty.peel_refinements(),
            Type::Fun {
                fun_kind: FunKind::Compute,
                ..
            }
        )
        && !recognized_by_its_binding(bound_expr)
        && !holds_recurrence_or_source(bound_expr)
    {
        let TypedExprNode::Let { bound_expr, .. } = take(expr).node else {
            unreachable!("matched as a `let`")
        };
        *expr = *bound_expr;
        return true;
    }
    fn builds(e: &Expr) -> bool {
        match &e.node {
            TypedExprNode::Compose(elts) => elts.last().is_some_and(builds),
            TypedExprNode::Let { body, .. } => builds(body),
            TypedExprNode::DisjointJoin(_) => true,
            TypedExprNode::Builtin(Builtin::VariantWrap(_)) => true,
            _ => product_arms(e).is_some(),
        }
    }
    fn eliminates(e: &Expr) -> bool {
        matches!(
            e.node,
            TypedExprNode::Proj(_) | TypedExprNode::Builtin(Builtin::VariantProject(_))
        )
    }
    try_pairwise_at_the_end(
        expr,
        |left, right| {
            matches!(&left.node, TypedExprNode::Let { body, .. } if builds(body))
                && eliminates(right)
        },
        |left, eliminator, mint_kind| {
            let TypedExprNode::Let {
                binding,
                bound_expr,
                body,
            } = left.node
            else {
                unreachable!("matched as a `let`")
            };
            // The eliminator now reads what `𝑏` builds, in the frame `𝑏` is typed in, which
            // can name `𝑏`'s input where the eliminator's type named the chain's.
            let mut elts = vec![*body, eliminator];
            let ty = match eliminated_function(&elts[0].ty, &elts[1]) {
                Some((ty, eliminator_ty)) => {
                    elts[1].ty = eliminator_ty;
                    ty
                }
                None => crate::ccl::ccl_utils::chain_type(&elts, mint_kind.clone()),
            };
            let body = Expr::compose(elts).with_ty(ty.clone());
            vec![Expr::let_in(binding, *bound_expr, body).with_ty(ty)]
        },
    )
}

/// A `variant_project` distributes over a disjoint join:
/// `(𝑎₀ ⊔ … ⊔ 𝑎ₙ) ≫ variant_project(𝑐)  ⟹  (𝑎₀ ≫ variant_project(𝑐)) ⊔ … ⊔ (𝑎ₙ ≫
/// variant_project(𝑐))`. The arms partition the keys, so each key's value is projected by the
/// copy in its own arm. It brings the projection to the `variant_wrap` each arm ends in, which
/// [`try_variant_beta`] reduces. The rule is scoped to the eliminator that needs it, so no other
/// step is copied into every arm.
///
/// The join is a compute morphism, fed the keys it partitions by what comes before it. A join
/// that is a collection over its domain, such as a feed's at the top position, is the head of
/// its own iteration, which planning marks at the join (`planning::iterate`); an arm alone is no
/// such head.
fn try_project_into_join(expr: &mut Expr) -> bool {
    try_pairwise_at_the_end(
        expr,
        |left, right| {
            matches!(left.node, TypedExprNode::DisjointJoin(_))
                && matches!(
                    left.ty.peel_refinements(),
                    Type::Fun {
                        fun_kind: FunKind::Compute,
                        ..
                    }
                )
                && projected_tag(right).is_some()
        },
        |left, project, mint_kind| {
            let elts = vec![left, project];
            let ty = crate::ccl::ccl_utils::chain_type(&elts, mint_kind.clone());
            let [left, project] = <[Expr; 2]>::try_from(elts).expect("two elements");
            let TypedExprNode::DisjointJoin(arms) = left.node else {
                unreachable!("matched as a disjoint join")
            };
            let arms = arms
                .into_iter()
                .map(|arm| {
                    let elts = vec![arm, project.duplicate()];
                    let ty = crate::ccl::ccl_utils::chain_type(&elts, mint_kind.clone());
                    Expr::compose(elts).with_ty(ty)
                })
                .collect();
            vec![Expr::disjoint_join(arms).with_ty(ty)]
        },
    )
}

/// Variant beta: `variant_wrap(𝑐) ≫ variant_project(𝑐)  ⟹  id`, and a disjoint join drops an
/// arm that projects a tag other than the one it wraps, which holds no key: `variant_wrap(𝑐) ≫
/// variant_project(𝑑)`, or a constant `𝑣 ▷ variant_wrap(𝑐)` read at `variant_project(𝑑)`, with
/// `𝑐 ≠ 𝑑`. A join left with one arm is that arm.
fn try_variant_beta(expr: &mut Expr) -> bool {
    if let TypedExprNode::DisjointJoin(arms) = &expr.node {
        let empty: Vec<bool> = arms.iter().map(projects_another_tag).collect();
        if !empty.iter().any(|e| *e) || empty.iter().all(|e| *e) {
            return false;
        }
        let ty = expr.ty.clone();
        let TypedExprNode::DisjointJoin(arms) = take(expr).node else {
            unreachable!("matched as a disjoint join")
        };
        let mut kept: Vec<Expr> = arms
            .into_iter()
            .zip(empty)
            .filter_map(|(arm, empty)| (!empty).then_some(arm))
            .collect();
        *expr = if kept.len() == 1 {
            kept.pop().expect("one arm")
        } else {
            Expr::disjoint_join(kept).with_ty(ty)
        };
        return true;
    }
    let TypedExprNode::Compose(elts) = &mut expr.node else {
        return false;
    };
    let Some(i) = elts.windows(2).position(
        |w| matches!((wrapped_tag(&w[0]), projected_tag(&w[1])), (Some(c), Some(d)) if c == d),
    ) else {
        return false;
    };
    // The pair maps each value to itself, so the chain's recorded type stays, unless the pair
    // ended it and its projection is generalized ([`try_pairwise_at_the_end`]).
    let retype =
        i + 2 == elts.len() && matches!(&elts[i + 1].ty, Type::Poly(p) if p.is_generalized());
    elts.drain(i..i + 2);
    match elts.len() {
        0 => {
            let ty = expr.ty.clone();
            *expr = id().with_ty(ty);
        }
        1 => {
            let ty = expr.ty.clone();
            let TypedExprNode::Compose(mut elts) = take(expr).node else {
                unreachable!("matched as a chain")
            };
            *expr = elts.pop().expect("one element left");
            if !retype {
                expr.ty = ty;
            }
        }
        _ if retype => {
            let kind = crate::ccl::generalize::opened(&expr.ty)
                .fun_kind()
                .cloned()
                .unwrap_or(FunKind::Compute);
            let TypedExprNode::Compose(elts) = &expr.node else {
                unreachable!("matched as a chain")
            };
            expr.ty = crate::ccl::ccl_utils::chain_type(elts, kind);
        }
        _ => {}
    }
    true
}

/// Whether the chain `arm` holds no key: a step `variant_wrap(𝑐)`, or a constant
/// `(𝑣 ▷ variant_wrap(𝑐)) ▷ const`, followed by `variant_project(𝑑)` with `𝑐 ≠ 𝑑`.
fn projects_another_tag(arm: &Expr) -> bool {
    let TypedExprNode::Compose(elts) = &arm.node else {
        return false;
    };
    elts.windows(2).any(|w| {
        let wrapped = wrapped_tag(&w[0]).or_else(|| {
            as_const(&w[0]).and_then(|value| match &value.node {
                TypedExprNode::Apply { function, .. } => wrapped_tag(function),
                _ => None,
            })
        });
        matches!((wrapped, projected_tag(&w[1])), (Some(c), Some(d)) if c != d)
    })
}

/// The tag of a `variant_wrap(𝑐)` step.
fn wrapped_tag(e: &Expr) -> Option<&crate::ccl::FieldKey> {
    match &e.node {
        TypedExprNode::Builtin(Builtin::VariantWrap(tag)) => Some(tag),
        _ => None,
    }
}

/// The tag of a `variant_project(𝑐)` step.
fn projected_tag(e: &Expr) -> Option<&crate::ccl::FieldKey> {
    match &e.node {
        TypedExprNode::Builtin(Builtin::VariantProject(tag)) => Some(tag),
        _ => None,
    }
}

/// Uncurrying a collection-valued morphism lambda elimination built
/// (`src/ccl/design/optimization.md`, "`uncurry` of an eliminated nest"). At `𝑛 = 2`, at a pair
/// `(𝑎, 𝑏)`:
/// - `curry(𝑔) ▷ uncurry ⟹ 𝑔`;
/// - `(𝑠 ≫ curry(𝑔)) ▷ uncurry ⟹ (.0 ≫ 𝑠, .1) ▷ zip ≫ 𝑔`, both `𝑔(𝑠(𝑎), 𝑏)`;
/// - `(𝑠 ≫ ⟨𝑡 ▷ const, curry(𝑔)⟩ ≫ compose) ▷ uncurry ⟹ (.0 ≫ 𝑠, .1 ≫ 𝑡) ▷ zip ≫ 𝑔`, both
///   `𝑔(𝑠(𝑎), 𝑡(𝑏))`: a generator over a sum composed with its source;
/// - `(𝑠 ≫ 𝑐 ▷ const) ▷ uncurry ⟹ .1 ≫ 𝑐`, both `𝑐(𝑏)`: an inner collection reading nothing of
///   the outer element. Where `𝑠` holds every outer key, the pair's domain is the type's, so
///   dropping `𝑠` keeps it. Where `𝑠` drops some ([`narrows_keys`]), it stays as a gate:
///   `⟨.0 ≫ 𝑠, .1⟩ ≫ .1 ≫ 𝑐`.
///
/// At `𝑛 > 2` each law pairs the first two keys as it does at `𝑛 = 2` and leaves
/// `uncurry(𝑛 − 1)` of what remains, over that pair beside the other keys: `𝑔` becomes
/// `(⟨…⟩, .2, …, .(𝑛−1)) ▷ zip ≫ (𝑔 ▷ uncurry(𝑛 − 1))`, and the constant inner collection
/// `(.1, …, .(𝑛−1)) ▷ zip ≫ (𝑐 ▷ uncurry(𝑛 − 1))`.
fn try_uncurry_curried(expr: &mut Expr) -> bool {
    /// The steps `elts` as one morphism: none, the only step, or their chain.
    fn chain(elts: Vec<Expr>) -> Option<Expr> {
        match <[Expr; 1]>::try_from(elts) {
            Ok([only]) => Some(only),
            Err(elts) if elts.is_empty() => None,
            Err(elts) => {
                let ty = match (
                    elts.first().and_then(|e| e.ty.domain()),
                    elts.last().and_then(|e| e.ty.codomain()),
                ) {
                    (Some(d), Some(c)) => Type::fun(d, c),
                    _ => Type::Hole,
                };
                Some(chain_typed(elts, ty))
            }
        }
    }
    /// The chain's elements before the curried tail, whether the tail composes a collection
    /// in front of the curried morphism, as a count of the elements it spans.
    fn tail(elts: &[Expr]) -> Option<usize> {
        match elts {
            [.., last] if as_curry(last).is_some() => Some(1),
            [.., pair, compose]
                if is_builtin(compose, Builtin::Compose)
                    && as_zip(pair)
                        .is_some_and(|(t, g)| as_const(t).is_some() && as_curry(g).is_some()) =>
            {
                Some(2)
            }
            _ => None,
        }
    }
    let TypedExprNode::Apply { argument, function } = &expr.node else {
        return false;
    };
    let TypedExprNode::Builtin(Builtin::Uncurry(n)) = function.node else {
        return false;
    };
    let ty = expr.ty.clone();
    let Some(Type::Tuple(parts)) = ty.domain().map(|d| d.peel_refinements().clone()) else {
        return false;
    };
    if parts.len() != n {
        return false;
    }
    let Some(value) = ty.codomain() else {
        return false;
    };
    let keys = Type::Tuple(parts.clone());
    let proj = |i: usize| Expr::proj_index(i).with_ty(Type::fun(keys.clone(), parts[i].clone()));
    let kind = ty.fun_kind().cloned().unwrap_or(FunKind::Data(None));
    // `uncurry(𝑘)` of `𝑓`, keyed by `𝑓`'s own key beside `rest`; `𝑓` itself at `𝑘 = 1`.
    let flattened = |f: Expr, k: usize, rest: &[Type]| {
        if k == 1 {
            return f;
        }
        let first = f.ty.domain().unwrap_or(Type::Hole);
        let tuple = Type::Tuple(std::iter::once(first).chain(rest.iter().cloned()).collect());
        apply_primitive(f, Builtin::Uncurry(k), Type::data_fun(tuple, value.clone()))
    };
    let last = match &argument.node {
        TypedExprNode::Compose(elts) => elts.last(),
        _ => Some(argument.as_ref()),
    };
    // Dropping the outer collection drops the only term that enumerates the keys, so a tuple
    // with a component whose keys only a collection holds keeps the chain
    // ([`keys_only_in_the_data`]): planning enumerates those tuples through this very term.
    if !keys_only_in_the_data(expr)
        && let Some(c) = last.and_then(as_const)
    {
        let c = c.clone_preserving_ids();
        let read = if n == 2 {
            proj(1)
        } else {
            zip_of((1..n).map(proj).collect(), &kind)
        };
        let inner = flattened(c, n - 1, &parts[2..]);
        // The pair `⟨.0 ≫ 𝑠, read⟩` holds only the keys both arms hold, and product beta keeps
        // it because `𝑠` narrows.
        let reading = if narrows_keys(argument) {
            let TypedExprNode::Compose(elts) = &argument.node else {
                unreachable!("only a chain of steps before the constant narrows the keys")
            };
            let before_c = elts[..elts.len() - 1].iter();
            let s = chain(before_c.map(Expr::clone_preserving_ids).collect())
                .expect("a narrowing chain has a step before the constant");
            let s_codomain = s.ty.codomain().unwrap_or(Type::Hole);
            let gate = chain_typed(vec![proj(0), s], Type::fun(keys.clone(), s_codomain));
            let read_codomain = read.ty.codomain().unwrap_or(Type::Hole);
            let pair = zip_pair(gate, read, &kind);
            let pair_codomain = pair.ty.codomain().unwrap_or(Type::Hole);
            let second = Expr::proj_index(1).with_ty(Type::fun(pair_codomain, read_codomain));
            vec![pair, second]
        } else {
            vec![read]
        };
        *expr = Expr::compose(reading.into_iter().chain([inner]).collect()).with_ty(ty);
        return true;
    }
    let spans = match &argument.node {
        TypedExprNode::Compose(elts) => tail(elts),
        _ => as_curry(argument).map(|_| 1),
    };
    let Some(spans) = spans else {
        return false;
    };
    let TypedExpr {
        node: TypedExprNode::Apply { argument, .. },
        ..
    } = take(expr)
    else {
        unreachable!("matched an application above")
    };
    let mut elts = match argument.node {
        TypedExprNode::Compose(elts) => elts,
        node => vec![TypedExpr { node, ..*argument }],
    };
    let tail_elts = elts.split_off(elts.len() - spans);
    let (t, g) = if spans == 1 {
        let [curried] = <[Expr; 1]>::try_from(tail_elts).expect("one element");
        (None, into_argument(curried))
    } else {
        let [pair_elt, _compose] = <[Expr; 2]>::try_from(tail_elts).expect("two elements");
        let (t, curried) = into_zip(pair_elt);
        (Some(into_argument(t)), into_argument(curried))
    };
    let g = flattened(g, n - 1, &parts[2..]);
    if n == 2 && elts.is_empty() && t.is_none() {
        *expr = g.with_ty(ty);
        return true;
    }
    // In `p ≫ c`, a codomain of `c` that reads its input, as a `groupby` group's type reads its
    // key, reads the component `p` projects ([`chain_typed`]).
    let read = |p: Expr, through: Option<Expr>| match through {
        None => p,
        Some(c) => {
            let c_codomain = c.ty.codomain().unwrap_or(Type::Hole);
            chain_typed(vec![p, c], Type::fun(keys.clone(), c_codomain))
        }
    };
    let pairing = zip_pair(read(proj(0), chain(elts)), read(proj(1), t), &kind);
    let reshaped = if n == 2 {
        pairing
    } else {
        zip_of(
            std::iter::once(pairing).chain((2..n).map(proj)).collect(),
            &kind,
        )
    };
    *expr = Expr::compose(vec![reshaped, g]).with_ty(ty);
    true
}

/// Literal tuple projection: `(e₀, …, eₙ).i  ⟹  eᵢ`
///
/// Sister rule to product-beta: where product-beta reduces a *zip* of
/// morphisms followed by a projection, this reduces a *literal tuple value*
/// followed by a projection.  The rewrite is pure constant folding —
/// equationally sound anywhere the pattern appears.
///
/// In practice this fires on uncurried multi-arg UDF call sites: after
/// `inline_compute_lambdas` beta-reduces the outer user-parameter lambda,
/// references like `__arg_pair.0` are left as `Apply(Tuple([list, n]),
/// Proj(0))`.  Operator conversion's list-element path needs the projection
/// folded, so this rule must fire before `operator_conversion` runs.
///
/// Out-of-range indices are intentionally a no-op: a later pass will surface
/// the real error rather than silently dropping the access here.
fn try_literal_tuple_projection(expr: &mut Expr) -> bool {
    // Look-only check first; if it matches, take ownership and rewrite.
    let matches = matches!(
        &expr.node,
        TypedExprNode::Apply { argument, function }
            if matches!(&function.node, TypedExprNode::Proj(ProjKey::Index(i))
                if matches!(&argument.node, TypedExprNode::Tuple(elts) if *i < elts.len()))
    );
    if !matches {
        return false;
    }
    let TypedExpr {
        node: TypedExprNode::Apply { argument, function },
        ..
    } = take(expr)
    else {
        unreachable!()
    };
    let TypedExprNode::Proj(ProjKey::Index(i)) = function.node else {
        unreachable!()
    };
    let TypedExpr {
        node: TypedExprNode::Tuple(mut elts),
        ..
    } = *argument
    else {
        unreachable!()
    };
    *expr = elts.swap_remove(i);
    true
}

/// CCC universal property: `⟨.1, .0 ≫ curry(f)⟩ ≫ apply  ⟹  f`
fn try_ccc_universal(expr: &mut Expr) -> bool {
    try_pairwise_in_compose(
        expr,
        |left, right| {
            is_builtin(right, Builtin::Apply)
                && as_zip(left).is_some_and(|(l, r)| {
                    is_proj_idx(l, 1)
                        && as_compose(r)
                            .is_some_and(|(cl, cr)| is_proj_idx(cl, 0) && as_curry(cr).is_some())
                })
        },
        |left, _apply, _mint_kind| {
            let (_, r) = into_zip(left);
            let mut r_elts = into_compose(r);
            vec![into_argument(r_elts.pop().unwrap())]
        },
    )
}

/// Exponential beta: `⟨g, curry(h)⟩ ≫ apply  ⟹  ⟨id, g⟩ ≫ h`
fn try_exponential_beta(expr: &mut Expr) -> bool {
    try_pairwise_in_compose(
        expr,
        |left, right| {
            is_builtin(right, Builtin::Apply)
                && as_zip(left).is_some_and(|(_, r)| as_curry(r).is_some())
        },
        |left, _apply, mint_kind| {
            let (g, curry_h) = into_zip(left);
            let h = into_argument(curry_h);
            // Type id: A → A where A = domain(g).  Type zip(id, g): A → (A, B)
            // where g: A → B.  Both fall back to Hole if g has no concrete type.
            //
            // Both are minted, and both span `g`'s domain, so they take
            // `mint_kind` (see `try_pairwise_in_compose`). `id` is the unit of
            // composition and has no kind of its own to lend, and a bare `Compute`
            // here reaches the tuple type the zip built-in is applied at. The kind
            // the pair carries is declared rather than read off an operand:
            // `zip_pair_ty` takes it as an argument, and reads the domain off the
            // first, the binder off either, so a dependent `g`'s binder rides the pair:
            // product β reads it there to rebind the chain after the pair
            // (`product_beta_rebinding`).
            let id_ty =
                g.ty.domain()
                    .map(|a| Type::Fun {
                        binder: crate::ccl::FunBinder::None,
                        fun_kind: mint_kind.clone(),
                        domain: Box::new(a.clone()),
                        codomain: Box::new(a),
                        capabilities: crate::ccl::capabilities::Capabilities::none(),
                    })
                    .unwrap_or(Type::Hole);
            let id_node = id().with_ty(id_ty);
            let pair = stating_domain_of(zip_pair(id_node, g, mint_kind), &h);
            vec![pair, h]
        },
    )
}

/// `pair`, the `⟨id, 𝑔⟩` exponential beta builds to feed `h`, with the refinements of `h`'s
/// domain stated on the pairs it gives.
///
/// Lambda elimination restates a filter on a curried lambda's inner binder on the pair its
/// uncurried body takes (`lambda_elim`'s nested-lambda rule), and `h` reads its pair at that
/// type. `⟨𝑔, curry(h)⟩ ≫ apply` applies `h` to `(𝑥, 𝑔(𝑥))` at each `𝑥`, so every pair the
/// zip gives satisfies `h`'s domain: the refinement is a fact about the pair, and the zip
/// states it, as a producer supplies the refinement its consumer's domain demands.
fn stating_domain_of(mut pair: Expr, h: &Expr) -> Expr {
    let refinements = match h.ty.peel_refinements() {
        Type::Fun { domain, .. } => domain.refinements().to_vec(),
        _ => Vec::new(),
    };
    if refinements.is_empty() {
        return pair;
    }
    let Type::Fun { codomain, .. } = &mut pair.ty else {
        return pair;
    };
    let mut set = crate::ccl::ty::RefinementSet::new();
    set.extend(refinements);
    let bare = std::mem::replace(&mut **codomain, Type::Hole);
    **codomain = Type::refined(bare, set);
    let TypedExprNode::Apply { argument, function } = &mut pair.node else {
        unreachable!("`zip_pair` builds `(𝑓, 𝑔) ▷ zip`")
    };
    function.ty = Type::compute_fun_or_hole(&argument.ty, &pair.ty);
    pair
}

/// Partial lookup: `⟨const(𝑐), 𝑔⟩ ≫ lookup?  ⟹  𝑔 ≫ (𝑐 ▷ curry(lookup?))`
///
/// `lookup?` takes a `(collection, key)` pair, so a lookup whose collection does not vary
/// has no term for "look a key up in `𝑐`" until the pair is broken apart again. `curry` is
/// that term, and supplying `𝑐` to it is the partial application op-conversion compiles to a
/// collection read once with every key answered against it. Without this the collection would
/// have to be replicated into every row, which a streamed collection cannot be: broadcasting
/// copies one present value, and a collection is a tile.
///
/// Stated on `lookup?` rather than on any tupled morphism. The rewrite is only an improvement
/// where the partial application has a compiled meaning, and `curry` of an arbitrary morphism
/// does not — `⟨const(2), 𝑔⟩ ≫ add` would become a function value nothing consumes.
fn try_partial_lookup(expr: &mut Expr) -> bool {
    try_pairwise_in_compose(
        expr,
        |left, right| {
            is_builtin(right, Builtin::LookupChecked)
                && as_zip(left).is_some_and(|(l, _)| as_const(l).is_some())
        },
        |left, mut lookup, mint_kind| {
            let (const_c, keys) = into_zip(left);
            let c = into_argument(const_c);
            let option_ty = lookup.ty.codomain().unwrap_or(Type::Hole);
            let key_ty = keys.ty.codomain().unwrap_or(Type::Hole);
            let at_key = if let Type::Fun {
                binder, codomain, ..
            } = c.ty.peel_refinements()
                && crate::ccl::subst::is_dependent(c.ty.peel_refinements())
                && let Type::Nominal(option, _) = option_ty.peel_refinements()
            {
                // Each result type reads the key supplied to that function. The original
                // application reads its key in the caller's scope.
                let result = |key: &Expr| {
                    Type::option_of(
                        option,
                        crate::ccl::subst::discharge_at_binder(binder, key, codomain),
                    )
                };
                let pair = Name::fresh("__lookup_pair");
                let pair_ty = Type::Tuple(vec![c.ty.clone(), key_ty.clone()]);
                let pair_key =
                    TypedExpr::projection_of(&Expr::var(pair.clone()).with_ty(pair_ty.clone()), 1);
                lookup.ty = Type::fun_over(pair, pair_ty, result(&pair_key), FunKind::Compute);
                let key = Name::fresh("__lookup_key");
                let key_read = Expr::var(key.clone()).with_ty(key_ty.clone());
                Type::fun_over(key, key_ty, result(&key_read), mint_kind.clone())
            } else {
                Type::Fun {
                    binder: crate::ccl::FunBinder::None,
                    fun_kind: mint_kind.clone(),
                    domain: Box::new(key_ty),
                    codomain: Box::new(option_ty),
                    capabilities: crate::ccl::capabilities::Capabilities::none(),
                }
            };
            // `curry(lookup?) : ((𝐶, 𝐾) ⇒ Option(𝑉)) ⇒ (𝐶 ⇒ (𝐾 ⇒ Option(𝑉)))`, applied at
            // the collection to leave the morphism the keys compose into.
            let curry_ty = Type::fun(c.ty.clone(), at_key.clone());
            let lookup_ty = lookup.ty.clone();
            let curry_of_lookup = Expr::apply(
                lookup,
                Expr::builtin(Builtin::Curry).with_ty(Type::fun(lookup_ty, curry_ty.clone())),
            )
            .with_ty(curry_ty);
            let partial = Expr::apply(c, curry_of_lookup).with_ty(at_key);
            vec![keys, partial]
        },
    )
}

/// A-normalization's morphism binding: `let x = 𝑚 in 𝑏  ⟹  𝑏[x := 𝑚]`, where `x` is an
/// A-normalization temp ([`Name::is_anf_temp`]) or a request channel ([`Name::is_request`]),
/// `𝑚` is function-typed, and `x` occurs once in `𝑏`.
///
/// Point-free CCL has no compiled form for a binding whose value is a morphism.
/// Op-conversion compiles a binding with the input available where the `let` sits
/// ([`crate::interpreter::operator_conversion`]'s `Let` arm), and a morphism takes its
/// input where it is used: a bare `.0` bound by a `let` reaches op-conversion's `Proj`
/// arm with no input and is rejected there. Planning does not repair it either. Its
/// iteration-site walk reads chain heads (`src/ccl/planning/iterate.rs`), so a binder
/// hides the head from the recognizers that rewrite a site, and a join whose operand is
/// bound reaches op-conversion unmaterialized. Substituting the morphism into its use
/// site restores the chain both passes read.
///
/// A-normalization (`crate::ccl::anf`) names every compound operand, including one that
/// [`crate::ccl::lambda_elim`] later turns into a morphism: `let x = __iter_record.0 in x
/// ▷ users` becomes `let x = .0 in x ≫ users`. A request channel is bound by staging
/// (`crate::ccl::transact_phase`) so that the feeds of a block's loop reach the drive of the
/// block's store, and the drive is its one read. The binder kind scopes the rule to those
/// two cases. A source binding (`let s = source(…)`) and a recurrence carrier (`let __hist
/// = Transact{…}`) are recognized by their binding, and substituting either one away
/// strands the consumer that recognizes it.
///
/// **One occurrence** makes the rewrite a move rather than a copy, so it duplicates
/// nothing and drops nothing, and the moved definition keeps its node ids
/// ([`crate::ccl::Ids::Kept`]) — which is what makes it safe on a subtree holding an
/// `iterate` ([`is_iteration`]).
///
/// **Either function kind.** A collection is a data function, and a collection standing
/// in a value former is substituted in here: planning reads a record component's chain
/// head structurally (`src/ccl/planning/iterate.rs`), so a component left as a binder
/// reaches op-conversion as a bare list literal with no `iterate` before it. This is the
/// pass that undoes the value-former exception [`crate::ccl::inline`]'s
/// `stands_in_a_value_former` maintains, after `diff` has read the pairing that exception
/// serves.
///
/// This is the third copy of "an `AnfTemp` read once, substituted away", alongside
/// [`crate::ccl::inline`]'s read-once arm and its `flatten_anf_bindings`. The three
/// differ in side conditions and in the phase they run at, and collapsing them into one
/// rule is unresolved.
fn try_let_morphism_inline(expr: &mut Expr) -> bool {
    let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = &expr.node
    else {
        return false;
    };
    if !(binding.name.is_anf_temp() || binding.name.is_request())
        || !matches!(bound_expr.ty, Type::Fun { .. })
        || count_free(&binding.name, body) != 1
    {
        return false;
    }
    let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = take(expr).node
    else {
        unreachable!("matched above");
    };
    // A move keeps the definition's node ids, its `iterate` sources' among them. The definition
    // stands where its read stood, so every node around the read keeps its type: a chain the read
    // heads keeps the type stated for it, which a rebuild from its elements' types would lose
    // where a morphism after the read still names the parameter that elimination removed.
    let mut body = *body;
    let mut definition = Some(*bound_expr);
    move_into_term_read(&mut body, &binding.name, &mut definition);
    *expr = match definition {
        None => body,
        // The one read is in a type slot.
        Some(definition) => crate::ccl::subst::Subst::discharge_env_in_place(
            body,
            &std::collections::HashMap::from([(binding.name, definition)]),
            crate::ccl::Ids::Kept,
        ),
    };
    true
}

/// `e` with its read of `name` in a term replaced by `definition`, which is taken. `definition`
/// is left where no term in `e` reads `name`.
fn move_into_term_read(e: &mut Expr, name: &Name, definition: &mut Option<Expr>) {
    if definition.is_none() {
        return;
    }
    if matches!(&e.node, TypedExprNode::Var(n) if n == name) {
        *e = definition.take().expect("checked above");
        return;
    }
    e.walk_children_mut(|c| move_into_term_read(c, name, definition));
}

/// Unread binding: `let x = e in b  ⟹  b` when `b` reads `x` nowhere, in a term or in a type
/// slot ([`count_free`]), so the rewritten term has the type the binding had.
///
/// Every CCL node denotes a pure value (`src/ccl/CLAUDE.md`), so a definition nothing reads
/// contributes nothing to the program's value. Operator conversion compiles a `let`'s definition
/// whether or not its body reads it (`src/ccl/design/optimization.md`, "`Let` nodes compile to a
/// shared binding, not `Apply(Lambda)`"), so an unread one left in place is an operator that
/// reads its inputs for no output. `channelize` leaves one behind where it copies a binding into
/// the contributions that read it.
///
/// Two bindings stay unread:
///
/// * One a consumer recognizes by the binding ([`recognized_by_its_binding`]). A store's guard
///   `let __prev = ⟨guard⟩` makes its group a recurrence even where the writer's decision reads
///   no earlier value, as a constant overwrite's does.
/// * One whose value holds a recurrence. A store nothing reads still declares its variables to a
///   reload (`src/ccl/design/program-evolution.md`, "Six refusals"), which is also why no rule
///   drops an unread `letrec`.
fn try_unread_binding(expr: &mut Expr) -> bool {
    let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = &expr.node
    else {
        return false;
    };
    if count_free(&binding.name, body) != 0
        || recognized_by_its_binding(bound_expr)
        || holds_recurrence(bound_expr)
    {
        return false;
    }
    let TypedExprNode::Let { body, .. } = take(expr).node else {
        unreachable!("matched as a `let` above")
    };
    *expr = *body;
    true
}

/// Const-apply: `⟨f, const(g)⟩ ≫ apply  ⟹  f ≫ g`
fn try_const_apply(expr: &mut Expr) -> bool {
    try_pairwise_in_compose(
        expr,
        |left, right| {
            is_builtin(right, Builtin::Apply)
                && as_zip(left).is_some_and(|(_, r)| as_const(r).is_some())
        },
        |left, _apply, _mint_kind| {
            let (f, const_g) = into_zip(left);
            vec![f, into_argument(const_g)]
        },
    )
}

/// `⟨𝑥, 𝑓⟩ ≫ apply`, typed: `𝑓`'s value is a function, and the chain is its codomain.
fn applied(x: Expr, f: Expr, kind: &FunKind) -> Expr {
    let result =
        f.ty.codomain()
            .and_then(|value| value.peel_refinements().codomain())
            .unwrap_or(Type::Hole);
    let pair = zip_pair(x, f, kind);
    let apply_ty = match pair.ty.codomain() {
        Some(arguments) => Type::compute_fun_or_hole(&arguments, &result),
        None => Type::Hole,
    };
    let elts = vec![pair, Expr::builtin(Builtin::Apply).with_ty(apply_ty)];
    let ty = crate::ccl::ccl_utils::chain_type(&elts, kind.clone());
    Expr::compose(elts).with_ty(ty)
}

/// `(𝐹, 𝐺)` if `m` is `⟨𝐹, 𝐺⟩ ≫ 𝑏` for the builtin `𝑏` taking a pair of functions to one.
fn as_paired_functions(m: &Expr, b: Builtin) -> Option<(&Expr, &Expr)> {
    as_compose(m).and_then(|(pair, combine)| as_zip(pair).filter(|_| is_builtin(combine, b)))
}

/// Apply of a composed function: `⟨𝑥, ⟨𝐹, 𝐺⟩ ≫ compose⟩ ≫ apply  ⟹  ⟨⟨𝑥, 𝐹⟩ ≫ apply, 𝐺⟩ ≫ apply`
///
/// With [`try_apply_zip`], [`try_apply_constant_valued`] and [`try_const_apply`], these are
/// the exponential's β-laws for the combinators lambda elimination writes where an
/// application's function reads the parameter. Together they return such an application to
/// first order wherever its source was first order.
fn try_apply_compose(expr: &mut Expr) -> bool {
    try_pairwise_in_compose(
        expr,
        |left, right| {
            is_builtin(right, Builtin::Apply)
                && as_zip(left)
                    .is_some_and(|(_, m)| as_paired_functions(m, Builtin::Compose).is_some())
        },
        |left, _apply, mint_kind| {
            let (x, m) = take_zip(left);
            let (f, g) = take_zip(take_compose_head(m));
            vec![applied(applied(x, f, mint_kind), g, mint_kind)]
        },
    )
}

/// Apply of a paired function: `⟨𝑥, ⟨𝐹, 𝐺⟩ ≫ zip⟩ ≫ apply  ⟹  ⟨⟨𝑥, 𝐹⟩ ≫ apply, ⟨𝑥, 𝐺⟩ ≫ apply⟩`
fn try_apply_zip(expr: &mut Expr) -> bool {
    try_pairwise_in_compose(
        expr,
        |left, right| {
            is_builtin(right, Builtin::Apply)
                && as_zip(left).is_some_and(|(_, m)| as_paired_functions(m, Builtin::Zip).is_some())
        },
        |left, _apply, mint_kind| {
            let (x, m) = take_zip(left);
            let (f, g) = take_zip(take_compose_head(m));
            // Both legs read `𝑥`, so the second takes a copy of its own.
            let x_again = x.duplicate();
            vec![zip_pair(
                applied(x, f, mint_kind),
                applied(x_again, g, mint_kind),
                mint_kind,
            )]
        },
    )
}

/// Apply of a constant-valued function: `⟨𝑥, ℎ ≫ const⟩ ≫ apply  ⟹  ℎ`
///
/// `ℎ ≫ const` sends each input to the function constantly `ℎ`'s value there, so applying it
/// to anything gives that value. The rule drops `𝑥`, so it does not fire where `𝑥` drops keys
/// ([`narrows_keys`]): the pair holds only the keys `𝑥` holds.
fn try_apply_constant_valued(expr: &mut Expr) -> bool {
    try_pairwise_in_compose(
        expr,
        |left, right| {
            is_builtin(right, Builtin::Apply)
                && as_zip(left).is_some_and(|(x, _)| !narrows_keys(x))
                && as_zip(left).is_some_and(|(_, m)| {
                    matches!(&m.node, TypedExprNode::Compose(elts)
                        if elts.len() >= 2 && elts.last().is_some_and(|c| is_builtin(c, Builtin::Const)))
                })
        },
        |left, _apply, _mint_kind| {
            let (_, m) = take_zip(left);
            let TypedExprNode::Compose(mut elts) = m.node else {
                unreachable!("matched a compose")
            };
            elts.pop();
            elts
        },
    )
}

/// `(𝑓, 𝑔)` out of `⟨𝑓, 𝑔⟩`, which the caller matched with [`as_zip`].
fn take_zip(pair: Expr) -> (Expr, Expr) {
    let TypedExprNode::Apply { argument, .. } = pair.node else {
        unreachable!("matched a zip")
    };
    let TypedExprNode::Tuple(mut elts) = argument.node else {
        unreachable!("matched a zip")
    };
    let g = elts.pop().expect("a zip pairs two");
    let f = elts.pop().expect("a zip pairs two");
    (f, g)
}

/// The head of a two-element compose, which the caller matched with [`as_compose`].
fn take_compose_head(m: Expr) -> Expr {
    let TypedExprNode::Compose(mut elts) = m.node else {
        unreachable!("matched a compose")
    };
    elts.swap_remove(0)
}

/// Product eta: `⟨f ≫ .0, f ≫ .1⟩  ⟹  f`
///
/// Works for n-ary compose arms: matches when both arms end in `.0`/`.1`
/// respectively and share the same prefix (which becomes `f`).
/// Collapses a singleton prefix to a bare expression.
///
/// Analogous to the function-type eta rule `λ x → f x  ⟹  f`.
///
/// Only sound when `f`'s codomain is a 2-tuple: `⟨.0, .1⟩` is the identity on a
/// pair, but on a wider tuple it is a lossy projection that drops components
/// `≥ 2`. The guard consults `lp.ty.domain()` (the tuple being projected from,
/// i.e. the prefix's codomain) and bails out for non-pair codomains.
fn try_product_eta(expr: &mut Expr) -> bool {
    let matched = as_zip(expr).is_some_and(|(left, right)| {
        compose_split_last(left).is_some_and(|(lpfx, lp)| {
            is_proj_idx(lp, 0)
                && compose_split_last(right)
                    .is_some_and(|(rpfx, rp)| is_proj_idx(rp, 1) && lpfx == rpfx)
                && matches!(lp.ty.domain(), Some(Type::Tuple(ts)) if ts.len() == 2)
        })
    });
    if matched {
        let ty = expr.ty.clone();
        let (left_compose, _) = into_zip(take(expr));
        let mut compose_elts = into_compose(left_compose);
        let _proj = compose_elts.pop().unwrap();
        let f = if compose_elts.len() == 1 {
            compose_elts.pop().unwrap()
        } else {
            Expr::compose(compose_elts)
        };
        *expr = f.with_ty(ty);
        return true;
    }
    false
}

// ---------------------------------------------------------------------------
// Zip distribute rule
// ---------------------------------------------------------------------------

/// Zip distribute: `⟨f0, f1⟩ ≫ ⟨g, h⟩  ⟹  ⟨⟨f0, f1⟩ ≫ g, ⟨f0, f1⟩ ≫ h⟩`, for zips of any
/// arity on either side.
///
/// Distributes a zip composition across another zip, but only when the left side
/// is itself a zip and the right-side arms will simplify nicely after the composition.
/// This latter property is called "simplifying" here and is defined in the nested `is_simplifying` helper.
///
/// After this rule is applied, product_beta will be able to perform further simplification.
///
/// Operates pairwise in an n-ary compose; trailing elements are preserved.
fn try_zip_distribute_compose(expr: &mut Expr) -> bool {
    // Returns true if every arm is simplifying, but not every arm is id.
    fn is_simplifying_zip(expr: &Expr) -> bool {
        as_zip_arms(expr)
            .is_some_and(|arms| arms.iter().all(is_simplifying) && !arms.iter().all(is_id))
    }

    /// Returns true if the arm is simplifying: id, projection, lifted const, or a zip with simplifying arms.
    fn is_simplifying(expr: &Expr) -> bool {
        if is_id(expr) {
            return true;
        }
        if let TypedExprNode::Proj(ProjKey::Index(_)) = &expr.node {
            return true;
        }
        // Lifted constant: <expr> ▷ const
        if let TypedExprNode::Apply {
            function,
            argument: _,
        } = &expr.node
            && is_builtin(function, Builtin::Const)
        {
            return true;
        }
        // Zip where both arms are simplifying
        if is_simplifying_zip(expr) {
            return true;
        }
        // Compose starting with projection (original behavior)
        if let TypedExprNode::Compose(elts) = &expr.node
            && let Some(first) = elts.first()
            && is_simplifying(first)
        {
            return true;
        }
        false
    }

    try_pairwise_in_compose(
        expr,
        |left, right| {
            // Match: left is a zip, right is a zip with simplifying arms
            // But don't match if both arms are just id (which would create unnecessary complexity)
            as_zip_arms(left).is_some() && is_simplifying_zip(right)
        },
        |left, right, mint_kind| {
            // Each distributed arm is the chain `left ≫ arm`, typed by the rule for chains
            // ([`crate::ccl::ccl_utils::chain_type`]) at the kind a minted morphism takes (see
            // `try_pairwise_in_compose`).
            let arm_chain = |left: Expr, arm: Expr| {
                let elts = vec![left, arm];
                let ty = match (&elts[0].ty, &elts[1].ty) {
                    (Type::Fun { .. }, Type::Fun { .. }) => {
                        crate::ccl::ccl_utils::chain_type(&elts, mint_kind.clone())
                    }
                    _ => Type::Hole,
                };
                Expr::compose(elts).with_ty(ty)
            };
            // Distribution places `left` on every leg of the zip.
            let arms = into_zip_arms(right)
                .into_iter()
                .map(|arm| arm_chain(left.duplicate(), arm))
                .collect();
            vec![zip_of(arms, mint_kind)]
        },
    )
}

/// Exponential eta: `curry(⟨.1, .0 ≫ 𝑓⟩ ≫ apply ≫ 𝑔)  ⟹  𝑓 ≫ map(𝑔)`
///
/// The inner compose must begin with `⟨.1, .0 ≫ 𝑓⟩` then `apply`; any element
/// before the zip disqualifies the rule. 𝑓 is the whole rest of the arm, which may be a
/// chain: a row read through `unbox` is `.0 ≫ unbox`, one projected from a nested pair
/// `.0 ≫ .0 ≫ unbox`. Both morphisms are optional — a bare
/// `.0` arm is `𝑓 = id`, an empty suffix is `𝑔 = id` — so the rule also covers
/// the degenerate forms `curry(⟨.1, .0 ≫ 𝑓⟩ ≫ apply) ⟹ 𝑓` and
/// `curry(⟨.1, .0⟩ ≫ apply) ⟹ id`. Where the curried collection is narrower than the
/// argument, the last form is `map(id)` instead.
///
/// 𝑔 leaves the curry as `map(𝑔)`, the internal hom's action on 𝑔
/// (`map(𝑔)(k) = k ≫ 𝑔`), post-composed onto the curried function's result. The
/// suffix and the curry go in one rewrite, which is what makes the rule safe: the
/// standalone split `curry(𝑓 ≫ 𝑔) ⟹ curry(𝑓) ≫ map(𝑔)` is omitted from the rule
/// set (see [`apply_simplification_rules`]) because a residual `curry` in a zip arm
/// is what [`try_exponential_beta`] matches on, and here no curry survives.
///
/// A projecting inner comprehension over a group (`sum([s.amount for s in g])`)
/// reaches operator conversion only through this rule: λ-elimination closes the
/// inner lambda over both binders and re-splits it with `curry`, for which
/// operator conversion has no arm.
fn try_exponential_eta(expr: &mut Expr) -> bool {
    let matched = as_curry(expr).is_some_and(|uncurried| {
        let TypedExprNode::Compose(elts) = &uncurried.node else {
            return false;
        };
        let [zip, ap, ..] = elts.as_slice() else {
            return false;
        };
        is_builtin(ap, Builtin::Apply)
            && as_zip(zip)
                .is_some_and(|(proj1, proj0f)| is_proj_idx(proj1, 1) && is_eta_apply_arm(proj0f))
    });
    if matched {
        let curry_ty = expr.ty.clone();
        // Kept to restore where `map`'s type has no spelling ([`restate_behind`]).
        let original = expr.clone_preserving_ids();
        let mut inner_elts = into_compose(into_argument(take(expr)));
        // `𝑔`: everything the curried function's result flows through.
        let mut suffix = inner_elts.split_off(2);
        let _apply = inner_elts.pop().unwrap();
        let (_, proj0f) = into_zip(inner_elts.pop().unwrap());
        // `𝑓`: the `.0` arm with its projection dropped, absent for a bare `.0`.
        let f = match proj0f.node {
            TypedExprNode::Compose(mut compose_elts) => {
                compose_elts.remove(0);
                Some(collapse_compose(compose_elts))
            }
            _ => None,
        };
        // **A curry whose collection is narrower than its argument keeps a node to say so.**
        // A filtered inner comprehension over the outer binder moves the filter onto the
        // pair's `.1` binder (`lambda_elim`, the cast-wrapped lambda), so the curried
        // collection is the argument restricted to `{𝐷 | 𝑝}` and only `curry_ty` records it.
        // With 𝑓 and the suffix both absent the rewrite would leave `id`, which
        // `try_compose_identity` removes, and the filter would be gone. `map(id)` carries the
        // narrowing, and planning materializes it as a per-group filter
        // (`planning/per_group_filter.rs`).
        //
        // The test is the one `id` itself would fail: with 𝑓 and the suffix absent the curry
        // is `𝐴 ⇒ 𝐵`, and `id` types only where `𝐴` is `𝐵`.
        // **With 𝑓 present the same holds behind 𝑓**: `𝑓 ≫ map(id)`, where `map`'s type is the
        // curry's result read over the chain's head position, which 𝑓's binder names
        // ([`restate_behind`]). A narrowing reading the argument only through `𝑥 ▷ 𝑓` is a
        // per-group filter on `map`'s input; one reading it otherwise has no spelling there,
        // and the rule leaves the curry ([`Restated::Unspellable`]).
        let mut f = f;
        let behind = match f.as_mut().map(|f| restate_behind(f, &curry_ty)) {
            Some(Restated::Unspellable) => {
                *expr = original;
                return false;
            }
            Some(Restated::As(map_ty, narrowed)) => Some((map_ty, narrowed)),
            Some(Restated::Unnamed) | None => None,
        };
        let narrowed = match (&f, &behind) {
            (None, _) => curry_ty.domain() != curry_ty.codomain(),
            (Some(_), Some((_, narrowed))) => *narrowed,
            (Some(_), None) => false,
        };
        if suffix.is_empty() && narrowed {
            let Some(elem) = curry_ty.codomain().and_then(|c| c.codomain()) else {
                unreachable!("a curry's result is a collection, got {curry_ty}")
            };
            suffix.push(id().with_ty(Type::fun(elem.clone(), elem)));
        }
        // With 𝑓 absent the `.0` arm hands `apply` the curry's argument unchanged,
        // so `map(𝑔)` is the whole replacement and carries the curry's type as it
        // stands — rebuilding it would drop the Pi binder a dependent refinement
        // needs and mint the kind bare. With 𝑓 present the map node is a minted
        // element behind 𝑓, spanning 𝑓's codomain at 𝑓's kind, and the curry's type
        // rides the compose that replaces the node.
        let mapped = (!suffix.is_empty()).then(|| {
            let map_ty = match (&f, behind) {
                (None, _) => curry_ty.clone(),
                (Some(_), Some((map_ty, _))) => map_ty,
                // `map` receives 𝑓's output, read by 𝑓's binder where it depends on 𝑓's input.
                (Some(f), None) => match (f.ty.codomain(), curry_ty.codomain()) {
                    (Some(domain), Some(codomain)) => {
                        let domain = crate::ccl::subst::open_codomain(&f.ty, &domain);
                        Type::fun_like_or_hole(&mut Closed::default(), &f.ty, &domain, &codomain)
                    }
                    _ => Type::Hole,
                },
            };
            apply_primitive(collapse_compose(suffix), Builtin::Map, map_ty)
        });
        *expr = match (f, mapped) {
            (Some(f), Some(mapped)) => Expr::compose(vec![f, mapped]).with_ty(curry_ty),
            (Some(f), None) => f,
            (None, Some(mapped)) => mapped,
            (None, None) => id().with_ty(curry_ty),
        };
        return true;
    }
    false
}

/// What [`restate_behind`] makes of `map`'s type behind 𝑓.
enum Restated {
    /// `map`'s type, and whether its result is narrower than its input.
    As(Type, bool),
    /// The curry names no binder, so its result reads no input.
    Unnamed,
    /// The curry's result reads its input other than through `𝑥 ▷ 𝑓` or what `𝑥 ▷ 𝑓`'s type
    /// determines, which `map` does not receive, so `map` has no type: the rule leaves the
    /// curry, whose own binder states it.
    Unspellable,
}

/// `map`'s type behind 𝑓 in `𝑓 ≫ map(𝑔)`, the replacement for the curry typed `curry_ty`, and
/// whether its result is narrower than its input.
///
/// `curry_ty` is `(𝑥 : 𝐴) ⇒ 𝑅`, where 𝑅 reads 𝑥. 𝑓 takes 𝑥's name as its binder, since its input
/// is the curry's, so 𝑓's output 𝑂 and 𝑅 spell that input alike; `map : (𝑐 : 𝑂) ⇒ 𝑅` reads `𝑥 ▷ 𝑓`
/// as its own binder 𝑐. A read of 𝑥 left in either is generalized after lambda elimination
/// (`src/ccl/design/type-parameters.md`, "Generalized types").
fn restate_behind(f: &mut Expr, curry_ty: &Type) -> Restated {
    let Type::Fun {
        binder: crate::ccl::FunBinder::Whole(x),
        codomain,
        ..
    } = curry_ty.peel_refinements()
    else {
        return Restated::Unnamed;
    };
    let result = crate::ccl::subst::open_codomain(curry_ty, codomain);
    // 𝑓's codomain reads its binder by index, so renaming the slot is an α-conversion.
    let Type::Fun {
        binder, fun_kind, ..
    } = &mut f.ty
    else {
        return Restated::Unnamed;
    };
    let previous = std::mem::replace(binder, crate::ccl::FunBinder::Whole(x.clone()));
    let fun_kind = fun_kind.clone();
    let Some(f_codomain) = f.ty.codomain() else {
        return Restated::Unnamed;
    };
    let input = crate::ccl::subst::open_codomain(&f.ty, &f_codomain);
    let narrowed = result.domain() != input.domain();
    let c = Name::fresh("__curried");
    // `map` receives `𝑥 ▷ 𝑓`, so its result reads that value through its own binder: a read
    // of `𝑥 ▷ 𝑓` in 𝑅 is `c` (`src/ccl/design/ir.md`, "Every stored type is well-scoped").
    let _g = crate::ccl::provenance::enter(
        f.node_id(),
        "simplify.restate_mapped_input",
        crate::ccl::provenance::Nature::Machinery,
    );
    //
    // Matched as written, not by normal form: normal form reads `𝑥 ▷ unbox` as `𝑥`, and a
    // witness projection `σ₁(𝑥)` names 𝑥's domain, which `c` does not have.
    let Some(f_domain) = f.ty.domain() else {
        return Restated::Unnamed;
    };
    let read = Expr::apply(Expr::var(x).with_ty(f_domain), f.clone_preserving_ids())
        .with_ty(input.clone());
    let binder = Expr::var(&c).with_ty(input.clone());
    fn restate(term: &mut Expr, read: &Expr, binder: &Expr) -> bool {
        if crate::ccl::eq_term_modulo_ty_slots(term, read) {
            *term = binder.duplicate();
            return true;
        }
        let mut changed = false;
        term.walk_children_mut(|child| changed |= restate(child, read, binder));
        changed
    }
    let mut result = result;
    let memo = PredMemo::default();
    walk_held_terms_mut(&mut result, &memo, &(), &mut |term, _| {
        restate(term, &read, &binder)
    });
    let map_ty = Type::pi_kinded(c, input, result, fun_kind);
    // A read of 𝑥 left in `map`'s type is one `map`'s input does not carry unless its type
    // determines it, as a collection's domain that `map` keeps does
    // (`crate::ccl::generalize::generalizes`).
    if !crate::ccl::generalize::generalizes(&map_ty, &|n| n == x) {
        if let Type::Fun { binder, .. } = &mut f.ty {
            *binder = previous;
        }
        return Restated::Unspellable;
    }
    Restated::As(map_ty, narrowed)
}

/// Flatten a [`TypedExprNode::Compose`] whose elements contain nested
/// `Compose` nodes, expanding them into a single flat list.
///
/// One of [`apply_simplification_rules`]' always-safe rules, which [`simplify_once`] applies to
/// each node after simplifying its children. Other rules build new `Compose` nodes via
/// [`Expr::compose`]; if any of their elements were already `Compose` nodes, the result is a
/// nested `Compose` that this function normalizes. A morphism's type names no binder of another
/// (`src/ccl/design/ir.md`, "Every stored type is well-scoped"), so splicing a chain in changes no
/// type.
fn try_flatten_compose(expr: &mut Expr) -> bool {
    let TypedExprNode::Compose(elts) = &expr.node else {
        return false;
    };
    if !elts
        .iter()
        .any(|e| matches!(&e.node, TypedExprNode::Compose(_)))
    {
        return false;
    }
    let TypedExpr {
        node: TypedExprNode::Compose(elts),
        ty,
        user_annotation,
        ..
    } = take(expr)
    else {
        unreachable!()
    };
    let mut flat: Vec<Expr> = Vec::new();
    for mut arm in elts {
        try_flatten_compose(&mut arm);
        match arm.node {
            TypedExprNode::Compose(inner) => flat.extend(inner),
            _ => flat.push(arm),
        }
    }
    *expr = Expr::compose(flat);
    expr.ty = ty;
    expr.user_annotation = user_annotation;
    true
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::Occurrence;
    use crate::ccl::ccl_utils::{
        apply_primitive, make_iterate, make_restrict, trivially_true_predicate,
    };
    use crate::ccl::lambda_elim::{curry_at, zip_pair};
    use crate::ccl::{BaseType, Expr, FieldKey, Lit, Name};

    fn var(s: &str) -> Expr {
        Expr::var(s)
    }

    fn id() -> Expr {
        Expr::builtin(Builtin::Id)
    }

    fn typed_const(c: Expr, param_ty: Type) -> Expr {
        let result_ty = fun_ty(param_ty.clone(), c.ty.clone());
        let const_var_ty = fun_ty(c.ty.clone(), result_ty.clone());
        Expr::apply(c, Expr::builtin(Builtin::Const).with_ty(const_var_ty)).with_ty(result_ty)
    }

    fn int_ty() -> Type {
        Type::Base(BaseType::Int)
    }

    fn fun_ty(a: Type, b: Type) -> Type {
        Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: FunKind::Compute,
            domain: Box::new(a),
            codomain: Box::new(b),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        }
    }

    fn typed_compose(elts: Vec<Expr>) -> Expr {
        let mut fun_tys = Vec::new();
        for e in &elts {
            if let Type::Fun {
                domain: d,
                codomain: c,
                ..
            } = &e.ty
            {
                fun_tys.push(((*d).clone(), (*c).clone()));
            } else {
                panic!("compose element not a function: {e:?}");
            }
        }
        let ty = Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: FunKind::Compute,
            domain: fun_tys.first().unwrap().0.clone(),
            codomain: fun_tys.last().unwrap().1.clone(),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        Expr::compose(elts).with_ty(ty)
    }

    fn typed_compose2(f: Expr, g: Expr) -> Expr {
        typed_compose(vec![f, g])
    }

    fn var_of(name: &Name, ty: Type) -> Expr {
        Expr::new(TypedExprNode::Var(name.clone())).with_ty(ty)
    }

    /// An ANF temp naming a morphism is substituted into its one use, restoring the
    /// chain op-conversion and planning both read.
    #[test]
    fn simplify_inlines_an_anf_bound_morphism() {
        let pair = Type::Tuple(vec![int_ty(), int_ty()]);
        let proj = Expr::proj_index(0).with_ty(fun_ty(pair.clone(), int_ty()));
        let users = var("users").with_ty(fun_ty(int_ty(), int_ty()));
        let name = Name::anf_temp();
        let expr = Expr::let_bind(
            name.clone(),
            Occurrence::mint(),
            proj.duplicate(),
            typed_compose2(
                var_of(&name, fun_ty(pair.clone(), int_ty())),
                users.duplicate(),
            ),
        );
        assert_eq!(simplify(expr), typed_compose2(proj, users));
    }

    /// A second occurrence makes the substitution a copy, so the rule declines it: the
    /// binding is what keeps the morphism single.
    #[test]
    fn simplify_keeps_an_anf_binding_used_twice() {
        let ty = fun_ty(int_ty(), int_ty());
        let name = Name::anf_temp();
        let expr = Expr::let_bind(
            name.clone(),
            Occurrence::mint(),
            var("f").with_ty(ty.clone()),
            typed_compose2(var_of(&name, ty.clone()), var_of(&name, ty.clone())),
        );
        assert_eq!(simplify(expr.duplicate()), expr);
    }

    /// A source binding is recognized by its binding, so the rule leaves every binder it
    /// did not mint alone — including one holding a morphism used once.
    #[test]
    fn simplify_keeps_a_non_anf_morphism_binding() {
        let ty = fun_ty(int_ty(), int_ty());
        let expr = Expr::let_bind(
            Name::raw("s"),
            Occurrence::mint(),
            var("f").with_ty(ty.clone()),
            typed_compose2(var("s").with_ty(ty.clone()), var("g").with_ty(ty.clone())),
        );
        assert_eq!(simplify(expr.duplicate()), expr);
    }

    /// Compose identity (left): id ≫ f  ⟹  f
    #[test]
    fn simplify_compose_identity_left() {
        let f_ty = fun_ty(int_ty(), int_ty());
        let expr = typed_compose2(id().with_ty(f_ty.clone()), var("f").with_ty(f_ty.clone()));
        let simplified = simplify(expr);
        assert_eq!(simplified, var("f").with_ty(f_ty));
    }

    /// Compose identity (right): f ≫ id  ⟹  f
    #[test]
    fn simplify_compose_identity_right() {
        let f_ty = fun_ty(int_ty(), int_ty());
        let expr = typed_compose2(var("f").with_ty(f_ty.clone()), id().with_ty(f_ty.clone()));
        assert_eq!(simplify(expr), var("f").with_ty(f_ty));
    }

    /// Compose identity (middle of n-ary): f ≫ id ≫ g  ⟹  f ≫ g
    #[test]
    fn simplify_compose_identity_middle() {
        let f_ty = fun_ty(int_ty(), int_ty());
        let expr = typed_compose(vec![
            var("f").with_ty(f_ty.clone()),
            id().with_ty(f_ty.clone()),
            var("g").with_ty(f_ty.clone()),
        ]);
        let expected = typed_compose2(
            var("f").with_ty(f_ty.clone()),
            var("g").with_ty(f_ty.clone()),
        );
        assert_eq!(simplify(expr), expected);
    }

    /// Product beta (first): ⟨f, g⟩ ≫ .0  ⟹  f
    #[test]
    fn simplify_product_beta_fst() {
        let f_ty = fun_ty(int_ty(), int_ty());
        let g_ty = fun_ty(int_ty(), int_ty());
        let f = var("f").with_ty(f_ty.clone());
        let g = var("g").with_ty(g_ty.clone());
        let zip = zip_pair(f.duplicate(), g, &FunKind::Compute); // A -> (B, C)
        let proj_ty = fun_ty(Type::Tuple(vec![int_ty(), int_ty()]), int_ty());
        let expr = typed_compose2(zip, Expr::proj_index(0).with_ty(proj_ty));
        assert_eq!(simplify(expr), f);
    }

    /// Product beta (first) inside a longer compose: a ≫ ⟨f, g⟩ ≫ .0 ≫ b  ⟹  a ≫ f ≫ b
    #[test]
    fn simplify_product_beta_fst_pairwise() {
        let ty = fun_ty(int_ty(), int_ty());
        let a = var("a").with_ty(ty.clone());
        let f = var("f").with_ty(ty.clone());
        let g = var("g").with_ty(ty.clone());
        let b = var("b").with_ty(ty.clone());

        let zip = zip_pair(f.duplicate(), g, &FunKind::Compute);
        let proj_ty = fun_ty(Type::Tuple(vec![int_ty(), int_ty()]), int_ty());
        let proj = Expr::proj_index(0).with_ty(proj_ty);

        let expr = typed_compose(vec![a.duplicate(), zip, proj, b.duplicate()]);
        let expected = typed_compose(vec![a, f, b]);
        assert_eq!(simplify(expr), expected);
    }

    /// Literal tuple projection: `Apply(Tuple([1, 2]), Proj(.1))  ⟹  2`
    #[test]
    fn simplify_literal_tuple_projection_in_range() {
        let lit1 = Expr::lit(Lit::int(1)).with_ty(int_ty());
        let lit2 = Expr::lit(Lit::int(2)).with_ty(int_ty());
        let tup_ty = Type::Tuple(vec![int_ty(), int_ty()]);
        let tuple = Expr::tuple(vec![lit1, lit2.duplicate()]).with_ty(tup_ty.clone());
        let proj = Expr::proj_index(1).with_ty(fun_ty(tup_ty, int_ty()));
        let expr = Expr::apply(tuple, proj).with_ty(int_ty());
        assert_eq!(simplify(expr), lit2);
    }

    /// Non-literal argument: `Apply(Var("xs"), Proj(.0))` is *not* a literal-tuple
    /// projection — the rule must leave it alone.
    ///
    /// (Out-of-range and non-product projections can't reach `simplify`:
    /// inference rejects them, and the pass-boundary typecheck enforces the
    /// `Proj` input shape. The scaffolding here is kept well-typed; the only
    /// thing under test is that a non-literal argument leaves the rewrite
    /// untriggered.)
    #[test]
    fn simplify_literal_tuple_projection_non_literal_argument_is_noop() {
        let xs_ty = Type::Tuple(vec![int_ty()]);
        let xs = var("xs").with_ty(xs_ty.clone());
        let proj = Expr::proj_index(0).with_ty(fun_ty(xs_ty, int_ty()));
        let expr = Expr::apply(xs, proj).with_ty(int_ty());
        assert_eq!(simplify(expr.duplicate()), expr);
    }

    /// Recurses through composition: a `Tuple(…).0` nested inside a Compose
    /// arm gets folded just like any other simplifiable subterm.
    #[test]
    fn simplify_literal_tuple_projection_recurses_into_compose() {
        let lit1 = Expr::lit(Lit::int(1)).with_ty(int_ty());
        let lit2 = Expr::lit(Lit::int(2)).with_ty(int_ty());
        let tup_ty = Type::Tuple(vec![int_ty(), int_ty()]);
        let tuple = Expr::tuple(vec![lit1.duplicate(), lit2]).with_ty(tup_ty.clone());
        let proj = Expr::proj_index(0).with_ty(fun_ty(tup_ty, int_ty()));
        let projection = Expr::apply(tuple, proj).with_ty(int_ty());
        // Wrap the projection inside a const(...) so it appears as a sub-expression.
        let wrapped = typed_const(projection, int_ty());
        let simplified = simplify(wrapped);
        let expected = typed_const(lit1, int_ty());
        assert_eq!(simplified, expected);
    }

    /// Product beta (second): ⟨f, g⟩ ≫ .1  ⟹  g
    #[test]
    fn simplify_product_beta_snd() {
        let f_ty = fun_ty(int_ty(), int_ty());
        let g_ty = fun_ty(int_ty(), int_ty());
        let f = var("f").with_ty(f_ty.clone());
        let g = var("g").with_ty(g_ty.clone());
        let zip = zip_pair(f, g.duplicate(), &FunKind::Compute); // A -> (B, C)
        let proj_ty = fun_ty(Type::Tuple(vec![int_ty(), int_ty()]), int_ty());
        let expr = typed_compose2(zip, Expr::proj_index(1).with_ty(proj_ty));
        assert_eq!(simplify(expr), g);
    }

    /// Product beta (second) inside a longer compose: a ≫ ⟨f, g⟩ ≫ .1 ≫ b  ⟹  a ≫ g ≫ b
    #[test]
    fn simplify_product_beta_snd_pairwise() {
        let ty = fun_ty(int_ty(), int_ty());
        let a = var("a").with_ty(ty.clone());
        let f = var("f").with_ty(ty.clone());
        let g = var("g").with_ty(ty.clone());
        let b = var("b").with_ty(ty.clone());

        let zip = zip_pair(f, g.duplicate(), &FunKind::Compute);
        let proj_ty = fun_ty(Type::Tuple(vec![int_ty(), int_ty()]), int_ty());
        let proj = Expr::proj_index(1).with_ty(proj_ty);

        let expr = typed_compose(vec![a.duplicate(), zip, proj, b.duplicate()]);
        let expected = typed_compose(vec![a, g, b]);
        assert_eq!(simplify(expr), expected);
    }

    /// Product eta: ⟨f ≫ .0, f ≫ .1⟩  ⟹  f
    #[test]
    fn simplify_product_eta() {
        let f_ty = fun_ty(int_ty(), Type::Tuple(vec![int_ty(), int_ty()]));
        let f = var("f").with_ty(f_ty.clone());
        let proj0_ty = fun_ty(Type::Tuple(vec![int_ty(), int_ty()]), int_ty());
        let proj1_ty = fun_ty(Type::Tuple(vec![int_ty(), int_ty()]), int_ty());

        let expr = zip_pair(
            typed_compose2(f.duplicate(), Expr::proj_index(0).with_ty(proj0_ty)),
            typed_compose2(f.duplicate(), Expr::proj_index(1).with_ty(proj1_ty)),
            &FunKind::Compute,
        );
        assert_eq!(simplify(expr), f);
    }

    /// Product eta with n-ary arms: ⟨f ≫ g ≫ .0, f ≫ g ≫ .1⟩  ⟹  f ≫ g
    #[test_log::test]
    fn simplify_product_eta_nary_arms() {
        let f_ty = fun_ty(int_ty(), int_ty());
        let g_ty = fun_ty(int_ty(), Type::Tuple(vec![int_ty(), int_ty()]));
        let f = var("f").with_ty(f_ty.clone());
        let g = var("g").with_ty(g_ty.clone());
        let proj_ty = fun_ty(Type::Tuple(vec![int_ty(), int_ty()]), int_ty());

        let expr = zip_pair(
            typed_compose(vec![
                f.duplicate(),
                g.duplicate(),
                Expr::proj_index(0).with_ty(proj_ty.clone()),
            ]),
            typed_compose(vec![
                f.duplicate(),
                g.duplicate(),
                Expr::proj_index(1).with_ty(proj_ty),
            ]),
            &FunKind::Compute,
        );
        let expected = typed_compose2(f, g);
        assert_eq!(simplify(expr), expected);
    }

    /// Product eta must not fire when the shared prefix's codomain is wider
    /// than a pair: `⟨f ≫ .0, f ≫ .1⟩` on `f: (Int,Int,Int) → (Int,Int,Int)`
    /// is a genuine projection (it drops component 2), not the identity, so
    /// reducing to `f` would stamp an incoherent `(Int,Int,Int) → (Int,Int)`
    /// type onto `f`.
    ///
    /// Uses a non-`id` prefix so that [`try_compose_identity`] does not
    /// pre-reduce the inner composes and hide the eta redex from the rule
    /// under test.
    #[test]
    fn product_eta_rejects_non_pair_codomain() {
        let triple_ty = Type::Tuple(vec![int_ty(), int_ty(), int_ty()]);
        let f_ty = fun_ty(triple_ty.clone(), triple_ty.clone());
        let f = var("f").with_ty(f_ty);
        let proj0_ty = fun_ty(triple_ty.clone(), int_ty());
        let proj1_ty = fun_ty(triple_ty.clone(), int_ty());
        let expr = zip_pair(
            typed_compose2(f.duplicate(), Expr::proj_index(0).with_ty(proj0_ty)),
            typed_compose2(f, Expr::proj_index(1).with_ty(proj1_ty)),
            &FunKind::Compute,
        );
        let before = expr.duplicate();
        assert_eq!(simplify(expr), before);
    }

    /// Exponential beta: ⟨g, curry(h)⟩ ≫ apply  ⟹  ⟨id, g⟩ ≫ h  (flattened to n-ary Compose)
    #[test]
    fn simplify_exponential_beta() {
        let a_ty = int_ty();
        let b_ty = int_ty();
        let c_ty = int_ty();

        let g_ty = fun_ty(a_ty.clone(), b_ty.clone());
        let h_ty = fun_ty(Type::Tuple(vec![a_ty.clone(), b_ty.clone()]), c_ty.clone());
        let curry_h_ty = fun_ty(a_ty.clone(), fun_ty(b_ty.clone(), c_ty.clone()));

        let g = var("g").with_ty(g_ty.clone());
        let h = var("h").with_ty(h_ty.clone());
        let curry_h = curry_at(h.duplicate(), curry_h_ty.clone());

        let zip = zip_pair(g.duplicate(), curry_h, &FunKind::Compute);
        let apply_ty = fun_ty(
            Type::Tuple(vec![b_ty.clone(), fun_ty(b_ty.clone(), c_ty.clone())]),
            c_ty.clone(),
        );
        let apply = Expr::builtin(Builtin::Apply).with_ty(apply_ty);

        let expr = typed_compose2(zip, apply);

        let id_ty = fun_ty(a_ty.clone(), a_ty.clone());
        let expected = typed_compose2(zip_pair(id().with_ty(id_ty), g, &FunKind::Compute), h);

        assert_eq!(simplify(expr), expected);
    }

    /// Exponential beta inside a longer compose: a ≫ ⟨g, curry(h)⟩ ≫ apply ≫ b
    #[test]
    fn simplify_exponential_beta_pairwise() {
        let a_ty = int_ty();
        let b_ty = int_ty();
        let c_ty = int_ty();

        let g_ty = fun_ty(a_ty.clone(), b_ty.clone());
        let h_ty = fun_ty(Type::Tuple(vec![a_ty.clone(), b_ty.clone()]), c_ty.clone());
        let curry_h_ty = fun_ty(a_ty.clone(), fun_ty(b_ty.clone(), c_ty.clone()));

        let aa_ty = fun_ty(a_ty.clone(), a_ty.clone());
        let bb_ty = fun_ty(c_ty.clone(), c_ty.clone());

        let aa = var("a").with_ty(aa_ty.clone());
        let bb = var("b").with_ty(bb_ty.clone());

        let g = var("g").with_ty(g_ty.clone());
        let h = var("h").with_ty(h_ty.clone());
        let curry_h = curry_at(h.duplicate(), curry_h_ty.clone());

        let zip = zip_pair(g.duplicate(), curry_h, &FunKind::Compute);
        let apply_ty = fun_ty(
            Type::Tuple(vec![b_ty.clone(), fun_ty(b_ty.clone(), c_ty.clone())]),
            c_ty.clone(),
        );
        let apply = Expr::builtin(Builtin::Apply).with_ty(apply_ty);

        let expr = typed_compose(vec![aa.duplicate(), zip, apply, bb.duplicate()]);

        let id_ty = fun_ty(a_ty.clone(), a_ty.clone());
        let expected = typed_compose(vec![
            aa,
            zip_pair(id().with_ty(id_ty), g, &FunKind::Compute),
            h,
            bb,
        ]);

        assert_eq!(simplify(expr), expected);
    }

    /// Const-apply: ⟨f, const(g)⟩ ≫ apply  ⟹  f ≫ g  (flattened to n-ary Compose)
    #[test]
    fn simplify_const_apply() {
        let a_ty = int_ty();
        let b_ty = int_ty();
        let c_ty = int_ty();

        let f_ty = fun_ty(a_ty.clone(), b_ty.clone());
        let g_ty = fun_ty(b_ty.clone(), c_ty.clone());

        let f = var("f").with_ty(f_ty.clone());
        let g = var("g").with_ty(g_ty.clone());
        let const_g = typed_const(g.duplicate(), a_ty.clone());

        let zip = zip_pair(f.duplicate(), const_g, &FunKind::Compute);
        let apply_ty = fun_ty(
            Type::Tuple(vec![b_ty.clone(), fun_ty(b_ty.clone(), c_ty.clone())]),
            c_ty.clone(),
        );
        let apply = Expr::builtin(Builtin::Apply).with_ty(apply_ty);

        let expr = typed_compose2(zip, apply);
        let expected = typed_compose2(f, g);

        assert_eq!(simplify(expr), expected);
    }

    /// `⟨x, 𝑀⟩ ≫ apply` for a function-valued `𝑀` over `Int`.
    fn apply_to(x: Expr, m: Expr, result: Type) -> Expr {
        let function = m.ty.codomain().expect("a morphism");
        let apply_ty = fun_ty(Type::Tuple(vec![int_ty(), function]), result);
        typed_compose2(
            zip_pair(x, m, &FunKind::Compute),
            Expr::builtin(Builtin::Apply).with_ty(apply_ty),
        )
    }

    /// `⟨𝐹, 𝐺⟩ ≫ 𝑏` for a builtin `𝑏` taking two `Int ⇒ Int` functions to `combined`.
    fn paired_functions(f: Expr, g: Expr, b: Builtin, combined: Type) -> Expr {
        let int_fn = fun_ty(int_ty(), int_ty());
        let combine =
            Expr::builtin(b).with_ty(fun_ty(Type::Tuple(vec![int_fn.clone(), int_fn]), combined));
        typed_compose2(zip_pair(f, g, &FunKind::Compute), combine)
    }

    /// Apply of a composed function returns to first order:
    /// `⟨x, ⟨const(f), const(g)⟩ ≫ compose⟩ ≫ apply  ⟹  x ≫ f ≫ g`.
    #[test]
    fn simplify_apply_compose() {
        let int_fn = fun_ty(int_ty(), int_ty());
        let x = var("x").with_ty(int_fn.clone());
        let f = var("f").with_ty(int_fn.clone());
        let g = var("g").with_ty(int_fn.clone());
        let m = paired_functions(
            typed_const(f.duplicate(), int_ty()),
            typed_const(g.duplicate(), int_ty()),
            Builtin::Compose,
            int_fn,
        );
        let simplified = simplify(apply_to(x.duplicate(), m, int_ty()));
        assert_eq!(
            crate::ccl::symbolic::symbolic(&simplified),
            crate::ccl::symbolic::symbolic(&typed_compose(vec![x, f, g])),
        );
    }

    /// Apply of a paired function distributes into the pair:
    /// `⟨x, ⟨const(f), const(g)⟩ ≫ zip⟩ ≫ apply  ⟹  ⟨x ≫ f, x ≫ g⟩`.
    #[test]
    fn simplify_apply_zip() {
        let int_fn = fun_ty(int_ty(), int_ty());
        let pair = Type::Tuple(vec![int_ty(), int_ty()]);
        let x = var("x").with_ty(int_fn.clone());
        let f = var("f").with_ty(int_fn.clone());
        let g = var("g").with_ty(int_fn);
        let m = paired_functions(
            typed_const(f.duplicate(), int_ty()),
            typed_const(g.duplicate(), int_ty()),
            Builtin::Zip,
            fun_ty(int_ty(), pair.clone()),
        );
        let simplified = simplify(apply_to(x.duplicate(), m, pair));
        let expected = zip_pair(
            typed_compose2(x.duplicate(), f),
            typed_compose2(x, g),
            &FunKind::Compute,
        );
        assert_eq!(
            crate::ccl::symbolic::symbolic(&simplified),
            crate::ccl::symbolic::symbolic(&expected),
        );
    }

    /// Apply of a constant-valued function is the value: `⟨x, h ≫ const⟩ ≫ apply  ⟹  h`.
    #[test]
    fn simplify_apply_constant_valued() {
        let int_fn = fun_ty(int_ty(), int_ty());
        let x = var("x").with_ty(int_fn.clone());
        let h = var("h").with_ty(int_fn.clone());
        let constant =
            Expr::builtin(Builtin::Const).with_ty(fun_ty(int_ty(), fun_ty(int_ty(), int_ty())));
        let m = typed_compose2(h.duplicate(), constant);
        let simplified = simplify(apply_to(x, m, int_ty()));
        assert_eq!(
            crate::ccl::symbolic::symbolic(&simplified),
            crate::ccl::symbolic::symbolic(&h),
        );
    }

    /// Const-apply inside a longer compose: a ≫ ⟨f, const(g)⟩ ≫ apply ≫ b  ⟹  a ≫ f ≫ g ≫ b
    #[test]
    fn simplify_const_apply_pairwise() {
        let a_ty = int_ty();
        let b_ty = int_ty();
        let c_ty = int_ty();

        let f_ty = fun_ty(a_ty.clone(), b_ty.clone());
        let g_ty = fun_ty(b_ty.clone(), c_ty.clone());

        let aa_ty = fun_ty(a_ty.clone(), a_ty.clone());
        let bb_ty = fun_ty(c_ty.clone(), c_ty.clone());

        let aa = var("a").with_ty(aa_ty.clone());
        let bb = var("b").with_ty(bb_ty.clone());

        let f = var("f").with_ty(f_ty.clone());
        let g = var("g").with_ty(g_ty.clone());
        let const_g = typed_const(g.duplicate(), a_ty.clone());

        let zip = zip_pair(f.duplicate(), const_g, &FunKind::Compute);
        let apply_ty = fun_ty(
            Type::Tuple(vec![b_ty.clone(), fun_ty(b_ty.clone(), c_ty.clone())]),
            c_ty.clone(),
        );
        let apply = Expr::builtin(Builtin::Apply).with_ty(apply_ty);

        let expr = typed_compose(vec![aa.duplicate(), zip, apply, bb.duplicate()]);
        let expected = typed_compose(vec![aa, f, g, bb]);

        assert_eq!(simplify(expr), expected);
    }

    // -----------------------------------------------------------------
    // Iteration guard
    //
    // The discard rules are equationally valid only on pure morphisms;
    // they must never drop an `iterate` source.  These tests pin that
    // guard: a discard-rule-shaped term *containing* an `iterate` must be
    // left intact, even though the identical iteration-free shape reduces.
    // -----------------------------------------------------------------

    /// `iterate ≫ (k ▷ const)` is a textbook `try_const_reduce` candidate
    /// (`f ≫ g ▷ const ⟹ g ▷ const`, which would drop `f` = the iterate
    /// source).  The iteration guard must skip the rule so the iterate
    /// survives.
    #[test]
    fn simplify_preserves_iteration_under_const_reduce() {
        let const_k = typed_const(Expr::lit(Lit::int(7)).with_ty(int_ty()), int_ty());

        // Sanity: with a plain morphism in the lead, the same shape *does*
        // reduce — so the rule genuinely fires here and the guard below is
        // meaningful, not vacuous.
        let unguarded = typed_compose2(
            var("f").with_ty(fun_ty(int_ty(), int_ty())),
            const_k.duplicate(),
        );
        assert!(
            !matches!(simplify(unguarded).node, TypedExprNode::Compose(_)),
            "const-reduce should have collapsed the iteration-free compose"
        );

        // With an `iterate` at the head, the compose is intact.
        let guarded = typed_compose2(make_iterate(trivially_true_predicate(int_ty())), const_k);
        assert_eq!(
            simplify(guarded.duplicate()),
            guarded,
            "const-reduce must not drop the iterate source"
        );
    }

    // ---- `try_map_domain_of_iteration` ------------------------------------------------

    /// The positions `0..3`, the domain every collection below ranges over.
    fn positions() -> Type {
        Type::UIntRange(3)
    }

    /// `iterate`, the identity collection on the positions: `0..3 ⤇ 0..3`.
    fn iteration() -> Expr {
        make_iterate(trivially_true_predicate(positions()))
    }

    /// A morphism out of the positions standing in for a list literal, `0..3 ⇒ Int`.
    fn values_by_position(name: &str) -> Expr {
        var(name).with_ty(fun_ty(positions(), int_ty()))
    }

    /// `argument ▷ map_domain`, typed as the identity collection on `domain`.
    fn map_domain_of(argument: Expr, domain: Type) -> Expr {
        let result = Type::data_fun(domain.clone(), domain);
        let function =
            Expr::builtin(Builtin::MapDomain).with_ty(fun_ty(argument.ty.clone(), result.clone()));
        Expr::apply(argument, function).with_ty(result)
    }

    /// `iterate ≫ h`, a collection led by the iteration.
    fn iteration_then(steps: Vec<Expr>) -> Expr {
        let mut chain = vec![iteration()];
        chain.extend(steps);
        let values = chain.last().unwrap().ty.codomain().unwrap();
        Expr::compose(chain).with_ty(Type::data_fun(positions(), values))
    }

    /// A bare iteration is its own key collection: its values already are its keys.
    #[test]
    fn map_domain_of_an_iteration_is_the_iteration() {
        let term = map_domain_of(iteration(), positions());
        assert_eq!(simplify(term), iteration());
    }

    /// The values the steps after an iteration compute are discarded by `map_domain`, so they
    /// go too, however many there are and whatever they read: `(iterate ≫ [1, 2, 3]) ▷
    /// map_domain` is `iterate`.
    #[test]
    fn map_domain_drops_every_value_step_after_the_iteration() {
        let doubled = || var("double").with_ty(fun_ty(int_ty(), int_ty()));
        let source = || {
            Expr::new(TypedExprNode::Source("testsource1".into(), Vec::new()))
                .with_ty(fun_ty(positions(), int_ty()))
        };
        let tails = [
            vec![values_by_position("xs")],
            vec![values_by_position("xs"), doubled()],
            vec![source()],
        ];
        for tail in tails {
            let term = map_domain_of(iteration_then(tail.duplicate()), positions());
            assert_eq!(simplify(term), iteration(), "tail: {tail:?}");
        }
    }

    /// A step that narrows the domain changes the keys, so `map_domain` of the chain is not
    /// the iteration's: the surviving keys are what it answers.
    #[test]
    fn map_domain_keeps_a_chain_that_narrows_the_domain() {
        let keep = apply_primitive(
            var("p").with_ty(fun_ty(int_ty(), Type::Base(BaseType::Bool))),
            Builtin::FilterValues,
            fun_ty(int_ty(), int_ty()),
        );
        let term = map_domain_of(
            iteration_then(vec![values_by_position("xs"), keep]),
            positions(),
        );
        assert_eq!(simplify(term.duplicate()), term);
    }

    /// A step that iterates is a source of its own; dropping it strands the iteration.
    #[test]
    fn map_domain_keeps_a_chain_with_a_second_iteration() {
        let term = map_domain_of(iteration_then(vec![iteration()]), positions());
        assert_eq!(simplify(term.duplicate()), term);
    }

    /// A collection that is not iteration-led has no known relation between values and keys.
    /// This one has the identity's type, `0..3 ⤇ 0..3`, and could hold the permutation
    /// `[2, 0, 1]`, whose `map_domain` is `[0, 1, 2]` and not itself: only the iteration check
    /// keeps it.
    #[test]
    fn map_domain_of_a_collection_typed_like_the_identity_is_left_alone() {
        let permutation = var("xs").with_ty(Type::data_fun(positions(), positions()));
        let term = map_domain_of(permutation, positions());
        assert_eq!(simplify(term.duplicate()), term);
    }

    /// `zip` inner-joins its arms on their keys, so an arm that narrows narrows the pair:
    /// `iterate ≫ ⟨id, variant_project(c)⟩` holds only the positions tagged `c`, and
    /// `map_domain` of it is not the iteration. `preserves_domain` looks through the zip.
    #[test]
    fn map_domain_keeps_a_chain_whose_zip_arm_narrows() {
        let identity = id().with_ty(fun_ty(int_ty(), int_ty()));
        let tagged = Expr::builtin(Builtin::VariantProject(FieldKey::Index(0)))
            .with_ty(fun_ty(int_ty(), int_ty()));
        let pair = zip_pair(identity, tagged, &FunKind::Compute);
        let term = map_domain_of(iteration_then(vec![pair]), positions());
        assert_eq!(simplify(term.duplicate()), term);
    }

    /// The same zip with arms that keep the keys is dropped like any other value step.
    #[test]
    fn map_domain_drops_a_chain_whose_zip_arms_keep_the_keys() {
        let identity = id().with_ty(fun_ty(int_ty(), int_ty()));
        let pair = zip_pair(identity.duplicate(), identity, &FunKind::Compute);
        let term = map_domain_of(iteration_then(vec![pair]), positions());
        assert_eq!(simplify(term), iteration());
    }

    /// `iterate ≫ ⟨id, 𝑓 ▷ const⟩ ≫ apply`, which looks each position up in `𝑓`, of type
    /// `function_ty`.
    fn iteration_applying(function_ty: Type) -> Expr {
        let identity = id().with_ty(fun_ty(positions(), positions()));
        let function = typed_const(var("f").with_ty(function_ty.clone()), positions());
        let pair = zip_pair(identity, function, &FunKind::Compute);
        let apply = Expr::builtin(Builtin::Apply).with_ty(fun_ty(
            Type::Tuple(vec![positions(), function_ty]),
            int_ty(),
        ));
        iteration_then(vec![pair, apply])
    }

    /// Applying a collection looks the position up in its keys, and a position that is not
    /// one of them drops: `map_domain` of the chain is the keys the collection holds, not the
    /// iteration.
    #[test]
    fn map_domain_keeps_a_chain_that_looks_up_a_collection() {
        let collection = Type::data_fun(positions(), int_ty());
        let term = map_domain_of(iteration_applying(collection), positions());
        assert_ne!(simplify(term), iteration());
    }

    /// Applying a compute function answers at every position, so the chain is dropped like
    /// any other value step.
    #[test]
    fn map_domain_drops_a_chain_that_applies_a_compute_function() {
        let function = fun_ty(positions(), int_ty());
        let term = map_domain_of(iteration_applying(function), positions());
        assert_eq!(simplify(term), iteration());
    }

    /// A `restrict` filter is protected *transitively*: it is always applied
    /// to an iterate-bearing upstream (`Apply(upstream, Apply(p, Restrict))`),
    /// so the subtree contains an `iterate` and the iteration guard skips the
    /// discard rule — a `restrict`-led filter in a const-reduce position
    /// survives without `is_iteration` flagging `restrict` itself.
    #[test]
    fn simplify_preserves_restrict_over_iteration_under_const_reduce() {
        // `restrict(p)` applied to an iterate source: `{Int | p} ⤇ Int`.
        let pred = apply_primitive(
            Expr::lit(Lit::Bool(false)).with_ty(Type::Base(BaseType::Bool)),
            Builtin::Const,
            fun_ty(int_ty(), Type::Base(BaseType::Bool)),
        );
        let restricted = make_restrict(pred, make_iterate(trivially_true_predicate(int_ty())));
        let const_k = typed_const(Expr::lit(Lit::int(7)).with_ty(int_ty()), int_ty());

        let guarded = typed_compose2(restricted, const_k);
        assert_eq!(
            simplify(guarded.duplicate()),
            guarded,
            "const-reduce must not drop the restrict (its upstream iterate guards it)"
        );
    }

    #[test]
    fn simplify_preserves_variant_project_under_const_reduce() {
        // `variant_project(c) ≫ const(g)` must NOT collapse to `const(g)`: the
        // projection restricts the domain to arm `c`'s tag partition at runtime
        // and carries no refinement to re-materialise, so dropping it would apply
        // the constant at *every* position, overlapping the other arms. Guards
        // `narrows_domain_irrecoverably`.
        let vp = Expr::builtin(Builtin::VariantProject(FieldKey::Index(0)))
            .with_ty(fun_ty(int_ty(), int_ty()));
        let const_k = typed_const(Expr::lit(Lit::int(7)).with_ty(int_ty()), int_ty());
        let compose = typed_compose2(vp, const_k);
        assert_eq!(
            simplify(compose.duplicate()),
            compose,
            "const-reduce must not collapse past variant_project (drops the tag restriction)"
        );
    }

    #[test]
    fn simplify_preserves_filter_values_under_const_reduce() {
        // The other half of `narrows_domain_irrecoverably`, and the same argument:
        // `filter_values(p)` narrows the domain at runtime with no refinement left
        // for planning to re-materialise, so collapsing `filter_values(p) ≫ const(g)`
        // would apply `g` at every position rather than only the ones that passed.
        // The two guarded elements are spelled differently — this one is an `Apply`
        // of its predicate, the projection is a bare builtin — so covering only one
        // would leave the other's pattern unexercised.
        let pred = typed_const(
            Expr::lit(Lit::Bool(true)).with_ty(Type::Base(BaseType::Bool)),
            int_ty(),
        );
        let filter = Expr::apply(
            pred,
            Expr::builtin(Builtin::FilterValues).with_ty(fun_ty(
                fun_ty(int_ty(), Type::Base(BaseType::Bool)),
                fun_ty(int_ty(), int_ty()),
            )),
        )
        .with_ty(fun_ty(int_ty(), int_ty()));
        let const_k = typed_const(Expr::lit(Lit::int(7)).with_ty(int_ty()), int_ty());
        let compose = typed_compose2(filter, const_k);
        assert_eq!(
            simplify(compose.duplicate()),
            compose,
            "const-reduce must not collapse past filter_values (drops the filter)"
        );
    }

    /// Exponential eta: curry(⟨.1, .0 ≫ f⟩ ≫ apply)  ⟹  f
    #[test]
    fn simplify_exponential_eta() {
        let a_ty = int_ty();
        let b_ty = int_ty();
        let c_ty = int_ty();
        let bc_ty = fun_ty(b_ty.clone(), c_ty.clone());
        let f_ty = fun_ty(a_ty.clone(), bc_ty.clone());
        let f = var("f").with_ty(f_ty.clone());

        let ab_tup_ty = Type::Tuple(vec![a_ty.clone(), b_ty.clone()]);
        let p1 = Expr::proj_index(1).with_ty(fun_ty(ab_tup_ty.clone(), b_ty.clone()));
        let p0 = Expr::proj_index(0).with_ty(fun_ty(ab_tup_ty.clone(), a_ty.clone()));

        let p0_f = typed_compose2(p0, f.duplicate());
        let zip = zip_pair(p1, p0_f, &FunKind::Compute);
        let apply = Expr::builtin(Builtin::Apply).with_ty(fun_ty(
            Type::Tuple(vec![b_ty.clone(), bc_ty.clone()]),
            c_ty.clone(),
        ));
        let inner_compose = typed_compose2(zip, apply);

        let curry_var =
            Expr::builtin(Builtin::Curry).with_ty(fun_ty(inner_compose.ty.clone(), f_ty.clone()));
        let expr = Expr::apply(inner_compose, curry_var).with_ty(f_ty.clone());

        assert_eq!(simplify(expr), f);
    }

    /// Exponential eta carrying only the suffix: `curry(⟨.1, .0⟩ ≫ apply ≫ g)  ⟹  map(g)`
    ///
    /// The projecting-inner-comprehension shape (`sum([s.amount for s in g])`):
    /// the group is applied to its own index and the element projected, so the
    /// curried function is post-composition over the group.
    #[test]
    fn simplify_exponential_eta_suffix_only() {
        let b_ty = int_ty();
        let c_ty = Type::Base(BaseType::String);
        let c2_ty = Type::Base(BaseType::Bool);
        // The collection the curried function closes over.
        let a_ty = fun_ty(b_ty.clone(), c_ty.clone());

        let ab_tup_ty = Type::Tuple(vec![a_ty.clone(), b_ty.clone()]);
        let p1 = Expr::proj_index(1).with_ty(fun_ty(ab_tup_ty.clone(), b_ty.clone()));
        let p0 = Expr::proj_index(0).with_ty(fun_ty(ab_tup_ty.clone(), a_ty.clone()));

        let zip = zip_pair(p1, p0, &FunKind::Compute);
        let apply = Expr::builtin(Builtin::Apply).with_ty(fun_ty(
            Type::Tuple(vec![b_ty.clone(), a_ty.clone()]),
            c_ty.clone(),
        ));
        let g = var("g").with_ty(fun_ty(c_ty, c2_ty.clone()));
        let inner_compose = typed_compose(vec![zip, apply, g.duplicate()]);

        let curry_ty = fun_ty(a_ty, fun_ty(b_ty, c2_ty));
        let expr = curry_at(inner_compose, curry_ty.clone());

        assert_eq!(
            simplify(expr),
            apply_primitive(g, Builtin::Map, curry_ty),
            "the suffix must leave the curry as map(g)"
        );
    }

    /// Exponential eta carrying both morphisms:
    /// `curry(⟨.1, .0 ≫ f⟩ ≫ apply ≫ g)  ⟹  f ≫ map(g)`
    #[test]
    fn simplify_exponential_eta_prefix_and_suffix() {
        let a_ty = Type::Base(BaseType::String);
        let b_ty = int_ty();
        let c_ty = Type::Base(BaseType::Bool);
        let c2_ty = int_ty();
        let bc_ty = fun_ty(b_ty.clone(), c_ty.clone());
        let f = var("f").with_ty(fun_ty(a_ty.clone(), bc_ty.clone()));
        let g = var("g").with_ty(fun_ty(c_ty.clone(), c2_ty.clone()));

        let ab_tup_ty = Type::Tuple(vec![a_ty.clone(), b_ty.clone()]);
        let p1 = Expr::proj_index(1).with_ty(fun_ty(ab_tup_ty.clone(), b_ty.clone()));
        let p0 = Expr::proj_index(0).with_ty(fun_ty(ab_tup_ty.clone(), a_ty.clone()));

        let zip = zip_pair(p1, typed_compose2(p0, f.duplicate()), &FunKind::Compute);
        let apply = Expr::builtin(Builtin::Apply)
            .with_ty(fun_ty(Type::Tuple(vec![b_ty.clone(), bc_ty.clone()]), c_ty));
        let inner_compose = typed_compose(vec![zip, apply, g.duplicate()]);

        let bc2_ty = fun_ty(b_ty, c2_ty);
        let curry_ty = fun_ty(a_ty, bc2_ty.clone());
        let expr = curry_at(inner_compose, curry_ty.clone());

        let mapped = apply_primitive(g, Builtin::Map, fun_ty(bc_ty, bc2_ty));
        assert_eq!(simplify(expr), typed_compose2(f, mapped));
    }

    /// Exponential eta carrying neither morphism: `curry(⟨.1, .0⟩ ≫ apply)  ⟹  id`
    #[test]
    fn simplify_exponential_eta_identity() {
        let b_ty = int_ty();
        let c_ty = Type::Base(BaseType::String);
        let a_ty = fun_ty(b_ty.clone(), c_ty.clone());

        let ab_tup_ty = Type::Tuple(vec![a_ty.clone(), b_ty.clone()]);
        let p1 = Expr::proj_index(1).with_ty(fun_ty(ab_tup_ty.clone(), b_ty.clone()));
        let p0 = Expr::proj_index(0).with_ty(fun_ty(ab_tup_ty.clone(), a_ty.clone()));

        let zip = zip_pair(p1, p0, &FunKind::Compute);
        let apply = Expr::builtin(Builtin::Apply)
            .with_ty(fun_ty(Type::Tuple(vec![b_ty.clone(), a_ty.clone()]), c_ty));
        let inner_compose = typed_compose2(zip, apply);

        let curry_ty = fun_ty(a_ty.clone(), a_ty);
        let expr = curry_at(inner_compose, curry_ty.clone());

        assert_eq!(simplify(expr), id().with_ty(curry_ty));
    }

    /// The rewrite carries the curry's type rather than rebuilding it: a Pi binder
    /// and a `Data` kind on it survive.
    ///
    /// Rebuilding the type from its parts mints `FunKind::Compute` and drops the
    /// binder, which reads a collection as a compute function and unbinds a dependent
    /// refinement's key. Both arms of the rule are covered — with 𝑓 absent the
    /// `map` node carries the type itself, with 𝑓 present the compose does.
    #[test]
    fn simplify_exponential_eta_carries_the_curry_type() {
        let b_ty = int_ty();
        let c_ty = Type::Base(BaseType::String);
        let c2_ty = Type::Base(BaseType::Bool);
        let a_ty = Type::data_fun(b_ty.clone(), c_ty.clone());
        let g = var("g").with_ty(fun_ty(c_ty.clone(), c2_ty.clone()));

        let eta_body = |arm: Expr, tuple_ty: Type| {
            let p1 = Expr::proj_index(1).with_ty(fun_ty(tuple_ty, b_ty.clone()));
            let apply = Expr::builtin(Builtin::Apply).with_ty(fun_ty(
                Type::Tuple(vec![b_ty.clone(), a_ty.clone()]),
                c_ty.clone(),
            ));
            typed_compose(vec![
                zip_pair(p1, arm, &FunKind::Compute),
                apply,
                g.duplicate(),
            ])
        };
        // `(k: A) ⤇ (B ⤇ Bool)` — a named, data-kinded curry type.
        let curry_ty = |domain: Type| Type::Fun {
            binder: crate::ccl::FunBinder::Whole(Name::from("k")),
            fun_kind: FunKind::Data(None),
            domain: Box::new(domain),
            codomain: Box::new(Type::data_fun(b_ty.clone(), c2_ty.clone())),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };

        // 𝑓 absent: the bare `.0` arm.
        let bare_tup_ty = Type::Tuple(vec![a_ty.clone(), b_ty.clone()]);
        let bare_ty = curry_ty(a_ty.clone());
        let bare = curry_at(
            eta_body(
                Expr::proj_index(0).with_ty(fun_ty(bare_tup_ty.clone(), a_ty.clone())),
                bare_tup_ty,
            ),
            bare_ty.clone(),
        );
        assert_eq!(
            simplify(bare).ty,
            bare_ty,
            "𝑓 absent: map must carry the curry's type"
        );

        // 𝑓 present: the `.0 ≫ 𝑓` arm, over a domain of its own.
        let f_dom = Type::data_fun(b_ty.clone(), Type::Base(BaseType::Int));
        let f_tup_ty = Type::Tuple(vec![f_dom.clone(), int_ty()]);
        let f = var("f").with_ty(Type::data_fun(f_dom.clone(), a_ty.clone()));
        let prefixed_ty = curry_ty(f_dom);
        let prefixed = curry_at(
            eta_body(
                typed_compose2(
                    Expr::proj_index(0).with_ty(fun_ty(f_tup_ty.clone(), f.ty.domain().unwrap())),
                    f,
                ),
                f_tup_ty,
            ),
            prefixed_ty.clone(),
        );
        assert_eq!(
            simplify(prefixed).ty,
            prefixed_ty,
            "𝑓 present: the compose must carry the curry's type"
        );
    }

    /// CCC universal: `⟨.1, .0 ≫ curry(f)⟩ ≫ apply  ⟹  f`
    #[test]
    fn simplify_ccc_universal() {
        let a_ty = int_ty();
        let b_ty = int_ty();
        let c_ty = int_ty();

        let f_ty = fun_ty(Type::Tuple(vec![a_ty.clone(), b_ty.clone()]), c_ty.clone());
        let f = var("f").with_ty(f_ty.clone());

        let curry_f_ty = fun_ty(a_ty.clone(), fun_ty(b_ty.clone(), c_ty.clone()));
        let curry_var =
            Expr::builtin(Builtin::Curry).with_ty(fun_ty(f_ty.clone(), curry_f_ty.clone()));
        let curry_f = Expr::apply(f.duplicate(), curry_var).with_ty(curry_f_ty.clone());

        let ab_tup_ty = Type::Tuple(vec![a_ty.clone(), b_ty.clone()]);
        let p1 = Expr::proj_index(1).with_ty(fun_ty(ab_tup_ty.clone(), b_ty.clone()));
        let p0 = Expr::proj_index(0).with_ty(fun_ty(ab_tup_ty.clone(), a_ty.clone()));

        let p0_curry_f = typed_compose2(p0, curry_f);
        let zip = zip_pair(p1, p0_curry_f, &FunKind::Compute);
        let apply = Expr::builtin(Builtin::Apply).with_ty(fun_ty(
            Type::Tuple(vec![b_ty.clone(), fun_ty(b_ty.clone(), c_ty.clone())]),
            c_ty.clone(),
        ));

        let expr = typed_compose2(zip, apply);
        assert_eq!(simplify(expr), f);
    }

    /// CCC universal inside a longer compose: a ≫ ⟨.1, .0 ≫ curry(f)⟩ ≫ apply ≫ b  ⟹  a ≫ f ≫ b
    #[test]
    fn simplify_ccc_universal_pairwise() {
        let a_ty = int_ty();
        let b_ty = int_ty();
        let c_ty = int_ty();

        let f_ty = fun_ty(Type::Tuple(vec![a_ty.clone(), b_ty.clone()]), c_ty.clone());
        let f = var("f").with_ty(f_ty.clone());

        let aa_ty = fun_ty(a_ty.clone(), Type::Tuple(vec![a_ty.clone(), b_ty.clone()]));
        let bb_ty = fun_ty(c_ty.clone(), c_ty.clone());
        let aa = var("a").with_ty(aa_ty.clone());
        let bb = var("b").with_ty(bb_ty.clone());

        let curry_f_ty = fun_ty(a_ty.clone(), fun_ty(b_ty.clone(), c_ty.clone()));
        let curry_var =
            Expr::builtin(Builtin::Curry).with_ty(fun_ty(f_ty.clone(), curry_f_ty.clone()));
        let curry_f = Expr::apply(f.duplicate(), curry_var).with_ty(curry_f_ty.clone());

        let ab_tup_ty = Type::Tuple(vec![a_ty.clone(), b_ty.clone()]);
        let p1 = Expr::proj_index(1).with_ty(fun_ty(ab_tup_ty.clone(), b_ty.clone()));
        let p0 = Expr::proj_index(0).with_ty(fun_ty(ab_tup_ty.clone(), a_ty.clone()));

        let p0_curry_f = typed_compose2(p0, curry_f);
        let zip = zip_pair(p1, p0_curry_f, &FunKind::Compute);
        let apply = Expr::builtin(Builtin::Apply).with_ty(fun_ty(
            Type::Tuple(vec![b_ty.clone(), fun_ty(b_ty.clone(), c_ty.clone())]),
            c_ty.clone(),
        ));

        let expr = typed_compose(vec![aa.duplicate(), zip, apply, bb.duplicate()]);
        let expected = typed_compose(vec![aa, f, bb]);
        assert_eq!(simplify(expr), expected);
    }

    /// `(k: Int) ⇒ {Int | k}`: a morphism whose codomain reads its own binder.
    fn dependent(binder: &str) -> Type {
        let k = Name::from(binder);
        Type::pi(
            k.clone(),
            int_ty(),
            Type::refined(
                int_ty(),
                crate::ccl::RefinementSet::one(crate::ccl::Refinement::born(std::rc::Rc::new(
                    Expr::var(k).with_ty(int_ty()),
                ))),
            ),
        )
    }

    /// `f ≫ const(7) : (k: Int) ⇒ {Int | k}` stays two steps: collapsed, nothing binds `k`.
    #[test]
    fn simplify_keeps_a_dependent_const_as_a_step() {
        let f = var("f").with_ty(fun_ty(int_ty(), int_ty()));
        let mut c = typed_const(Expr::lit(Lit::int(7)).with_ty(int_ty()), int_ty());
        c.ty = dependent("k");
        // Typed as the dependent chain it is, never as the plain one `typed_compose2` states.
        let mut compose = Expr::compose(vec![f, c]);
        compose.ty = dependent("k");
        assert_eq!(simplify(compose.duplicate()), compose);
    }

    /// Flatten: f ≫ g ≫ h (binary tree)  ⟹  Compose([f, g, h])
    #[test]
    fn simplify_flatten_compose() {
        let f_ty = fun_ty(int_ty(), int_ty());
        let f = var("f").with_ty(f_ty.clone());
        let g = var("g").with_ty(f_ty.clone());
        let h = var("h").with_ty(f_ty.clone());

        let expr = typed_compose2(f.duplicate(), typed_compose2(g.duplicate(), h.duplicate()));
        let expected = typed_compose(vec![f, g, h]);
        assert_eq!(simplify(expr), expected);
    }

    /// Flatten left-associative: (f ≫ g) ≫ h  ⟹  Compose([f, g, h])
    #[test]
    fn simplify_flatten_compose_left_assoc() {
        let f_ty = fun_ty(int_ty(), int_ty());
        let f = var("f").with_ty(f_ty.clone());
        let g = var("g").with_ty(f_ty.clone());
        let h = var("h").with_ty(f_ty.clone());

        let expr = typed_compose2(typed_compose2(f.duplicate(), g.duplicate()), h.duplicate());
        let expected = typed_compose(vec![f, g, h]);
        assert_eq!(simplify(expr), expected);
    }

    /// Zip beta, n1=0 (id left): ⟨id, f⟩ ≫ ⟨.0 ≫ g, .1⟩  ⟹  ⟨g, f⟩
    #[test]
    fn simplify_zip_beta_n1_0_id() {
        let a_ty = int_ty();
        let b_ty = int_ty();
        let c_ty = int_ty();

        let id_val = id().with_ty(fun_ty(a_ty.clone(), a_ty.clone()));
        let f = var("f").with_ty(fun_ty(a_ty.clone(), b_ty.clone()));
        let zip1 = zip_pair(id_val, f.duplicate(), &FunKind::Compute);

        let g = var("g").with_ty(fun_ty(a_ty.clone(), c_ty.clone()));
        let tup_ty = Type::Tuple(vec![a_ty.clone(), b_ty.clone()]);
        let p0 = Expr::proj_index(0).with_ty(fun_ty(tup_ty.clone(), a_ty.clone()));
        let p1 = Expr::proj_index(1).with_ty(fun_ty(tup_ty.clone(), b_ty.clone()));

        let p0_g = typed_compose2(p0, g.duplicate());
        let zip2 = zip_pair(p0_g, p1, &FunKind::Compute);

        let expr = typed_compose2(zip1, zip2);
        let expected = zip_pair(g, f, &FunKind::Compute);
        assert_eq!(simplify(expr), expected);
    }

    /// Zip beta, n1=0 (general h): ⟨h, f⟩ ≫ ⟨.0 ≫ g, .1⟩  ⟹  ⟨h ≫ g, f⟩
    #[test]
    fn simplify_zip_beta_n1_0_general() {
        let x_ty = int_ty();
        let a_ty = int_ty();
        let b_ty = int_ty();
        let c_ty = int_ty();

        let h = var("h").with_ty(fun_ty(x_ty.clone(), a_ty.clone()));
        let f = var("f").with_ty(fun_ty(x_ty.clone(), b_ty.clone()));
        let zip1 = zip_pair(h.duplicate(), f.duplicate(), &FunKind::Compute);

        let g = var("g").with_ty(fun_ty(a_ty.clone(), c_ty.clone()));
        let tup_ty = Type::Tuple(vec![a_ty.clone(), b_ty.clone()]);
        let p0 = Expr::proj_index(0).with_ty(fun_ty(tup_ty.clone(), a_ty.clone()));
        let p1 = Expr::proj_index(1).with_ty(fun_ty(tup_ty.clone(), b_ty.clone()));

        let p0_g = typed_compose2(p0, g.duplicate());
        let zip2 = zip_pair(p0_g, p1, &FunKind::Compute);

        let expr = typed_compose2(zip1, zip2);
        let expected = zip_pair(typed_compose2(h, g), f, &FunKind::Compute);
        assert_eq!(simplify(expr), expected);
    }

    /// Zip beta, n1=1 (id left): ⟨id, f⟩ ≫ ⟨.1, .0 ≫ g⟩  ⟹  ⟨f, g⟩
    #[test]
    fn simplify_zip_beta_n1_1_id() {
        let a_ty = int_ty();
        let b_ty = int_ty();
        let c_ty = int_ty();

        let id_val = id().with_ty(fun_ty(a_ty.clone(), a_ty.clone()));
        let f = var("f").with_ty(fun_ty(a_ty.clone(), b_ty.clone()));
        let zip1 = zip_pair(id_val, f.duplicate(), &FunKind::Compute);

        let g = var("g").with_ty(fun_ty(a_ty.clone(), c_ty.clone()));
        let tup_ty = Type::Tuple(vec![a_ty.clone(), b_ty.clone()]);
        let p0 = Expr::proj_index(0).with_ty(fun_ty(tup_ty.clone(), a_ty.clone()));
        let p1 = Expr::proj_index(1).with_ty(fun_ty(tup_ty.clone(), b_ty.clone()));

        let p0_g = typed_compose2(p0, g.duplicate());
        let zip2 = zip_pair(p1, p0_g, &FunKind::Compute);

        let expr = typed_compose2(zip1, zip2);
        let expected = zip_pair(f, g, &FunKind::Compute);
        assert_eq!(simplify(expr), expected);
    }

    /// Zip beta, n1=1 (general h): ⟨h, f⟩ ≫ ⟨.1, .0 ≫ g⟩  ⟹  ⟨f, h ≫ g⟩
    #[test]
    fn simplify_zip_beta_n1_1_general() {
        let x_ty = int_ty();
        let a_ty = int_ty();
        let b_ty = int_ty();
        let c_ty = int_ty();

        let h = var("h").with_ty(fun_ty(x_ty.clone(), a_ty.clone()));
        let f = var("f").with_ty(fun_ty(x_ty.clone(), b_ty.clone()));
        let zip1 = zip_pair(h.duplicate(), f.duplicate(), &FunKind::Compute);

        let g = var("g").with_ty(fun_ty(a_ty.clone(), c_ty.clone()));
        let tup_ty = Type::Tuple(vec![a_ty.clone(), b_ty.clone()]);
        let p0 = Expr::proj_index(0).with_ty(fun_ty(tup_ty.clone(), a_ty.clone()));
        let p1 = Expr::proj_index(1).with_ty(fun_ty(tup_ty.clone(), b_ty.clone()));

        let p0_g = typed_compose2(p0, g.duplicate());
        let zip2 = zip_pair(p1, p0_g, &FunKind::Compute);

        let expr = typed_compose2(zip1, zip2);
        let expected = zip_pair(f, typed_compose2(h, g), &FunKind::Compute);
        assert_eq!(simplify(expr), expected);
    }

    /// Zip beta, both arms suffixed: ⟨h, f⟩ ≫ ⟨.0 ≫ g, .1 ≫ i⟩  ⟹  ⟨h ≫ g, f ≫ i⟩
    #[test]
    fn simplify_zip_beta_both_arms() {
        let x_ty = int_ty();
        let a_ty = int_ty();
        let b_ty = int_ty();
        let c_ty = int_ty();
        let d_ty = int_ty();

        let h = var("h").with_ty(fun_ty(x_ty.clone(), a_ty.clone()));
        let f = var("f").with_ty(fun_ty(x_ty.clone(), b_ty.clone()));
        let zip1 = zip_pair(h.duplicate(), f.duplicate(), &FunKind::Compute);

        let g = var("g").with_ty(fun_ty(a_ty.clone(), c_ty.clone()));
        let i = var("i").with_ty(fun_ty(b_ty.clone(), d_ty.clone()));

        let tup_ty = Type::Tuple(vec![a_ty.clone(), b_ty.clone()]);
        let p0 = Expr::proj_index(0).with_ty(fun_ty(tup_ty.clone(), a_ty.clone()));
        let p1 = Expr::proj_index(1).with_ty(fun_ty(tup_ty.clone(), b_ty.clone()));

        let p0_g = typed_compose2(p0, g.duplicate());
        let p1_i = typed_compose2(p1, i.duplicate());
        let zip2 = zip_pair(p0_g, p1_i, &FunKind::Compute);

        let expr = typed_compose2(zip1, zip2);
        let expected = zip_pair(
            typed_compose2(h, g),
            typed_compose2(f, i),
            &FunKind::Compute,
        );
        assert_eq!(simplify(expr), expected);
    }

    /// Zip beta in n-ary compose: a ≫ ⟨h, f⟩ ≫ ⟨.0 ≫ g, .1⟩ ≫ b  ⟹  a ≫ ⟨h ≫ g, f⟩ ≫ b
    #[test]
    fn simplify_zip_beta_pairwise() {
        let x_ty = int_ty();
        let a_ty = int_ty();
        let b_ty = int_ty();
        let c_ty = int_ty();

        let aa = var("a").with_ty(fun_ty(x_ty.clone(), x_ty.clone()));
        let h = var("h").with_ty(fun_ty(x_ty.clone(), a_ty.clone()));
        let f = var("f").with_ty(fun_ty(x_ty.clone(), b_ty.clone()));
        let zip1 = zip_pair(h.duplicate(), f.duplicate(), &FunKind::Compute);

        let g = var("g").with_ty(fun_ty(a_ty.clone(), c_ty.clone()));
        let tup_ty = Type::Tuple(vec![a_ty.clone(), b_ty.clone()]);
        let p0 = Expr::proj_index(0).with_ty(fun_ty(tup_ty.clone(), a_ty.clone()));
        let p1 = Expr::proj_index(1).with_ty(fun_ty(tup_ty.clone(), b_ty.clone()));

        let p0_g = typed_compose2(p0, g.duplicate());
        let zip2 = zip_pair(p0_g, p1, &FunKind::Compute);

        let bb = var("b").with_ty(fun_ty(
            Type::Tuple(vec![c_ty.clone(), b_ty.clone()]),
            x_ty.clone(),
        ));

        let expr = typed_compose(vec![aa.duplicate(), zip1, zip2, bb.duplicate()]);
        let expected = typed_compose(vec![
            aa,
            zip_pair(typed_compose2(h, g), f, &FunKind::Compute),
            bb,
        ]);
        assert_eq!(simplify(expr), expected);
    }

    /// Zip beta with n-ary arm: ⟨h, f⟩ ≫ ⟨.0 ≫ g ≫ k, .1⟩  ⟹  ⟨h ≫ g ≫ k, f⟩
    #[test]
    fn simplify_zip_beta_nary_arm() {
        let x_ty = int_ty();
        let a_ty = int_ty();
        let b_ty = int_ty();
        let c_ty = int_ty();
        let d_ty = int_ty();

        let h = var("h").with_ty(fun_ty(x_ty.clone(), a_ty.clone()));
        let f = var("f").with_ty(fun_ty(x_ty.clone(), b_ty.clone()));
        let zip1 = zip_pair(h.duplicate(), f.duplicate(), &FunKind::Compute);

        let g = var("g").with_ty(fun_ty(a_ty.clone(), c_ty.clone()));
        let k = var("k").with_ty(fun_ty(c_ty.clone(), d_ty.clone()));

        let tup_ty = Type::Tuple(vec![a_ty.clone(), b_ty.clone()]);
        let p0 = Expr::proj_index(0).with_ty(fun_ty(tup_ty.clone(), a_ty.clone()));
        let p1 = Expr::proj_index(1).with_ty(fun_ty(tup_ty.clone(), b_ty.clone()));

        let p0_g_k = typed_compose(vec![p0, g.duplicate(), k.duplicate()]);
        let zip2 = zip_pair(p0_g_k, p1, &FunKind::Compute);

        let expr = typed_compose2(zip1, zip2);
        let expected = zip_pair(typed_compose(vec![h, g, k]), f, &FunKind::Compute);
        assert_eq!(simplify(expr), expected);
    }

    /// Idempotency: simplify(simplify(e)) == simplify(e)
    #[test]
    fn simplify_idempotent() {
        let f_ty = fun_ty(int_ty(), int_ty());
        let f = var("f").with_ty(f_ty.clone());
        let g = var("g").with_ty(f_ty.clone());

        let expr = typed_compose2(
            id().with_ty(f_ty.clone()),
            typed_compose2(f.duplicate(), g.duplicate()),
        );
        let once = simplify(expr);
        let twice = simplify(once.duplicate());
        assert_eq!(once, twice);
    }

    /// Zip distribute doesn't match when left is not a zip
    /// f ≫ ⟨.0, .1⟩ where f is not a zip
    /// Should not distribute
    #[test]
    fn simplify_zip_no_distribute_when_left_not_zip() {
        // Left is NOT a zip: just a function
        let f = var("f").with_ty(fun_ty(int_ty(), Type::Tuple(vec![int_ty(), int_ty()])));

        // Right is a zip with simplifying arms
        let tup_ty = Type::Tuple(vec![int_ty(), int_ty()]);
        let p0 = Expr::proj_index(0).with_ty(fun_ty(tup_ty.clone(), int_ty()));
        let p1 = Expr::proj_index(1).with_ty(fun_ty(tup_ty.clone(), int_ty()));
        let zip = zip_pair(p0, p1, &FunKind::Compute);

        let expr = typed_compose2(f.duplicate(), zip.duplicate());
        let simplified = simplify(expr);

        // Should NOT distribute because left is not a zip
        assert_eq!(simplified, typed_compose2(f, zip));
    }

    /// Zip distribute with projection arms: ⟨f0, f1⟩ ≫ ⟨.0, .1⟩
    /// Both arms are projections (simplifying), but not both id
    #[test]
    fn simplify_zip_distribute_projection_arms() {
        let int_fun = fun_ty(int_ty(), int_ty());
        let int_pair = Type::Tuple(vec![int_ty(), int_ty()]);

        let f0 = var("f0").with_ty(int_fun.clone());
        let f1 = var("f1").with_ty(int_fun.clone());
        let zip1 = zip_pair(f0.duplicate(), f1.duplicate(), &FunKind::Compute);

        // Both .0 and .1 are simplifying projections
        let p0 = Expr::proj_index(0).with_ty(fun_ty(int_pair.clone(), int_ty()));
        let p1 = Expr::proj_index(1).with_ty(fun_ty(int_pair, int_ty()));

        let zip2 = zip_pair(p0, p1, &FunKind::Compute);

        let expr = typed_compose2(zip1.duplicate(), zip2);
        let simplified = simplify(expr);

        // Should distribute: ⟨f0 ≫ .0, f1 ≫ .1⟩
        // Then further simplify via product_beta: ⟨f0, f1⟩
        assert_eq!(simplified, zip1);
    }

    /// Zip distribute with composed arms: ⟨f0, f1⟩ ≫ ⟨.0 ≫ g, .1 ≫ h⟩
    /// where both arms are composes starting with projections (simplifying)
    #[test]
    fn simplify_zip_distribute_composed_arms() {
        let int_fun = fun_ty(int_ty(), int_ty());
        let int_pair = Type::Tuple(vec![int_ty(), int_ty()]);

        let f0 = var("f0").with_ty(int_fun.clone());
        let f1 = var("f1").with_ty(int_fun.clone());
        let zip1 = zip_pair(f0.duplicate(), f1.duplicate(), &FunKind::Compute);

        // .0 ≫ g and .1 ≫ h are composes starting with projections (simplifying)
        let p0 = Expr::proj_index(0).with_ty(fun_ty(int_pair.clone(), int_ty()));
        let p1 = Expr::proj_index(1).with_ty(fun_ty(int_pair, int_ty()));

        let g = var("g").with_ty(int_fun.clone());
        let h = var("h").with_ty(int_fun.clone());

        let p0_g = typed_compose2(p0, g.duplicate());
        let p1_h = typed_compose2(p1, h.duplicate());
        let zip2 = zip_pair(p0_g, p1_h, &FunKind::Compute);

        let expr = typed_compose2(zip1.duplicate(), zip2);
        let simplified = simplify(expr);

        // Should distribute: ⟨f0 ≫ (.0 ≫ g), f1 ≫ (.1 ≫ h)⟩
        // Which flattens to: ⟨f0 ≫ .0 ≫ g, f1 ≫ .1 ≫ h⟩
        // Then product_beta simplifies: ⟨f0 ≫ g, f1 ≫ h⟩
        let expected = zip_pair(
            typed_compose2(f0.duplicate(), g),
            typed_compose2(f1.duplicate(), h),
            &FunKind::Compute,
        );
        assert_eq!(simplified, expected);
    }

    /// Zip distribute places the left operand on both legs, so the two
    /// placements must not share one identity.
    ///
    /// Arms reading the *same* slot are what make the duplication observable:
    /// with `⟨.0, .1⟩` the follow-on product-beta consumes one copy per leg and
    /// the survivors are disjoint, which is why the pipeline boundaries stayed
    /// green over a corpus that never produced this shape. `⟨.0, .0⟩` beta-
    /// reduces to `⟨f0, f0⟩`, leaving both copies of `f0` live.
    #[test]
    fn zip_distribute_yields_unique_node_ids_when_both_arms_read_one_slot() {
        let int_fun = fun_ty(int_ty(), int_ty());
        let int_pair = Type::Tuple(vec![int_ty(), int_ty()]);

        let f0 = var("f0").with_ty(int_fun.clone());
        let f1 = var("f1").with_ty(int_fun.clone());
        let zip1 = zip_pair(f0, f1, &FunKind::Compute);

        // ⟨.0, .0⟩ — simplifying (projections), and not both `id`, so the rule
        // fires; both arms select the *first* component.
        let p0 = Expr::proj_index(0).with_ty(fun_ty(int_pair.clone(), int_ty()));
        let p0_again = Expr::proj_index(0).with_ty(fun_ty(int_pair, int_ty()));
        let zip2 = zip_pair(p0, p0_again, &FunKind::Compute);

        let simplified = simplify(typed_compose2(zip1, zip2));
        crate::ccl::context::check_unique_node_ids(&simplified, "simplify::zip_distribute");
    }

    /// The same guarantee on the shape whose beta-reduction *does* split the two
    /// copies — a regression here would mean the fix moved rather than removed
    /// the duplication.
    #[test]
    fn zip_distribute_yields_unique_node_ids_with_composed_arms() {
        let int_fun = fun_ty(int_ty(), int_ty());
        let int_pair = Type::Tuple(vec![int_ty(), int_ty()]);

        let zip1 = zip_pair(
            var("f0").with_ty(int_fun.clone()),
            var("f1").with_ty(int_fun.clone()),
            &FunKind::Compute,
        );
        let p0 = Expr::proj_index(0).with_ty(fun_ty(int_pair.clone(), int_ty()));
        let p1 = Expr::proj_index(1).with_ty(fun_ty(int_pair, int_ty()));
        let zip2 = zip_pair(
            typed_compose2(p0, var("g").with_ty(int_fun.clone())),
            typed_compose2(p1, var("h").with_ty(int_fun)),
            &FunKind::Compute,
        );

        let simplified = simplify(typed_compose2(zip1, zip2));
        crate::ccl::context::check_unique_node_ids(&simplified, "simplify::zip_distribute");
    }

    /// Zip distribute in n-ary compose: a ≫ ⟨f0, f1⟩ ≫ ⟨.0, .1⟩ ≫ b
    /// where right zip has simplifying arms (both projections)
    #[test]
    fn simplify_zip_distribute_nary_compose() {
        let int_fun = fun_ty(int_ty(), int_ty());
        let int_pair = Type::Tuple(vec![int_ty(), int_ty()]);

        let aa = var("a").with_ty(int_fun.clone());
        let f0 = var("f0").with_ty(int_fun.clone());
        let f1 = var("f1").with_ty(int_fun.clone());
        let zip1 = zip_pair(f0.duplicate(), f1.duplicate(), &FunKind::Compute);

        // Both .0 and .1 are simplifying projections
        let p0 = Expr::proj_index(0).with_ty(fun_ty(int_pair.clone(), int_ty()));
        let p1 = Expr::proj_index(1).with_ty(fun_ty(int_pair.clone(), int_ty()));
        let zip2 = zip_pair(p0, p1, &FunKind::Compute);

        let bb = var("b").with_ty(fun_ty(int_pair, int_ty()));

        let expr = typed_compose(vec![aa.duplicate(), zip1.duplicate(), zip2, bb.duplicate()]);
        let simplified = simplify(expr);

        // Should distribute: ⟨f0 ≫ .0, f1 ≫ .1⟩ then simplify via product_beta to ⟨f0, f1⟩
        let expected = typed_compose(vec![aa, zip1, bb]);
        assert_eq!(simplified, expected);
    }

    /// Zip distribute with composed/projected arms: ⟨f0, f1⟩ ≫ ⟨.0 ≫ id, .1 ≫ id⟩
    /// Both arms are composes starting with projections (simplifying)
    #[test]
    fn simplify_zip_distribute_project_compose_arms() {
        let int_fun = fun_ty(int_ty(), int_ty());
        let int_pair = Type::Tuple(vec![int_ty(), int_ty()]);

        let f0 = var("f0").with_ty(int_fun.clone());
        let f1 = var("f1").with_ty(int_fun.clone());
        let zip1 = zip_pair(f0.duplicate(), f1.duplicate(), &FunKind::Compute);

        // Both arms are composes: projection followed by identity
        let p0 = Expr::proj_index(0).with_ty(fun_ty(int_pair.clone(), int_ty()));
        let p1 = Expr::proj_index(1).with_ty(fun_ty(int_pair, int_ty()));
        let id_fn = id().with_ty(int_fun.clone());

        let p0_id = typed_compose2(p0, id_fn.duplicate());
        let p1_id = typed_compose2(p1, id_fn);
        let zip2 = zip_pair(p0_id, p1_id, &FunKind::Compute);

        let expr = typed_compose2(zip1.duplicate(), zip2);
        let simplified = simplify(expr);

        // Should distribute and simplify back to zip1 via product_beta
        assert_eq!(simplified, zip1);
    }

    /// Zip distribute with composed projection arms (matching full behavior)
    /// ⟨f0, f1⟩ ≫ ⟨.0 ≫ id, .1 ≫ id⟩ (simplifying arms)
    #[test]
    fn simplify_zip_distribute_complex_arms() {
        let int_fun = fun_ty(int_ty(), int_ty());
        let int_pair = Type::Tuple(vec![int_ty(), int_ty()]);

        let f0 = var("f0").with_ty(int_fun.clone());
        let f1 = var("f1").with_ty(int_fun.clone());
        let zip1 = zip_pair(f0.duplicate(), f1.duplicate(), &FunKind::Compute);

        // .0 ≫ id and .1 ≫ id are projections composed with identity (simplifying)
        let p0 = Expr::proj_index(0).with_ty(fun_ty(int_pair.clone(), int_ty()));
        let p1 = Expr::proj_index(1).with_ty(fun_ty(int_pair, int_ty()));
        let id_fn = id().with_ty(int_fun.clone());

        let p0_id = typed_compose2(p0, id_fn.duplicate());
        let p1_id = typed_compose2(p1, id_fn);
        let zip2 = zip_pair(p0_id, p1_id, &FunKind::Compute);

        let expr = typed_compose2(zip1.duplicate(), zip2);
        let simplified = simplify(expr);

        // After distribution: ⟨f0 ≫ (.0 ≫ id), f1 ≫ (.1 ≫ id)⟩
        // After flattening: ⟨f0 ≫ .0 ≫ id, f1 ≫ .1 ≫ id⟩
        // After product_beta: ⟨f0 ≫ id, f1 ≫ id⟩
        // After compose identity: ⟨f0, f1⟩
        assert_eq!(simplified, zip1);
    }
}
