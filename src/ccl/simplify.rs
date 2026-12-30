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
//! [`is_iteration`].  A rule is *unguarded* (✓ — always safe) iff it
//! preserves every sub-expression of the input (and therefore every
//! `iterate` inside any of them).  A *guarded* rule (✗) drops or relocates a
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
//! | Const reduce | `f ≫ g ▷ const` | `g ▷ const` | ✗ (drops `f`) |
//! | Product beta | `⟨f₀, …, fₙ⟩ ≫ .i` (the other components keep the keys) | `fᵢ` | ✗ (drops siblings) |
//! | Literal tuple projection | `(e₀, …, eₙ).i` | `eᵢ` | ✗ (drops siblings) |
//! | CCC universal | `⟨.1, .0 ≫ curry(f)⟩ ≫ apply` | `f` | ✗ (drops structure) |
//! | Exponential beta | `⟨g, curry(h)⟩ ≫ apply` | `⟨id, g⟩ ≫ h` | ✗ (restructures) |
//! | Constant collection | `curry(.1 ≫ L)`, independent inner domain `D` | `const(L restricted to D)` | ✗ (drops structure) |
//! | Exponential eta | `curry(⟨.1, .0 ≫ f⟩ ≫ apply ≫ g)`, `f` a chain | `f ≫ map(g)` | ✗ (drops structure) |
//! | Const-apply | `⟨f, const(g)⟩ ≫ apply` | `f ≫ g` | ✗ (drops `const` wrap) |
//! | Apply-compose | `⟨x, ⟨F, G⟩ ≫ compose⟩ ≫ apply` | `⟨⟨x, F⟩ ≫ apply, G⟩ ≫ apply` | ✗ (restructures) |
//! | Apply-zip | `⟨x, ⟨F, G⟩ ≫ zip⟩ ≫ apply` | `⟨⟨x, F⟩ ≫ apply, ⟨x, G⟩ ≫ apply⟩` | ✗ (duplicates `x`) |
//! | Apply-constant-valued | `⟨x, h ≫ const⟩ ≫ apply` | `h` | ✗ (drops `x`) |
//! | Product eta | `⟨f ≫ .0, f ≫ .1⟩` | `f` | ✗ (collapses) |
//! | Flatten compose | `Compose([…, Compose([…]), …])` | `Compose([…flat…])` | ✓ |
//! | Zip distribute | `⟨f0, f1⟩ ≫ ⟨g, h⟩` (if g,h will simplify), zips of any arity | `⟨⟨f0, f1⟩ ≫ g, ⟨f0, f1⟩ ≫ h⟩` | ✗ (restructures) |
//! | Uncurry of a nest | `(s ≫ curry(g)) ▷ uncurry(n)` and the forms in [`UncurryCurried`] | `⟨⟨.0 ≫ s, .1⟩, .2, …⟩ ≫ (g ▷ uncurry(n − 1))` | ✗ (drops structure) |
//! | ANF morphism binding | `let x = 𝑚 in 𝑏` (`x` an ANF temp, `𝑚` a morphism, used once) | `𝑏[x := 𝑚]` | ✓ |

use crate::ccl::Duplicate;
use crate::ccl::ccl_utils::{
    PredMemo, apply_primitive, count_free, is_builtin, walk_held_terms_mut,
};
use crate::ccl::infer::solver::Closed;
use crate::ccl::lambda_elim::{id, strength_over, zip_of, zip_pair};
use crate::ccl::matching::{self, as_curry, as_zip, is_proj_idx};
use crate::ccl::provenance::RewriteLabel;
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
/// `ConstReduce`, re-stamps the dropped operand's *domain* — refinement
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
    // respelled type denotes the same set (`ProductBeta`). A former propagation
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
/// [`ExponentialEta`] fires its composite with eta instead, which discharges
/// the curry rather than splitting it.
///
/// Returns `true` if any rule fired.
fn apply_simplification_rules(expr: &mut Expr, contains_iteration: bool) -> bool {
    let mut rules = Simplifier::new(expr, contains_iteration);
    rules.apply::<ComposeIdentity>();
    rules.apply::<FlattenCompose>();
    rules.apply::<PartialLookup>();
    rules.apply::<ComposeConstantFunction>();
    rules.apply::<LetMorphismInline>();
    rules.apply::<ComposeWithStrength>();
    rules.apply::<MapDomainOfIteration>();
    rules.apply::<ConstReduce>();
    rules.apply::<ProductBeta>();
    rules.apply::<LiteralTupleProjection>();
    rules.apply::<UncurryCurried>();
    rules.apply::<CccUniversal>();
    rules.apply::<ExponentialBeta>();
    rules.apply::<ConstantCollection>();
    rules.apply::<ExponentialEta>();
    rules.apply::<ConstApply>();
    rules.apply::<ApplyCompose>();
    rules.apply::<ApplyZip>();
    rules.apply::<ApplyConstantValued>();
    rules.apply::<ProductEta>();
    rules.apply::<ZipDistributeCompose>();
    rules.changed
}

/// A rule that can discard an iteration would strand its source. The policy
/// determines whether the rule may run on a subtree containing one.
#[derive(Clone, Copy, PartialEq, Eq)]
enum IterationPolicy {
    PreservesIteration,
    RequiresPure,
}

/// A match establishes every condition for rewriting while the candidate
/// is borrowed. The bindings carry the facts the rule needs after it takes
/// ownership of the candidate.
trait RewriteRule {
    const LABEL: RewriteLabel;
    const ITERATION: IterationPolicy;

    type Bindings;

    fn match_expr(expr: &Expr) -> Option<Self::Bindings>;

    fn rewrite(expr: Expr, bindings: Self::Bindings) -> Expr;
}

/// One pass over a single expression. Each rule sees the result of earlier
/// rewrites. The iteration flag from `simplify_once` stays valid because every
/// rule allowed on an iteration preserves its sources.
struct Simplifier<'a> {
    expr: &'a mut Expr,
    contains_iteration: bool,
    changed: bool,
}

impl<'a> Simplifier<'a> {
    fn new(expr: &'a mut Expr, contains_iteration: bool) -> Self {
        Self {
            expr,
            contains_iteration,
            changed: false,
        }
    }

    fn apply<R: RewriteRule>(&mut self) {
        if self.contains_iteration && R::ITERATION == IterationPolicy::RequiresPure {
            return;
        }

        // Matching can construct terms while checking dependent types. Recording
        // covers both phases so new nodes inherit the original expression's id
        // as their provenance parent. Promoted children keep their own ids.
        let _recording = crate::ccl::provenance::enter(
            self.expr.node_id(),
            R::LABEL,
            crate::ccl::provenance::Nature::Machinery,
        );
        let Some(bindings) = R::match_expr(self.expr) else {
            return;
        };
        let before = (cfg!(debug_assertions)
            && R::ITERATION == IterationPolicy::PreservesIteration)
            .then(|| iteration_ids(self.expr));
        *self.expr = R::rewrite(take(self.expr), bindings);
        self.changed = true;
        if let Some(before) = before {
            debug_assert_eq!(
                iteration_ids(self.expr),
                before,
                "{} must preserve the identity and multiplicity of every iteration source",
                R::LABEL,
            );
        }
    }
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
/// Top-level compose patterns use [`PairRule`] instead.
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
    let ty = composition_type(&elts);
    Expr::compose(elts).with_ty(ty)
}

fn composition_type(elts: &[impl std::borrow::Borrow<Expr>]) -> Type {
    if let [one] = elts {
        return one.borrow().ty.clone();
    }
    // The chain's type by the one rule for chains ([`crate::ccl::ccl_utils::chain_type`]): a
    // last morphism whose codomain reads its own binder is read at each position.
    match (
        elts.first().map(|e| e.borrow().ty.clone()),
        elts.last().and_then(|e| e.borrow().ty.codomain()),
    ) {
        (Some(head), Some(codomain)) => match (head.domain(), head.fun_kind()) {
            (Some(domain), Some(fun_kind))
                if !domain.is_unresolved() && !codomain.is_unresolved() =>
            {
                crate::ccl::ccl_utils::chain_type(elts, fun_kind.clone())
            }
            _ => Type::Hole,
        },
        _ => Type::Hole,
    }
}

/// Split a [`TypedExprNode::Compose`] into `(prefix, last)` if it has ≥ 2 elements.
///
/// Used by [`ProductEta`] to match n-ary compose arms like `[f, .0]`.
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

/// A rule over adjacent steps in a composition. The first matching pair
/// supplies both owned steps. All other steps stay in their original order.
trait PairRule {
    const LABEL: RewriteLabel;
    const ITERATION: IterationPolicy;

    fn matches(left: &Expr, right: &Expr) -> bool;

    fn rewrite_pair(left: Expr, right: Expr, mint_kind: &FunKind) -> Vec<Expr>;
}

impl<R: PairRule> RewriteRule for R {
    const LABEL: RewriteLabel = <R as PairRule>::LABEL;
    const ITERATION: IterationPolicy = <R as PairRule>::ITERATION;

    type Bindings = usize;

    fn match_expr(expr: &Expr) -> Option<usize> {
        let (position, ()) = matching::pairwise(|l, r| R::matches(l, r).then_some(()))(expr)?;
        Some(position)
    }

    fn rewrite(expr: Expr, position: usize) -> Expr {
        rewrite_pair(expr, position, R::rewrite_pair)
    }
}

/// Splices the replacement at the matched pair's position and restores the
/// chain's type and annotation, including when a single element remains.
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
fn rewrite_pair(
    expr: Expr,
    i: usize,
    apply: impl FnOnce(Expr, Expr, &FunKind) -> Vec<Expr>,
) -> Expr {
    let TypedExpr {
        node: TypedExprNode::Compose(mut elts),
        ty,
        user_annotation,
        ..
    } = expr
    else {
        unreachable!("a matched pair belongs to a composition")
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
    let mut expr = if collapsed {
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
    expr
}

// ---------------------------------------------------------------------------
// Individual simplification rules
// ---------------------------------------------------------------------------

/// Compose identity: `… ≫ id ≫ …  ⟹  …` (removes `id` from any position in a compose chain)
struct ComposeIdentity;

impl PairRule for ComposeIdentity {
    const LABEL: RewriteLabel = "simplify.compose_identity";
    const ITERATION: IterationPolicy = IterationPolicy::PreservesIteration;

    fn matches(left: &Expr, right: &Expr) -> bool {
        is_id(left) || is_id(right)
    }

    fn rewrite_pair(left: Expr, right: Expr, _mint_kind: &FunKind) -> Vec<Expr> {
        if is_id(&left) {
            vec![right]
        } else {
            vec![left]
        }
    }
}

/// Whether `source` is a generator's source as `compose_sum_generators` leaves it: a morphism
/// to a sum, or one ending in `unbox`, whose collection is over the witness the sum projects
/// (`σ₁(𝑐)`). The second is read from the term rather than from the projected domain, because a
/// history over a projected domain has that type too and is not a generator's source. A `map`
/// after the `unbox`, which a filter on the generator leaves, keeps its keys. A collection whose
/// domain the enclosing scope refines, as a group's, is the third such source
/// ([`over_a_refined_domain`]).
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
struct ComposeConstantFunction;

impl PairRule for ComposeConstantFunction {
    const LABEL: RewriteLabel = "simplify.compose_constant_function";
    const ITERATION: IterationPolicy = IterationPolicy::PreservesIteration;

    fn matches(left: &Expr, right: &Expr) -> bool {
        fn constant_function(left: &Expr) -> Option<(&Expr, &Expr)> {
            let (source, lifted) = as_zip(left)?;
            if !a_generator_source(source) && !is_id(source) && as_curry(source).is_none() {
                return None;
            }
            Some((source, as_const(lifted)?))
        }
        is_builtin(right, Builtin::Compose) && constant_function(left).is_some()
    }

    fn rewrite_pair(left: Expr, _right: Expr, _mint_kind: &FunKind) -> Vec<Expr> {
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
    }
}

/// Composition with a curried function of the enclosing value, through **strength**:
/// `⟨𝑆, curry(𝑔)⟩ ≫ compose  ⟹  𝑆 ▷ strength_over ≫ map(𝑔)`.
///
/// At each input `𝑥` the left side is `𝑆(𝑥) ≫ (𝑣 ↦ 𝑔(𝑥, 𝑣))`. The right side pairs `𝑥` with
/// each value of `𝑆(𝑥)` under that value's own key ([`Builtin::StrengthOver`]) and maps `𝑔` over
/// the pairs, which is the same collection. `lambda_elim` leaves the left side for a generator
/// over a sum whose element function reads the enclosing scope (`compose_sum_generators`), the
/// counterpart of [`ComposeConstantFunction`]'s shape where the function reads nothing.
/// Conversion has no operator for a bare `compose`, and the right side is combinators it
/// compiles.
///
/// Scoped as [`ComposeConstantFunction`] is, to a generator's source.
struct ComposeWithStrength;

impl PairRule for ComposeWithStrength {
    const LABEL: RewriteLabel = "simplify.compose_with_strength";
    const ITERATION: IterationPolicy = IterationPolicy::PreservesIteration;

    fn matches(left: &Expr, right: &Expr) -> bool {
        fn curried_function(left: &Expr) -> Option<(&Expr, &Expr)> {
            let (source, curried) = as_zip(left)?;
            if !a_generator_source(source) {
                return None;
            }
            Some((source, as_curry(curried)?))
        }
        is_builtin(right, Builtin::Compose) && curried_function(left).is_some()
    }

    fn rewrite_pair(left: Expr, _right: Expr, _mint_kind: &FunKind) -> Vec<Expr> {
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
    }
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
        TypedExprNode::Builtin(Builtin::VariantProject(_)) => true,
        _ => false,
    }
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
/// [`narrows_domain_irrecoverably`] step or a `restrict`, or a chain, a `zip` or a `let` body
/// holding one. A `zip` intersects its arms' keys, so one narrowing arm narrows the pair:
/// `⟨id, 𝑠 ≫ variant_project(𝑐)⟩` holds only the positions tagged `𝑐`.
pub(crate) fn narrows_keys(expr: &Expr) -> bool {
    if narrows_domain_irrecoverably(expr) {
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
        TypedExprNode::Let { body, .. } => narrows_keys(body),
        _ => false,
    }
}

/// Whether the morphism `expr`, composed after a collection, leaves that collection's keys as
/// they were: no key is dropped and none is added.
///
/// An allow-list: a form it does not name is a form the caller leaves alone. It recurses
/// through compose elements and `zip` arms, because a `zip` inner-joins its arms on their keys
/// (`src/interpreter/design-operators.md`, "Tile Operators", on a scrutinee `Case`'s outer-binder
/// arms): one arm that narrows narrows the pair, as `⟨id, s ≫ variant_project(c)⟩` holds
/// only the positions tagged `c`. The literals, projections and lookups it accepts are
/// functions of the key that hold at every key the collection has;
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
        TypedExprNode::Builtin(builtin) => builtin_preserves_domain(builtin),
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
        | Builtin::PlaceWrites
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
struct MapDomainOfIteration;

impl RewriteRule for MapDomainOfIteration {
    const LABEL: RewriteLabel = "simplify.map_domain_of_iteration";
    const ITERATION: IterationPolicy = IterationPolicy::PreservesIteration;

    type Bindings = ();

    fn match_expr(expr: &Expr) -> Option<Self::Bindings> {
        let TypedExprNode::Apply { argument, function } = &expr.node else {
            return None;
        };
        if !is_builtin(function, Builtin::MapDomain) {
            return None;
        }
        let (source, tail): (&Expr, &[Expr]) = match &argument.node {
            TypedExprNode::Compose(elts) => elts.split_first()?,
            _ => (&**argument, &[]),
        };
        if !is_iteration(source)
            || tail
                .iter()
                .any(|step| !preserves_domain(step) || holds_iteration(step))
        {
            return None;
        }
        debug_assert!(
            source.ty == expr.ty,
            "the steps after an iteration preserve its keys, so the iteration has the type of the \
             whole term: {} vs {}",
            source.ty,
            expr.ty,
        );
        Some(())
    }

    fn rewrite(expr: Expr, (): Self::Bindings) -> Expr {
        let argument = into_argument(expr);
        match argument.node {
            TypedExprNode::Compose(mut elts) => elts.swap_remove(0),
            _ => argument,
        }
    }
}

/// Const reduce: `f ≫ g ▷ const  ⟹  g ▷ const` (with updated type)
///
/// When composing with a lifted constant, the constant discards its input and
/// returns the constant value. Therefore, any preceding function `f` has no effect.
/// The type of the resulting `g ▷ const` changes from `codomain(f) → codomain(g)`
/// to `domain(f) → codomain(g)`.
///
/// Operates pairwise in an n-ary compose; trailing elements are preserved.
struct ConstReduce;

impl PairRule for ConstReduce {
    const LABEL: RewriteLabel = "simplify.const_reduce";
    const ITERATION: IterationPolicy = IterationPolicy::RequiresPure;

    fn matches(left: &Expr, right: &Expr) -> bool {
        // A `left ≫ const(g)` collapses to `const(g)` carrying `left`'s *type*
        // domain — sound only when `left` keeps every key, which `narrows_keys` rules
        // on. An outer-binder arm `⟨id, 𝑠 ≫ variant_project(𝑐)⟩ ≫ 𝑒` whose `𝑒` reads only
        // the pair's first half simplifies to `⟨id, 𝑠 ≫ variant_project(𝑐)⟩ ≫ const(𝑔)`, and
        // the `zip` is the arm's gate.
        //
        // A dependent `const(g)`, `(𝑘: 𝐾) ⇒ 𝐶[𝑘]`, is constant in value but not in type: its
        // codomain reads the input `left` delivers, and the rest of the chain speaks that
        // input by `𝑘`'s name. Collapsed, nothing would bind `𝑘`, so it stays a step.
        as_const(right).is_some()
            && !narrows_keys(left)
            && !keys_only_in_the_data(left)
            && !crate::ccl::subst::is_dependent(&right.ty)
    }

    fn rewrite_pair(left: Expr, right: Expr, mint_kind: &FunKind) -> Vec<Expr> {
        // The collapsed constant takes `left`'s domain (see
        // `PairRule` for which kind that makes it).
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
    }
}

/// The removed projection's binder and the components that replace reads of it.
/// A projection with an independent codomain needs no rebinding.
///
/// A dependent projection `.𝑘 : (𝑥 : 𝑃) ⇒ 𝐶(𝑥)` binds `𝑥` over the chain after it, whose
/// types may read `𝑥`. The rule removes both the projection and the pairing, so `𝑥` is bound
/// nowhere after it, and the types that read it read the pairing's value instead
/// ([`crate::ccl::subst::rewrite_pairing_projections`]): simplify keeps each node's type,
/// and a type naming a binder no node binds is not one.
type Rebinding = Option<(Name, Vec<Expr>)>;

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

/// Product beta: `⟨f₀, f₁, …⟩ ≫ .i  ⟹  fᵢ`. The discarded arms must
/// preserve keys. A product holds only the keys every component holds.
struct ProductBeta;

struct ProductBindings {
    position: usize,
    arm: usize,
    rebinding: Rebinding,
}

impl RewriteRule for ProductBeta {
    const LABEL: RewriteLabel = "simplify.product_beta";
    const ITERATION: IterationPolicy = IterationPolicy::RequiresPure;

    type Bindings = ProductBindings;

    fn match_expr(expr: &Expr) -> Option<ProductBindings> {
        let (position, arm) = matching::pairwise(|left, right| {
            let TypedExprNode::Proj(ProjKey::Index(i)) = right.node else {
                return None;
            };
            let arms = as_zip_arms(left)?;
            (i < arms.len()
                && arms
                    .iter()
                    .enumerate()
                    .all(|(j, arm)| j == i || !narrows_keys(arm)))
            .then_some(i)
        })(expr)?;
        // A dependent projection that cannot be rebound blocks this rule
        // at the first eligible pair, even if a later pair could reduce.
        let TypedExprNode::Compose(steps) = &expr.node else {
            unreachable!("product beta matches a pair in a composition")
        };
        // Resolve dependent reads before dismantling the pairing. A pairing
        // without a named input cannot supply the projection's binder.
        let rebinding = match steps[position + 1].ty.peel_refinements() {
            Type::Fun {
                binder: crate::ccl::FunBinder::Whole(x),
                codomain,
                ..
            } if crate::ccl::subst::codomain_depends_on(x, codomain) => {
                let components = crate::ccl::lambda_elim::pairing_components(&steps[position])?;
                Some((x.clone(), components))
            }
            _ => None,
        };
        Some(ProductBindings {
            position,
            arm,
            rebinding,
        })
    }

    fn rewrite(
        expr: Expr,
        ProductBindings {
            position,
            arm,
            rebinding,
        }: ProductBindings,
    ) -> Expr {
        let mut result = rewrite_pair(expr, position, |left, _, _| {
            vec![into_zip_arms(left).swap_remove(arm)]
        });
        rebind_after(&mut result, position + 1, rebinding);
        result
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
///   the outer element. The pair's domain is the type's, so dropping `𝑠` keeps it.
///
/// At `𝑛 > 2` each law pairs the first two keys as it does at `𝑛 = 2` and leaves
/// `uncurry(𝑛 − 1)` of what remains, over that pair beside the other keys: `𝑔` becomes
/// `(⟨…⟩, .2, …, .(𝑛−1)) ▷ zip ≫ (𝑔 ▷ uncurry(𝑛 − 1))`, and the constant inner collection
/// `(.1, …, .(𝑛−1)) ▷ zip ≫ (𝑐 ▷ uncurry(𝑛 − 1))`.
struct UncurryCurried;

enum UncurryTail {
    Constant,
    Curried,
    Composed,
}

struct UncurryBindings {
    tail: UncurryTail,
    parts: Vec<Type>,
    value: Type,
}

impl RewriteRule for UncurryCurried {
    const LABEL: RewriteLabel = "simplify.uncurry_curried";
    const ITERATION: IterationPolicy = IterationPolicy::RequiresPure;

    type Bindings = UncurryBindings;

    fn match_expr(expr: &Expr) -> Option<Self::Bindings> {
        let TypedExprNode::Apply { argument, function } = &expr.node else {
            return None;
        };
        let TypedExprNode::Builtin(Builtin::Uncurry(n)) = function.node else {
            return None;
        };
        let domain = expr.ty.domain()?;
        let Type::Tuple(parts) = domain.peel_refinements() else {
            return None;
        };
        if n < 2 || parts.len() != n {
            return None;
        }
        let steps = match &argument.node {
            TypedExprNode::Compose(steps) => steps.as_slice(),
            _ => std::slice::from_ref(argument.as_ref()),
        };
        let tail = match steps {
            // Dropping the outer collection would lose keys only it enumerates.
            [.., last] if as_const(last).is_some() && !keys_only_in_the_data(expr) => {
                UncurryTail::Constant
            }
            [.., last] if as_curry(last).is_some() => UncurryTail::Curried,
            [.., pair, compose]
                if is_builtin(compose, Builtin::Compose)
                    && as_zip(pair)
                        .is_some_and(|(t, g)| as_const(t).is_some() && as_curry(g).is_some()) =>
            {
                UncurryTail::Composed
            }
            _ => return None,
        };
        Some(UncurryBindings {
            tail,
            parts: parts.clone(),
            value: expr.ty.codomain()?,
        })
    }

    fn rewrite(expr: Expr, UncurryBindings { tail, parts, value }: Self::Bindings) -> Expr {
        let ty = expr.ty;
        let n = parts.len();
        let TypedExprNode::Apply { argument, .. } = expr.node else {
            unreachable!("uncurrying matches an application")
        };
        let (mut elts, last) = match argument.node {
            TypedExprNode::Compose(mut elts) => {
                let last = elts.pop().expect("a matched uncurry has a final step");
                (elts, last)
            }
            _ => (Vec::new(), *argument),
        };
        let keys = Type::Tuple(parts.clone());
        let proj =
            |i: usize| Expr::proj_index(i).with_ty(Type::fun(keys.clone(), parts[i].clone()));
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

        let (t, g) = match tail {
            UncurryTail::Constant => {
                let read = if n == 2 {
                    proj(1)
                } else {
                    zip_of((1..n).map(proj).collect(), &kind)
                };
                let inner = flattened(into_argument(last), n - 1, &parts[2..]);
                return Expr::compose(vec![read, inner]).with_ty(ty);
            }
            UncurryTail::Curried => (None, into_argument(last)),
            UncurryTail::Composed => {
                let (t, curried) = into_zip(
                    elts.pop()
                        .expect("a composed curry ends in a zip and compose"),
                );
                (Some(into_argument(t)), into_argument(curried))
            }
        };
        let g = flattened(g, n - 1, &parts[2..]);
        if n == 2 && elts.is_empty() && t.is_none() {
            return g.with_ty(ty);
        }
        let read = |p: Expr, through: Option<Expr>| match through {
            None => p,
            Some(c) => {
                let c_codomain = c.ty.codomain().unwrap_or(Type::Hole);
                Expr::compose(vec![p, c]).with_ty(Type::fun(keys.clone(), c_codomain))
            }
        };
        let s = match <[Expr; 1]>::try_from(elts) {
            Ok([only]) => Some(only),
            Err(elts) if elts.is_empty() => None,
            Err(elts) => {
                let s_ty = match (
                    elts.first().and_then(|e| e.ty.domain()),
                    elts.last().and_then(|e| e.ty.codomain()),
                ) {
                    (Some(d), Some(c)) => Type::fun(d, c),
                    _ => Type::Hole,
                };
                Some(Expr::compose(elts).with_ty(s_ty))
            }
        };
        let pairing = zip_pair(read(proj(0), s), read(proj(1), t), &kind);
        let reshaped = if n == 2 {
            pairing
        } else {
            zip_of(
                std::iter::once(pairing).chain((2..n).map(proj)).collect(),
                &kind,
            )
        };
        Expr::compose(vec![reshaped, g]).with_ty(ty)
    }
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
struct LiteralTupleProjection;

impl RewriteRule for LiteralTupleProjection {
    const LABEL: RewriteLabel = "simplify.literal_tuple_projection";
    const ITERATION: IterationPolicy = IterationPolicy::RequiresPure;

    type Bindings = usize;

    fn match_expr(expr: &Expr) -> Option<Self::Bindings> {
        let TypedExprNode::Apply { argument, function } = &expr.node else {
            return None;
        };
        let TypedExprNode::Proj(ProjKey::Index(i)) = function.node else {
            return None;
        };
        let TypedExprNode::Tuple(elts) = &argument.node else {
            return None;
        };
        (i < elts.len()).then_some(i)
    }

    fn rewrite(expr: Expr, index: Self::Bindings) -> Expr {
        let TypedExprNode::Tuple(mut elts) = into_argument(expr).node else {
            unreachable!("literal projection matches a tuple argument")
        };
        elts.swap_remove(index)
    }
}

/// CCC universal property: `⟨.1, .0 ≫ curry(f)⟩ ≫ apply  ⟹  f`
struct CccUniversal;

impl PairRule for CccUniversal {
    const LABEL: RewriteLabel = "simplify.ccc_universal";
    const ITERATION: IterationPolicy = IterationPolicy::RequiresPure;

    fn matches(left: &Expr, right: &Expr) -> bool {
        is_builtin(right, Builtin::Apply)
            && as_zip(left).is_some_and(|(l, r)| {
                is_proj_idx(l, 1)
                    && as_compose(r)
                        .is_some_and(|(cl, cr)| is_proj_idx(cl, 0) && as_curry(cr).is_some())
            })
    }

    fn rewrite_pair(left: Expr, _apply: Expr, _mint_kind: &FunKind) -> Vec<Expr> {
        let (_, r) = into_zip(left);
        let mut r_elts = into_compose(r);
        vec![into_argument(r_elts.pop().unwrap())]
    }
}

/// Exponential beta: `⟨g, curry(h)⟩ ≫ apply  ⟹  ⟨id, g⟩ ≫ h`
struct ExponentialBeta;

impl PairRule for ExponentialBeta {
    const LABEL: RewriteLabel = "simplify.exponential_beta";
    const ITERATION: IterationPolicy = IterationPolicy::RequiresPure;

    fn matches(left: &Expr, right: &Expr) -> bool {
        is_builtin(right, Builtin::Apply)
            && as_zip(left).is_some_and(|(_, r)| as_curry(r).is_some())
    }

    fn rewrite_pair(left: Expr, _apply: Expr, mint_kind: &FunKind) -> Vec<Expr> {
        let (g, curry_h) = into_zip(left);
        let h = into_argument(curry_h);
        // Type id: A → A where A = domain(g).  Type zip(id, g): A → (A, B)
        // where g: A → B.  Both fall back to Hole if g has no concrete type.
        //
        // Both are minted, and both span `g`'s domain, so they take
        // `mint_kind` (see `PairRule`). `id` is the unit of
        // composition and has no kind of its own to lend, and a bare `Compute`
        // here reaches the tuple type the zip built-in is applied at. The kind
        // the pair carries is declared rather than read off an operand:
        // `zip_pair_ty` takes it as an argument, and reads the domain off the
        // first, the binder off either, so a dependent `g`'s binder rides the pair:
        // product β reads it there to rebind the chain after the pair
        // (`ProductBeta`).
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
    }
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
struct PartialLookup;

impl PairRule for PartialLookup {
    const LABEL: RewriteLabel = "simplify.partial_lookup";
    const ITERATION: IterationPolicy = IterationPolicy::PreservesIteration;

    fn matches(left: &Expr, right: &Expr) -> bool {
        is_builtin(right, Builtin::LookupChecked)
            && as_zip(left).is_some_and(|(l, _)| as_const(l).is_some())
    }

    fn rewrite_pair(left: Expr, mut lookup: Expr, mint_kind: &FunKind) -> Vec<Expr> {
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
    }
}

/// A-normalization's morphism binding: `let x = 𝑚 in 𝑏  ⟹  𝑏[x := 𝑚]`, where `x` is an
/// A-normalization temp ([`Name::is_anf_temp`]), `𝑚` is function-typed, and `x` occurs
/// once in `𝑏`.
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
/// ▷ users` becomes `let x = .0 in x ≫ users`. The binder kind scopes the rule to that
/// case. A source binding (`let s = source(…)`) and a recurrence carrier (`let __hist =
/// Transact{…}`) are recognized by their binding, and substituting either one away
/// strands the consumer that recognizes it.
///
/// **One occurrence** makes the rewrite a move rather than a copy, so it duplicates
/// nothing and drops nothing — which is what makes it safe on a subtree holding an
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
struct LetMorphismInline;

impl RewriteRule for LetMorphismInline {
    const LABEL: RewriteLabel = "simplify.let_morphism_inline";
    const ITERATION: IterationPolicy = IterationPolicy::PreservesIteration;

    type Bindings = ();

    fn match_expr(expr: &Expr) -> Option<Self::Bindings> {
        let TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } = &expr.node
        else {
            return None;
        };
        (binding.name.is_anf_temp()
            && matches!(bound_expr.ty, Type::Fun { .. })
            && count_free(&binding.name, body) == 1)
            .then_some(())
    }

    fn rewrite(expr: Expr, (): Self::Bindings) -> Expr {
        let TypedExprNode::Let {
            binding,
            bound_expr,
            mut body,
        } = expr.node
        else {
            unreachable!("morphism inlining matches a let binding")
        };
        crate::ccl::subst::Subst::discharge_in_place(&mut body, &binding.name, &bound_expr);
        *body
    }
}

/// Const-apply: `⟨f, const(g)⟩ ≫ apply  ⟹  f ≫ g`
struct ConstApply;

impl PairRule for ConstApply {
    const LABEL: RewriteLabel = "simplify.const_apply";
    const ITERATION: IterationPolicy = IterationPolicy::RequiresPure;

    fn matches(left: &Expr, right: &Expr) -> bool {
        is_builtin(right, Builtin::Apply)
            && as_zip(left).is_some_and(|(_, r)| as_const(r).is_some())
    }

    fn rewrite_pair(left: Expr, _apply: Expr, _mint_kind: &FunKind) -> Vec<Expr> {
        let (f, const_g) = into_zip(left);
        vec![f, into_argument(const_g)]
    }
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
/// With [`ApplyZip`], [`ApplyConstantValued`] and [`ConstApply`], these are
/// the exponential's β-laws for the combinators lambda elimination writes where an
/// application's function reads the parameter. Together they return such an application to
/// first order wherever its source was first order.
struct ApplyCompose;

impl PairRule for ApplyCompose {
    const LABEL: RewriteLabel = "simplify.apply_compose";
    const ITERATION: IterationPolicy = IterationPolicy::RequiresPure;

    fn matches(left: &Expr, right: &Expr) -> bool {
        is_builtin(right, Builtin::Apply)
            && as_zip(left).is_some_and(|(_, m)| as_paired_functions(m, Builtin::Compose).is_some())
    }

    fn rewrite_pair(left: Expr, _apply: Expr, mint_kind: &FunKind) -> Vec<Expr> {
        let (x, m) = take_zip(left);
        let (f, g) = take_zip(take_compose_head(m));
        vec![applied(applied(x, f, mint_kind), g, mint_kind)]
    }
}

/// Apply of a paired function: `⟨𝑥, ⟨𝐹, 𝐺⟩ ≫ zip⟩ ≫ apply  ⟹  ⟨⟨𝑥, 𝐹⟩ ≫ apply, ⟨𝑥, 𝐺⟩ ≫ apply⟩`
struct ApplyZip;

impl PairRule for ApplyZip {
    const LABEL: RewriteLabel = "simplify.apply_zip";
    const ITERATION: IterationPolicy = IterationPolicy::RequiresPure;

    fn matches(left: &Expr, right: &Expr) -> bool {
        is_builtin(right, Builtin::Apply)
            && as_zip(left).is_some_and(|(_, m)| as_paired_functions(m, Builtin::Zip).is_some())
    }

    fn rewrite_pair(left: Expr, _apply: Expr, mint_kind: &FunKind) -> Vec<Expr> {
        let (x, m) = take_zip(left);
        let (f, g) = take_zip(take_compose_head(m));
        // Both legs read `𝑥`, so the second takes a copy of its own.
        let x_again = x.duplicate();
        vec![zip_pair(
            applied(x, f, mint_kind),
            applied(x_again, g, mint_kind),
            mint_kind,
        )]
    }
}

/// Apply of a constant-valued function: `⟨𝑥, ℎ ≫ const⟩ ≫ apply  ⟹  ℎ`
///
/// `ℎ ≫ const` sends each input to the function constantly `ℎ`'s value there, so applying it
/// to anything gives that value. The rule drops `𝑥`, so it does not fire where `𝑥` drops keys
/// ([`narrows_keys`]): the pair holds only the keys `𝑥` holds.
struct ApplyConstantValued;

impl PairRule for ApplyConstantValued {
    const LABEL: RewriteLabel = "simplify.apply_constant_valued";
    const ITERATION: IterationPolicy = IterationPolicy::RequiresPure;

    fn matches(left: &Expr, right: &Expr) -> bool {
        is_builtin(right, Builtin::Apply)
                && as_zip(left).is_some_and(|(x, _)| !narrows_keys(x))
                && as_zip(left).is_some_and(|(_, m)| {
                    matches!(&m.node, TypedExprNode::Compose(elts)
                        if elts.len() >= 2 && elts.last().is_some_and(|c| is_builtin(c, Builtin::Const)))
                })
    }

    fn rewrite_pair(left: Expr, _apply: Expr, _mint_kind: &FunKind) -> Vec<Expr> {
        let (_, m) = take_zip(left);
        let TypedExprNode::Compose(mut elts) = m.node else {
            unreachable!("matched a compose")
        };
        elts.pop();
        elts
    }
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
struct ProductEta;

impl RewriteRule for ProductEta {
    const LABEL: RewriteLabel = "simplify.product_eta";
    const ITERATION: IterationPolicy = IterationPolicy::RequiresPure;

    type Bindings = ();

    fn match_expr(expr: &Expr) -> Option<Self::Bindings> {
        let (left, right) = as_zip(expr)?;
        let (lpfx, lp) = compose_split_last(left)?;
        let (rpfx, rp) = compose_split_last(right)?;
        (is_proj_idx(lp, 0)
            && is_proj_idx(rp, 1)
            && lpfx == rpfx
            && matches!(lp.ty.domain(), Some(Type::Tuple(ts)) if ts.len() == 2))
        .then_some(())
    }

    fn rewrite(expr: Expr, (): Self::Bindings) -> Expr {
        let ty = expr.ty.clone();
        let (left, _) = into_zip(expr);
        let mut steps = into_compose(left);
        steps.pop();
        let prefix = if steps.len() == 1 {
            steps.pop().unwrap()
        } else {
            Expr::compose(steps)
        };
        prefix.with_ty(ty)
    }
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
struct ZipDistributeCompose;

impl PairRule for ZipDistributeCompose {
    const LABEL: RewriteLabel = "simplify.zip_distribute_compose";
    const ITERATION: IterationPolicy = IterationPolicy::RequiresPure;

    fn matches(left: &Expr, right: &Expr) -> bool {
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

        // Match: left is a zip, right is a zip with simplifying arms
        // But don't match if both arms are just id (which would create unnecessary complexity)
        as_zip_arms(left).is_some() && is_simplifying_zip(right)
    }

    fn rewrite_pair(left: Expr, right: Expr, mint_kind: &FunKind) -> Vec<Expr> {
        // Each distributed arm is the chain `left ≫ arm`, typed by the rule for chains
        // ([`crate::ccl::ccl_utils::chain_type`]) at the kind a minted morphism takes (see
        // `PairRule`).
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
    }
}

/// Planning lifts each independent domain predicate onto the pair through `.1`.
/// Runtime gates stay inside the conditional's disjoint join, even for one arm.
/// Planning folds those joins only after pairing the remaining curries.
fn is_inner_domain_filter(filter: &Expr) -> bool {
    matches!(&filter.node, TypedExprNode::Apply { argument, function }
        if is_builtin(function, Builtin::FilterValues)
            && matches!(&argument.node, TypedExprNode::Compose(steps)
                if steps.first().is_some_and(|p| is_proj_idx(p, 1))))
}

/// `curry(.1 ≫ L)` shares one collection across the enclosing rows. A new
/// independent filter narrows the shared collection through the same cast as
/// a filtered comprehension. Planning may already have emitted the filter on
/// the pair, in which case the domain must account for each emitted filter.
struct ConstantCollection;

impl RewriteRule for ConstantCollection {
    const LABEL: RewriteLabel = "simplify.constant_collection";
    const ITERATION: IterationPolicy = IterationPolicy::RequiresPure;

    type Bindings = Option<Type>;

    fn match_expr(expr: &Expr) -> Option<Self::Bindings> {
        let TypedExprNode::Compose(steps) = &as_curry(expr)?.node else {
            return None;
        };
        let [filters @ .., projection, collection] = steps.as_slice() else {
            return None;
        };
        if !is_proj_idx(projection, 1)
            || !matches!(collection.ty.fun_kind(), Some(FunKind::Data(None)))
            || crate::ccl::subst::is_dependent(crate::ccl::generalize::opened(&expr.ty))
        {
            return None;
        }
        let result = expr.ty.codomain()?;
        let domain = result.domain()?;
        let narrow = result != collection.ty;
        if narrow {
            let from = collection.ty.domain()?;
            if !matches!(result.fun_kind(), Some(FunKind::Data(None)))
                || collection.ty.codomain() != result.codomain()
                || from.peel_refinements() != domain.peel_refinements()
                || from.refinements().len() >= domain.refinements().len()
                || !from
                    .refinements()
                    .iter()
                    .all(|r| domain.refinements().contains(r))
                || domain
                    .refinements()
                    .iter()
                    .any(|r| r.is_collection_membership())
            {
                return None;
            }
        }
        if !filters.is_empty()
            && (!filters.iter().all(is_inner_domain_filter)
                || filters.len()
                    != domain
                        .refinements()
                        .iter()
                        .filter(|r| !r.is_collection_membership())
                        .count())
        {
            return None;
        }
        Some(narrow.then_some(result))
    }

    fn rewrite(expr: Expr, narrowed: Self::Bindings) -> Expr {
        let ty = expr.ty.clone();
        let mut collection = into_compose(into_argument(expr))
            .pop()
            .expect("the matched composition ends in a collection");
        if let Some(result) = narrowed {
            collection =
                crate::ccl::ccl_utils::make_cast(collection, result.clone()).with_ty(result);
        }
        apply_primitive(collection, Builtin::Const, ty)
    }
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
/// is what [`ExponentialBeta`] matches on, and here no curry survives.
///
/// A projecting inner comprehension over a group (`sum([s.amount for s in g])`)
/// reaches operator conversion only through this rule: λ-elimination closes the
/// inner lambda over both binders and re-splits it with `curry`, for which
/// operator conversion has no arm.
struct ExponentialEta;

impl RewriteRule for ExponentialEta {
    const LABEL: RewriteLabel = "simplify.exponential_eta";
    const ITERATION: IterationPolicy = IterationPolicy::RequiresPure;

    type Bindings = EtaTypes;

    fn match_expr(expr: &Expr) -> Option<EtaTypes> {
        use matching::{Steps, compose, curry, proj, remaining, skip, then, zip};
        let (path, _) = curry(compose(then(
            zip(proj(1), compose(skip(proj(0), Some))),
            skip(|e| is_builtin(e, Builtin::Apply), remaining),
        )))(expr)?;
        match path {
            Steps::Flat(steps) => eta_types(steps, &expr.ty),
            Steps::Nested(steps) => eta_types(steps.as_slice(), &expr.ty),
        }
    }

    fn rewrite(
        expr: Expr,
        EtaTypes {
            keep,
            path_ty,
            behind,
        }: EtaTypes,
    ) -> Expr {
        // Both structural matching and dependent typing have succeeded. Reuse
        // the body's array for the suffix and the second zip arm's for the path.
        let curry_ty = expr.ty;
        let TypedExprNode::Apply { argument, .. } = expr.node else {
            unreachable!("exponential eta matches a curry")
        };
        let mut suffix = flat_chain(into_compose(*argument));
        let zip = suffix
            .drain(..2)
            .next()
            .expect("the curry body starts with a zip and apply");
        let (_, arm) = into_zip(zip);
        let mut path = match arm.node {
            TypedExprNode::Compose(parts) => {
                let mut path = flat_chain(parts);
                path.remove(0);
                path
            }
            _ => Vec::new(),
        };
        suffix.splice(..0, path.drain(keep..).map(into_argument));
        let f = match path.len() {
            0 => None,
            1 => Some(path.pop().unwrap().with_ty(path_ty)),
            _ => Some(Expr::compose(path).with_ty(path_ty)),
        };
        // **A curry whose collection is narrower than its argument keeps a node to say so.**
        // A filtered inner comprehension over the outer binder moves the filter onto the
        // pair's `.1` binder (`lambda_elim`, the cast-wrapped lambda), so the curried
        // collection is the argument restricted to `{𝐷 | 𝑝}` and only `curry_ty` records it.
        // With 𝑓 and the suffix both absent the rewrite would leave `id`, which
        // `ComposeIdentity` removes, and the filter would be gone. `map(id)` carries the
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
        match (f, mapped) {
            (Some(f), Some(mapped)) => Expr::compose(vec![f, mapped]).with_ty(curry_ty),
            (Some(f), None) => f,
            (None, Some(mapped)) => mapped,
            (None, None) => id().with_ty(curry_ty),
        }
    }
}

struct EtaTypes {
    keep: usize,
    path_ty: Type,
    behind: Option<(Type, bool)>,
}

/// The path length before the lookup, its type and the optional map type.
/// A filter can read the collection before trailing element maps. In that
/// case the lookup keeps the prefix and the value predicate takes the maps.
fn eta_types(path: &[impl std::borrow::Borrow<Expr>], curry_ty: &Type) -> Option<EtaTypes> {
    if path.is_empty() {
        return Some(EtaTypes {
            keep: 0,
            path_ty: Type::Hole,
            behind: None,
        });
    }
    let mut ty = composition_type(path);
    match restate_behind(path, &mut ty, curry_ty) {
        Restated::As(map, narrow) => {
            return Some(EtaTypes {
                keep: path.len(),
                path_ty: ty,
                behind: Some((map, narrow)),
            });
        }
        Restated::Unnamed => {
            return Some(EtaTypes {
                keep: path.len(),
                path_ty: ty,
                behind: None,
            });
        }
        Restated::Unspellable => {}
    }
    let element_map = |e: &Expr| {
        matches!(&e.node,
        TypedExprNode::Apply { argument, function }
        if is_builtin(function, Builtin::Map) && preserves_domain(argument))
    };
    let keep = path.iter().rposition(|e| !element_map(e.borrow()))? + 1;
    if keep == path.len() {
        return None;
    }
    let mut ty = composition_type(&path[..keep]);
    let Restated::As(map, true) = restate_behind(&path[..keep], &mut ty, curry_ty) else {
        return None;
    };
    Some(EtaTypes {
        keep,
        path_ty: ty,
        behind: Some((map, true)),
    })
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
fn restate_behind(
    steps: &[impl std::borrow::Borrow<Expr>],
    ty: &mut Type,
    curry_ty: &Type,
) -> Restated {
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
    } = ty
    else {
        return Restated::Unnamed;
    };
    *binder = crate::ccl::FunBinder::Whole(x.clone());
    let fun_kind = fun_kind.clone();
    let Some(f_codomain) = ty.codomain() else {
        return Restated::Unnamed;
    };
    let input = crate::ccl::subst::open_codomain(ty, &f_codomain);
    let narrowed = result.domain() != input.domain();
    let c = Name::fresh("__curried");
    // `map` receives `𝑥 ▷ 𝑓`, so its result reads that value through its own binder: a read
    // of `𝑥 ▷ 𝑓` in 𝑅 is `c` (`src/ccl/design/ir.md`, "Every stored type is well-scoped").
    let _g = crate::ccl::provenance::enter(
        steps[0].borrow().node_id(),
        "simplify.restate_mapped_input",
        crate::ccl::provenance::Nature::Machinery,
    );
    let binder = Expr::var(&c).with_ty(input.clone());
    fn restate(
        term: &mut Expr,
        x: &Name,
        path: &[impl std::borrow::Borrow<Expr>],
        binder: &Expr,
    ) -> bool {
        use matching::{apply, prefix, remaining};
        let input = |e: &Expr| matches!(&e.node, TypedExprNode::Var(n) if n == x);
        let matched = apply(input, prefix(path, remaining))(term);
        if let Some(len) = matched {
            *term = if len == 0 {
                binder.duplicate()
            } else {
                // Walk back from the last application until the matched suffix
                // is exhausted, even when it starts inside a composition.
                let mut suffix = Vec::with_capacity(len);
                let mut cursor = &mut *term;
                while suffix.len() < len {
                    let TypedExprNode::Apply { argument, function } = &mut cursor.node else {
                        unreachable!("the matched application contains its entire suffix")
                    };
                    let step = take(function);
                    match step.node {
                        TypedExprNode::Compose(parts) => {
                            suffix.extend(
                                flat_chain(parts).into_iter().rev().take(len - suffix.len()),
                            );
                        }
                        _ => suffix.push(step),
                    }
                    cursor = argument;
                }
                suffix.reverse();
                for step in &mut suffix {
                    restate(step, x, path, binder);
                }
                Expr::apply(binder.duplicate(), collapse_compose(suffix)).with_ty(term.ty.clone())
            };
            return true;
        }
        let mut changed = false;
        term.walk_children_mut(|child| changed |= restate(child, x, path, binder));
        changed
    }
    let mut result = result;
    let memo = PredMemo::default();
    walk_held_terms_mut(&mut result, &memo, &(), &mut |term, _| {
        restate(term, x, steps, &binder)
    });
    let map_ty = Type::pi_kinded(c, input, result, fun_kind);
    // A read of 𝑥 left in `map`'s type is one `map`'s input does not carry unless its type
    // determines it, as a collection's domain that `map` keeps does
    // (`crate::ccl::generalize::generalizes`).
    if !crate::ccl::generalize::generalizes(&map_ty, &|n| n == x) {
        return Restated::Unspellable;
    }
    Restated::As(map_ty, narrowed)
}

/// Owned counterpart of the composition matcher. Flat chains keep their
/// backing array. A nested chain moves its leaves into one array in order.
fn flat_chain(steps: Vec<Expr>) -> Vec<Expr> {
    fn append(steps: Vec<Expr>, out: &mut Vec<Expr>) {
        for step in steps {
            match step.node {
                TypedExprNode::Compose(inner) => append(inner, out),
                _ => out.push(step),
            }
        }
    }
    if steps
        .iter()
        .all(|e| !matches!(e.node, TypedExprNode::Compose(_)))
    {
        return steps;
    }
    let mut flat = Vec::with_capacity(steps.len());
    append(steps, &mut flat);
    flat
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
struct FlattenCompose;

impl RewriteRule for FlattenCompose {
    const LABEL: RewriteLabel = "simplify.flatten_compose";
    const ITERATION: IterationPolicy = IterationPolicy::PreservesIteration;

    type Bindings = ();

    fn match_expr(expr: &Expr) -> Option<Self::Bindings> {
        let TypedExprNode::Compose(elts) = &expr.node else {
            return None;
        };
        elts.iter()
            .any(|e| matches!(e.node, TypedExprNode::Compose(_)))
            .then_some(())
    }

    fn rewrite(expr: Expr, (): Self::Bindings) -> Expr {
        let TypedExpr {
            node: TypedExprNode::Compose(elts),
            ty,
            user_annotation,
            ..
        } = expr
        else {
            unreachable!("flattening matches a composition containing a composition")
        };
        let mut flat = Expr::compose(flat_chain(elts)).with_ty(ty);
        flat.user_annotation = user_annotation;
        flat
    }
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

    fn apply_rule<R: RewriteRule>(expr: &mut Expr) -> bool {
        let contains_iteration = holds_iteration(expr);
        let mut rules = Simplifier::new(expr, contains_iteration);
        rules.apply::<R>();
        rules.changed
    }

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

    #[test]
    fn product_beta_moves_the_selected_arm_without_copying_its_subtree() {
        let selected = typed_const(Expr::lit(Lit::int(7)).with_ty(int_ty()), int_ty());
        let id = selected.node_id();
        let allocation = std::ptr::from_ref(as_const(&selected).unwrap());
        let other = || var("f").with_ty(fun_ty(int_ty(), int_ty()));
        let zip = zip_of(vec![other(), other(), selected], &FunKind::Compute);
        let proj = Expr::proj_index(2).with_ty(fun_ty(Type::Tuple(vec![int_ty(); 3]), int_ty()));
        let mut expr = typed_compose2(zip, proj);
        assert!(apply_rule::<ProductBeta>(&mut expr));
        assert_eq!(expr.node_id(), id);
        assert_eq!(std::ptr::from_ref(as_const(&expr).unwrap()), allocation);
    }

    #[test]
    fn product_beta_can_only_rebind_a_dependent_suffix_with_a_named_input() {
        let input = Name::fresh("input");
        let pair = Name::fresh("pair");
        let flag = Type::Base(BaseType::Bool);
        let tuple = Type::Tuple(vec![flag.clone(), int_ty()]);
        let predicate = Expr::projection_of(&Expr::var(&pair).with_ty(tuple.clone()), 0);
        let refined = Type::refined_one(
            int_ty(),
            crate::ccl::Refinement::born(std::rc::Rc::new(predicate)),
        );
        let chain = |flag_ty| {
            let zip = zip_pair(
                var("flag").with_ty(flag_ty),
                var("value").with_ty(fun_ty(int_ty(), int_ty())),
                &FunKind::Compute,
            );
            let proj =
                Expr::proj_index(1).with_ty(Type::pi(pair.clone(), tuple.clone(), refined.clone()));
            let after = var("after").with_ty(fun_ty(refined.clone(), int_ty()));
            typed_compose(vec![zip, proj, after])
        };

        let mut unnamed = chain(fun_ty(int_ty(), flag.clone()));
        let original = unnamed.clone_preserving_ids();
        assert!(ProductBeta::match_expr(&unnamed).is_none());
        assert!(!apply_rule::<ProductBeta>(&mut unnamed));
        assert_eq!(unnamed.node_id(), original.node_id());
        assert_eq!(unnamed, original);

        // A second independent projection must not bypass the first.
        let mut steps = into_compose(unnamed);
        let later_pair = zip_pair(
            var("a").with_ty(fun_ty(int_ty(), int_ty())),
            var("b").with_ty(fun_ty(int_ty(), int_ty())),
            &FunKind::Compute,
        );
        let later_proj =
            Expr::proj_index(0).with_ty(fun_ty(Type::Tuple(vec![int_ty(), int_ty()]), int_ty()));
        let later = typed_compose2(later_pair, later_proj);
        assert!(ProductBeta::match_expr(&later).is_some());
        steps.extend(into_compose(later));
        assert!(ProductBeta::match_expr(&typed_compose(steps)).is_none());

        let named = chain(Type::pi(input.clone(), int_ty(), flag));
        let bindings = ProductBeta::match_expr(&named).unwrap();
        assert!(bindings.rebinding.is_some());
        let named = ProductBeta::rewrite(named, bindings);
        let (_, after) = as_compose(&named).unwrap();
        let reads = crate::ccl::subst::type_free_vars(&after.ty);
        assert!(reads.contains(&input));
        assert!(!reads.contains(&pair));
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

    #[test]
    fn uncurry_moves_the_constant_inner_collection() {
        let collection = Type::data_fun(int_ty(), int_ty());
        let inner = apply_primitive(
            Expr::lit(Lit::int(7)).with_ty(int_ty()),
            Builtin::Const,
            collection.clone(),
        );
        let allocation = std::ptr::from_ref(as_const(&inner).unwrap());
        let outer = apply_primitive(inner, Builtin::Const, Type::data_fun(int_ty(), collection));
        let ty = Type::data_fun(Type::Tuple(vec![int_ty(), int_ty()]), int_ty());
        let mut expr = apply_primitive(outer, Builtin::Uncurry(2), ty.clone());

        assert!(apply_rule::<UncurryCurried>(&mut expr));
        assert_eq!(expr.ty, ty);
        let (key, inner) = as_compose(&expr).unwrap();
        assert!(is_proj_idx(key, 1));
        assert_eq!(std::ptr::from_ref(as_const(inner).unwrap()), allocation);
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
    /// Uses a non-`id` prefix so that [`ComposeIdentity`] does not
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

    /// `iterate ≫ (k ▷ const)` is a textbook `ConstReduce` candidate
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

    // ---- `MapDomainOfIteration` ------------------------------------------------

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
        let nested = typed_compose2(
            zip.duplicate(),
            typed_compose2(apply.duplicate(), g.duplicate()),
        );
        let inner_compose = typed_compose(vec![zip, apply, g.duplicate()]);

        let bc2_ty = fun_ty(b_ty, c2_ty);
        let curry_ty = fun_ty(a_ty, bc2_ty.clone());
        let expr = curry_at(inner_compose, curry_ty.clone());

        let mut nested = curry_at(nested, curry_ty);
        let bindings = ExponentialEta::match_expr(&nested).unwrap();
        assert_eq!(bindings.keep, 1);
        let mapped = apply_primitive(g, Builtin::Map, fun_ty(bc_ty, bc2_ty));
        assert!(apply_rule::<ExponentialEta>(&mut nested));
        assert_eq!(nested, typed_compose2(f.duplicate(), mapped.duplicate()));
        assert_eq!(simplify(expr), typed_compose2(f, mapped));
    }

    #[test]
    fn eta_moves_both_the_collection_path_and_the_value_function() {
        let collection = fun_ty(int_ty(), int_ty());
        let pair = Type::Tuple(vec![int_ty(), int_ty()]);
        let row = Expr::proj_index(0).with_ty(fun_ty(pair.clone(), int_ty()));
        let key = Expr::proj_index(1).with_ty(fun_ty(pair, int_ty()));
        let f = typed_const(var("values").with_ty(collection.clone()), int_ty());
        let g = typed_const(Expr::lit(Lit::int(7)).with_ty(int_ty()), int_ty());
        let allocation = |e: &Expr| std::ptr::from_ref(as_const(e).unwrap());
        let (original_f, original_g) = (allocation(&f), allocation(&g));
        let zip = zip_pair(key, typed_compose2(row, f), &FunKind::Compute);
        let apply = Expr::builtin(Builtin::Apply).with_ty(fun_ty(
            Type::Tuple(vec![int_ty(), collection.clone()]),
            int_ty(),
        ));
        let body = typed_compose2(zip, typed_compose2(apply, g));
        let mut expr = curry_at(body, fun_ty(int_ty(), collection));
        assert!(apply_rule::<ExponentialEta>(&mut expr));
        let (f, mapped) = as_compose(&expr).unwrap();
        let TypedExprNode::Apply { argument: g, .. } = &mapped.node else {
            panic!("eta maps the value function after the collection path")
        };
        assert_eq!(allocation(f), original_f);
        assert_eq!(allocation(g), original_g);
    }

    #[test]
    fn eta_reuses_the_flat_path_and_body_arrays() {
        fn storage(e: &Expr) -> *const Expr {
            let TypedExprNode::Compose(steps) = &e.node else {
                panic!("the path and value function each have two steps")
            };
            steps.as_ptr()
        }
        let collection = fun_ty(int_ty(), int_ty());
        let pair = Type::Tuple(vec![int_ty(), int_ty()]);
        let row = Expr::proj_index(0).with_ty(fun_ty(pair.clone(), int_ty()));
        let key = Expr::proj_index(1).with_ty(fun_ty(pair, int_ty()));
        let path = typed_compose(vec![
            row,
            var("prepare").with_ty(fun_ty(int_ty(), int_ty())),
            var("values").with_ty(fun_ty(int_ty(), collection.clone())),
        ]);
        let original_path = storage(&path);
        let zip = zip_pair(key, path, &FunKind::Compute);
        let apply = Expr::builtin(Builtin::Apply).with_ty(fun_ty(
            Type::Tuple(vec![int_ty(), collection.clone()]),
            int_ty(),
        ));
        let body = typed_compose(vec![
            zip,
            apply,
            var("first").with_ty(fun_ty(int_ty(), int_ty())),
            var("second").with_ty(fun_ty(int_ty(), int_ty())),
        ]);
        let original_body = storage(&body);
        let mut expr = curry_at(body, fun_ty(int_ty(), collection));
        assert!(apply_rule::<ExponentialEta>(&mut expr));
        let (path, mapped) = as_compose(&expr).unwrap();
        let TypedExprNode::Apply { argument, .. } = &mapped.node else {
            panic!("eta maps the two remaining functions")
        };
        assert_eq!(storage(path), original_path);
        assert_eq!(storage(argument), original_body);
    }

    #[test]
    fn eta_declines_a_filter_that_reads_the_other_field_before_consuming_it() {
        let collection = Type::data_fun(int_ty(), int_ty());
        let row = Type::Tuple(vec![collection.clone(), Type::Base(BaseType::Bool)]);
        let pair = Type::Tuple(vec![row.clone(), int_ty()]);
        let key = Expr::proj_index(1).with_ty(fun_ty(pair.clone(), int_ty()));
        let outer = Expr::proj_index(0).with_ty(fun_ty(pair, row.clone()));
        let field = Expr::proj_index(0).with_ty(fun_ty(row.clone(), collection.clone()));
        let op = typed_const(Expr::lit(Lit::int(7)).with_ty(int_ty()), int_ty());
        let map = apply_primitive(
            op,
            Builtin::Map,
            fun_ty(collection.clone(), collection.clone()),
        );
        let arm = typed_compose2(outer, typed_compose2(field, map));
        let lookup = zip_pair(key, arm, &FunKind::Compute);
        let apply = Expr::builtin(Builtin::Apply)
            .with_ty(fun_ty(Type::Tuple(vec![int_ty(), collection]), int_ty()));
        let x = Name::fresh("row");
        let other = Expr::projection_of(&Expr::var(&x).with_ty(row.clone()), 1);
        let keys = Type::refined_one(
            int_ty(),
            crate::ccl::Refinement::born(std::rc::Rc::new(other)),
        );
        let ty = Type::pi(x, row, Type::data_fun(keys, int_ty()));
        let mut expr = curry_at(typed_compose2(lookup, apply), ty);
        let original = expr.clone_preserving_ids();

        assert!(ExponentialEta::match_expr(&expr).is_none());
        assert!(!apply_rule::<ExponentialEta>(&mut expr));
        assert_eq!(expr.node_id(), original.node_id());
        assert_eq!(expr, original);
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
        assert!(FlattenCompose::match_expr(&expr).is_some());
        assert!(FlattenCompose::match_expr(&expected).is_none());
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
