//! Iteration-site materialisation walk (design §6.5).
//!
//! [`insert_iterate_markers`] walks the post-lambda-elim CCL and makes every
//! iteration site iteration-bearing, dispatching at each site via
//! [`wrap_with_iterate`] to the hash-join strategy ([`super::join::try_hash_join_rewrite`])
//! when applicable, else the uniform iterate-then-restricts chain.

use crate::ccl::infer::solver::Closed;
use std::mem::take;

use super::join::try_hash_join_rewrite;
use crate::ccl::ccl_utils::PredMemo;
use crate::ccl::provenance;

use super::predicates::{
    PredicateContext, compile_refinement_predicates, fn_of_bare_predicate, refinements_under_lets,
};
use super::*;
use crate::ccl::{Duplicate, FieldKey, ty::Openness};

/// Walks `expr` and materializes every iteration site, choosing the best
/// available implementation strategy at each one.
///
/// "Iteration site" means any position where op-conversion would otherwise
/// compile with `input=None` and the expression is function-typed —
/// aggregate arguments, the stream side of `FinalOrDefault`, mutation-loop
/// sources, product components and program outputs, `Copair` operands,
/// the program's top-level function-valued result, let-bound function values
/// at the top level and under a `const`, and a few other shapes enumerated by
/// [`insert_iterate_recurse`].  At each site the pass dispatches via
/// [`wrap_with_iterate`]:
///
/// 1. **Hash-join rewrite** ([`try_hash_join_rewrite`]) when the site's
///    domain is a refined tuple whose predicate decomposes into equality
///    join conditions.  The emitted chain is itself iteration-bearing
///    (its `JoinPlan::Loop` leaves emit `Apply(true ▷ const, Iterate)`),
///    so no extra marker is added.
/// 2. **Iterate-then-restricts chain** (the [`wrap_with_iterate`]
///    fallback) — build the source by *applying* one `restrict(p)`
///    filter per refinement, in [`crate::ccl::application_order`], to a
///    chain-head `Apply(true ▷ const, Iterate)`, then compose the body
///    onto it: `(iterate ▷ (p₁ ▷ restrict) ▷ … ▷ (pₙ ▷ restrict)) ≫
///    body`.  Each `restrict` *applies* to its upstream (it is a
///    function transformer, not a composed morphism — see
///    [`make_restrict`](crate::ccl::ccl_utils::make_restrict)).  Unrefined
///    sites get just the chain-head iterate.
///
/// Hash join is the specialised strategy; the iterate-then-restricts
/// chain is the default.  Folding hash-join dispatch into the
/// iteration-site walk (rather than running it as a separate
/// top-level-only pass) automatically extends hash-join coverage to
/// every iteration site — see [`try_hash_join_rewrite`] for the full
/// list.
///
/// The pass is idempotent on already-iteration-bearing chains via
/// [`is_iteration_bearing`], which treats `Apply(_, Iterate)` at a head
/// — and, on a refined site, the outer `restrict` filter
/// `Apply(_, Apply(_, Restrict))` — plus the other iteration-
/// internalising builtins (`MapDomain`, `Uncurry`, `Copair`,
/// `Converse`, the nested `PermuteDomain` / `FlattenDomain` shapes) as
/// already providing iteration — avoiding the double-wrap that would
/// otherwise feed those `input=None` arms an unwanted upstream stream
/// (or, for a refined site, stack a second iteration source onto a
/// still-refined domain).
///
/// Op-conversion relies on this pass: the only term that creates
/// iteration without an upstream input is [`Builtin::Iterate`].  Any
/// other input-less term reaching op-conversion (after this pass) is a
/// planner bug.
pub(crate) fn insert_iterate_markers(
    expr: &mut Expr,
    ctx: &mut PlanningCtx,
    memo: &PredMemo<PredicateContext>,
) -> Result<(), String> {
    insert_iterate_recurse(expr, ctx, memo)?;
    // In addition to any deeper iteration sites materialised by the
    // recursion, the program root itself may also be an iteration site.
    wrap_with_iterate(expr, ctx, memo, "root")
}

/// Recursively walks `expr` and materializes every iteration site that
/// op-conversion's `input=None` arms expose.
///
/// Op-conversion's combinator arms split into two groups:
///
/// - **Input-internalising** (`Sum`/`Max`/`FinalOrDefault`, `Converse`,
///   `MapDomain`, `Uncurry`, `FlattenDomain`, `PermuteDomain`,
///   `Copair`, plus `Iterate` itself): these arms require
///   `input=None` and compile their argument (or each operand, in
///   `Copair`'s case) with `input=None`.  The argument is a
///   function-typed sub-expression that is iterated by the surrounding
///   tile operator, so it is an iteration site — its chain head must
///   be iteration-bearing (`Apply(_, Iterate)` in the default case; a
///   hash-join chain when the site's domain matches a join pattern).
/// - **Input-threading** (`Const`, `Zip`, `Map`, `Restrict`): these
///   accept an upstream `input` and thread it (or fan it out, in
///   `Zip`'s case) into their argument's compilation, so their
///   argument is not an iteration site.
///
/// This pass walks the AST and calls [`wrap_with_iterate`] on each
/// argument of an input-internalising arm.  `wrap_with_iterate` then
/// picks the materialisation strategy (hash join when applicable, else
/// the uniform `iterate(true) ▷ (p₁ ▷ restrict) ▷ … ▷ (pₙ ▷ restrict)`
/// source — each `restrict` applied to its upstream, not composed —
/// with the body composed onto it).  Structural recursion covers the
/// rest of the tree — every iteration site reachable from the program
/// root is reached.
pub(super) fn insert_iterate_recurse(
    expr: &mut Expr,
    ctx: &mut PlanningCtx,
    memo: &PredMemo<PredicateContext>,
) -> Result<(), String> {
    // A list literal's elements are **values**: op-conversion evaluates each with
    // `expr_to_value` and compiles none of them, so nothing inside one is an iteration
    // site. Marking a collection-valued element would leave `iterate ≫ […]` where a value
    // belongs, and constant evaluation would report a computation it cannot reduce.
    if matches!(&expr.node, TypedExprNode::List(_)) {
        return Ok(());
    }
    // A domain rewriter's positions, `[𝑖…] ▷ flatten_domain` or `▷ permute_domain`, are the
    // literal list op-conversion reads off it (`extract_usize_list`), not a collection anything
    // iterates. The morphism it rewrites is the iteration site, which the application around
    // this one marks.
    if let TypedExprNode::Apply { function, .. } = &expr.node
        && (is_builtin(function, Builtin::FlattenDomain)
            || is_builtin(function, Builtin::PermuteDomain))
    {
        return Ok(());
    }
    // A zipped product pairs its components beneath the levels they were applied over:
    // op-conversion's `Zip` arm fans the outer input out to each component, so each is
    // compiled with `input=Some(fan_out_slot)`. The value-position arms below would mark a
    // collection-valued component as an iteration site ([`mark_component_source`]),
    // and an `iterate` chain takes no input — the same shape the `Copair` arm's
    // `Data`-kind test keeps a fanned-out `Case` arm away from. Recurse into each
    // component without firing those arms.
    //
    // `curry_over`'s pair is the same: op-conversion compiles its key family `𝐹` and its
    // morphism over the pairs `𝐹 ▷ strength_over` makes, both with an input.
    if let TypedExprNode::Apply { argument, function } = &mut expr.node
        && matches!(
            &function.node,
            TypedExprNode::Builtin(Builtin::Zip | Builtin::CurryOver)
        )
    {
        match &mut argument.node {
            TypedExprNode::Tuple(elts) => {
                for elt in elts.iter_mut() {
                    insert_iterate_recurse(elt, ctx, memo)?;
                }
            }
            TypedExprNode::Record(fields) => {
                for entry in fields.iter_mut() {
                    insert_iterate_recurse(&mut entry.value, ctx, memo)?;
                }
            }
            _ => insert_iterate_recurse(argument, ctx, memo)?,
        }
        return insert_iterate_recurse(function, ctx, memo);
    }

    let mut result = Ok(());
    expr.walk_children_mut(|child| {
        if result.is_ok() {
            result = insert_iterate_recurse(child, ctx, memo);
        }
    });
    result?;
    // Read before the match takes `expr.node` mutably. A `Data` domain is one the
    // runtime sweeps, which is what makes a node an iteration site rather than a
    // morphism waiting for an input.
    let is_collection = matches!(
        expr.ty.former(),
        Type::Fun {
            fun_kind: crate::ccl::ty::FunKind::Data(..),
            ..
        }
    );
    match &mut expr.node {
        // `FinalOrDefault`'s stream argument is the iteration site. Two argument
        // shapes: `Tuple([stream, default])`, where only `stream` is iterated (the
        // `default` is a scalar consumed when the stream is empty), and a **bare
        // stream** for a source known total (an exhaustive tag partition), which is
        // the whole argument.
        TypedExprNode::Apply { argument, function }
            if matches!(
                &function.node,
                TypedExprNode::Builtin(Builtin::FinalOrDefault)
            ) =>
        {
            match &mut argument.node {
                TypedExprNode::Tuple(elts) => {
                    if let Some(stream) = elts.first_mut() {
                        wrap_with_iterate(stream, ctx, memo, "final-or-default-stream")?;
                    }
                }
                _ => wrap_with_iterate(argument, ctx, memo, "final-or-default")?,
            }
        }
        // `Copair`'s function form: argument is `Tuple(ops...)`
        // and op-conversion compiles each operand with `input=None` — wrap
        // each.
        TypedExprNode::Apply { argument, function }
            if matches!(&function.node, TypedExprNode::Builtin(Builtin::Copair)) =>
        {
            if let TypedExprNode::Tuple(elts) = &mut argument.node {
                for elt in elts.iter_mut() {
                    wrap_with_iterate(elt, ctx, memo, "zip-field")?;
                }
            }
        }
        // The value forms of both collection merges: op-conversion compiles every
        // operand with `input=None`, so each is its own iteration site.
        //
        // A merge comes in two forms, and only the **collection** one is unfed.
        // The other — the in-lambda `Case` fan-out — is a *morphism* out of the
        // eliminated binder, which op-conversion wires to the fanned-out input;
        // wrapping one of its arms would hand `iterate` an input it rejects. The
        // [`FunKind`](crate::ccl::ty::FunKind) is exactly that distinction, so ask
        // it: a `Data` domain is one the runtime sweeps, which is what an
        // iteration site is.
        TypedExprNode::Copair(operands)
        | TypedExprNode::DisjointJoin(operands)
        | TypedExprNode::Realized { legs: operands, .. }
            if is_collection =>
        {
            for operand in operands.iter_mut() {
                wrap_with_iterate(operand, ctx, memo, "copair-operand")?;
            }
        }
        // The **checked lookup**'s collection is compiled with `input=None` (`𝑐 ▷ lookup?`
        // reads the collection once and takes the keys as its input), so it is an
        // iteration site.
        TypedExprNode::Apply { argument, function }
            if matches!(
                &function.node,
                TypedExprNode::Builtin(Builtin::LookupChecked)
            ) =>
        {
            wrap_with_iterate(argument, ctx, memo, "checked-lookup-collection")?;
        }
        // `𝑐 ▷ const` compiles `𝑐` with `input=None` and broadcasts what it produces over
        // the input (`MapResultToConst`), so `𝑐` is an iteration site exactly when it holds
        // a collection, as a product's component is.
        // A `let` there is compiled with `input=None` as one at the program's root is, so its
        // bound collections are iteration sites too.
        TypedExprNode::Apply { argument, function } if is_builtin(function, Builtin::Const) => {
            if matches!(argument.node, TypedExprNode::Let { .. }) {
                wrap_with_iterate(argument, ctx, memo, "const-let")?;
            } else {
                mark_component_source(argument, ctx, memo)?;
            }
        }
        // The remaining input-internalising builtins all compile their
        // (single) argument with `input=None` — wrap it uniformly.
        TypedExprNode::Apply { argument, function }
            if is_internalising_builtin_function(function) =>
        {
            wrap_with_iterate(argument, ctx, memo, "internalising-builtin")?;
        }
        // Each transaction writer's source is iterated internally by the
        // mutable variable engine (the induction store for an accumulator); op-conversion
        // compiles it with `input=None`, so wrap it like a loop source.
        // A top-level `Transact` evaluates its initial values independently and sweeps
        // each writer's source. A nested one receives its initial values and sources as
        // morphisms of the enclosing input.
        TypedExprNode::Transact {
            keys,
            writers,
            parameter,
            ..
        } => {
            if parameter.is_none() {
                for key in keys.iter_mut() {
                    mark_component_source(&mut key.init, ctx, memo)?;
                }
                for w in writers.iter_mut() {
                    wrap_with_iterate(&mut w.source, ctx, memo, "transact-source")?;
                }
            }
        }
        // A product's components — and a program's outputs, which are the same
        // node ([`crate::ccl::lower`] appends them as a trailing `Record`).
        // Either way a component is an iteration site exactly when it holds a
        // collection — see [`mark_component_source`].
        TypedExprNode::Tuple(elts) => {
            for elt in elts.iter_mut() {
                mark_component_source(elt, ctx, memo)?;
            }
        }
        TypedExprNode::Record(fields) => {
            for entry in fields.iter_mut() {
                mark_component_source(&mut entry.value, ctx, memo)?;
            }
        }
        // A constructor's payload is a component of the nominal value, as a product's is. A
        // `box` entering the sum the declaration states stays, and is the identity at run
        // time, so the collection it boxes is the source ([`mark_component_source`] looks
        // through it).
        TypedExprNode::NominalCtor { payload, .. } => {
            mark_component_source(payload, ctx, memo)?;
        }
        _ => {}
    }
    Ok(())
}

/// Mark a product's `component` as an iteration site when it holds a collection
/// ([`Type::is_collection`]).
///
/// A collection component compiles as a collection compiles anywhere, and the product holds
/// the tile it produces (`src/interpreter/design-operators.md`, "A product value is a record
/// of tiles"). A program output is such a component: its outputs are a trailing `Record`
/// compiled with `input=None` by
/// [`convert_outputs_to_operators`](crate::interpreter::operator_conversion::convert_outputs_to_operators).
/// A compute function is not a collection, and handing one an iteration source gives it an
/// input it rejects.
///
/// A tuple, a record and the program's trailing `Record` differ only in whether a
/// component carries a name, so the rule is one rule.
///
/// A variant's payload is a component the same way: `𝑐 ▷ variant_wrap(tag)` compiles `𝑐` with
/// the input the wrap is given and wraps what it produces, so the rule looks through the wrap.
/// A `box` planning left standing is the identity at runtime and compiles `𝑐` the same way,
/// so the rule looks through it too: a per-row choice between boxed rows broadcasts each arm
/// as `box(𝑐) ▷ const`.
/// An unfed `let` evaluates its definition and body independently, as a product evaluates
/// its components.
fn mark_component_source(
    component: &mut Expr,
    ctx: &mut PlanningCtx,
    memo: &PredMemo<PredicateContext>,
) -> Result<(), String> {
    if let TypedExprNode::Apply { argument, function } = &mut component.node
        && matches!(
            function.node,
            TypedExprNode::Builtin(Builtin::VariantWrap(_) | Builtin::Box)
        )
    {
        return mark_component_source(argument, ctx, memo);
    }
    if let TypedExprNode::Let {
        bound_expr, body, ..
    } = &mut component.node
    {
        mark_component_source(bound_expr, ctx, memo)?;
        return mark_component_source(body, ctx, memo);
    }
    if crate::ccl::generalize::opened(&component.ty).is_collection() {
        wrap_with_iterate(component, ctx, memo, "product-component-source")?;
    }
    Ok(())
}

/// The collection `box(𝑥)` or `unbox(box(𝑥))` holds, `𝑥`.
///
/// `box` is the identity at runtime, and `unbox(𝑐)` is `𝑐`'s value keyed as it is, so either
/// one iterates exactly when `𝑥` does ([`is_iteration_bearing`]). An `iterate` in front of the
/// application would not reach `𝑥`: an applied function's argument is a stream of its own.
fn under_box(expr: &mut Expr) -> Option<&mut Expr> {
    let is_box = |e: &Expr| matches!(&e.node, TypedExprNode::Builtin(Builtin::Box));
    let TypedExprNode::Apply { argument, function } = &mut expr.node else {
        return None;
    };
    if is_box(function) {
        return Some(argument);
    }
    if builtin_at_function_position(function) == Some(Builtin::Unbox)
        && let TypedExprNode::Apply {
            argument: inner,
            function: boxing,
        } = &mut argument.node
        && is_box(boxing)
    {
        return Some(inner);
    }
    None
}

/// Returns `true` if `func` is a function position that op-conversion
/// compiles by treating its argument as an `input=None` iteration site.
///
/// Used by [`insert_iterate_recurse`] to enumerate the input-internalising
/// arms.  The actual policy lives on [`Builtin::iterates_arg`]; this
/// helper just handles the structural cases (direct builtin vs the
/// nested `PermuteDomain` / `FlattenDomain` shape).
fn is_internalising_builtin_function(func: &Expr) -> bool {
    builtin_at_function_position(func).is_some_and(Builtin::iterates_arg)
}

/// Extract the [`Builtin`] in `func`'s function position, handling both
/// the direct `Builtin(_)` form and the nested
/// `Apply { function: Builtin(_), .. }` form used by `PermuteDomain` and
/// `FlattenDomain`.
pub(super) fn builtin_at_function_position(func: &Expr) -> Option<Builtin> {
    match &func.node {
        TypedExprNode::Builtin(b) => Some(b.clone()),
        TypedExprNode::Apply {
            function: inner, ..
        } => match &inner.node {
            TypedExprNode::Builtin(b) => Some(b.clone()),
            _ => None,
        },
        _ => None,
    }
}

/// Materialize the iteration site at `expr`, picking the best available
/// implementation strategy.
///
/// Dispatch order:
///
/// 1. `Let` is structural — recurse into the bound expression and body
///    (op-conversion's `Let` arm threads its `input=None` to both).
/// 2. If the chain at `expr` already provides iteration ([`is_iteration_bearing`]),
///    return — wrapping would either be redundant or break op-conversion.
/// 3. Try the hash-join rewrite ([`try_hash_join_rewrite`]) when `expr`'s
///    domain is a refined tuple whose predicate decomposes into equality
///    join conditions.  On success the rewrite replaces `expr` with the
///    hash-join chain (whose leaves are themselves iteration-bearing) and
///    returns.
/// 4. Otherwise fall through to the default strategy: build the iteration
///    source from the domain's keys ([`domain_keys`]) and compose the body
///    onto it. For a domain with no membership and no projection, that is
///    one `restrict(p)` filter per refinement *applied* to a single
///    chain-head `Apply(true ▷ const, Iterate)` over the unrefined base —
///    `(iterate ▷ (p₁ ▷ restrict) ▷ … ▷ (pₙ ▷ restrict)) ≫ body`. The
///    filters are `restrict`s *applied* to the source, not additional
///    iterates and not morphisms composed with it (its honest type makes
///    the composed form ill-typed — see
///    [`make_restrict`](crate::ccl::ccl_utils::make_restrict)). A product
///    with a refined or projected component takes each component's keys in
///    turn, so each component's refinements restrict that component.
///    Unrefined sites get just the chain-head iterate with a single
///    trivially-true predicate (`true ▷ const`) so op-conversion still
///    sees an explicit iteration marker; the trivially-true form is
///    recognised by op-conversion and compiles to a bare `IterateExtent`
///    with no filter tile.
///
/// The hash-join branch and the default branch are *both* materialising
/// the same iteration site — hash join is just the specialised strategy
/// when the type structure permits.  In both cases the result is a chain
/// whose head provides iteration, so the surrounding op-conversion arm
/// can compile its argument with `input=None` without erroring.
///
/// `site` names the consumer whose operand this is — the assert that the site is already a
/// collection reports it, and which consumer lost a kind is the whole content of that
/// report. Every caller names its own; there is no unlabelled one.
pub(super) fn wrap_with_iterate(
    expr: &mut Expr,
    ctx: &mut PlanningCtx,
    memo: &PredMemo<PredicateContext>,
    site: &str,
) -> Result<(), String> {
    // `Let` nodes pass input through to both children — op-conversion's
    // `Let` arm threads its `input` into bound_expr and body.  At a
    // top-level Let (the only context that calls into this function with
    // a Let), both children are at `input=None` positions, so recurse
    // into them rather than prepending iterate to the Let itself.  This
    // arm runs before [`is_iteration_bearing`]'s early-return below because
    // the two sides are planned separately: each is wrapped at its own
    // `input=None` position.
    //
    // No matching product arm here: [`insert_iterate_recurse`] runs first and has
    // already wrapped every component that holds a collection, so a descent here
    // would re-visit iterate-led nodes.
    if let TypedExprNode::Let {
        bound_expr, body, ..
    } = &mut expr.node
    {
        mark_component_source(bound_expr, ctx, memo)?;
        return wrap_with_iterate(body, ctx, memo, site);
    }
    if is_iteration_bearing(expr) {
        return Ok(());
    }
    // A `box` planning left standing is the identity at runtime, so its argument is the
    // collection iterated: the sum it builds has a witness for a domain, which no source
    // enumerates, while the argument's domain is the one its keys stand at.
    // `mark_component_source` looks through it for the same reason.
    if let Some(boxed) = under_box(expr) {
        return wrap_with_iterate(boxed, ctx, memo, site);
    }
    // A chain led by one iterates from its head the same way.
    if let TypedExprNode::Compose(elts) = &mut expr.node
        && let Some(head) = elts.first_mut()
        && let Some(boxed) = under_box(head)
    {
        return wrap_with_iterate(boxed, ctx, memo, site);
    }
    let Some(domain_ty) = expr.ty.domain() else {
        // Non-function expressions can't be iterated; leave them alone.
        return Ok(());
    };
    // **A bare witness has no extent.** A sum *is* a function, so the domain read above is
    // its witness — "whichever candidate was taken" — and that is not something
    // `extent_of` can turn into an iteration source. Marking it for iteration would put a
    // witness where a domain belongs, replacing op-conversion's named rejection of a sum
    // with no concrete domain (`src/ccl/design/collections.md`, "Compiling a conditional
    // collection") with a confusing one.
    //
    // **A refined witness is different: it still owes a restrict.** A consumer's filter
    // over a summed collection rides the witness (`{𝑤 | 𝑝}`, see
    // `src/ccl/design/type-inference.md`, "Consuming a sum: pinning the consumer's kind"), so a
    // refinement in this position is a restriction nothing has emitted yet. Skipping it
    // would compute the *unfiltered* answer; falling through instead hands the witness to
    // `extent_of`, which rejects it by name.
    //
    // **A compile error is the correct failure here**, and deliberately so: the wrong
    // answer this refuses to produce is silent, and indistinguishable from the right one
    // in exactly the cases where the filter happens to admit every element. What is owed
    // is an extent for the witness — with one, the ordinary iterate-then-restricts chain
    // below runs unchanged. Pinned by `sums.rs`, `a_filter_over_a_boxed_source_is_applied`,
    // and `conditionals.rs`, `a_filter_over_a_conditional_source_is_applied`.
    if crate::ccl::ty::has_free_witness_ref(&domain_ty, &[]) {
        // **A realized sum owes nothing here.** Realization materializes the witness, and
        // with it discharges the restriction the site placed on that witness — as a gate
        // per leg, reading that leg's own arm (`planning::conditionals`). So a site sitting
        // over a realized conditional is already both iterated and filtered, and the `{𝑤 | 𝑝}`
        // its type still shows is the sum it is typed as.
        //
        // Emitting a chain here would restrict a second time, over a witness with no
        // extent.
        if all_witnesses_realized(&domain_ty, &ctx.witnesses.realized) {
            return Ok(());
        }
        // Otherwise the witness is the value's to carry, and iterating one is what has no
        // source yet: every site starts from `IterateExtent` over an extent read off the
        // type, and a carried witness bounds its keys without enumerating them. Falling
        // through hands it to `extent_of`, which rejects it by name rather than dropping the
        // restriction silently.
        if !matches!(
            crate::ccl::ty::TypeLet::peel(&domain_ty).1,
            Type::Refinement(..)
        ) {
            return Ok(());
        }
    }

    // Specialised iteration strategies come first: try the hash/loop-join
    // rewrite when the domain is a refined tuple whose **pointful** predicate
    // decomposes into equality join conditions (design §6.5 — the recognizer
    // matches the lambda form directly). Both this and the default
    // `iterate(predicate)` fall-through are choosing how to materialise the same
    // iteration site — hash join is just a more efficient strategy when the type
    // structure permits.
    if try_hash_join_rewrite(expr, &domain_ty, ctx)? {
        return Ok(());
    }
    // Generic fallback. Now compile the site's refinement predicates (design
    // §6.5: "run the lambda-elim → simplify sub-pipeline on the lifted predicate
    // when a refined type is iterated") so the iterate/restrict lowering below
    // consumes point-free predicates. (Group-by and join sites matched the
    // pointful form and were already rewritten.)
    //
    // NOT YET HANDLED here: §6.5's binder-*lifting* for the loop-join fallback —
    // hoisting an enclosing `Fun`-binder that is *not* in scope at the iteration
    // site into the predicate's parameter list (matrix case F: a returned filter
    // capting an outer binder, iterated outside that binder's scope). The
    // recognized shapes (group-by, hash/loop join, in-scope filters: matrix
    // cases A–E, G, H) are covered and tested; case F has no lowering that
    // reaches it today and is deferred with the opaque/polymorphic
    // dependent-function work (proposal O3). A predicate that *did* reach here
    // with a free outer binder would surface as a surviving free var, not a
    // silent miscompile.
    //
    // The domain as the site states it before compilation, whose refinements each `restrict`
    // lifts and plans: a lifted term reaches planning's phases in the form the tree does, its
    // nested refinements bare, so a group-by recognizer matches inside it as in the tree.
    let uncompiled = domain_ty.clone();
    // `memo` is the pass's one memo ([`PredMemo`], "One memo per pass"): a predicate
    // `Rc` reachable from several sites, as every earlier position's predicate is
    // through a nest's types, compiles once, and every occurrence is re-pointed at that
    // one rebuild.
    compile_refinement_predicates(expr, memo, &ctx.held);
    let Some(domain_ty) = expr.ty.domain() else {
        return Ok(());
    };
    // The recording names the site being wrapped, so the staging minted under it
    // — the chain-head `iterate(true)` and one `restrict` per refinement —
    // descends from the site and not from the predicate each `restrict` applies.
    // The predicate itself does not: it lands as a `Copy` of the term it was
    // freshened from, so it keeps the predicate's parentage. See
    // `both_raising_paths_attribute_the_predicate_to_the_predicate`, which pins
    // that narrower claim.
    let _g = provenance::enter(
        expr.node_id(),
        "planning.iterate",
        provenance::Nature::Machinery,
    );
    // **The site is already a collection.** A site is what an aggregate or a combinator
    // sweeps, so its kind says `Data` before this rewrite touches it: the rewrite gives it an
    // iteration *source*, a term, and does not re-declare what the site is.
    //
    // Asked of the site on the way **in**, which is the only place the claim has content.
    // Asking it of the chain this builds answers itself — the chain's kind is the iteration
    // source's, `make_iterate` declares that `Data`, `make_restrict` and `set_extent` ride it
    // through with `fun_like`, and `typed_compose` takes the head's.
    debug_assert!(
        expr.ty.fun_kind().is_some_and(|k| k.resolved().is_data()),
        "an iteration site is a collection, and its kind says so before this rewrite [{site}]: {} on {}",
        expr.ty,
        symbolic(expr),
    );
    // The iteration source enumerates the site's keys ([`domain_keys`]), and the
    // value-producing `body` is composed onto it as a CCC morphism.
    let source = domain_keys(&domain_ty, &uncompiled, ctx, memo, site)?;
    let body = take(expr);
    let site_ty = body.ty.clone();
    let mut elts: Vec<Expr> = vec![source];
    match body.node {
        // The body's own `Compose` is dissolved and its elements spliced into
        // the new chain. Those elements keep their ids and become children, so
        // the only node that vanishes is the `Compose` itself — which is the
        // node this recording named (`body` is `expr`, taken above). Its fate is
        // the boundary's live-set difference, so there is nothing to declare:
        // `RecordingGuard::also_consumes` exists for a node the construction hooks
        // *cannot* see, and this one is the node the recording named.
        TypedExprNode::Compose(existing) => elts.extend(existing),
        _ => elts.push(body),
    }
    // The override is now redundant — `source`'s domain already carries
    // the full refinement structure, so `typed_compose` derives the
    // correct `{…} ⇒ T`.  Keep it as a defensive pin on the site's own
    // type: predicates are immutable terms, so the layers `make_restrict`
    // re-mints (each rebuilt as a fresh `Rc`) compare equal structurally,
    // and nothing downstream depends on which term instance the codomain
    // holds.
    let chain = typed_compose(elts);
    // **The site keeps the type it had**, kind included. This rewrite replaces the term
    // with a chain that produces the same collection, so nothing about the site's type has
    // changed and re-declaring it here would put a fact about the *chain* — its head is an
    // iteration source, so `typed_compose` gives it `Data` — where the site's own
    // declaration belongs. The site was asserted a collection on the way in.
    *expr = chain.with_ty(site_ty);
    Ok(())
}

/// `restrict` applied to `upstream`, applying `lifted` planned ([`plan_lifted`]) while the
/// refinement states `stated`, the same predicate compiled. `lifted` is the predicate as the
/// site stated it before compilation.
///
/// A `restrict` evaluates its predicate per element, so a collection the predicate
/// aggregates (`zs` in `if x > sum(zs)`) is an iteration site and a comprehension in it a
/// correlated site, as anywhere else. The refinement is the predicate the types carry, and a
/// refinement carries no planning.
pub(super) fn planned_restrict(
    stated: Expr,
    lifted: Expr,
    upstream: Expr,
    ctx: &mut PlanningCtx,
) -> Result<Expr, String> {
    let planned = plan_lifted(lifted, PlanningPhase::MarkIterationSites, ctx)?;
    // The predicate's domain reads a type `let`'s definition the root binds by the root's binder.
    let held = Rc::clone(&ctx.held);
    Ok(ccl_utils::make_restrict_stating_under(
        &mut Closed::default(),
        stated,
        planned,
        upstream,
        &|n| held.definitions.get(n).map(|d| d.term()),
    ))
}

/// The morphism a `Compose` chain leads with, or the expression itself when it is
/// not a chain — what decides whether a site is an iteration source.
fn head_of(expr: &Expr) -> &Expr {
    match &expr.node {
        TypedExprNode::Compose(elts) if !elts.is_empty() => &elts[0],
        _ => expr,
    }
}

/// Whether every witness this domain names has already been realized.
///
/// **Named, not equal to.** With one generator the site is indexed by the witness itself
/// and the domain peels to it; with a second the index is a *product* `(𝑤, 𝐷)` and the
/// witness is one position of it. Both are the same site owing the same restriction, so
/// reading only the whole leaves the product case emitting a chain over a witness with no
/// extent.
///
/// **Every** one, because a domain naming two ctx is iterable only once both have an
/// extent — one realized and one not is still a witness short.
fn all_witnesses_realized(
    domain: &Type,
    realized: &std::collections::HashSet<crate::ccl::ty::WitnessId>,
) -> bool {
    let named = crate::ccl::ty::free_witness_refs(domain, &[]);
    !named.is_empty() && named.iter().all(|w| realized.contains(w))
}

/// Returns `true` if `expr` (or the first element of `expr` if it's a
/// `Compose`) already provides iteration — i.e. wrapping it with
/// `iterate` would either be redundant or break op-conversion.
///
/// The check covers four groups:
///
/// 1. Already iterate-led: `Apply(_, Iterate)` at head — or
///    `restrict`-led, `Apply(_, Apply(_, Restrict))` at head.  A
///    `restrict` application always sits on an iteration source by
///    construction ([`make_restrict`](crate::ccl::ccl_utils::make_restrict) only ever wraps an
///    iteration-bearing upstream), so a refined site whose head is the
///    outermost `restrict` filter is iteration-bearing just as its
///    unrefined `iterate`-led counterpart is.
/// 2. Self-iterating builtins ([`Builtin::iterates_arg`]): the
///    iteration-internalising group — `MapDomain`, `Uncurry`,
///    `Converse`, `Copair`, plus the nested `PermuteDomain` /
///    `FlattenDomain` shapes.  (Sum / Max / FinalOrDefault are also in
///    `iterates_arg`, but they produce scalars; [`wrap_with_iterate`]'s
///    `expr.ty.domain()` check filters them out independently.)  Plus
///    the catch-all `Apply` with a non-builtin function (`Proj`, `Var`,
///    curried `Apply`, …) — op-conversion's catch-all arm rejects
///    `input=Some`.  Plus value-position `Tuple` / `Record` literals
///    (also reject `input=Some`).
///    A disjoint join is a source too, except a value `Case`'s fan-out over its
///    input, `⊔ᵢ (π̂ᵢ ▷ filter_values ≫ 𝑒ᵢ)`: its legs read the element stream fed to
///    the join, so one standing at a site needs an `iterate` over its domain. A `let`
///    binding a conditional chosen per row binds that shape.
/// 3. `Var` references bound to a **collection** ([`FunKind::Data`]) —
///    op-conversion's `Var` arm returns its bound op directly under
///    `input=None`, and that bound op was itself iterate-wrapped at its
///    let-bind site. A `Var` typed as a compute function has no such wrapping behind it,
///    so the kind is what distinguishes them rather than mere `Fun`-ness.
/// 4. A `Let` whose bound value and body both are: op-conversion feeds the `let`'s input to
///    both sides.
pub(super) fn is_iteration_bearing(expr: &Expr) -> bool {
    let head = head_of(expr);
    match &head.node {
        // A value `Case` fanned out over its input reads the stream it is fed, as one leg led
        // by `filter_values` does; standing at a site, nothing feeds it.
        TypedExprNode::DisjointJoin(legs) if legs.iter().all(is_filter_values_led) => false,
        TypedExprNode::Copair(_)
        | TypedExprNode::DisjointJoin(_)
        | TypedExprNode::Realized { .. }
        | TypedExprNode::Tuple(_)
        | TypedExprNode::Record(_) => true,
        // Op-conversion feeds a `let`'s input to its bound value and to its body alike, so the
        // `let` takes no input when neither side does; when only one does, the `let` is wrapped.
        TypedExprNode::Let {
            bound_expr, body, ..
        } => is_iteration_bearing(bound_expr) && is_iteration_bearing(body),
        TypedExprNode::Var(_)
            if matches!(
                head.ty.former(),
                Type::Fun {
                    fun_kind: crate::ccl::ty::FunKind::Data(..),
                    ..
                }
            ) =>
        {
            true
        }
        // `unbox(𝑐)` is `𝑐`'s value over the domain its witness names, keys and all, so it
        // iterates exactly when `𝑐` does: an `iterate` over its projected domain would
        // enumerate the witness's whole bound (`src/ccl/design/collections.md`, "A projection
        // at runtime").
        TypedExprNode::Apply { function, argument }
            if builtin_at_function_position(function) == Some(Builtin::Unbox) =>
        {
            is_iteration_bearing(argument)
        }
        // A collection projected out of one variant value is the payload it holds, keys and
        // all, as `unbox`'s is: an `iterate` over its type's domain would rebuild what the
        // value already carries.
        TypedExprNode::Apply { function, argument }
            if matches!(
                builtin_at_function_position(function),
                Some(Builtin::VariantProject(_))
            ) && !matches!(argument.ty.former(), Type::Fun { .. }) =>
        {
            true
        }
        TypedExprNode::Apply { function, .. } => match builtin_at_function_position(function) {
            // `Iterate` is the canonical head marker; `Restrict` heads a
            // refined site whose upstream is itself iteration-bearing
            // (`make_restrict` only wraps an iteration source), so a
            // restrict-led chain must be recognised too — otherwise
            // re-running the marker pass would double-wrap refined sites.
            // `FilterValues` heads a value-`Case` fan-out arm inside a writer body
            // (`filter_values(π̂) ≫ eᵢ`); it consumes the fed element stream as its
            // source and op-conversion rejects a non-empty extra input, so a
            // filter-values-led chain is already source-bearing — like `Restrict`,
            // wrapping it with an `iterate` would strand the filter mid-chain.
            Some(b) => {
                matches!(
                    b,
                    Builtin::Iterate | Builtin::Restrict | Builtin::FilterValues
                ) || b.iterates_arg()
            }
            // Non-builtin function position (`Proj`, `Var`, curried
            // `Apply`, …): op-conversion's catch-all `Apply` arm
            // rejects `input=Some`, so wrapping would break compilation.
            None => true,
        },
        _ => false,
    }
}

/// Whether `leg`'s head filters the element stream it is fed (`π̂ ▷ filter_values`).
fn is_filter_values_led(leg: &Expr) -> bool {
    matches!(&head_of(leg).node, TypedExprNode::Apply { function, .. }
        if builtin_at_function_position(function) == Some(Builtin::FilterValues))
}

/// `𝑚 ▷ converse ▷ map_domain`, the keys present in the membership refinement
/// `__elem ▷ (𝑚 ▷ collection_contains)`: the image of `𝑚`, keyed by itself, over `present`.
///
/// `𝑚` is a term lifted out of a type into the tree, so it is planned as every such term is
/// (`src/ccl/design/optimization.md`, "Planning a lifted term").
pub(super) fn membership_keys(
    collection: &Expr,
    present: &Type,
    ctx: &mut PlanningCtx,
) -> Result<Expr, String> {
    let image = predicates::eliminate_lifted(collection.duplicate())
        .map_err(|e| format!("eliminating a membership's collection: {e:?}"))?;
    let indices = image
        .ty
        .domain()
        .ok_or_else(|| format!("a membership's collection is a function, got {}", image.ty))?;
    let keys = present.peel_refinements().clone();
    let groups = Type::data_fun(keys, Type::data_fun(indices.clone(), indices));
    let grouped = apply_primitive(image, Builtin::Converse, groups);
    let key_set = Type::data_fun(present.clone(), present.clone());
    let keys = apply_primitive(grouped, Builtin::MapDomain, key_set);
    plan_lifted(keys, PlanningPhase::MarkIterationSites, ctx)
}

/// `unbox(𝑡) ▷ map_domain`, the keys of the sum `𝑡`, over its projected domain.
fn keys_of(term: &Expr, ctx: &mut PlanningCtx) -> Result<Expr, String> {
    let stamp = crate::ccl::ty::unbox_type(&term.ty)
        .ok_or_else(|| format!("a projected value has a sum type, got {}", term.ty))?;
    let (copy, held) = {
        let _frame = provenance::copy_frame("planning.projected_keys");
        (
            term.duplicate(),
            crate::ccl::ty::HeldTerm::new(term.duplicate()),
        )
    };
    // The copy is a term lifted out of a type into the tree, so it is planned as every such
    // term is (`src/ccl/design/optimization.md`, "Planning a lifted term"): a conditional it
    // held is realized, and its legs iterated.
    let copy = plan_lifted(copy, PlanningPhase::MarkIterationSites, ctx)?;
    let unboxed_ty = crate::ccl::ty::unboxed_type(&term.ty, &held)
        .ok_or_else(|| format!("a projected value has a sum type, got {}", term.ty))?;
    let unboxed =
        Expr::apply(copy, Expr::builtin(Builtin::Unbox).with_ty(stamp)).with_ty(unboxed_ty.clone());
    let keys = unboxed_ty
        .domain()
        .ok_or_else(|| format!("an unboxed collection is a function, got {unboxed_ty}"))?;
    let key_set = Type::data_fun(keys.clone(), keys);
    Ok(Expr::apply(
        unboxed,
        Expr::builtin(Builtin::MapDomain).with_ty(Type::fun(unboxed_ty, key_set.clone())),
    )
    .with_ty(key_set))
}

/// The keys `domain` ranges over, as an iteration source: at each level of the domain, the
/// level's keys restricted by the level's filters.
///
/// A level's membership refinement states which keys are present and is never executed, so
/// the level's keys are its collection's image ([`membership_keys`]) and the membership gets
/// no `restrict`. A level without one takes its keys from its base ([`base_keys`]). Every
/// other refinement of the level is a filter, applied as one `restrict(p)` in
/// [`crate::ccl::application_order`]; any order yields the same keys, and choosing it in one
/// place keeps the compiled predicates in step with the stages they filter.
///
/// `uncompiled` is `domain` before its predicates were compiled, level for level; each
/// `restrict` plans its predicate in that form ([`planned_restrict`]). `site` names the
/// consumer for the errors, as in [`wrap_with_iterate`].
fn domain_keys(
    domain: &Type,
    uncompiled: &Type,
    ctx: &mut PlanningCtx,
    memo: &PredMemo<PredicateContext>,
    site: &str,
) -> Result<Expr, String> {
    // Compilation rewrites the set in place, so each refinement keeps its position unless two
    // compile to one and the set drops the duplicate. Each is read under the level's held
    // `let`s ([`refinements_under_lets`]), and the level's structure below them.
    let stated_refinements = refinements_under_lets(domain, &ctx.held);
    let uncompiled_refinements = refinements_under_lets(uncompiled, &ctx.held);
    let (uncompiled_lets, uncompiled) = crate::ccl::ty::TypeLet::peel(uncompiled);
    if stated_refinements.len() != uncompiled_refinements.len() {
        return Err(format!(
            "two refinements of an iteration site compiled to one, which planning does not pair \
             with the refinements it lifts yet [{site}]: {domain}"
        ));
    }
    // The level's base taken out of its refinements, its structure at the root and each part
    // holding the type `let`s it reads.
    let (domain_lets, refined) = crate::ccl::ty::TypeLet::peel(domain);
    let base =
        &crate::ccl::ty::TypeLet::innermost_each(&domain_lets, refined.peel_refinements().clone())
            .lets_distributed()
            .into_owned();
    // A level carries at most one membership: a second would fall into the filters as a
    // `restrict`, which op-conversion cannot compile, and which membership supplied the keys
    // would depend on the refinement set's physical order.
    let mut memberships = stated_refinements
        .iter()
        .filter_map(|r| r.membership_collection().map(|collection| (r, collection)));
    let membership = memberships.next();
    if memberships.next().is_some() {
        return Err(format!(
            "a site's domain carries at most one membership refinement [{site}]: {domain}"
        ));
    }
    // The filters are ordered over the level's base, narrowed by the membership when there is
    // one; `compile_predicates_in_type` walks the same order, so each compiled predicate
    // matches the element type its stage sees.
    let (mut source, filters, filtered_base) = match membership {
        Some((m, collection)) => {
            let present = Type::refined_one(base.clone(), m.clone());
            let filters: Vec<_> = stated_refinements
                .iter()
                .filter(|r| *r != m)
                .cloned()
                .collect();
            (
                membership_keys(collection, &present, ctx)?,
                filters,
                present,
            )
        }
        None => (
            base_keys(
                base,
                &crate::ccl::ty::TypeLet::innermost_each(
                    &uncompiled_lets,
                    uncompiled.peel_refinements().clone(),
                ),
                ctx,
                memo,
                site,
            )?,
            stated_refinements.clone(),
            base.clone(),
        ),
    };
    for (r, elem_ty) in crate::ccl::application_order(&filters, &filtered_base) {
        let position = stated_refinements
            .iter()
            .position(|stated| stated == r)
            .expect("a filter is one of the level's refinements");
        let stated = fn_of_bare_predicate(&elem_ty, &r.predicate, &[]);
        let lifted =
            fn_of_bare_predicate(&elem_ty, &uncompiled_refinements[position].predicate, &[]);
        source = planned_restrict(stated, lifted, source, ctx)?;
    }
    // A refined level's source produces the refined domain it iterates, `{𝐷 | p} ⤇ {𝐷 | p}`,
    // as `make_iterate`'s does: what consumes it, a body casting each element to the refined
    // element type or a product family over it, expects that domain as the codomain.
    // The membership enumerator and filters have now materialized the site's whole
    // domain, so both sides use the same scoped type the site states.
    Ok(if !stated_refinements.is_empty() {
        set_extent(
            &mut Closed::default(),
            source,
            domain.clone(),
            domain.clone(),
        )
    } else {
        source
    })
}

/// The keys of an unrefined `base`, as an iteration source.
///
/// A static domain is its extent, `iterate(true)`. A projected one is the keys of the sum it
/// projects ([`keys_of`]), since its extent is the witness's whole key bound. A product with a
/// component whose keys its extent overstates ([`extent_overstates_keys`]) is its components'
/// keys in turn: the first component's keys, each later one's broadcast as a `const` family
/// over them, and `uncurry` back to the one level of tuple keys the domain states. A component
/// reads no other (a dependence is a `Type::DepTuple`), so the `const` family is exact. Any
/// other product keeps its one extent. A tagged domain with such an arm enumerates each arm
/// separately and tags the resulting keys through a `Copair`.
///
/// `uncompiled` is `base` before its predicates were compiled, as in [`domain_keys`].
fn base_keys(
    base: &Type,
    uncompiled: &Type,
    ctx: &mut PlanningCtx,
    memo: &PredMemo<PredicateContext>,
    site: &str,
) -> Result<Expr, String> {
    // A part of `uncompiled` a component's keys read takes the type `let`s it reads with it.
    let (uncompiled_lets, uncompiled) = crate::ccl::ty::TypeLet::peel(uncompiled);
    let with_lets = |part: Type| crate::ccl::ty::TypeLet::innermost_each(&uncompiled_lets, part);
    match base {
        Type::CollectionProjection(p) => keys_of(&p.term, ctx),
        Type::Variant(arms, Openness::Closed)
            if arms.len() >= 2
                && arms.iter().any(|(_, ty)| extent_overstates_keys(ty))
                && (arms.iter().any(|(tag, _)| matches!(tag, FieldKey::Name(_)))
                    || arms
                        .iter()
                        .enumerate()
                        .all(|(i, (tag, _))| *tag == FieldKey::Index(i))) =>
        {
            let Type::Variant(uncompiled_arms, _) = uncompiled else {
                return Err(format!(
                    "compiling a domain's predicates keeps its structure, but the variant \
                     {base} compiled from {uncompiled} [{site}]"
                ));
            };
            // Copair needs a value extent common to all its arms. Unit supplies that extent
            // while map_domain recovers the dependent keys from the tagged result.
            let unit = Type::Base(BaseType::Unit);
            let operands = arms
                .iter()
                .zip(uncompiled_arms)
                .map(|((_, arm), (_, uncompiled_arm))| {
                    let keys =
                        domain_keys(arm, &with_lets(uncompiled_arm.clone()), ctx, memo, site)?;
                    let unit_values = apply_primitive(
                        Expr::lit(Lit::Unit).with_ty(unit.clone()),
                        Builtin::Const,
                        Type::fun(arm.clone(), unit.clone()),
                    );
                    Ok(typed_compose(vec![keys, unit_values]))
                })
                .collect::<Result<Vec<_>, String>>()?;
            let tagged = Expr::new(TypedExprNode::Copair(operands))
                .with_ty(Type::data_fun(base.clone(), unit));
            Ok(apply_primitive(
                tagged,
                Builtin::MapDomain,
                Type::data_fun(base.clone(), base.clone()),
            ))
        }
        Type::Tuple(components) if components.iter().any(extent_overstates_keys) => {
            let Type::Tuple(uncompiled) = uncompiled else {
                return Err(format!(
                    "compiling a domain's predicates keeps its structure, but the product \
                     {base} compiled from {uncompiled} [{site}]"
                ));
            };
            // Each component's keys, nested under the ones before it as a constant family,
            // `𝐾₀ ≫ const(𝐾₁ ≫ const(…))`, flattened to one level over the tuple by `uncurry(𝑛)`
            // and taken as their own values.
            let mut keys = components
                .iter()
                .zip(uncompiled)
                .map(|(c, uc)| domain_keys(c, &with_lets(uc.clone()), ctx, memo, site))
                .collect::<Result<Vec<_>, _>>()?;
            let Some(mut nested) = keys.pop() else {
                return Ok(make_iterate(trivially_true_predicate(base.clone())));
            };
            if keys.is_empty() {
                return Ok(nested);
            }
            for (outer, component) in keys.into_iter().zip(components).rev() {
                let inner_ty = nested.ty.clone();
                let family = apply_primitive(
                    nested,
                    Builtin::Const,
                    Type::fun(component.clone(), inner_ty.clone()),
                );
                nested = typed_compose(vec![outer, family])
                    .with_ty(Type::data_fun(component.clone(), inner_ty));
            }
            let last = components
                .last()
                .expect("the tuple has a last component")
                .clone();
            let flat = apply_primitive(
                nested,
                Builtin::Uncurry(components.len()),
                Type::data_fun(base.clone(), last),
            );
            Ok(apply_primitive(
                flat,
                Builtin::MapDomain,
                Type::data_fun(base.clone(), base.clone()),
            ))
        }
        // **A dependent tuple's keys are a family**: the first component's keys, and at each
        // of them the keys of the component its value picks ([`super::correlated::keys_family`]),
        // flattened to one level over the tuple (`src/ccl/design/type-inference.md`,
        // "Iterating a dependent tuple").
        // More than two components are the prefix's keys and the last component's as a family
        // over the prefix: the last component read at the prefix's projections, the pairs
        // flattened back to one tuple as a product's are.
        Type::DepTuple(components) if components.len() > 2 => {
            let Type::DepTuple(uncompiled_components) = uncompiled else {
                return Err(format!(
                    "compiling a domain's predicates keeps its structure, but the dependent \
                     tuple {base} compiled from {uncompiled} [{site}]"
                ));
            };
            let p = Name::fresh("__prefix");
            // The prefix and the last component read at it, of the compiled tuple and of the
            // tuple before its predicates were compiled alike.
            let pair_of = |tuple: &Type, components: &[(Option<Name>, Type)]| {
                let (last, prefix) = components.split_last().expect("more than two components");
                let prefix_ty = Type::dep_tuple(prefix.to_vec());
                let of_p = Expr::var(&p).with_ty(prefix_ty.clone());
                let last_at_prefix = tuple
                    .component_type(prefix.len(), |j, ty| component_of(&prefix_ty, &of_p, j, ty))
                    .expect("the last component of a dependent tuple has a type");
                Type::dep_tuple(vec![
                    (Some(p.clone()), prefix_ty),
                    (last.0.clone(), last_at_prefix),
                ])
            };
            let pair = pair_of(base, components);
            let uncompiled_pair = with_lets(pair_of(uncompiled, uncompiled_components));
            let paired = domain_keys(&pair, &uncompiled_pair, ctx, memo, site)?;
            let indices = Expr::list(vec![
                Expr::lit(Lit::Int(0)).with_ty(Type::Base(BaseType::Int)),
            ])
            .with_ty(Type::data_fun(
                Type::index_range(1),
                Type::Base(BaseType::Int),
            ));
            // The splice re-addresses the keys and leaves the values the pairs they were, so
            // the keys are taken as the values again after it.
            let pair_values = paired.ty.codomain().unwrap_or(Type::Hole);
            let spliced = Type::data_fun(base.clone(), pair_values);
            let flatten = apply_primitive(
                indices,
                Builtin::FlattenDomain,
                Type::fun(paired.ty.clone(), spliced.clone()),
            );
            let flat = apply_function(paired, flatten, spliced);
            Ok(apply_primitive(
                flat,
                Builtin::MapDomain,
                Type::data_fun(base.clone(), base.clone()),
            ))
        }
        Type::DepTuple(components) => {
            let [(_, first), _] = components.as_slice() else {
                unreachable!("a dependent tuple has more than one component")
            };
            let Type::DepTuple(uncompiled_components) = uncompiled else {
                return Err(format!(
                    "compiling a domain's predicates keeps its structure, but the dependent \
                     tuple {base} compiled from {uncompiled} [{site}]"
                ));
            };
            let [(_, uncompiled_first), _] = uncompiled_components.as_slice() else {
                unreachable!("a dependent tuple keeps its components when compiled")
            };
            // Move predicates on the second component onto the pair. The source can then
            // enumerate the keys before those predicates restrict them.
            let original = with_lets(uncompiled.clone());
            let mut filter =
                Expr::builtin(Builtin::Id).with_ty(Type::fun(original.clone(), original));
            if correlated::emit_component_filter(&mut filter, ctx)? {
                let uncompiled_keys = filter.ty.domain().expect("the pair filter is a function");
                compile_refinement_predicates(&mut filter, memo, &ctx.held);
                let keys = filter.ty.domain().expect("the pair filter is a function");
                let source = domain_keys(&keys, &uncompiled_keys, ctx, memo, site)?;
                let filtered = typed_compose(vec![source, filter]);
                return Ok(apply_primitive(
                    filtered,
                    Builtin::MapDomain,
                    Type::data_fun(base.clone(), base.clone()),
                ));
            }
            let outer = domain_keys(first, &with_lets(uncompiled_first.clone()), ctx, memo, site)?;
            let family = correlated::keys_family(components, ctx)?;
            let Type::Fun {
                binder, codomain, ..
            } = family.ty.peel_refinements().clone()
            else {
                return Err(format!("a key family is a function, got {}", family.ty));
            };
            let nested_ty = Type::Fun {
                binder,
                fun_kind: crate::ccl::FunKind::Data(None),
                domain: Box::new(first.clone()),
                codomain,
                capabilities: crate::ccl::capabilities::Capabilities::none(),
            };
            let nested = typed_compose(vec![outer, family]).with_ty(nested_ty);
            let p = Name::fresh("__keys");
            let of_p = Expr::var(&p).with_ty(base.clone());
            let second = base
                .component_type(1, |j, ty| component_of(base, &of_p, j, ty))
                .expect("a dependent tuple of two components has a second");
            let flat = apply_primitive(
                nested,
                Builtin::Uncurry(2),
                Type::pi_kinded(p, base.clone(), second, crate::ccl::FunKind::Data(None)),
            );
            Ok(apply_primitive(
                flat,
                Builtin::MapDomain,
                Type::data_fun(base.clone(), base.clone()),
            ))
        }
        _ => Ok(make_iterate(trivially_true_predicate(base.clone()))),
    }
}

/// `of.𝑗`, typed `opened`, the component already read at `of`'s earlier components. The
/// projection's own type is a Pi where component `𝑗` reads an earlier one, opened at its own
/// binder, as `lambda_elim` types `.1` out of a dependent pair.
fn component_of(tuple: &Type, of: &Expr, j: usize, opened: &Type) -> Expr {
    let own = Name::fresh("__tuple");
    let of_own = Expr::var(&own).with_ty(tuple.clone());
    let at_own = tuple
        .component_type(j, |i, ty| component_of(tuple, &of_own, i, ty))
        .expect("a projected component exists");
    let projection_ty = Type::fun_over(own, tuple.clone(), at_own, crate::ccl::FunKind::Compute);
    Expr::apply(
        of.clone_preserving_ids(),
        Expr::proj_index(j).with_ty(projection_ty),
    )
    .with_ty(opened.clone())
}

/// Whether `ty`'s extent holds keys `ty` does not: a refinement narrows the keys, a
/// projection's keys are the ones its collection holds, and a dependent tuple's later
/// components' keys are a family over the earlier ones.
pub(super) fn extent_overstates_keys(ty: &Type) -> bool {
    match ty {
        Type::Refinement(..) | Type::CollectionProjection(_) | Type::DepTuple(_) => true,
        Type::Tuple(cs) => cs.iter().any(extent_overstates_keys),
        Type::Variant(arms, _) => arms.iter().any(|(_, ty)| extent_overstates_keys(ty)),
        // A type `let` decorates the position it holds.
        Type::Let(l) => extent_overstates_keys(&l.body),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::super::test_helpers::*;
    use super::*;
    use crate::ccl::FieldKey;
    use crate::ccl::Occurrence;
    use crate::ccl::RecordEntry;
    use crate::ccl::ccl_utils::is_trivially_true_predicate;
    use crate::ccl::symbolic::symbolic;
    use rstest::rstest;
    // `super::*` also glob-imports `lambda_elim::compose`; name the test-helper
    // `compose` (`Expr::compose`) explicitly so it wins over the glob.
    use super::super::test_helpers::compose;

    /// A **sum** is a function, so it reaches the iteration decision like any collection —
    /// and must be declined there, because its domain is the witness rather than an
    /// extent.
    ///
    /// The decline has to be deliberate: a sum *is* a function and answers a domain, so
    /// what says stop is the undetermined witness. This pins that reason rather than the
    /// symptom, which an early return on a missing domain would also produce.
    #[test]
    fn an_undetermined_witness_is_not_an_iteration_source() {
        let int = Type::Base(BaseType::Int);
        let sum = Type::sum_over(
            crate::ccl::ty::TypeKind::Enumerated(vec![Type::UIntRange(2), Type::UIntRange(3)]),
            None,
            int.clone(),
        );
        // The sum *is* a function: it answers with a domain, unlike a scalar.
        let sg = sum.sum().expect("built as a sum")[0].clone();
        assert_eq!(
            sum.domain(),
            Some(Type::WitnessRef(*sg.id())),
            "a sum's domain is its own binder's witness"
        );
        assert_eq!(
            sum.codomain(),
            Some(int),
            "its codomain is witness-independent"
        );
        assert_eq!(Type::Base(BaseType::Int).domain(), None);

        // And that domain is exactly what disqualifies it as an iteration source.
        let mut expr = Expr::var(Name::from("xs")).with_ty(sum);
        let before = symbolic(&expr);
        insert_iterate_markers(
            &mut expr,
            &mut PlanningCtx::of(std_checker()),
            &PredMemo::new(),
        )
        .unwrap();
        assert_eq!(
            symbolic(&expr),
            before,
            "an undetermined witness must not be wrapped for iteration"
        );
    }

    // -----------------------------------------------------------------
    // is_iteration_bearing
    // -----------------------------------------------------------------

    #[test]
    fn test_is_iteration_bearing_iterate_apply() {
        // `Apply(true_pred, Iterate)` is the canonical marker — wrapping
        // would be redundant.
        let pred = trivially_true_predicate(int_ty());
        let iter_expr = make_iterate(pred);
        assert!(is_iteration_bearing(&iter_expr));
    }

    #[test]
    fn test_is_iteration_bearing_restrict_apply() {
        // A refined site's head is the outermost `restrict` filter
        // *applied* to an iterate source — `Apply(iterate, Apply(p,
        // Restrict))`.  It is iteration-bearing because its upstream is
        // (`make_restrict` only ever wraps an iteration source); without
        // this, a second marker pass would re-enter `wrap_with_iterate`
        // and double-iterate the refined collection.
        let iter_expr = make_iterate(trivially_true_predicate(int_ty()));
        // A non-trivial predicate (`false ▷ const`, structurally distinct
        // from the trivially-true one) so `make_restrict` actually wraps
        // the domain in a `Type::Refinement` — the refined-site shape.
        let pred = apply_primitive(
            Expr::lit(Lit::Bool(false)).with_ty(bool_ty()),
            Builtin::Const,
            fun_ty(int_ty(), bool_ty()),
        );
        let restricted = make_restrict(pred, iter_expr);
        // Sanity: the head really is a restrict applied to its upstream.
        assert!(restrict_application_upstream(&restricted).is_some());
        assert!(is_iteration_bearing(&restricted));
    }

    #[test]
    fn test_is_iteration_bearing_map_domain_apply() {
        // `Apply(_, MapDomain)` is a source: op-conversion's arm takes no input, so
        // prepending an `iterate` would strand it mid-chain.
        let int = int_ty();
        let inner = list_123();
        let expr = apply_builtin(
            inner,
            Builtin::MapDomain,
            fun_ty(
                fun_ty(Type::UIntRange(3), int.clone()),
                fun_ty(Type::UIntRange(3), int.clone()),
            ),
            fun_ty(Type::UIntRange(3), int),
        );
        assert!(is_iteration_bearing(&expr));
    }

    #[test]
    fn test_is_iteration_bearing_converse_apply() {
        // `Apply(_, Converse)` accepts `input=None` (it is itself an
        // iteration source) — recognising it prevents prepending an
        // outer iterate that would force an infinite extent over the
        // converse's input domain.
        let int = int_ty();
        let inner = list_123();
        let expr = apply_builtin(
            inner,
            Builtin::Converse,
            fun_ty(
                fun_ty(Type::UIntRange(3), int.clone()),
                fun_ty(int.clone(), fun_ty(Type::UIntRange(3), Type::UIntRange(3))),
            ),
            fun_ty(int, fun_ty(Type::UIntRange(3), Type::UIntRange(3))),
        );
        assert!(is_iteration_bearing(&expr));
    }

    #[test]
    fn test_is_iteration_bearing_const_apply_not_iteration_bearing() {
        // `Apply(_, Const)` is input-threading — wrapping it adds a real
        // iteration source.
        let int = int_ty();
        let const_apply = apply_builtin(
            Expr::lit(Lit::Int(5)).with_ty(int.clone()),
            Builtin::Const,
            fun_ty(int.clone(), fun_ty(int.clone(), int.clone())),
            fun_ty(int.clone(), int),
        );
        assert!(!is_iteration_bearing(&const_apply));
    }

    #[test]
    fn test_is_iteration_bearing_list_literal_not_iteration_bearing() {
        // List literals are iteration leaves; op-conversion's arm
        // requires an input stream, so planning must prepend iterate.
        assert!(!is_iteration_bearing(&list_123()));
    }

    #[test]
    fn test_is_iteration_bearing_var_function_typed() {
        // A **collection**-typed `Var` references a let-bound iteration source
        // that was already iterate-wrapped at its bind site, so the
        // dereference itself doesn't need another wrap. A `Var` typed as a compute
        // function has no such wrapping behind it and is not iteration-bearing.
        let coll = var("xs").with_ty(data_fun_ty(Type::UIntRange(3), int_ty()));
        assert!(is_iteration_bearing(&coll));
        let compute = var("f").with_ty(fun_ty(Type::UIntRange(3), int_ty()));
        assert!(!is_iteration_bearing(&compute));
    }

    #[test]
    fn test_is_iteration_bearing_var_scalar_not_iteration_bearing() {
        // A scalar `Var` isn't an iteration site at all — it shouldn't
        // be flagged as already-iterating either; `wrap_with_iterate`'s
        // domain-check then no-ops on it.
        let var_expr = var("x").with_ty(int_ty());
        assert!(!is_iteration_bearing(&var_expr));
    }

    #[test]
    fn test_is_iteration_bearing_record_at_head() {
        // Value-position `Record` is compiled by op-conversion's
        // `Record` arm under `input=None`; wrapping the chain would
        // feed an unwanted upstream stream in.
        let int = int_ty();
        let record = Expr::new(TypedExprNode::Record(vec![RecordEntry::new(
            "f",
            Occurrence::mint(),
            list_123(),
        )]))
        .with_ty(Type::Record(vec![(
            "f".into(),
            fun_ty(Type::UIntRange(3), int),
        )]));
        assert!(is_iteration_bearing(&record));
    }

    #[test]
    fn test_is_iteration_bearing_proj_apply() {
        // `Apply(record, Proj)` falls through to op-conversion's catch-all
        // `Apply` arm, which asserts `input.is_none()`.  Recognising
        // non-builtin function position as iteration-bearing avoids the
        // wrap-then-fail trap.
        let int = int_ty();
        let record_ty = Type::Record(vec![("f".into(), fun_ty(Type::UIntRange(3), int.clone()))]);
        let record = Expr::new(TypedExprNode::Record(vec![RecordEntry::new(
            "f",
            Occurrence::mint(),
            list_123(),
        )]))
        .with_ty(record_ty.clone());
        let proj = Expr::proj_field("f")
            .with_ty(fun_ty(record_ty, fun_ty(Type::UIntRange(3), int.clone())));
        let apply = Expr::apply(record, proj).with_ty(fun_ty(Type::UIntRange(3), int));
        assert!(is_iteration_bearing(&apply));
    }

    #[test]
    fn test_is_iteration_bearing_compose_inspects_head() {
        // `is_iteration_bearing` peeks at the first compose element —
        // a compose led by a non-iteration-bearing leaf is itself
        // wrap-eligible.
        let int = int_ty();
        let chain = compose(vec![
            list_123(),
            apply_builtin(
                Expr::tuple(vec![
                    Expr::builtin(Builtin::Id).with_ty(fun_ty(int.clone(), int.clone())),
                    apply_builtin(
                        Expr::lit(Lit::Int(10)).with_ty(int.clone()),
                        Builtin::Const,
                        fun_ty(int.clone(), fun_ty(int.clone(), int.clone())),
                        fun_ty(int.clone(), int.clone()),
                    ),
                ])
                .with_ty(Type::Tuple(vec![
                    fun_ty(int.clone(), int.clone()),
                    fun_ty(int.clone(), int.clone()),
                ])),
                Builtin::Zip,
                fun_ty(
                    Type::Tuple(vec![
                        fun_ty(int.clone(), int.clone()),
                        fun_ty(int.clone(), int.clone()),
                    ]),
                    fun_ty(int.clone(), Type::Tuple(vec![int.clone(), int.clone()])),
                ),
                fun_ty(int.clone(), Type::Tuple(vec![int.clone(), int.clone()])),
            ),
        ])
        .with_ty(fun_ty(
            Type::UIntRange(3),
            Type::Tuple(vec![int.clone(), int]),
        ));
        assert!(!is_iteration_bearing(&chain));
    }

    // -----------------------------------------------------------------
    // wrap_with_iterate
    // -----------------------------------------------------------------

    #[test]
    fn test_wrap_with_iterate_unrefined_list_prepends_trivial_iterate() {
        let mut expr = list_123();
        wrap_with_iterate(
            &mut expr,
            &mut PlanningCtx::of(std_checker()),
            &PredMemo::new(),
            "test",
        )
        .unwrap();
        let head = chain_head(&expr);
        assert!(
            is_iterate_apply(head),
            "expected iterate at chain head, got: {}",
            symbolic(&expr)
        );
        // Trivial predicate => the symbolic shortcut shows just `iterate`.
        assert!(
            symbolic(&expr).starts_with("iterate ≫"),
            "expected trivial-iterate prefix, got: {}",
            symbolic(&expr)
        );
    }

    #[test]
    fn test_wrap_with_iterate_refined_emits_iterate_then_restrict() {
        // Build a refined-domain list: `[1,2,3] : {[0,2] | some_pred} ⇒ Int`.
        // After wrapping, the iteration source is `restrict(some_pred)`
        // *applied* to a chain-head trivially-true `iterate`, with the
        // value-producer `[1, 2, 3]` composed onto it:
        //   (iterate(true) ▷ some_pred ▷ restrict) ≫ [1, 2, 3].
        let int = int_ty();
        let pred = var("some_pred").with_ty(fun_ty(Type::UIntRange(3), bool_ty()));
        let refined_domain = refined_ty(Type::UIntRange(3), pred.duplicate());

        let mut expr = list_123().with_ty(data_fun_ty(refined_domain, int));
        wrap_with_iterate(
            &mut expr,
            &mut PlanningCtx::of(std_checker()),
            &PredMemo::new(),
            "test",
        )
        .unwrap();

        let TypedExprNode::Compose(elts) = &expr.node else {
            panic!("expected Compose, got: {}", symbolic(&expr));
        };
        assert_eq!(
            elts.len(),
            2,
            "expected [source, body], got {}: {}",
            elts.len(),
            symbolic(&expr)
        );
        // Chain head is the iteration source: `restrict(some_pred)` applied
        // to the trivially-true `iterate`.
        let upstream = restrict_application_upstream(&elts[0]).unwrap_or_else(|| {
            panic!(
                "expected restrict application at head, got: {}",
                symbolic(&elts[0])
            )
        });
        let TypedExprNode::Apply { argument, function } = &upstream.node else {
            panic!(
                "expected iterate Apply as upstream, got: {}",
                symbolic(upstream)
            );
        };
        assert!(matches!(
            &function.node,
            TypedExprNode::Builtin(Builtin::Iterate)
        ));
        assert!(
            is_trivially_true_predicate(argument),
            "head iterate's predicate should be trivially true, got: {}",
            symbolic(argument)
        );
    }

    #[test]
    fn test_wrap_with_iterate_nested_refinements_emits_chain() {
        // `{D | p₁, p₂} ⇒ Int` builds the iteration source by *applying* one
        // restrict per refinement, in `application_order`, to a chain-head
        // trivially-true iterate, then composes `body` onto it:
        //   restrict(p₂)(restrict(p₁)(iterate(true))) ≫ body.
        // So the outermost application narrows by the last refinement in that
        // order, its upstream by the first, and the innermost upstream is the
        // iterate.
        let int = int_ty();
        let inner_pred = var("p_inner").with_ty(fun_ty(Type::UIntRange(3), bool_ty()));
        let outer_pred = var("p_outer").with_ty(fun_ty(Type::UIntRange(3), bool_ty()));
        let inner_refined = refined_ty(Type::UIntRange(3), inner_pred);
        let outer_refined = refined_ty(inner_refined, outer_pred);

        let mut expr = list_123().with_ty(data_fun_ty(outer_refined, int));
        wrap_with_iterate(
            &mut expr,
            &mut PlanningCtx::of(std_checker()),
            &PredMemo::new(),
            "test",
        )
        .unwrap();

        let TypedExprNode::Compose(elts) = &expr.node else {
            panic!("expected Compose, got: {}", symbolic(&expr));
        };
        // [source, body]: the source is the stack of applied restricts.
        assert_eq!(
            elts.len(),
            2,
            "expected [source, body], got {}: {}",
            elts.len(),
            symbolic(&expr)
        );
        // Outermost filter restrict(p_outer); upstream restrict(p_inner);
        // innermost upstream the trivially-true iterate.
        let outer_upstream = restrict_application_upstream(&elts[0])
            .unwrap_or_else(|| panic!("expected outer restrict, got: {}", symbolic(&elts[0])));
        let inner_upstream = restrict_application_upstream(outer_upstream).unwrap_or_else(|| {
            panic!("expected inner restrict, got: {}", symbolic(outer_upstream))
        });
        assert!(
            is_iterate_apply(inner_upstream),
            "innermost upstream should be the trivially-true iterate, got: {}",
            symbolic(inner_upstream)
        );
    }

    #[test]
    fn test_wrap_with_iterate_already_iteration_bearing_is_noop() {
        // Wrapping an `iterate(...)`-led chain leaves it untouched —
        // double-wrap would mean a redundant `IterateExtent` at runtime.
        let pred = trivially_true_predicate(int_ty());
        let mut expr = make_iterate(pred);
        let before = symbolic(&expr);
        wrap_with_iterate(
            &mut expr,
            &mut PlanningCtx::of(std_checker()),
            &PredMemo::new(),
            "test",
        )
        .unwrap();
        assert_eq!(
            symbolic(&expr),
            before,
            "wrapping an already-iterate expression should be a no-op"
        );
    }

    #[test]
    fn test_wrap_with_iterate_recurses_into_let() {
        // For a `Let { bound_expr: list, body: var }`, the helper should
        // descend: wrap the bound list and walk into the body (the
        // collection-typed Var is already iteration-bearing, so no wrap
        // there).  Critically, the Let itself is *not* prefixed
        // with iterate — that would force op-conversion's Let arm to
        // feed an unwanted input through to its bound expression.
        let int = int_ty();
        let list_ty = data_fun_ty(Type::UIntRange(3), int);
        let mut expr = Expr::let_bind(
            "xs".to_string(),
            Occurrence::mint(),
            list_123(),
            var("xs").with_ty(list_ty.clone()),
        )
        .with_ty(list_ty);

        wrap_with_iterate(
            &mut expr,
            &mut PlanningCtx::of(std_checker()),
            &PredMemo::new(),
            "test",
        )
        .unwrap();

        // Outer Let stays as a Let — no wrap inserted at the program root.
        let TypedExprNode::Let {
            bound_expr, body, ..
        } = &expr.node
        else {
            panic!("expected Let to remain at root, got: {}", symbolic(&expr));
        };
        // Bound expression is now iterate-led.
        assert!(
            is_iterate_apply(chain_head(bound_expr)),
            "bound list should be iterate-led, got: {}",
            symbolic(bound_expr)
        );
        // Body is a collection-typed Var (iteration-bearing) ⇒ unchanged.
        assert!(matches!(body.node, TypedExprNode::Var(_)));
    }

    #[test]
    fn test_wrap_with_iterate_record_is_noop() {
        // [`wrap_with_iterate`] no-ops on a Record: [`is_iteration_bearing`]
        // returns `true` for Records, which reject `input=Some` and so cannot
        // be wrapped without breaking op-conversion.
        let int = int_ty();
        let field_ty = fun_ty(Type::UIntRange(3), int.clone());
        let mut expr = Expr::new(TypedExprNode::Record(vec![
            RecordEntry::new("xs", Occurrence::mint(), list_123()),
            RecordEntry::new(
                "constant",
                Occurrence::mint(),
                Expr::lit(Lit::Int(42)).with_ty(int.clone()),
            ),
        ]))
        .with_ty(Type::Record(vec![
            ("xs".into(), field_ty),
            ("constant".into(), int),
        ]));

        let before = symbolic(&expr);
        wrap_with_iterate(
            &mut expr,
            &mut PlanningCtx::of(std_checker()),
            &PredMemo::new(),
            "test",
        )
        .unwrap();
        assert_eq!(
            symbolic(&expr),
            before,
            "wrap_with_iterate on a Record should be a no-op; insert_iterate_recurse \
             handles field wrapping at the walk site",
        );
    }

    #[test]
    fn test_wrap_with_iterate_scalar_is_noop() {
        // Top-level scalars (e.g. an aggregate result) have no domain
        // to iterate; the helper bails without modifying anything.
        let mut expr = Expr::lit(Lit::Int(5)).with_ty(int_ty());
        let before = symbolic(&expr);
        wrap_with_iterate(
            &mut expr,
            &mut PlanningCtx::of(std_checker()),
            &PredMemo::new(),
            "test",
        )
        .unwrap();
        assert_eq!(symbolic(&expr), before);
    }

    // -----------------------------------------------------------------
    // insert_iterate_recurse
    // -----------------------------------------------------------------

    #[test]
    fn test_insert_iterate_recurse_aggregate_wraps_argument() {
        // `Apply(list, Sum)` — Sum's arm needs an iteration source
        // before the scalar fold, so the argument gets iterate-wrapped.
        let int = int_ty();
        let mut expr = apply_builtin(
            list_123(),
            Builtin::Sum,
            fun_ty(fun_ty(Type::UIntRange(3), int.clone()), int.clone()),
            int,
        );
        insert_iterate_recurse(
            &mut expr,
            &mut PlanningCtx::of(std_checker()),
            &PredMemo::new(),
        )
        .unwrap();
        let TypedExprNode::Apply { argument, .. } = &expr.node else {
            panic!("expected Apply, got: {}", symbolic(&expr));
        };
        assert!(
            is_iterate_apply(chain_head(argument)),
            "Sum's argument should be iterate-led, got: {}",
            symbolic(argument)
        );
    }

    #[test]
    fn test_insert_iterate_recurse_converse_wraps_argument() {
        // `Apply(list, Converse)` — Converse compiles its argument
        // under `input=None`, so the argument is an iteration site.
        let int = int_ty();
        let mut expr = apply_builtin(
            list_123(),
            Builtin::Converse,
            fun_ty(
                fun_ty(Type::UIntRange(3), int.clone()),
                fun_ty(int.clone(), fun_ty(Type::UIntRange(3), Type::UIntRange(3))),
            ),
            fun_ty(int, fun_ty(Type::UIntRange(3), Type::UIntRange(3))),
        );
        insert_iterate_recurse(
            &mut expr,
            &mut PlanningCtx::of(std_checker()),
            &PredMemo::new(),
        )
        .unwrap();
        let TypedExprNode::Apply { argument, .. } = &expr.node else {
            panic!("expected Apply, got: {}", symbolic(&expr));
        };
        assert!(
            is_iterate_apply(chain_head(argument)),
            "Converse's argument should be iterate-led, got: {}",
            symbolic(argument)
        );
    }

    #[test]
    fn test_insert_iterate_recurse_zip_arg_tuple_left_alone() {
        // `Apply(Tuple(fields), Zip)` — Zip's arm runs the tuple under
        // `input=Some(fan_out_slot)`, so each field receives the
        // surrounding iteration via fan-out and must *not* be wrapped.
        // The catch-all `Apply` walk would otherwise wrap the inner
        // Record/Tuple fields and introduce redundant operators.
        let int = int_ty();
        let proj0 = Expr::proj_index(0).with_ty(fun_ty(
            Type::Tuple(vec![int.clone(), int.clone()]),
            int.clone(),
        ));
        let tuple_arg =
            Expr::tuple(vec![proj0.duplicate(), proj0.duplicate()]).with_ty(Type::Tuple(vec![
                fun_ty(Type::Tuple(vec![int.clone(), int.clone()]), int.clone()),
                fun_ty(Type::Tuple(vec![int.clone(), int.clone()]), int.clone()),
            ]));
        let mut expr = apply_builtin(
            tuple_arg,
            Builtin::Zip,
            fun_ty(
                Type::Tuple(vec![
                    fun_ty(Type::Tuple(vec![int.clone(), int.clone()]), int.clone()),
                    fun_ty(Type::Tuple(vec![int.clone(), int.clone()]), int.clone()),
                ]),
                fun_ty(
                    Type::Tuple(vec![int.clone(), int.clone()]),
                    Type::Tuple(vec![int.clone(), int.clone()]),
                ),
            ),
            fun_ty(
                Type::Tuple(vec![int.clone(), int.clone()]),
                Type::Tuple(vec![int.clone(), int]),
            ),
        );
        let before = symbolic(&expr);
        insert_iterate_recurse(
            &mut expr,
            &mut PlanningCtx::of(std_checker()),
            &PredMemo::new(),
        )
        .unwrap();
        assert_eq!(
            symbolic(&expr),
            before,
            "Zip's tuple-argument fields should not get iterate prepended"
        );
    }

    #[test]
    fn test_insert_iterate_recurse_copair_wraps_operands() {
        // The value-form `Copair(operands)` — op-conversion
        // compiles each operand with `input=None`, so each is an
        // iteration site.
        let int = int_ty();
        let mut expr =
            Expr::new(TypedExprNode::Copair(vec![list_123(), list_123()])).with_ty(Type::data_fun(
                Type::variant(vec![
                    (FieldKey::Index(0), Type::UIntRange(3)),
                    (FieldKey::Index(1), Type::UIntRange(3)),
                ]),
                int,
            ));
        insert_iterate_recurse(
            &mut expr,
            &mut PlanningCtx::of(std_checker()),
            &PredMemo::new(),
        )
        .unwrap();
        let TypedExprNode::Copair(operands) = &expr.node else {
            panic!("expected Copair, got: {}", symbolic(&expr));
        };
        for (i, operand) in operands.iter().enumerate() {
            assert!(
                is_iterate_apply(chain_head(operand)),
                "operand {i} should be iterate-led, got: {}",
                symbolic(operand)
            );
        }
    }

    /// The **morphism** form of a merge is left alone.
    ///
    /// A `Case` fan-out eliminated inside a lambda is a morphism out of the
    /// eliminated binder — op-conversion wires it to the fanned-out input — so
    /// wrapping an arm would hand `iterate` an input it rejects. The
    /// [`FunKind`](crate::ccl::ty::FunKind) is what says which form this is: a
    /// `Data` domain is one the runtime sweeps, a `Compute` one is an argument
    /// still to be supplied. The domains are indistinguishable structurally —
    /// both are just types — which is why the kind has to carry it.
    #[test]
    fn test_insert_iterate_recurse_leaves_a_compute_kinded_merge_alone() {
        let int = int_ty();
        // Same shape as the collection case above, differing only in kind.
        let mut expr = Expr::new(TypedExprNode::DisjointJoin(vec![list_123(), list_123()]))
            .with_ty(Type::fun(int.clone(), int));
        insert_iterate_recurse(
            &mut expr,
            &mut PlanningCtx::of(std_checker()),
            &PredMemo::new(),
        )
        .unwrap();
        let TypedExprNode::DisjointJoin(operands) = &expr.node else {
            panic!("expected DisjointJoin, got: {}", symbolic(&expr));
        };
        for (i, operand) in operands.iter().enumerate() {
            assert!(
                !is_iterate_apply(chain_head(operand)),
                "operand {i} of a morphism-kinded merge must not be iterate-led, got: {}",
                symbolic(operand)
            );
        }
    }

    #[test]
    fn test_insert_iterate_recurse_transact_wraps_writer_source() {
        use crate::ccl::{TransactKey, WriterSite};
        // A `Transact` writer's `source` is iterated by the mutable variable engine at
        // runtime (op-conversion compiles it with `input=None`), so it must be
        // iterate-wrapped here — the same as a loop source was.
        let int = int_ty();
        let list_ty = data_fun_ty(Type::UIntRange(3), int.clone());
        // A minimal induction accumulator: one key, one writer whose body is a bare
        // previous-accumulator read.  The exact body shape doesn't matter for
        // this test — we only check the writer `source` gets iterate-wrapped.
        let body = Expr::var("acc").with_ty(int.clone());
        let hist_ty = Type::Record(vec![(
            "acc".into(),
            ccl_utils::history_ty(&Type::UIntRange(3), &int),
        )]);
        let mut expr = Expr::new(TypedExprNode::Transact {
            keys: vec![TransactKey {
                name: "acc".into(),
                init: Expr::lit(Lit::Int(0)).with_ty(int.clone()),
                site: None,
            }],
            writers: vec![WriterSite {
                read_keys: vec!["acc".into()],
                write_keys: vec!["acc".into()],
                source: list_123().with_ty(list_ty.clone()),
                body,
                fed_back: Vec::new(),
            }],
            domain: Type::UIntRange(3),
            parameter: None,
        })
        .with_ty(hist_ty);

        insert_iterate_recurse(
            &mut expr,
            &mut PlanningCtx::of(std_checker()),
            &PredMemo::new(),
        )
        .unwrap();

        let TypedExprNode::Transact { writers, .. } = &expr.node else {
            panic!("expected Transact, got: {}", symbolic(&expr));
        };
        assert!(
            is_iterate_apply(chain_head(&writers[0].source)),
            "Transact writer source should be iterate-led, got: {}",
            symbolic(&writers[0].source)
        );
    }

    /// End-to-end coverage: `test_filter_over_a_projected_component` in
    /// `tests/it/compilation_pipeline/records.rs` for a filtered component, and
    /// `a_conditionally_fed_output_answers_the_requests_its_guard_admits` in
    /// `tests/it/http_server.rs` for the same shape as a program output.
    #[rstest]
    #[case::collection(data_fun_ty(Type::UIntRange(3), int_ty()), true)]
    #[case::compute_function(fun_ty(Type::UIntRange(3), int_ty()), false)]
    #[case::scalar(int_ty(), false)]
    fn test_a_product_component_is_a_site_exactly_when_it_holds_a_collection(
        #[case] component_ty: Type,
        #[case] expect_site: bool,
    ) {
        let component = list_123().with_ty(component_ty.clone());
        let mut expr = Expr::new(TypedExprNode::Record(vec![RecordEntry::new(
            "out",
            Occurrence::mint(),
            component,
        )]))
        .with_ty(Type::Record(vec![("out".into(), component_ty.clone())]));
        insert_iterate_recurse(
            &mut expr,
            &mut PlanningCtx::of(std_checker()),
            &PredMemo::new(),
        )
        .unwrap();
        let TypedExprNode::Record(fields) = &expr.node else {
            panic!("still a record: {}", symbolic(&expr));
        };
        assert_eq!(
            is_iterate_apply(chain_head(&fields[0].value)),
            expect_site,
            "{component_ty} as a product component: got {}",
            symbolic(&fields[0].value),
        );
    }

    /// A record's collection-valued field is an iteration site, and its scalar field is not.
    #[test]
    fn test_insert_iterate_recurse_wraps_a_collection_record_field() {
        let int = int_ty();
        let mut expr = Expr::new(TypedExprNode::Record(vec![
            RecordEntry::new("xs", Occurrence::mint(), list_123()),
            RecordEntry::new(
                "n",
                Occurrence::mint(),
                Expr::lit(Lit::Int(0)).with_ty(int.clone()),
            ),
        ]))
        .with_ty(Type::Record(vec![
            ("xs".into(), fun_ty(Type::UIntRange(3), int.clone())),
            ("n".into(), int),
        ]));
        insert_iterate_recurse(
            &mut expr,
            &mut PlanningCtx::of(std_checker()),
            &PredMemo::new(),
        )
        .unwrap();
        let TypedExprNode::Record(fields) = &expr.node else {
            panic!("expected Record, got: {}", symbolic(&expr));
        };
        let xs = &fields
            .iter()
            .find(|f| f.label.name() == "xs")
            .unwrap()
            .value;
        assert!(
            is_iterate_apply(chain_head(xs)),
            "the collection field `xs` is a site: {}",
            symbolic(xs)
        );
        let n = &fields.iter().find(|f| f.label.name() == "n").unwrap().value;
        assert!(
            matches!(n.node, TypedExprNode::Lit(_)),
            "the scalar field `n` is untouched: {}",
            symbolic(n)
        );
    }
}
