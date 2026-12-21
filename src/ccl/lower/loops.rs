//! `for`-loop lowering: side-effecting / generator (`yield`) loops lowering to
//! `For` nodes, and mutation-accumulation loops lowering to `Loop` nodes.

use crate::ccl::Annotation;
use crate::ccl::Occurrence;
use std::collections::HashSet;

use super::*;
use crate::{
    ccl::{BindingTransparency, Branch, Expr, Lit, Type, TypedBinding, TypedExprNode},
    chl_parser::ast::{AssignTarget, Expr as ChlExpr, IfBranch, Spanned, Stmt as ChlStmt},
};

// ---------------------------------------------------------------------------
// For-loop lowering — For CCL node
// ---------------------------------------------------------------------------

/// The spelling of the position a `For` binds beside its target. Source-disjoint, as every
/// `__` spelling lowering mints is; uniquification gives each loop its own.
pub(super) const LOOP_POSITION: &str = "__pos";

/// Whether a `yield` statement sits in `stmts` or beneath it, in the blocks [`any_stmt_beneath`]
/// enters: a nested `for` body, an `if` branch or its `else`, a `match` arm, a `try` block or an
/// `except` clause.
///
/// A `yield` in a `with` body is not found. Lowering refuses it there as "yield outside a
/// generator for-loop context".
pub(super) fn for_body_has_yield(stmts: &[Spanned<ChlStmt>]) -> bool {
    any_stmt_beneath(stmts, &|stmt| match &stmt.node {
        ChlStmt::Expr(value) => matches!(value.node, ChlExpr::Yield(_)),
        _ => false,
    })
}

/// Whether a `<<` feed statement sits in `stmts` or beneath it, in the blocks
/// [`for_body_has_yield`] searches.
///
/// Used to keep a feed-bearing side-effect loop on the `Compose`/`channelize`
/// path: only a loop with neither a feed nor a yield (a bare-effect body such
/// as `for x: bump(cnt)`, whose only possible effect is a hidden mutable write
/// inside a call) is routed to the direct-mirror `For` marker.
pub(super) fn for_body_has_feed(stmts: &[Spanned<ChlStmt>]) -> bool {
    any_stmt_beneath(stmts, &|stmt| match &stmt.node {
        ChlStmt::Expr(value) => matches!(value.node, ChlExpr::Feed { .. }),
        _ => false,
    })
}

/// Whether `p` holds of a statement in `stmts` or of one beneath it: in a `for` body or one of
/// a statement's [`branch_blocks`](ChlStmt::branch_blocks) (an `if` branch or its `else`, a
/// `match` arm, a `try` block or an `except` clause). The search enters nothing else: not a
/// `def` body, a `with` body, an `impl` or instance block, the statement under `pub`, or any
/// expression, so it misses an `if` or `match` in value position ([`ChlExpr::Block`],
/// [`block_value_stmt`]).
fn any_stmt_beneath(stmts: &[Spanned<ChlStmt>], p: &dyn Fn(&Spanned<ChlStmt>) -> bool) -> bool {
    stmts.iter().any(|stmt| {
        p(stmt)
            || match &stmt.node {
                ChlStmt::For { body, .. } => any_stmt_beneath(body, p),
                node => node
                    .branch_blocks()
                    .into_iter()
                    .any(|block| any_stmt_beneath(block, p)),
            }
    })
}

/// Whether the loop body contains a `with begin():` transaction block, as one of its
/// statements or in a branch of an `if`, a `match` or a `try`.
///
/// A routing predicate, like [`for_body_has_yield`]/[`for_body_has_feed`]: a
/// for-loop whose body has a `with` block (with or without sibling induction
/// writes/feeds) takes the direct-mirror `For` path, where the block lowers to a
/// [`TypedExprNode::Begin`] marker `transact_phase` later strips. A `with` in an inner
/// `for` is that loop's, which [`body_has_with`] asks about.
pub(super) fn for_body_has_with(stmts: &[Spanned<ChlStmt>]) -> bool {
    stmts
        .iter()
        .any(|stmt| is_with(stmt) || stmt.node.branch_blocks().into_iter().any(for_body_has_with))
}

/// Whether `stmt` is a `with begin():` block, as a statement or on an assignment's right-hand
/// side (`x = with begin(): …`).
fn is_with(stmt: &Spanned<ChlStmt>) -> bool {
    matches!(stmt.node, ChlStmt::With { .. })
        || block_value_stmt(stmt).is_some_and(|inner| matches!(inner.node, ChlStmt::With { .. }))
}

/// Whether the loop body holds a `raise` or a `try` anywhere beneath it.
///
/// A routing predicate, like [`for_body_has_with`]: such a loop takes the direct-mirror `For`
/// path, whose body is a statement chain exception elimination rewrites, and which carries the
/// loop state it adds when an exception escapes the body.
pub(super) fn for_body_has_exceptions(stmts: &[Spanned<ChlStmt>]) -> bool {
    any_stmt_beneath(stmts, &|stmt| {
        matches!(stmt.node, ChlStmt::Raise(_) | ChlStmt::Try { .. })
    })
}

/// Return `true` if the loop body's **terminal** statement is a bare *effect*
/// expression — a call (or other expression) that is neither a `yield` nor a
/// `<<` feed, e.g. `for x in xs: bump(cnt)`. Such a terminal is a hidden-writer
/// / side-effect statement (a borrowing call may write an outer mutable variable,
/// invisible pre-inference), which [`lower_direct_mirror_loop`] carries. A
/// terminal that reassigns the loop variable (`x += 1`) or a non-mutable is *not*
/// a bare effect and stays rejected by the generator path. Gates the
/// final-statement hidden-writer fallback in [`super::stmts::lower_final_stmt`];
/// mirrors the non-yield/non-feed `ChlStmt::Expr` arm of [`lower_for_body_stmt`].
///
/// TODO: this reads `stmts.last()` before `pass` removal, so a body ending in
/// `bump(c)` followed by `pass` misses the effect-call path and lowering rejects
/// the loop. Select the terminal through [`super::stmts::contributing_stmts`]
/// instead. See `src/ccl/design/lowering.md`, "`pass` statements".
pub(super) fn for_body_terminal_is_bare_effect(stmts: &[Spanned<ChlStmt>]) -> bool {
    matches!(
        stmts.last().map(|s| &s.node),
        Some(ChlStmt::Expr(value))
            if !matches!(&value.node, ChlExpr::Yield(_) | ChlExpr::Feed { .. })
    )
}

/// Lower a `for` statement to a `Compose([src, Lambda(x, body)])` CCL expression.
///
/// When the body contains `yield`, the loop is desugared:
/// ```text
/// for i in src:
///     yield e
/// ```
/// becomes
/// ```text
/// let __result = Defer in
///     (src ≫ λi → feed(__result, e)); __result
/// ```
///
/// When the body uses `<<` directly (feeding into a pre-existing defer), the
/// Compose+Lambda is returned with `Unit` type.
///
/// `outer_bindings` carries all names in scope above this loop (function args
/// and preceding lets). Assignments to these names inside the body are rejected
/// as mutation.
pub(super) fn lower_generator_for(
    target: &Spanned<AssignTarget>,
    iter: &Spanned<ChlExpr>,
    body: &[Spanned<ChlStmt>],
    outer_bindings: &HashSet<String>,
    for_span: Span,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    let iter_var = extract_name_target(target, "for-loop target")?;

    if for_body_has_yield(body) {
        // A generator with loop-carried state (the mutability design notes' §4b) — yield
        // alongside mutation of an outer-scope variable — routes through the
        // direct-mirror `For`/`MutWrite`/`Feed` path; the unified letrec
        // phase (src/ccl/design/mutability.md) builds the recurrence and
        // hoists the yield-feed to an ordinary feed of the loop's history.
        // Detect loop-carried writes (`:=` / `+=` to an outer-scope name) so we
        // can dispatch on them; mutability of each write is checked
        // post-inference, not here.
        let acc_names = find_mutation_loop_vars(body, outer_bindings);
        if !acc_names.is_empty() {
            // The generator's defer is bound around the loop and used as the
            // continuation — same shape as the plain yield-only path below.
            let defer_name = ctx.fresh_result_name();
            let continuation = ctx.tag_machinery(
                Expr::var(defer_name.clone()),
                for_span,
                "lower.generator_defer",
            );
            let site = ForSite {
                target,
                iter,
                body_stmts: body,
                acc_names: &acc_names,
                outer_bindings,
                for_span,
            };
            let inner = lower_direct_mirror_loop(&site, continuation, Some(&defer_name), ctx)?;
            return Ok(generator_defer_binding(defer_name, inner, for_span, ctx));
        }

        let source = lower_loop_source(iter, ctx)?;
        let frame_introduced = HashSet::from([iter_var.clone()]);
        // Plain yield without loop-carried mutation: desugar yield → defer + feed.
        let defer_name = ctx.fresh_result_name();
        // The loop target shadows a like-named root cell in the body.
        let for_body = ctx.with_shadowed([iter_var.clone()], |ctx| {
            lower_for_body_stmts(
                body,
                Some(&defer_name),
                outer_bindings,
                frame_introduced,
                ctx,
            )
        })?;
        let for_node = tagged_for_loop(iter_var, target.span, source, for_body, for_span, ctx);
        let feed_var = ctx.tag_machinery(
            Expr::var(defer_name.clone()),
            for_span,
            "lower.generator_defer",
        );
        let seq = ctx.tag_machinery(
            Expr::expr_stmt(for_node, feed_var),
            for_span,
            "lower.generator_defer",
        );
        Ok(generator_defer_binding(defer_name, seq, for_span, ctx))
    } else {
        let source = lower_loop_source(iter, ctx)?;
        let frame_introduced = HashSet::from([iter_var.clone()]);
        // The loop target shadows a like-named root cell in the body.
        let for_body = ctx.with_shadowed([iter_var.clone()], |ctx| {
            lower_for_body_stmts(body, None, outer_bindings, frame_introduced, ctx)
        })?;
        Ok(tagged_for_loop(
            iter_var,
            target.span,
            source,
            for_body,
            for_span,
            ctx,
        ))
    }
}

/// Build the `Compose([source, Lambda(iter_var, body)])` loop encoding (the
/// shape of [`Expr::for_loop`]), tagging **both** minted nodes — the `Compose`
/// and the interior `Lambda` — as the for statement's direct image. The comprehension phase
/// indexes it by its position before inference ([`crate::ccl::comprehension`]).
///
/// Stamped `Data`: a loop over a collection *is* that collection mapped, and
/// this is the site that knows it. Leaving the function unstamped would hand the
/// question to whatever consumed the chain, which is how a loop ends up reading
/// as a compute function.
fn tagged_for_loop(
    iter_var: String,
    target_span: Span,
    source: Expr,
    body: Expr,
    for_span: Span,
    ctx: &mut LoweringContext,
) -> Expr {
    let occurrence = ctx.occurrence_at(target_span);
    let lambda = ctx.tag_image(
        Expr::lambda(iter_var, occurrence, Type::Hole, body),
        for_span,
    );
    // A loop is a generator, so it reads its source as a comprehension does: through
    // `unbox`, which is the source itself for a plain collection and the witness the value
    // carries for a sum.
    let unbox = ctx.tag_machinery(
        Expr::builtin(crate::ccl::Builtin::Unbox),
        for_span,
        "lower.loop_source",
    );
    let read = ctx.tag_machinery(Expr::apply(source, unbox), for_span, "lower.loop_source");
    ctx.tag_image(
        Expr::compose(vec![read, lambda])
            .with_user_annotation(Type::data_fun(Type::Hole, Type::Hole)),
        for_span,
    )
}

/// Wrap a generator's lowered loop in its synthesized defer binding,
/// `let <defer_name> = Defer in <inner>` — manufactured wiring of the
/// yield-desugaring rule.
fn generator_defer_binding(
    defer_name: String,
    inner: Expr,
    for_span: Span,
    ctx: &mut LoweringContext,
) -> Expr {
    let defer = ctx.tag_machinery(
        Expr::new(TypedExprNode::Defer),
        for_span,
        "lower.generator_defer",
    );
    ctx.tag_machinery(
        Expr::let_bind(defer_name, Occurrence::mint(), defer, inner),
        for_span,
        "lower.generator_defer",
    )
}

/// Rejection for a write to a name bound *outside* a for-loop body. Inside a
/// loop a plain `=` cannot carry state across iterations, and `=` is immutable
/// regardless — it would be a per-iteration shadow that silently discards each
/// update. To mutate a mutable variable, introduce it with `:=` before the loop and write
/// it with `:=` / `+=`.
pub(super) fn outer_binding_write_error(span: Span, name: &str) -> LoweringError {
    LoweringError::unsupported(
        span,
        format!(
            "assignment to `{name}` is mutation: `{name}` is bound outside the \
             for-loop body (function argument or pre-loop binding). `=` binds \
             immutably; to mutate a mutable variable, introduce it with `:=` before the \
             loop and write it with `{name} := …` or `{name} += …`"
        ),
    )
}

/// Rejection for a **mutable variable introduced inside a for-loop body** that the loop
/// cannot sequence.
///
/// A mutable variable scoped to one iteration is a recurrence nested inside the loop's,
/// which is the nested `Transact` a nest builds ([`body_introduced_mut_vars`]). Two introductions
/// are not that: a **transactional** one, sequenced by commit time rather than by the loop
/// around it, and one in a *generator* body, whose statements the yield path lowers
/// without a recurrence.
///
/// Blocked at lowering rather than misinterpreted: the alternative every spelling used to
/// fall back on is a per-iteration shadowing `let`, which silently discards each update at
/// the iteration boundary.
fn in_loop_mut_var_error(span: Span, name: &str) -> LoweringError {
    LoweringError::unsupported(
        span,
        format!(
            "`{name}` is a mutable variable introduced inside a for-loop body, \
             which is not supported: declare it before the loop (`{name} := …`) \
             so its updates carry across iterations, or bind a per-iteration \
             value immutably with `{name} = …`"
        ),
    )
}

/// Rejection for `x op= e` inside a for-loop body where `x` is not a mutable
/// variable declared before the loop.
///
/// `op=` is a mutable write and the spec says so — *a `+=` to an immutable binding is
/// a type error, not a silent rebind*. The fallback this replaces was a per-iteration
/// shadowing `let`, which is wrong twice over: the update is discarded at the
/// iteration boundary, and because `op=` reads the old value, each iteration reads the
/// binding's *initial* value rather than the running one.
fn in_loop_aug_assign_error(span: Span, name: &str) -> LoweringError {
    LoweringError::unsupported(
        span,
        format!(
            "`{name}` is not a mutable variable, so `{name} op= …` inside a for-loop \
             body cannot accumulate into it: declare it before the loop with \
             `{name} := …` so its updates carry across iterations, or compute a \
             per-iteration value with `{name} = …`"
        ),
    )
}

/// Lower a loop's source, `for x in 𝑐` or a comprehension's `for x in 𝑐`, to the collection the
/// loop walks: `𝑐 ▷ summon(Iterable(_))::elements` (`docs/chl-spec.md`, "4.6 `for` —
/// iteration").
///
/// The call places the requirement `Iterable(C)` on `𝑐`'s type, and the loop binds each value of
/// its `Elements`. Coalescing removes the call again where `𝑐` is a structural collection, which
/// is its own `Elements`.
pub(super) fn lower_loop_source(
    iter: &Spanned<ChlExpr>,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    use crate::ccl::infer::solver::traits::{ITERABLE_ELEMENTS, StdTrait};
    let source = lower_expr(iter, ctx)?;
    let trait_ = ctx.instances.std_trait(StdTrait::Iterable);
    let label = "lower.iterable_elements";
    let elements = ctx.tag_machinery(
        Expr::new(TypedExprNode::TraitFn {
            operands: (0..trait_.arity()).map(|_| Type::Hole).collect(),
            assoc: Vec::new(),
            trait_,
            function: ITERABLE_ELEMENTS.into(),
            obligation: crate::ccl::expr::CallObligation::default(),
        }),
        iter.span,
        label,
    );
    Ok(ctx.tag_machinery(Expr::apply(source, elements), iter.span, label))
}

/// A `for` whose binder is a pattern or `_`, as the loop over a plain name it means.
///
/// `for 𝑝 in 𝑠: body` binds each element to a minted name `𝑒` and takes it apart in
/// `𝑝 = 𝑒`, the first statement of the body, so every loop site lowers a binder that is one
/// name. The pattern's names are bound by the loop, as a plain binder's name is: they shadow
/// a like-named outer binding over the body rather than writing it, which is why they are
/// returned for the caller to take out of the body's mutation scope.
pub(super) struct ForPattern {
    pub(super) target: Spanned<AssignTarget>,
    pub(super) body: Vec<Spanned<ChlStmt>>,
    pub(super) names: Vec<String>,
}

impl ForPattern {
    /// The loop `target` and `body` mean, or `None` when `target` is a plain name.
    pub(super) fn of(
        target: &Spanned<AssignTarget>,
        body: &[Spanned<ChlStmt>],
        ctx: &mut LoweringContext,
    ) -> Option<ForPattern> {
        let element = match &target.node {
            AssignTarget::Name(n) if n.as_str() != WILDCARD => return None,
            AssignTarget::Name(_) => {
                let element = ctx.fresh_ignored_payload();
                return Some(ForPattern {
                    target: Spanned::new(target.span, AssignTarget::Name(element.into())),
                    body: body.to_vec(),
                    names: Vec::new(),
                });
            }
            _ => ctx.fresh_tuple_payload(),
        };
        let take_apart = Spanned::new(
            target.span,
            ChlStmt::Assign {
                target: target.clone(),
                value: Spanned::new(target.span, ChlExpr::Name(element.as_str().into())),
                transparency: chl_parser::ast::BindingTransparency::Transparent,
            },
        );
        let names = target
            .node
            .bound_names()
            .into_iter()
            .map(|n| n.to_string())
            .collect();
        Some(ForPattern {
            target: Spanned::new(target.span, AssignTarget::Name(element.into())),
            body: std::iter::once(take_apart)
                .chain(body.iter().cloned())
                .collect(),
            names,
        })
    }

    /// `scope` without the names the pattern binds, which the loop shadows over its body.
    pub(super) fn shadow(&self, scope: &HashSet<String>) -> HashSet<String> {
        let mut scope = scope.clone();
        for name in &self.names {
            scope.remove(name);
        }
        scope
    }
}

/// The names a for-loop body's statement sits under: those bound above the loop
/// and those the frame has bound. A block right-hand side is lowered in this
/// scope, which decides whether a `:=` inside it writes a variable from outside
/// the block or introduces one of its own
/// ([`lower_block_value`](super::stmts::lower_block_value)); a nested `for`
/// takes it as its own `mutation_scope`, since its body may not mutate the
/// frame either.
fn body_scope(
    mutation_scope: &HashSet<String>,
    frame_introduced: &HashSet<String>,
) -> HashSet<String> {
    mutation_scope.union(frame_introduced).cloned().collect()
}

/// Lower the body statements of a `for`-loop to a single CCL expression.
///
/// The last statement is the body's value. A binding above it becomes a
/// [`TypedExprNode::Let`] around the rest of the body, and a feed becomes an effect
/// sequenced before the rest with [`TypedExprNode::ExprStmt`]; those two are the whole
/// of what a non-final statement may be (`docs/chl-spec.md`, "4. Statement semantics").
/// Every position lowers through [`lower_for_body_stmt`], so a feed lowers by one rule
/// wherever it sits.
///
/// `defer_name` — if `Some`, `yield e` terminals are replaced with
/// `feed(defer_name, e)`. If `None`, a `yield` is an error.
///
/// `mutation_scope` — names that cannot be assigned to (function args,
/// pre-loop lets, and enclosing for's iteration variables). Assignments to
/// these produce a mutation error.
///
/// `frame_introduced` — names introduced by the current for clause (the
/// iteration variable) and any let-bindings accumulated so far. These may
/// be re-bound (shadowed) inside the body without triggering a mutation error.
fn lower_for_body_stmts(
    stmts: &[Spanned<ChlStmt>],
    defer_name: Option<&str>,
    mutation_scope: &HashSet<String>,
    frame_introduced: HashSet<String>,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    // A loop body is a block, so it declares its own type aliases.
    with_block_type_aliases(stmts, ctx, |ctx| {
        lower_for_body_stmts_scoped(stmts, defer_name, mutation_scope, frame_introduced, ctx)
    })
}

/// [`lower_for_body_stmts`] with the body's type aliases already in scope.
fn lower_for_body_stmts_scoped(
    stmts: &[Spanned<ChlStmt>],
    defer_name: Option<&str>,
    mutation_scope: &HashSet<String>,
    mut frame_introduced: HashSet<String>,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    // Reached via `lower_for_body_stmts` from a parsed for-loop body, which
    // goes through the CHL `block` parser (`.at_least(1)`). Empty here means
    // a caller has bypassed the parser.
    assert!(
        !stmts.is_empty(),
        "lower_for_body_stmts: empty body (parser invariant violated)"
    );

    refuse_nested_cells(stmts)?;

    // The body's value is its last *contributing* statement ([`contributing_stmts`]).
    // A body that contributes nothing is `unit` — the same terminal a guard with no
    // `else` falls through to — so the loop still runs, once per element of its source,
    // and its body has no effect.
    let mut contributing = contributing_stmts(stmts);
    let Some((_, last)) = contributing.next_back() else {
        let body_span = stmts[0].span.join(stmts[stmts.len() - 1].span);
        return Ok(ctx.tag_machinery(Expr::lit(Lit::Unit), body_span, "lower.loop_unit"));
    };

    // Each item carries its statement's span so the `Let` or `ExprStmt` folded around
    // the terminal below can be tagged as that statement's direct image.
    let mut prefix: Vec<PrefixStmt<'_>> = Vec::new();

    for (_, stmt) in contributing {
        match &stmt.node {
            // A type alias binds no value, so it contributes no `Let` to the frame,
            // only the `LetType` its predicates resolve at.
            ChlStmt::Assign { target, value, .. } if type_alias_decl(target, value).is_some() => {
                prefix.push(PrefixStmt::Alias {
                    target,
                    span: stmt.span,
                });
            }
            ChlStmt::Assign {
                target,
                value,
                transparency,
            } => {
                #[cfg(test)]
                refuse_nested_sink(target, value, stmt.span)?;
                let assignment = AssignmentBindings::of(target, *transparency, stmt.span, ctx)?;
                let names = assignment.names();
                if let Some(name) = names.iter().find(|name| mutation_scope.contains(*name)) {
                    return Err(outer_binding_write_error(stmt.span, name));
                }
                let scope = body_scope(mutation_scope, &frame_introduced);
                let val = lower_assigned_value(value, &[], &scope, ctx)?;
                frame_introduced.extend(names);
                for (binder, value) in assignment.bindings(val, stmt.span, ctx) {
                    let occurrence = binder.occurrence(ctx);
                    prefix.push(PrefixStmt::Bind {
                        name: binder.name,
                        occurrence,
                        value,
                        annotation: None,
                        transparency: binder.transparency,
                        span: stmt.span,
                    });
                }
            }
            ChlStmt::AnnAssign {
                target,
                annotation,
                value,
            } => {
                let name = extract_name_target(target, "annotated assignment")?;
                if mutation_scope.contains(&name) {
                    return Err(outer_binding_write_error(stmt.span, &name));
                }
                if mut_annotation_value(&annotation.ty, ctx).is_some() {
                    return Err(mut_decl_with_assign_error(stmt.span, &name));
                }
                let ann = Annotation::new(
                    lower_let_annotation(&name, annotation, value, ctx)?,
                    ctx.occurrence_at(annotation.ty.span),
                );
                let scope = body_scope(mutation_scope, &frame_introduced);
                let val = lower_assigned_value(value, &[], &scope, ctx)?;
                frame_introduced.insert(name.clone());
                prefix.push(PrefixStmt::Bind {
                    name,
                    occurrence: ctx.occurrence_at(target.span),
                    value: val,
                    annotation: Some(ann),
                    span: stmt.span,
                    transparency: BindingTransparency::Transparent,
                });
            }
            ChlStmt::Declare {
                target,
                annotation,
                builtin,
            } => {
                if let Some(at) = builtin {
                    return Err(builtin_misplaced(*at));
                }
                let (name, occurrence, channel, ty) =
                    feed_declaration(target, annotation, stmt.span, ctx)?;
                if mutation_scope.contains(&name) {
                    return Err(outer_binding_write_error(stmt.span, &name));
                }
                frame_introduced.insert(name.clone());
                prefix.push(PrefixStmt::Bind {
                    name,
                    occurrence,
                    value: channel,
                    annotation: Some(ty),
                    span: stmt.span,
                    transparency: BindingTransparency::Transparent,
                });
            }
            ChlStmt::AugAssign { target, .. } => {
                let name = extract_name_target(target, "augmented assignment")?;
                if mutation_scope.contains(&name) {
                    return Err(outer_binding_write_error(stmt.span, &name));
                }
                // `op=` is a mutable write, and nothing in this body is mutable: an
                // outer-scope target was rejected above, and everything `frame_introduced`
                // holds was bound immutably by `=` (or is the iteration variable).
                // Rebinding it per iteration is what the spec forbids by name — the
                // update is discarded at the boundary, and since `op=` reads the old
                // value, each iteration would read the *initial* one. This path has no
                // accumulators by construction: a loop with loop-carried writes routes
                // to `lower_direct_mirror_loop` instead.
                return Err(in_loop_aug_assign_error(stmt.span, &name));
            }
            ChlStmt::Define { .. } => {
                return Err(LoweringError::unsupported(
                    stmt.span,
                    "`<<=` as a non-terminal statement in a for-loop body \
                     is not supported",
                ));
            }
            ChlStmt::FunctionDef { owner: Some(_), .. } | ChlStmt::Impl(_) => {
                return Err(LoweringError::unsupported(
                    stmt.span,
                    "an associated function is declared at a module's top level",
                ));
            }
            ChlStmt::Instance(_) => {
                return Err(LoweringError::unsupported(
                    stmt.span,
                    "an instance is declared at a module's top level",
                ));
            }
            ChlStmt::FunctionDef {
                builtin: Some(builtin),
                ..
            } => {
                return Err(builtin_misplaced(*builtin));
            }
            ChlStmt::FunctionDef {
                materialize: Some(materialize),
                ..
            } => {
                return Err(crate::ccl::materialize::not_at_top_level(materialize.span));
            }
            ChlStmt::FunctionDef {
                owner: None,
                name,
                type_params,
                params,
                output,
                requires,
                causes,
                body: fn_body,
                builtin: None,
                materialize: None,
            } => {
                let name_str = name.node.as_str().to_string();
                if mutation_scope.contains(&name_str) {
                    return Err(outer_binding_write_error(stmt.span, &name_str));
                }
                let (func_expr, annotation) = lower_def(
                    stmt.span,
                    type_params,
                    ParameterList::new(params),
                    output.as_ref(),
                    requires,
                    causes,
                    DefBody::Written(fn_body),
                    ctx,
                )?;
                frame_introduced.insert(name_str.clone());
                prefix.push(PrefixStmt::Bind {
                    name: name_str,
                    occurrence: ctx.occurrence_at(name.span),
                    value: func_expr,
                    // A `def`'s polymorphic annotation is built from its signature.
                    annotation: annotation.map(|poly| Annotation::new(poly, Occurrence::mint())),
                    span: stmt.span,
                    transparency: BindingTransparency::Transparent,
                });
            }
            // A `with begin():` transaction inside a *generator* loop body is a
            // later increment; top-level and simple `for … with begin():` loops
            // are lowered in `stmts.rs`/`transactions.rs`.
            ChlStmt::With { .. } => {
                return Err(LoweringError::unsupported(
                    stmt.span,
                    "a `with begin():` transaction inside a generator/nested for-loop body \
                     is not yet supported",
                ));
            }
            // `x := e` and `x: T := e` introduce a mutable variable inside the body. This
            // loop writes no mutable variable declared before it, so it has no recurrence
            // for the introduction to nest in, and the introduction is rejected
            // ([`in_loop_mut_var_error`]). A projected target writes an existing
            // variable rather than introducing one, and falls through below.
            ChlStmt::MutAssign { target, .. } if name_target_as_name(target).is_some() => {
                let name = extract_name_target(target, "mutable assignment")?;
                if mutation_scope.contains(&name) {
                    return Err(outer_binding_write_error(stmt.span, &name));
                }
                return Err(in_loop_mut_var_error(stmt.span, &name));
            }
            // A feed is an effect: it contributes to a deferred collection and nothing
            // to the body's value, so it is lowered by the rule that lowers it last
            // ([`lower_for_body_stmt`]) and sequenced before what follows. That is what
            // lets two feeds into one deferred collection stand in a body with no
            // accumulator, the shape [`lower_loop_body_chain`] already admits when one
            // is present.
            //
            // A binding and a feed are the whole of what a non-final statement may be
            // (`docs/chl-spec.md`, "4. Statement semantics"). An `if`, a `match` and a
            // nested `for` are the body's value and stay last: `channelize`'s fan-out
            // dispatches on a bare `Case` at the lambda body (`try_extract_fanout_feed`),
            // so one sequenced under an `ExprStmt` is not fanned out at all, and the
            // generic path it falls to builds a companion channel whose predicate
            // references the loop binder — which the post-channelize typecheck rejects.
            ChlStmt::Expr(value)
                if matches!(&value.node, ChlExpr::Yield(_) | ChlExpr::Feed { .. }) =>
            {
                let effect =
                    lower_for_body_stmt(stmt, defer_name, mutation_scope, &frame_introduced, ctx)?;
                prefix.push(PrefixStmt::Effect {
                    effect,
                    span: stmt.span,
                });
            }
            // A statement the parser could not read fails the loop, which its parse error
            // reports.
            ChlStmt::Error { .. } => return Err(LoweringError::parse_hole(stmt.span)),
            _ => {
                return Err(LoweringError::unsupported(
                    stmt.span,
                    "only assignments, function definitions, `<<` feeds and `yield` \
                     are supported as non-terminal statements in for-loop bodies",
                ));
            }
        }
    }

    let terminal = lower_for_body_stmt(last, defer_name, mutation_scope, &frame_introduced, ctx)?;

    // Fold the prefix around the terminal from outermost to innermost; each wrapper
    // images the statement it came from.
    Ok(prefix.into_iter().rev().fold(terminal, |body, item| {
        let (wrapped, span) = match item {
            PrefixStmt::Bind {
                name,
                occurrence,
                value,
                annotation: Some(a),
                transparency,
                span,
            } => {
                // An annotation states the binder's type, which is what an
                // opaque binder takes from its initializer, so the grammar
                // admits no annotated `^=` — and an annotated binding that
                // arrived opaque would lose that here silently.
                debug_assert_eq!(
                    transparency,
                    BindingTransparency::Transparent,
                    "an annotated binding is transparent"
                );
                (
                    Expr::let_bind_annotated(name, occurrence, value, body, a),
                    span,
                )
            }
            PrefixStmt::Bind {
                name,
                occurrence,
                value,
                annotation: None,
                transparency,
                span,
            } => (
                Expr::let_bind_with(name, occurrence, value, body, transparency),
                span,
            ),
            PrefixStmt::Effect { effect, span } => (Expr::expr_stmt(effect, body), span),
            // Imaged by `lower_type_alias_decl` itself.
            PrefixStmt::Alias { target, span } => {
                return lower_type_alias_decl(target, span, body, ctx);
            }
        };
        ctx.tag_image(wrapped, span)
    }))
}

/// One statement of a for-loop body that is not its last: a binding the rest of the
/// body reads, an effect sequenced before it, or a type alias declared over it.
enum PrefixStmt<'a> {
    Bind {
        name: String,
        occurrence: Occurrence,
        value: Expr,
        annotation: Option<Annotation>,
        transparency: BindingTransparency,
        span: Span,
    },
    Effect {
        effect: Expr,
        span: Span,
    },
    Alias {
        target: &'a Spanned<AssignTarget>,
        span: Span,
    },
}

/// Lower one statement of a for-loop body.
///
/// - `yield e` — `Feed(defer_name, lower(e))` (requires `defer_name` to be set)
/// - `r << e` — `Feed("r", lower(e))`
/// - `if cond: body` (no else) — `Case` with `Unit` fallthrough
/// - `match m: case …` — the same `Case`, dispatching on a tag
/// - `for j in ys: body` — nested `Compose([ys, Lambda(j, body)])`
///
/// A feed reaches here at either position: it is the body's value when it stands last,
/// and an effect [`lower_for_body_stmts`] sequences before what follows when it does
/// not. One rule lowers it either way, which is what lets two feeds into one deferred
/// collection stand in a body with no accumulator.
///
/// The other three forms are the body's value and reach here only last. `channelize`'s
/// fan-out dispatches on a bare `Case` at the lambda body (`try_extract_fanout_feed`),
/// so one sequenced under an `ExprStmt` is not fanned out at all, and the generic path
/// it falls to builds a companion channel whose predicate references the loop binder —
/// which the post-channelize typecheck rejects. [`lower_for_body_stmts`] keeps them out
/// of a non-final position for that reason.
///
/// `mutation_scope` and `frame_introduced` carry the same semantics as in
/// [`lower_for_body_stmts`]; they are threaded through for recursive calls.
fn lower_for_body_stmt(
    stmt: &Spanned<ChlStmt>,
    defer_name: Option<&str>,
    mutation_scope: &HashSet<String>,
    frame_introduced: &HashSet<String>,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    match &stmt.node {
        ChlStmt::Expr(value) => match &value.node {
            ChlExpr::Yield(y) => {
                let name = defer_name.ok_or_else(|| {
                    LoweringError::unsupported(
                        stmt.span,
                        "yield outside a generator for-loop context",
                    )
                })?;
                let feed = Expr::feed_at(
                    name.to_string(),
                    Occurrence::mint(),
                    lower_expr(y, ctx)?,
                    Some(ctx.places.site(value.span)),
                );
                Ok(ctx.tag_image(feed, stmt.span))
            }
            // `r << e` — direct feed into a named feed place.
            // Note: when inside a yield-bearing generator (defer_name is Some),
            // `r` is not validated to equal defer_name; a mismatch would
            // type-check via inference but could produce confusing behaviour.
            // A future improvement could add a lowering-time error here.
            ChlExpr::Feed { target, value: v } => {
                let feed = lower_feed(target, v, ctx)?;
                Ok(ctx.tag_image(feed, value.span))
            }
            ChlExpr::Error => Err(LoweringError::parse_hole(value.span)),
            _ => Err(LoweringError::unsupported(
                value.span,
                "for-loop body must end in a yield, `<<` feed, nested for, \
                 if-guard, or match",
            )),
        },
        ChlStmt::If {
            branches,
            else_body,
        } => {
            // `if` / `elif` [/ `else`]: one `Case` branch per guard, in source
            // order. A feeding multi-arm `Case` is fanned out by `channelize` into
            // one refined-source channel per feeding arm (predicate
            // `gᵢ ∧ ¬⋁ⱼ<ᵢ gⱼ`, first-matching-guard-wins), so `elif` and `else` are
            // both ordinary arms. The trailing arm is the `else` body when present
            // (guard `true`, so its first-match predicate is `¬⋁ⱼ gⱼ`), else a
            // `true → Unit` fallthrough (positions no guard admits do nothing).
            let mut out_branches = Vec::with_capacity(branches.len() + 1);
            for branch in branches {
                let cond = lower_expr(&branch.cond, ctx)?;
                // Same frame: pass through mutation_scope and frame_introduced
                // unchanged so the iter_var remains shadowable inside the guard.
                let arm = lower_for_body_stmts(
                    &branch.body,
                    defer_name,
                    mutation_scope,
                    frame_introduced.clone(),
                    ctx,
                )?;
                out_branches.push(Branch {
                    pattern: None,
                    guard: cond,
                    body: arm,
                });
            }
            // The fallthrough arm's guard is manufactured encoding; the `Case`
            // itself images the `if` statement. An `else` body is *not*
            // manufactured — its nodes are recorded by their own lowering, and
            // re-tagging its root here would overwrite that attribution with
            // `Machinery` (last tag wins) — so only the `Unit` synthesized to
            // stand in for a missing `else` is tagged.
            let fallthrough = match else_body {
                Some(else_body) => lower_for_body_stmts(
                    else_body,
                    defer_name,
                    mutation_scope,
                    frame_introduced.clone(),
                    ctx,
                )?,
                None => {
                    ctx.tag_machinery(Expr::lit(Lit::Unit), stmt.span, "lower.guard_fallthrough")
                }
            };
            out_branches.push(Branch {
                pattern: None,
                guard: ctx.tag_machinery(
                    Expr::lit(Lit::Bool(true)),
                    stmt.span,
                    "lower.guard_fallthrough",
                ),
                body: fallthrough,
            });
            Ok(ctx.tag_image(
                Expr::new(TypedExprNode::Case {
                    scrutinee: None,
                    branches: out_branches,
                    refuted: Default::default(),
                }),
                stmt.span,
            ))
        }
        ChlStmt::For { target, iter, body } => {
            let pattern = ForPattern::of(target, body, ctx);
            let (target, body) = match &pattern {
                Some(p) => (&p.target, p.body.as_slice()),
                None => (target, body.as_slice()),
            };
            let inner_var = extract_name_target(target, "for-loop target")?;
            let inner_source = lower_loop_source(iter, ctx)?;
            // New frame: the outer frame's names (including iter_var) move into
            // mutation_scope so that the inner body cannot mutate them, except those a
            // pattern binder shadows.
            let inner_mutation_scope = body_scope(mutation_scope, frame_introduced);
            let inner_mutation_scope = match &pattern {
                Some(p) => p.shadow(&inner_mutation_scope),
                None => inner_mutation_scope,
            };
            let inner_frame = HashSet::from([inner_var.clone()]);
            // The inner loop target shadows a like-named root cell.
            let inner_body = ctx.with_shadowed([inner_var.clone()], |ctx| {
                lower_for_body_stmts(body, defer_name, &inner_mutation_scope, inner_frame, ctx)
            })?;
            Ok(tagged_for_loop(
                inner_var,
                target.span,
                inner_source,
                inner_body,
                stmt.span,
                ctx,
            ))
        }
        // ``match m: case `tag(w): …`` — tag dispatch, the `match` counterpart of
        // the `if` above. The arms share one first-match rule over one `Case`, so
        // a feeding arm fans out as an `if` arm does. The arm also binds a
        // payload, which `lower_match_over` puts in the scope its statements are
        // lowered under; that scope is the arm's mutation scope, because a payload
        // binder is bound outside the arm's statements and writing it is rejected
        // for the reason writing the iteration variable is.
        ChlStmt::Match { scrutinee, arms } => lower_match_over(
            stmt.span,
            scrutinee,
            arms,
            mutation_scope,
            ctx,
            |body, scope, ctx| {
                lower_for_body_stmts(body, defer_name, scope, frame_introduced.clone(), ctx)
            },
        ),
        // A `with begin():` transaction as a *generator* loop-body terminal is a
        // later increment; top-level and simple `for … with begin():` loops are
        // lowered in `stmts.rs`/`transactions.rs`.
        ChlStmt::With { .. } => Err(LoweringError::unsupported(
            stmt.span,
            "a `with begin():` transaction inside a generator/nested for-loop body \
             is not yet supported",
        )),
        ChlStmt::Error { .. } => Err(LoweringError::parse_hole(stmt.span)),
        _ => Err(LoweringError::unsupported(
            stmt.span,
            "for-loop body must end in a yield, `<<` feed, nested for, if-guard, or match",
        )),
    }
}

// ---------------------------------------------------------------------------
// Mutation loop lowering — `Loop` CCL nodes
// ---------------------------------------------------------------------------

/// If `stmt` is a *mutation* of an existing binding to a simple name, return
/// that name.
///
/// Only the mutation operators qualify: `:=` ([`ChlStmt::MutAssign`]) and its
/// shorthand `+=` ([`ChlStmt::AugAssign`]). A plain `=` ([`ChlStmt::Assign`]) is
/// an immutable binding, never a mutable write — a loop body's `x = e` is a
/// per-iteration `let`, so it is *not* a loop-carried accumulator and does not
/// qualify here. (A plain `=` to a name bound *outside* the loop is then caught
/// as an error by the generator-loop path, which forbids rebinding an outer
/// name — the author must use `:=` to write a mutable variable.) `<<=` is a
/// [`ChlStmt::Define`] (deferred-collection define, not a mutation) and is
/// rejected here automatically.
fn mutation_target_name(stmt: &Spanned<ChlStmt>) -> Option<&str> {
    match &stmt.node {
        ChlStmt::AugAssign { target, .. } => write_target_name(target),
        // `write_target_name`, not `name_target_as_name`: `m[k] := v` mutates `m`, so
        // the loop carries `m` as an accumulator even though the target binds nothing.
        ChlStmt::MutAssign { target, .. } => write_target_name(target),
        _ => None,
    }
}

/// The statement an assignment's block right-hand side wraps, when this
/// statement has one.
///
/// The accumulator scans below walk statements, and a block right-hand side
/// puts statements inside an expression, so a write in one of its branches is
/// invisible to them without this. It is a loop-carried write like any other:
/// `WriterWalk` walks the bound `Case`'s branches as a statement `if`'s and
/// merges the value it binds.
fn block_value_stmt(stmt: &Spanned<ChlStmt>) -> Option<&Spanned<ChlStmt>> {
    let value = match &stmt.node {
        ChlStmt::Assign { value, .. }
        | ChlStmt::AnnAssign { value, .. }
        | ChlStmt::AugAssign { value, .. }
        | ChlStmt::MutAssign { value, .. }
        | ChlStmt::Define { value, .. }
        | ChlStmt::Expr(value) => value,
        _ => return None,
    };
    match &value.node {
        ChlExpr::Block(inner) => Some(inner),
        _ => None,
    }
}

/// Scan a for-loop body for assignments that mutate names already
/// bound in `mutation_scope`.  Returns every such name in first-mention
/// order, deduplicated, so the direct-mirror loop's `acc_names` cover
/// *all* loop-carried accumulators.
///
/// Used by [`lower_middle_stmt`] both as a predicate ("is this for-loop a
/// mutation accumulator loop?" — non-empty result) and as the canonical
/// accumulator list for [`lower_direct_mirror_loop`].  The body's own
/// sequential walk there handles every individual mutation; this just
/// decides which names are loop-carried.
///
/// `o <<= x` is a [`ChlStmt::Define`] (deferred-collection define), not a
/// mutation — [`mutation_target_name`] filters those out.
pub(super) fn find_mutation_loop_vars(
    body: &[Spanned<ChlStmt>],
    mutation_scope: &HashSet<String>,
) -> Vec<String> {
    let mut vars = Vec::new();
    let mut seen = HashSet::new();
    collect_mutation_loop_vars(body, mutation_scope, &mut vars, &mut seen);
    vars
}

/// Recurse the accumulator scan into `if`/`elif`/`else` branches, `match` arms, `try` blocks
/// and inner `for` loops: a `+=` / `:=` under a conditional is still a loop-carried accumulator
/// (`mut_elim::WriterWalk` merges the paths into one writer decision), and one inside an
/// inner loop is a write the nested recurrence carries. `with begin()` blocks are not entered:
/// they carry their own transactional keys.
fn collect_mutation_loop_vars(
    body: &[Spanned<ChlStmt>],
    scope: &HashSet<String>,
    vars: &mut Vec<String>,
    seen: &mut HashSet<String>,
) {
    for stmt in body {
        if let Some(name) = mutation_target_name(stmt)
            && scope.contains(name)
            && seen.insert(name.to_string())
        {
            vars.push(name.to_string());
        }
        match &stmt.node {
            // An inner `for` writing an outer accumulator makes the enclosing loop a
            // mutation loop too: the write is one the nested recurrence carries.
            ChlStmt::For { body, .. } => collect_mutation_loop_vars(body, scope, vars, seen),
            node => {
                for block in node.branch_blocks() {
                    collect_mutation_loop_vars(block, scope, vars, seen);
                }
            }
        }
        if let Some(inner) = block_value_stmt(stmt) {
            collect_mutation_loop_vars(std::slice::from_ref(inner), scope, vars, seen);
        }
    }
}

/// The first name a top-level plain `=` ([`ChlStmt::Assign`]) in `body` binds, through a
/// destructuring pattern included, that is bound *outside* the loop (`mutation_scope`).
///
/// `=` binds immutably, so such a write is not a mutable-variable mutation — it is a
/// per-iteration shadow that silently discards each update, almost always a
/// mistaken accumulator. A no-yield / no-feed mutation loop bypasses
/// [`lower_for_body_stmts`] (which rejects the same shape), so its caller uses
/// this to reject it explicitly and point the author at `:=`. Real mutations
/// (`:=` / `+=`) are surfaced by [`find_mutation_loop_vars`], not here.
pub(super) fn first_outer_plain_assign<'a>(
    body: &'a [Spanned<ChlStmt>],
    mutation_scope: &HashSet<String>,
) -> Option<&'a str> {
    body.iter().find_map(|stmt| match &stmt.node {
        ChlStmt::Assign { target, .. } => target
            .node
            .bound_names()
            .into_iter()
            .find(|n| mutation_scope.contains(n.as_str()))
            .map(SmolStr::as_str),
        _ => None,
    })
}

/// The `for` statement a loop-lowering entry point is lowering: everything the
/// statement itself says, as against the continuation and the generator defer
/// the caller supplies.
///
/// `acc_names` may be empty: a bare-effect loop (`for x: bump(cnt)`) has no
/// *visible* accumulator, since the write is hidden inside a call and only
/// surfaces post-inline. The phase then decides — a `MutWrite` in the inlined
/// body makes it an accumulator loop, a write-free body makes it a no-op.
///
/// `outer_bindings` is the scope the loop sits in. The body's own statements
/// consult it to lower a block right-hand side, whose meaning depends on which
/// names are bound above the block
/// ([`lower_block_value`](super::stmts::lower_block_value)).
pub(super) struct ForSite<'a> {
    pub target: &'a Spanned<AssignTarget>,
    pub iter: &'a Spanned<ChlExpr>,
    pub body_stmts: &'a [Spanned<ChlStmt>],
    pub acc_names: &'a [String],
    pub outer_bindings: &'a HashSet<String>,
    pub for_span: Span,
}

/// Whether a statement list holds a `with begin():` block anywhere beneath it. The search enters
/// the blocks [`any_stmt_beneath`] enters, and also a block statement in value position on an
/// assignment's right-hand side or in an expression statement ([`block_value_stmt`]), as in
/// `z = if c: …`.
///
/// [`for_body_has_with`] asks only about the body's own statements, which is what
/// routes a loop carrying a transaction. This asks the transitive question an inner
/// loop needs: a commit site anywhere inside it is one the nested `Transact` cannot key.
fn body_has_with(stmts: &[Spanned<ChlStmt>]) -> bool {
    any_stmt_beneath(stmts, &|stmt| {
        matches!(stmt.node, ChlStmt::With { .. })
            || block_value_stmt(stmt)
                .is_some_and(|inner| body_has_with(std::slice::from_ref(inner)))
    })
}

/// Whether `body` holds a bare effect statement — a call that may hide a write through a
/// borrowed parameter ([`for_body_terminal_is_bare_effect`]) — anywhere a write in it would
/// reach the enclosing loops: in a branch, an arm or a deeper loop.
fn body_has_bare_call(body: &[Spanned<ChlStmt>]) -> bool {
    any_stmt_beneath(body, &|stmt| match &stmt.node {
        ChlStmt::Expr(value) => !matches!(value.node, ChlExpr::Yield(_) | ChlExpr::Feed { .. }),
        _ => false,
    })
}

/// What a feed-only loop nested in a mutation loop holds that the compiler does not compile
/// yet, if anything: a `yield`, a `match`, or a filter or a source that reads a binding in the
/// mutation loop's body or a mutable variable an enclosing loop writes. The language accepts
/// each, so the refusal is an internal error, a gap to close.
///
/// `source` and `body` are the lowered source and body of the loop over `iter_var`; in the
/// body, a filter is a `Case` that feeds. A filter or a source may read a local binder around
/// this loop (`is_local_binder`: a loop's variable, a `def`'s parameter, a match arm's or a
/// comprehension's binder), what the scope around the mutation loop binds (`outer_bindings`),
/// and a `let` the feed-only loops' bodies bind from those. A mutable
/// variable the enclosing loops write (`written`) takes one value per position of theirs, so
/// neither may read it, even where `outer_bindings` holds it, nor a `let` that reads it.
fn nested_feed_only_gap(
    body_stmts: &[Spanned<ChlStmt>],
    iter_var: &str,
    source: &Expr,
    body: &Expr,
    outer_bindings: &HashSet<String>,
    written: &[String],
    is_local_binder: &dyn Fn(&str) -> bool,
) -> Option<&'static str> {
    type Names = HashSet<Name>;
    if for_body_has_yield(body_stmts) {
        return Some("a `yield` in a feed-only loop nested in a mutation loop is not compiled yet");
    }
    if body_has_match(body_stmts) {
        return Some("a `match` in a feed-only loop nested in a mutation loop is not compiled yet");
    }
    let is_written = |n: &Name| written.iter().any(|w| w == n.base());
    // A name the mutation loop's body binds or its loops write, as against one the feed-only
    // loops bind (`lets`, `loops`) or the scope around the mutation loop binds.
    let reads_mutation_scope = |e: &Expr, lets: &Names, loops: &Names| {
        crate::ccl::ccl_utils::free_names(e).iter().any(|n| {
            !lets.contains(n)
                && !loops.contains(n)
                && !is_local_binder(n.base())
                && (!outer_bindings.contains(n.base()) || is_written(n))
        })
    };
    // A filter reads nothing of the mutation loop's scope. `lets` are the `let`s the nest binds
    // from what it may read; one the nest binds from a written variable is in `from_written`.
    let filter_gap = |guard: &Expr, lets: &Names, from_written: &Names, loops: &Names| {
        let reads = crate::ccl::ccl_utils::free_names(guard);
        if reads
            .iter()
            .any(|n| from_written.contains(n) || (!lets.contains(n) && is_written(n)))
        {
            Some(WRITTEN_FILTER_GAP)
        } else if reads_mutation_scope(guard, lets, loops) {
            Some(BINDING_FILTER_GAP)
        } else {
            None
        }
    };
    if reads_mutation_scope(source, &Names::new(), &Names::new()) {
        return Some(SOURCE_GAP);
    }
    fn feeds(expr: &Expr) -> bool {
        matches!(expr.node, TypedExprNode::Feed { .. }) || expr.any_child(feeds)
    }
    struct Checks<'c> {
        source: &'c dyn Fn(&Expr, &Names, &Names) -> bool,
        filter: &'c dyn Fn(&Expr, &Names, &Names, &Names) -> Option<&'static str>,
        written: &'c dyn Fn(&Name) -> bool,
    }
    /// The `let`s the feed-only nest's bodies bind so far: `own` from what a filter may read,
    /// `from_written` from a variable an enclosing loop writes.
    #[derive(Clone, Default)]
    struct Lets {
        own: Names,
        from_written: Names,
    }
    /// The gap under `expr`, beneath the loops `loops` of the feed-only nest.
    fn walk(expr: &Expr, lets: &mut Lets, loops: &Names, checks: &Checks) -> Option<&'static str> {
        match &expr.node {
            TypedExprNode::Compose(elts) => match elts.split_last() {
                Some((last, sources)) => match &last.node {
                    TypedExprNode::Lambda { params, body } => {
                        if sources.iter().any(|s| (checks.source)(s, &lets.own, loops)) {
                            return Some(SOURCE_GAP);
                        }
                        let mut loops = loops.clone();
                        loops.extend(params.iter().map(|p| p.name.clone()));
                        walk(body, &mut lets.clone(), &loops, checks)
                    }
                    _ => children(expr, lets, loops, checks),
                },
                None => None,
            },
            TypedExprNode::Let {
                binding,
                bound_expr,
                body,
            } => walk(bound_expr, lets, loops, checks).or_else(|| {
                let reads = crate::ccl::ccl_utils::free_names(bound_expr);
                if reads
                    .iter()
                    .any(|n| lets.from_written.contains(n) || (checks.written)(n))
                {
                    lets.from_written.insert(binding.name.clone());
                } else if !(checks.source)(bound_expr, &lets.own, loops) {
                    lets.own.insert(binding.name.clone());
                }
                walk(body, lets, loops, checks)
            }),
            // An `if` statement that feeds is a filter; a value's `Case` is not.
            TypedExprNode::Case { branches, .. } if branches.iter().any(|b| feeds(&b.body)) => {
                branches.iter().find_map(|b| {
                    (checks.filter)(&b.guard, &lets.own, &lets.from_written, loops)
                        .or_else(|| walk(&b.body, lets, loops, checks))
                })
            }
            _ => children(expr, lets, loops, checks),
        }
    }
    fn children(
        expr: &Expr,
        lets: &mut Lets,
        loops: &Names,
        checks: &Checks,
    ) -> Option<&'static str> {
        let mut found = None;
        expr.any_child(|c| {
            found = walk(c, lets, loops, checks);
            found.is_some()
        });
        found
    }
    const SOURCE_GAP: &str = "a loop whose source reads a binding in the mutation loop's body or \
                              a mutable variable an enclosing loop writes, nested in a mutation \
                              loop and only feeding, is not compiled yet";
    const WRITTEN_FILTER_GAP: &str = "a filter that reads a mutable variable an enclosing loop \
                                      writes, in a feed-only loop nested in a mutation loop, is \
                                      not compiled yet";
    const BINDING_FILTER_GAP: &str = "a filter that reads a binding in the mutation loop's body, \
                                      in a feed-only loop nested in it, is not compiled yet";
    walk(
        body,
        &mut Lets::default(),
        &Names::from([Name::from(iter_var)]),
        &Checks {
            source: &reads_mutation_scope,
            filter: &filter_gap,
            written: &is_written,
        },
    )
}

/// Whether a statement list holds a `match` anywhere beneath it.
fn body_has_match(stmts: &[Spanned<ChlStmt>]) -> bool {
    any_stmt_beneath(stmts, &|stmt| matches!(stmt.node, ChlStmt::Match { .. }))
}

/// Lower an inner `for` in a loop body to the direct-mirror `For` node a top-level
/// mutation loop produces.
///
/// The node is the same one either way, so `mut_elim` meets a nested loop as a `For`
/// inside the enclosing loop's body chain and folds one recurrence against the other.
/// The source is lowered before the inner binder is shadowed, so it reads the
/// enclosing loop's binder — a dependent inner source — and the body carries the
/// enclosing loop's accumulators, a write to one being a write the nest sequences.
fn lower_nested_loop(
    site: &ForSite<'_>,
    yield_defer: Option<&str>,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    let &ForSite {
        target,
        iter,
        body_stmts,
        acc_names,
        outer_bindings,
        for_span,
    } = site;
    // A commit site is keyed on the loop that encloses it, and a nested `Transact` does
    // not yet carry one: `transact_phase` strips each `Begin` against a single
    // enclosing loop, and the accumulator scan does not enter a `with` block, so an
    // inner loop around one loses its own iteration rather than sequencing it. Refuse
    // while that is true — the answer would otherwise be silently short.
    if body_has_with(body_stmts) {
        return Err(LoweringError::unsupported(
            for_span,
            "a `with begin():` transaction inside a nested `for` is not supported: the \
             commit site is keyed on one enclosing loop, so the inner loop's own \
             iteration would not sequence it.  Move the transaction to the outer loop \
             body.",
        ));
    }
    // A nested loop is folded as a recurrence over what it writes of the loops around it,
    // so one that writes none of their mutable variables has nothing to fold. One that feeds
    // is a feed-only loop; one whose body only binds or writes variables of its own is not
    // realized yet. A bare call may write through a borrow (`bump(y)`), which lowering
    // runs too early to see, so a body holding one and no feed is left for `mut_elim` to
    // classify, as a flat loop's is: it drops one whose calls turn out to write nothing.
    let mut writes = Vec::new();
    collect_mutation_loop_vars(
        body_stmts,
        &acc_names.iter().cloned().collect(),
        &mut writes,
        &mut HashSet::new(),
    );
    let feeds = for_body_has_feed(body_stmts) || for_body_has_yield(body_stmts);
    if writes.is_empty() && !feeds && !body_has_bare_call(body_stmts) {
        return Err(LoweringError::unsupported(
            for_span,
            "a nested `for` loop must write a mutable variable declared outside it or \
             feed: one whose body only binds values or writes variables of its own is not \
             supported yet.",
        ));
    }
    let iter_var = extract_name_target(target, "for-loop target")?;
    let source = lower_loop_source(iter, ctx)?;
    // One that feeds and writes nothing outside it is a feed-only loop, built as one is
    // anywhere ([`tagged_for_loop`]); a `yield` in it feeds the enclosing generator.
    if writes.is_empty() && feeds {
        let frame_introduced = HashSet::from([iter_var.clone()]);
        let for_body = ctx.with_shadowed([iter_var.clone()], |ctx| {
            lower_for_body_stmts(
                body_stmts,
                yield_defer,
                outer_bindings,
                frame_introduced,
                ctx,
            )
        })?;
        if let Some(gap) = nested_feed_only_gap(
            body_stmts,
            &iter_var,
            &source,
            &for_body,
            outer_bindings,
            acc_names,
            &|n| ctx.is_shadowed(n),
        ) {
            return Err(LoweringError::internal(for_span, gap));
        }
        // A bare call may write an outer mutable variable through a borrow, which lowering
        // cannot see and this route does not fold. `lower_for_body_stmts` refuses one in a
        // loop body, which is what makes the route sound.
        debug_assert!(
            !body_has_bare_call(body_stmts),
            "a feed-only nested loop lowered a body holding a bare call: a write through a borrow \
             in it would be dropped, since this route folds no recurrence"
        );
        return Ok(tagged_for_loop(
            iter_var,
            target.span,
            source,
            for_body,
            for_span,
            ctx,
        ));
    }
    let chain = ctx.with_shadowed([iter_var.clone()], |ctx| {
        // A `yield` in the inner body feeds the generator the enclosing loop is in, one
        // value per inner iteration.
        lower_loop_body_chain(
            body_stmts,
            acc_names,
            yield_defer,
            outer_bindings,
            for_span,
            ctx,
        )
    })?;
    let occurrence = ctx.occurrence_at(target.span);
    Ok(ctx.tag_image(
        Expr::new(TypedExprNode::For {
            position: Box::new(Name::raw(LOOP_POSITION)),
            target: TypedBinding {
                parameter_mode: Default::default(),
                name: iter_var.into(),
                occurrence,
                ty: Type::Hole,
                user_annotation: None,
                transparency: BindingTransparency::Transparent,
                // The loop's place, which names the stores of the variables it writes.
                site: Some(ctx.places.site(target.span)),
            },
            iter: Box::new(source),
            body: Box::new(chain),
        }),
        for_span,
    ))
}

/// Lower a `for` statement in a `with begin():` block to the `For` node an inner loop in
/// a loop body lowers to. Its accumulators are the variables in `scope` its body writes:
/// a cell, whose transaction-local value the loop folds, or a mutable variable declared
/// outside the block. The writer walk folds the loop into the block's decision as a nested
/// recurrence (`src/ccl/design/mutability.md`, "A loop in a transaction").
pub(super) fn lower_tx_loop(
    target: &Spanned<AssignTarget>,
    iter: &Spanned<ChlExpr>,
    body: &[Spanned<ChlStmt>],
    scope: &HashSet<String>,
    for_span: Span,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    let scope = &ctx.with_root_cells(scope);
    let pattern = ForPattern::of(target, body, ctx);
    let shadowed;
    let (target, body, scope) = match &pattern {
        Some(p) => {
            shadowed = p.shadow(scope);
            (&p.target, p.body.as_slice(), &shadowed)
        }
        None => (target, body, scope),
    };
    let acc_names = find_mutation_loop_vars(body, scope);
    let site = ForSite {
        target,
        iter,
        body_stmts: body,
        acc_names: &acc_names,
        outer_bindings: scope,
        for_span,
    };
    lower_nested_loop(&site, None, ctx)
}

/// The mutable variables a loop body **introduces**, against the statement that
/// introduces each.
///
/// A `:=` naming something the loop does not already accumulate declares a mutable
/// variable scoped to one iteration of this loop. Its sequencing domain is whatever
/// writes it — an inner `for`, or the rest of this body — so it is a recurrence nested
/// inside this one, which is the nested `Transact` a nest already builds.
///
/// A later `:=` to the same name is a write to what the first one introduced, so only the
/// first statement index is recorded.
fn body_introduced_mut_vars(
    body_stmts: &[Spanned<ChlStmt>],
    acc_names: &[String],
) -> HashMap<String, usize> {
    let mut introduced: HashMap<String, usize> = HashMap::new();
    for (i, stmt) in contributing_stmts(body_stmts) {
        let ChlStmt::MutAssign { target, .. } = &stmt.node else {
            continue;
        };
        let Some(name) = name_target_as_name(target) else {
            continue;
        };
        if acc_names.iter().any(|a| a == name) {
            continue;
        }
        introduced.entry(name.to_string()).or_insert(i);
    }
    introduced
}

/// Lower a mutation loop to the direct-mirror shape
/// `ExprStmt(For { target, iter, body }, continuation)` consumed by the
/// unified letrec phase (src/ccl/design/mutability.md).
///
/// The body lowers statement-by-statement without read-your-writes
/// shadowing: writes to `acc_names` become [`TypedExprNode::MutWrite`]
/// markers, `<<` feeds and `yield`s become [`TypedExprNode::Feed`] markers,
/// a bare expression statement (e.g. a call to a writer that borrows
/// `bump(cnt)`) becomes a side-effect `ExprStmt`, and their embedded reads
/// stay bare `Var`s. The phase threads the recurrence, the read-your-writes
/// shadowing, and hoists each in-loop feed to an ordinary feed of the loop's
/// history for channelize to route. Other assignments are per-iteration `Let`s.
///
/// `yield_defer` names the synthesised generator defer a `yield` feeds; a
/// `yield` with no `yield_defer` in scope is an error.
pub(super) fn lower_direct_mirror_loop(
    site: &ForSite<'_>,
    continuation: Expr,
    yield_defer: Option<&str>,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    let &ForSite {
        target,
        iter,
        body_stmts,
        acc_names,
        outer_bindings,
        for_span,
    } = site;
    let iter_var = extract_name_target(target, "for-loop target")?;
    let source = lower_loop_source(iter, ctx)?;

    // Build the statement chain right-to-left, ending in Unit (the For's
    // body is a statement, not a value). The loop target is in scope over the
    // body — shadow it so a body read of a like-named root cell is
    // read as the loop local, not gated as a mutable variable read outside a transaction.
    let chain = ctx.with_shadowed([iter_var.clone()], |ctx| {
        lower_loop_body_chain(
            body_stmts,
            acc_names,
            yield_defer,
            outer_bindings,
            for_span,
            ctx,
        )
    })?;

    // The direct-mirror `For` images the for statement; the sequencing
    // `ExprStmt` splicing it before the continuation is manufactured.
    let occurrence = ctx.occurrence_at(target.span);
    let for_node = ctx.tag_image(
        Expr::new(TypedExprNode::For {
            position: Box::new(Name::raw(LOOP_POSITION)),
            target: TypedBinding {
                parameter_mode: Default::default(),
                name: iter_var.into(),
                occurrence,
                ty: Type::Hole,
                user_annotation: None,
                transparency: BindingTransparency::Transparent,
                // The loop's place, which names the stores of the variables it writes.
                site: Some(ctx.places.site(target.span)),
            },
            iter: Box::new(source),
            body: Box::new(chain),
        }),
        for_span,
    );
    Ok(ctx.tag_machinery(
        Expr::expr_stmt(for_node, continuation),
        for_span,
        "lower.stmt_seq",
    ))
}

/// Lower a for-loop body's statement list to the direct-mirror statement chain
/// (right-to-left, ending in `Unit`; the `For` body is a statement, not a
/// value). Shared by [`lower_direct_mirror_loop`] and the conditional-write
/// `ChlStmt::If` arm below, which recurses through it to lower each branch's
/// body identically — so a `+=` under an `if` produces the same `MutWrite`
/// marker it would at top level, just nested inside a statement-position `Case`.
fn lower_loop_body_chain(
    body_stmts: &[Spanned<ChlStmt>],
    acc_names: &[String],
    yield_defer: Option<&str>,
    outer_bindings: &HashSet<String>,
    for_span: Span,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    // The body, and each `if`-branch it recurses into, is a block, so each
    // declares its own type aliases.
    with_block_type_aliases(body_stmts, ctx, |ctx| {
        lower_loop_body_chain_scoped(
            body_stmts,
            acc_names,
            yield_defer,
            outer_bindings,
            for_span,
            ctx,
        )
    })
}

/// [`lower_loop_body_chain`] with the body's type aliases already in scope.
fn lower_loop_body_chain_scoped(
    body_stmts: &[Spanned<ChlStmt>],
    acc_names: &[String],
    yield_defer: Option<&str>,
    outer_bindings: &HashSet<String>,
    for_span: Span,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    refuse_nested_cells(body_stmts)?;
    // Every node this chain mints is recorded: an unrecorded lowering mint is a
    // `Leak::Unrecorded` at the lowering boundary. A statement's own image gets
    // `tag_image`; the `ExprStmt` that sequences one statement before the rest is
    // manufactured plumbing (`src/ccl/design/provenance.md`, "The seam").
    // A mutable variable this body introduces accumulates over the rest of it exactly as
    // one declared before the loop accumulates over the loop, so from its introducing
    // statement on it joins the set the body's writes are read against — including the
    // inner loops and conditionals this chain recurses into, which is where the write
    // usually sits. A statement before the introduction does not see it: a branch there
    // that writes the same name introduces its own.
    let introduced = body_introduced_mut_vars(body_stmts, acc_names);
    // A body with no mutable variable declared before it carried by this loop — one whose
    // only writes sit in `with begin():` blocks — has no recurrence for an introduction to
    // nest in, so the introduction is refused as a generator body's is.
    if acc_names.is_empty()
        && let Some((name, &at)) = introduced.iter().min_by_key(|&(_, &at)| at)
    {
        return Err(in_loop_mut_var_error(body_stmts[at].span, name));
    }
    let declared_before = acc_names;
    let mut chain = ctx.tag_machinery(Expr::lit(Lit::Unit), for_span, "lower.loop_unit");
    for (i, stmt) in contributing_stmts(body_stmts).rev() {
        let in_scope: Vec<String> = declared_before
            .iter()
            .cloned()
            .chain(
                introduced
                    .iter()
                    .filter(|&(_, &at)| at <= i)
                    .map(|(name, _)| name.clone()),
            )
            .collect();
        let acc_names = in_scope.as_slice();
        chain = match &stmt.node {
            ChlStmt::Assign { target, value, .. } if type_alias_decl(target, value).is_some() => {
                lower_type_alias_decl(target, stmt.span, chain, ctx)
            }
            // `x = value` — a plain immutable binding. Inside a loop body it
            // is a per-iteration shadowing `let`, *never* a mutable write: `=`
            // is not a mutation operator (accumulators are written with `:=`
            // / `+=`). A loop-carried accumulator therefore never appears here.
            ChlStmt::Assign {
                target,
                value,
                transparency,
            } => {
                #[cfg(test)]
                refuse_nested_sink(target, value, stmt.span)?;
                let assignment = AssignmentBindings::of(target, *transparency, stmt.span, ctx)?;
                let val = lower_assigned_value(value, &[], outer_bindings, ctx)?;
                assignment.wrap(val, chain, stmt.span, ctx)
            }
            // `x op= value` — a mutable write, always. A write to an accumulator
            // declared before the loop is the `MutWrite` the phase threads as the
            // recurrence; `op=` on anything else is a write to a non-mutable, which
            // is a type error and not a rebind. It cannot fall back to a shadowing
            // `let` for the same reason `:=` cannot: the update would be discarded
            // at the iteration boundary, and `op=` reads the old value, so a
            // per-iteration rebind reads the *seed* every time.
            ChlStmt::AugAssign { target, op, value } => {
                let name = write_target_name(target)
                    .ok_or_else(|| {
                        LoweringError::unsupported(
                            target.span,
                            "augmented assignment must name a place",
                        )
                    })?
                    .to_string();
                if !acc_names.contains(&name) {
                    return Err(in_loop_aug_assign_error(stmt.span, &name));
                }
                let rhs = lower_assigned_value(value, &[], outer_bindings, ctx)?;
                let write = if let AssignTarget::Projected(path) = &target.node {
                    lower_projected_aug_write(path, *op, rhs, stmt.span, ctx)?
                } else {
                    let val = lower_aug_binop(&name, *op, rhs, stmt.span, ctx)?;
                    let occurrence = ctx.occurrence_at(target.span);
                    ctx.tag_image(Expr::mut_write(name, occurrence, val), stmt.span)
                };
                ctx.tag_image(Expr::expr_stmt(write, chain), stmt.span)
            }
            // `x := value` — a write to an accumulator, lowered to the `MutWrite` the
            // phase threads as the recurrence. The accumulator is one declared before
            // the loop, or one this body introduced ([`body_introduced_mut_vars`]); the
            // statement that introduces it mints the `MutDecl` instead, scoping the
            // mutable variable to the rest of the iteration.
            ChlStmt::MutAssign {
                target,
                value,
                annotation,
            } => {
                let name = write_target_name(target)
                    .ok_or_else(|| {
                        LoweringError::unsupported(
                            target.span,
                            "mutable assignment: only simple name targets are supported",
                        )
                    })?
                    .to_string();
                if introduced.get(&name) == Some(&i) {
                    let (value_ty, _, storage) = match annotation {
                        None => (Type::Hole, Type::Hole, crate::ccl::StorageKind::Induction),
                        Some(ann) => check_mut_decl_annotation(&name, ann, stmt.span, ctx)?,
                    };
                    assert!(
                        !storage.is_cell(),
                        "`refuse_nested_cells` refuses a cell declared in a loop body"
                    );
                    // `D = Hole`: the domain is whatever writes it — an inner `for`, or
                    // the rest of this body — which the unified phase resolves exactly as
                    // it does for one declared before a top-level loop.
                    let mut_ty = Type::mutable(Type::Hole, value_ty);
                    let init = lower_assigned_value(value, &[], outer_bindings, ctx)?;
                    let occurrence = ctx.occurrence_at(target.span);
                    let decl = Expr::mut_decl(name, occurrence, mut_ty, init, chain)
                        .declared_at(ctx.places.site(target.span));
                    ctx.tag_image(decl, stmt.span)
                } else {
                    if !acc_names.contains(&name) {
                        return Err(in_loop_mut_var_error(stmt.span, &name));
                    }
                    // Both projected and whole-place writes target the same accumulator.
                    let write = match &target.node {
                        AssignTarget::Projected(path) => lower_projected_write(
                            path,
                            annotation.as_ref(),
                            value,
                            &[],
                            outer_bindings,
                            stmt.span,
                            ctx,
                        )?,
                        _ => {
                            let val = lower_assigned_value(value, &[], outer_bindings, ctx)?;
                            let occurrence = ctx.occurrence_at(target.span);
                            ctx.tag_image(Expr::mut_write(name, occurrence, val), stmt.span)
                        }
                    };
                    ctx.tag_image(Expr::expr_stmt(write, chain), stmt.span)
                }
            }
            // `y: T = value` — an ordinary annotated per-iteration local, the
            // annotated counterpart of the plain `y = value` binding above.
            // Lowers to an annotated shadowing `let` (never a `MutWrite`: a
            // `Mut(…)` accumulator must be declared *before* the loop, matching
            // `lower_for_body_stmts`).
            ChlStmt::AnnAssign {
                target,
                annotation,
                value,
            } => {
                let name = extract_name_target(target, "annotated assignment")?;
                if mut_annotation_value(&annotation.ty, ctx).is_some() {
                    return Err(mut_decl_with_assign_error(stmt.span, &name));
                }
                let ann = Annotation::new(
                    lower_let_annotation(&name, annotation, value, ctx)?,
                    ctx.occurrence_at(annotation.ty.span),
                );
                let val = lower_assigned_value(value, &[], outer_bindings, ctx)?;
                let occurrence = ctx.occurrence_at(target.span);
                ctx.tag_image(
                    Expr::let_bind_annotated(name, occurrence, val, chain, ann),
                    stmt.span,
                )
            }
            ChlStmt::Declare {
                target,
                annotation,
                builtin,
            } => {
                if let Some(at) = builtin {
                    return Err(builtin_misplaced(*at));
                }
                let (name, occurrence, channel, ty) =
                    feed_declaration(target, annotation, stmt.span, ctx)?;
                ctx.tag_image(
                    Expr::let_bind_annotated(name, occurrence, channel, chain, ty),
                    stmt.span,
                )
            }
            // `o << value` — an in-loop feed. Emitted as a raw `Feed` marker
            // (reads stay bare); the phase resolves its value in the
            // read-your-writes environment and hoists it out of the loop.
            ChlStmt::Expr(value)
                if let ChlExpr::Feed {
                    target,
                    value: feed_value,
                } = &value.node =>
            {
                let feed = lower_feed(target, feed_value, ctx)?;
                let feed = ctx.tag_image(feed, value.span);
                ctx.tag_machinery(Expr::expr_stmt(feed, chain), stmt.span, "lower.stmt_seq")
            }
            // `yield value` — a feed into the surrounding generator's defer.
            ChlStmt::Expr(value) if let ChlExpr::Yield(y) = &value.node => {
                let defer_name = yield_defer.ok_or_else(|| {
                    LoweringError::unsupported(
                        value.span,
                        "yield outside a generator for-loop context",
                    )
                })?;
                let lowered = lower_expr(y, ctx)?;
                let site = ctx.places.site(value.span);
                let feed = ctx.tag_image(
                    Expr::feed_at(
                        defer_name.to_string(),
                        Occurrence::mint(),
                        lowered,
                        Some(site),
                    ),
                    value.span,
                );
                ctx.tag_machinery(Expr::expr_stmt(feed, chain), stmt.span, "lower.stmt_seq")
            }
            // ``match m: case `tag(w): …`` — tag dispatch over a conditional
            // write path, the `match` counterpart of the `if` below. Every arm
            // is a write path; there is no complement, because the arms
            // partition the scrutinee's tags.
            ChlStmt::Match { scrutinee, arms } => {
                let case = lower_match_over(
                    stmt.span,
                    scrutinee,
                    arms,
                    outer_bindings,
                    ctx,
                    |body, scope, ctx| {
                        lower_loop_body_chain(body, acc_names, yield_defer, scope, stmt.span, ctx)
                    },
                )?;
                ctx.tag_machinery(Expr::expr_stmt(case, chain), stmt.span, "lower.stmt_seq")
            }
            // `raise e` — the rest of the iteration runs only where it does not raise, which
            // exception elimination decides; here it is one statement of the chain.
            ChlStmt::Raise(value) => {
                let value = lower_expr(value, ctx)?;
                let raise = ctx.tag_image(
                    Expr::new(TypedExprNode::Raise {
                        value: Box::new(value),
                    }),
                    stmt.span,
                );
                ctx.tag_machinery(Expr::expr_stmt(raise, chain), stmt.span, "lower.stmt_seq")
            }
            // `try: … except T as e: …` — its blocks are write paths of this body, as a
            // `match`'s arms are.
            ChlStmt::Try { body, handlers } => {
                let attempt = lower_try_over(
                    stmt.span,
                    body,
                    handlers,
                    outer_bindings,
                    ctx,
                    |body, scope, ctx| {
                        lower_loop_body_chain(body, acc_names, yield_defer, scope, stmt.span, ctx)
                    },
                )?;
                ctx.tag_machinery(Expr::expr_stmt(attempt, chain), stmt.span, "lower.stmt_seq")
            }
            // `if p: … [else: …]` — a conditional write path. Lowered to a
            // statement-position filter-`Case` (`[gᵢ → branchᵢ; true → else|unit]`).
            // `mut_elim::WriterWalk` merges its branches into one writer
            // decision with a per-accumulator value-`Case`. See
            // `src/ccl/design/mutability.md`, "Value-selecting `Case` and
            // conditional induction writes".
            ChlStmt::If {
                branches,
                else_body,
            } => {
                let case = build_loop_if_case(
                    branches,
                    else_body.as_deref(),
                    acc_names,
                    yield_defer,
                    outer_bindings,
                    stmt.span,
                    ctx,
                )?;
                ctx.tag_machinery(Expr::expr_stmt(case, chain), stmt.span, "lower.stmt_seq")
            }
            // A bare expression statement — the `Feed`/`Yield` guards above
            // did not match, so this is an ordinary side-effect (e.g. a call
            // to a writer that borrows, `bump(cnt)`). Sequence it before
            // the rest; its value is discarded (the loop body is a statement),
            // so it is an expression statement, which inference refuses when it
            // causes nothing ([`EXPRESSION_STATEMENT`]).
            ChlStmt::Expr(value) => {
                let lowered = lower_statement_expr(value, ctx)?;
                ctx.tag_machinery(
                    Expr::expr_stmt(lowered, chain),
                    stmt.span,
                    EXPRESSION_STATEMENT,
                )
            }
            // `with begin(): <block>` — a per-iteration transaction, emitted
            // as a `Begin` marker (one statement in the loop body). Its
            // atomic writes/reads live in the block; sibling induction `+=`
            // writes and `<<` feeds around it stay on this loop body.
            // `transact_phase` strips the `Begin` into a commit-record site
            // keyed on this loop and leaves the induction remainder for the
            // recurrence — which is what lets one loop mix both.
            ChlStmt::With { .. } => {
                let begin = lower_with_block(stmt, outer_bindings, ctx)?;
                ctx.tag_machinery(Expr::expr_stmt(begin, chain), stmt.span, "lower.stmt_seq")
            }
            // An inner `for` — a nested recurrence. It images the same direct-mirror
            // `For` a top-level loop does, sequenced before the chain, so `mut_elim`
            // meets a loop inside a loop body and folds it against the enclosing
            // one. Its source is lowered in the body's scope, which is what lets the
            // source name the outer binder.
            ChlStmt::For {
                target,
                iter,
                body: inner_body,
            } => {
                let pattern = ForPattern::of(target, inner_body, ctx);
                let shadowed;
                let (target, inner_body, outer_bindings) = match &pattern {
                    Some(p) => {
                        shadowed = p.shadow(outer_bindings);
                        (&p.target, p.body.as_slice(), &shadowed)
                    }
                    None => (target, inner_body.as_slice(), outer_bindings),
                };
                let site = ForSite {
                    target,
                    iter,
                    body_stmts: inner_body,
                    acc_names,
                    outer_bindings,
                    for_span: stmt.span,
                };
                let inner = lower_nested_loop(&site, yield_defer, ctx)?;
                ctx.tag_machinery(Expr::expr_stmt(inner, chain), stmt.span, "lower.stmt_seq")
            }
            // A statement the parser could not read fails the loop, which its parse error
            // reports.
            ChlStmt::Error { .. } => return Err(LoweringError::parse_hole(stmt.span)),
            _ => {
                return Err(LoweringError::unsupported(
                    stmt.span,
                    "only assignments (`x = …`, `x op= …`), `<<` feeds, \
                     `yield`, `if` guards, `match` dispatch, `with begin():` \
                     transactions, nested `for` loops, and bare side-effect calls \
                     are supported inside a for-loop body. A declaration goes above the \
                     loop, `@LoadFrom` included: its value is a snapshot, so a \
                     per-iteration one would be the same constant every time",
                ));
            }
        };
    }
    Ok(chain)
}

/// Build the statement-position filter-`Case` for an `if`/`elif`/`else` in a
/// for-loop body (a conditional induction write / feed). Each branch's body is
/// lowered through [`lower_loop_body_chain`] (so nested writes and feeds lower
/// identically to top-level ones); a missing `else` becomes an implicit
/// `true → unit` carry-forward branch — the position where the accumulator
/// keeps its previous value. `mut_elim::WriterWalk` merges this `Case`'s
/// branches into one writer decision with a per-accumulator value-`Case`.
fn build_loop_if_case(
    branches: &[IfBranch],
    else_body: Option<&[Spanned<ChlStmt>]>,
    acc_names: &[String],
    yield_defer: Option<&str>,
    outer_bindings: &HashSet<String>,
    stmt_span: Span,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    let mut out = Vec::with_capacity(branches.len() + 1);
    for br in branches {
        let guard = lower_expr(&br.cond, ctx)?;
        let body = lower_loop_body_chain(
            &br.body,
            acc_names,
            yield_defer,
            outer_bindings,
            br.cond.span,
            ctx,
        )?;
        out.push(Branch {
            pattern: None,
            guard,
            body,
        });
    }
    let else_chain = match else_body {
        Some(eb) => {
            lower_loop_body_chain(eb, acc_names, yield_defer, outer_bindings, stmt_span, ctx)?
        }
        // The implicit carry-forward arm: manufactured, so it is tagged here rather
        // than carrying a statement's image.
        None => ctx.tag_machinery(Expr::lit(Lit::Unit), stmt_span, "lower.loop_if_carry"),
    };
    out.push(Branch {
        pattern: None,
        guard: ctx.tag_machinery(Expr::lit(Lit::Bool(true)), stmt_span, "lower.loop_if_carry"),
        body: else_chain,
    });
    // The `Case` images the `if` statement inside the loop body.
    Ok(ctx.tag_image(
        Expr::new(TypedExprNode::Case {
            scrutinee: None,
            branches: out,
            refuted: Default::default(),
        }),
        stmt_span,
    ))
}

/// Lower a mutation loop that feeds or yields, via the direct-mirror
/// `For`/`MutWrite`/`Feed` path (the unified letrec phase routes the feeds).
/// A `yield`ing loop is a generator: allocate its `__result` defer, wrap the
/// loop in `let __result = Defer in <loop>; __result`, and lower each `yield`
/// as a feed to `__result`. A `<<`-only loop feeds pre-existing defers/sinks
/// and needs no wrapper.
pub(super) fn lower_generator_or_mutation_loop(
    site: &ForSite<'_>,
    continuation: Expr,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    if for_body_has_yield(site.body_stmts) {
        let yield_defer = ctx.fresh_result_name();
        let inner = lower_direct_mirror_loop(site, continuation, Some(&yield_defer), ctx)?;
        Ok(generator_defer_binding(
            yield_defer,
            inner,
            site.for_span,
            ctx,
        ))
    } else {
        lower_direct_mirror_loop(site, continuation, None, ctx)
    }
}

#[cfg(test)]
mod tests {
    use super::super::test_helpers::*;
    use super::super::*;
    use crate::ccl::symbolic::symbolic;
    use rstest::rstest;

    // -----------------------------------------------------------------------
    // Generator function tests
    // -----------------------------------------------------------------------

    #[rstest]
    // Simple generator: map pattern.
    #[case(
        indoc::indoc! {r#"
            def doubles(xs):
                for x in xs:
                    yield x * 2
            doubles"#},
        indoc::indoc! {r#"
            let doubles : (_ ⇒ _) = λ xs → let __result_0 = defer
            in xs ▷ Iterable::elements ▷ unbox ≫ (λ x → feed(__result_0, x * 2)); __result_0
            in doubles"#}
    )]
    // Multi-param generator: captures outer parameter, which the body reads by name.
    #[case(
        indoc::indoc! {r#"
            def add_to(xs, n):
                for x in xs:
                    yield x + n
            add_to"#},
        indoc::indoc! {r#"
            let add_to : (((_, _): (_, _)) ⇒ _) = λ (xs, n) → let __result_0 = defer
            in xs ▷ Iterable::elements ▷ unbox ≫ (λ x → feed(__result_0, x + n)); __result_0
            in add_to"#}
    )]
    // Generator with if-guard: guard becomes a Case in the For body.
    #[case(
        indoc::indoc! {r#"
            def positives(xs):
                for x in xs:
                    if x > 0:
                        yield x
            positives"#},
        indoc::indoc! {r#"
            let positives : (_ ⇒ _) = λ xs → let __result_0 = defer
            in xs ▷ Iterable::elements ▷ unbox ≫ (λ x → { x > 0 → feed(__result_0, x); true → unit }); __result_0
            in positives"#}
    )]
    // Nested for-loops: inner iter independent of outer loop variable.
    #[case(
        indoc::indoc! {r#"
            def cross(xs, ys):
                for x in xs:
                    for y in ys:
                        yield x + y
            cross"#},
        indoc::indoc! {r#"
            let cross : (((_, _): (_, _)) ⇒ _) = λ (xs, ys) → let __result_0 = defer
            in xs ▷ Iterable::elements ▷ unbox ≫ (λ x → ys ▷ Iterable::elements ▷ unbox ≫ (λ y → feed(__result_0, x + y))); __result_0
            in cross"#}
    )]
    // Three-level nested for.
    #[case(
        indoc::indoc! {r#"
            def triple(xs, ys, zs):
                for x in xs:
                    for y in ys:
                        for z in zs:
                            yield x + y + z
            triple"#},
        indoc::indoc! {r#"
            let triple : (((_, _, _): (_, _, _)) ⇒ _) = λ (xs, ys, zs) → let __result_0 = defer
            in xs ▷ Iterable::elements ▷ unbox ≫ (λ x → ys ▷ Iterable::elements ▷ unbox ≫ (λ y → zs ▷ Iterable::elements ▷ unbox ≫ (λ z → feed(__result_0, x + y + z)))); __result_0
            in triple"#}
    )]
    // Guard before inner for: Case wraps the nested For node.
    #[case(
        indoc::indoc! {r#"
            def cross_filtered(xs, ys):
                for x in xs:
                    if x > 0:
                        for y in ys:
                            yield y
            cross_filtered"#},
        indoc::indoc! {r#"
            let cross_filtered : (((_, _): (_, _)) ⇒ _) = λ (xs, ys) → let __result_0 = defer
            in xs ▷ Iterable::elements ▷ unbox ≫ (λ x → { x > 0 → ys ▷ Iterable::elements ▷ unbox ≫ (λ y → feed(__result_0, y)); true → unit }); __result_0
            in cross_filtered"#}
    )]
    // Let-binding in generator body: y is a fresh local per iteration.
    #[case(
        indoc::indoc! {r#"
            def with_let(xs):
                for x in xs:
                    y = x + 1
                    yield y * 2
            with_let"#},
        indoc::indoc! {r#"
            let with_let : (_ ⇒ _) = λ xs → let __result_0 = defer
            in xs ▷ Iterable::elements ▷ unbox ≫ (λ x → let y = x + 1
            in feed(__result_0, y * 2)); __result_0
            in with_let"#}
    )]
    // Iter-var shadowing: x = x + 1 re-binds x as a let inside the For body.
    #[case(
        indoc::indoc! {r#"
            def shadow(xs):
                for x in xs:
                    x = x + 1
                    yield x
            shadow"#},
        indoc::indoc! {r#"
            let shadow : (_ ⇒ _) = λ xs → let __result_0 = defer
            in xs ▷ Iterable::elements ▷ unbox ≫ (λ x → let x = x + 1
            in feed(__result_0, x)); __result_0
            in shadow"#}
    )]
    // Dependent inner iter: inner source references the outer iter var.
    #[case(
        indoc::indoc! {r#"
            def dep(xss):
                for xs in xss:
                    for x in xs:
                        yield x
            dep"#},
        indoc::indoc! {r#"
            let dep : (_ ⇒ _) = λ xss → let __result_0 = defer
            in xss ▷ Iterable::elements ▷ unbox ≫ (λ xs → xs ▷ Iterable::elements ▷ unbox ≫ (λ x → feed(__result_0, x))); __result_0
            in dep"#}
    )]
    // Let inside an if-guard body.
    #[case(
        indoc::indoc! {r#"
            def guarded_let(xs):
                for x in xs:
                    if x > 0:
                        y = x * 2
                        yield y
            guarded_let"#},
        indoc::indoc! {r#"
            let guarded_let : (_ ⇒ _) = λ xs → let __result_0 = defer
            in xs ▷ Iterable::elements ▷ unbox ≫ (λ x → { x > 0 → let y = x * 2
            in feed(__result_0, y); true → unit }); __result_0
            in guarded_let"#}
    )]
    fn test_lower_generator_fn(#[case] code: &str, #[case] expected: &str) {
        let stmts = parse_module(code);
        let ccl = lower_stmts(&stmts, &mut std_context())
            .into_result()
            .expect("lowering failed");
        assert_eq!(symbolic(&ccl), expected);
    }

    // -----------------------------------------------------------------------
    // Generator function negative / mutation-loop tests
    // -----------------------------------------------------------------------

    /// A feed-only loop nested in a mutation loop is refused with an internal error where it
    /// holds what the compiler does not compile yet, and lowers where its filters read only
    /// loop variables, what the scope around the mutation loop binds and no loop writes, and
    /// the nest's `let`s of those.
    #[rstest::rstest]
    #[case::a_filter_reading_the_enclosing_loop(
        indoc::indoc! {"
            if j > i:
                out << j
        "},
        None
    )]
    #[case::a_filter_reading_a_binding_of_the_enclosing_loop(
        indoc::indoc! {"
            if j > m:
                out << j
        "},
        Some("a filter that reads a binding in the mutation loop's body")
    )]
    #[case::a_filter_reading_a_mutable_variable_the_enclosing_loop_writes(
        indoc::indoc! {"
            if j > t:
                out << j
        "},
        Some("a filter that reads a mutable variable an enclosing loop writes")
    )]
    #[case::a_filter_reading_a_binding_of_its_own_loop(
        indoc::indoc! {"
            n = j * 10
            if n > 150:
                out << j
        "},
        None
    )]
    #[case::a_filter_reading_a_binding_that_reads_the_enclosing_loop(
        indoc::indoc! {"
            n = i * 10
            if j > n:
                out << j
        "},
        None
    )]
    #[case::a_filter_reading_a_binding_that_reads_a_mutable_variable_the_enclosing_loop_writes(
        indoc::indoc! {"
            n = t * 10
            if j > n:
                out << j
        "},
        Some("a filter that reads a mutable variable an enclosing loop writes")
    )]
    #[case::a_source_reading_the_enclosing_loop(
        indoc::indoc! {"
            for k in [z for z in [1, 2] if z > j]:
                out << k
        "},
        None
    )]
    #[case::a_source_reading_a_binding_of_its_loop(
        indoc::indoc! {"
            n = j + 1
            for k in [z for z in [11, 21] if z > n]:
                out << k
        "},
        None
    )]
    #[case::a_source_reading_a_binding_of_the_mutation_loop(
        indoc::indoc! {"
            for k in [z for z in [5, 15] if z > m]:
                out << k + j
        "},
        Some("a loop whose source reads a binding in the mutation loop's body or a mutable variable an enclosing loop writes")
    )]
    #[case::a_source_reading_a_mutable_variable_the_enclosing_loop_writes(
        indoc::indoc! {"
            for k in [z for z in [1, 2] if z > t]:
                out << k + j
        "},
        Some("a loop whose source reads a binding in the mutation loop's body or a mutable variable an enclosing loop writes")
    )]
    #[case::a_match(
        indoc::indoc! {"
            match `some(j):
                case `some(v):
                    out << v
                case `none:
                    out << 0
        "},
        Some("a `match`")
    )]
    #[case::a_filter_reading_its_own_loop_and_the_outer_scope(
        indoc::indoc! {"
            if j > lim:
                out << j + t
        "},
        None
    )]
    fn a_feed_only_loop_in_a_mutation_loop(#[case] inner: &str, #[case] gap: Option<&str>) {
        let inner: String = inner.lines().map(|l| format!("        {l}\n")).collect();
        let code = indoc::formatdoc! {"
            lim = 15
            t := 0
            out: Feed(_)
            for i in [1, 2]:
                t += i
                m = i * 10
                for j in [10, 20]:
            {inner}"};
        let stmts = parse_module(&code);
        let lowered = lower_stmts(&stmts, &mut std_context()).into_result();
        match gap {
            None => {
                lowered.expect("lowering failed");
            }
            Some(gap) => {
                let errs = lowered.expect_err("expected an internal error");
                let [LoweringError::Internal { message, .. }] = errs.as_slice() else {
                    panic!("expected one internal error, got {errs:?}")
                };
                assert!(message.contains(gap), "expected {gap:?}, got: {message}");
            }
        }
    }

    /// A `yield` from a feed-only loop nested in a generator's mutation loop is refused with an
    /// internal error.
    #[test]
    fn a_yield_from_a_feed_only_loop_in_a_mutation_loop() {
        let code = indoc::indoc! {r#"
            def g(xs):
                t := 0
                for i in xs:
                    t += i
                    for j in [10, 20]:
                        yield j
            g"#};
        let err = expect_one_lowering_error(code);
        let LoweringError::Internal { message, .. } = &err else {
            panic!("expected an internal error, got {err:?}")
        };
        assert!(message.contains("a `yield`"), "got: {message}");
    }

    /// Augmented assignment to iter var (shadowing) in a generator for-loop.
    /// This is NOT a yield — the for-loop body ends in `bad` (the bare var),
    /// which is not a yield, so this should still be rejected.
    #[test]
    fn test_generator_aug_assign_no_yield_rejected() {
        let code = indoc::indoc! {r#"
            def bad(xs):
                for x in xs:
                    x += 1
            bad"#};
        let err = expect_one_lowering_error(code);
        assert!(matches!(err, LoweringError::Unsupported { .. }));
    }

    /// Brainstorm §4b — a generator with loop-carried state lowers to a
    /// `Loop` whose body contains a raw `Feed(__result_*, …)` followed by
    /// a `(step: …)` Record, with the surrounding `let __result = defer`
    /// collecting the yields.  [`crate::ccl::channelize`] absorbs
    /// the raw `Feed` into a `__to_<defer>` field on the same Record
    /// before inference.
    #[test]
    fn test_generator_with_loop_carried_mutation_lowers() {
        let code = indoc::indoc! {r#"
            def running_totals(items):
                total := 0
                for item in items:
                    total += item
                    yield total
            running_totals"#};
        let stmts = parse_module(code);
        let ccl = lower_stmts(&stmts, &mut std_context())
            .into_result()
            .expect("running_totals should lower as a direct-mirror generator loop");
        let s = symbolic(&ccl);
        // The generator lowers to the direct-mirror shape: a `__result` defer
        // bound around a `For` loop whose body writes `total` and feeds the
        // defer with each yield. The unified letrec phase turns this into a
        // causal `LetRec` and hoists the yield-feed (src/ccl/design/mutability.md).
        assert!(
            s.contains("__result_") && s.contains("defer"),
            "should bind a defer for the generator's yields: {s}"
        );
        assert!(
            s.contains("for item in"),
            "should produce a direct-mirror `For` loop over `item`: {s}"
        );
        assert!(
            s.contains("total :="),
            "should emit a `MutWrite` (`total := …`) for the accumulator: {s}"
        );
        assert!(
            s.contains("feed(__result_"),
            "should feed the generator defer with each yield: {s}"
        );
    }

    /// Rebinding a function *parameter* with a plain `=` inside a generator
    /// loop is rejected: `=` binds immutably, so it cannot carry state across
    /// iterations. The error points at `:=` (introduce a mutable variable to mutate).
    #[test]
    fn test_generator_mutation_of_arg_rejected() {
        let code = indoc::indoc! {r#"
            def bad(xs, n):
                for x in xs:
                    n = n + 1
                    yield n
            bad"#};
        let err = expect_one_lowering_error(code);
        let LoweringError::Unsupported { message: msg, .. } = &err else {
            panic!("expected an unsupported error, got {err:?}")
        };
        assert!(
            msg.contains("mutation") && msg.contains("`n`") && msg.contains(":="),
            "error should call out mutation of `n` and hint at `:=`: {msg}"
        );
    }

    /// Mutation of an outer-frame variable from inside a *nested* generator
    /// for-loop is still rejected.  The outer for-body has a yield (via the
    /// inner loop), so the mutation-loop path doesn't fire; the generator
    /// path then sees `y = y + z` as an assignment to a name bound outside
    /// the inner for's own frame and rejects it.
    #[test]
    fn test_generator_mutation_across_nested_for_rejected() {
        let code = indoc::indoc! {r#"
            def bad(xs, ys):
                for x in xs:
                    y = 0
                    for z in ys:
                        y = y + z
                        yield y
            bad"#};
        let err = expect_one_lowering_error(code);
        let LoweringError::Unsupported { message: msg, .. } = &err else {
            panic!("expected an unsupported error, got {err:?}")
        };
        assert!(
            msg.contains("mutation") && msg.contains("`y`"),
            "error should mention mutation of `y`: {msg}"
        );
    }

    /// A plain `=` accumulator (`x = x + i` over an outer `x`, no `:=`) is
    /// rejected rather than silently lowering to a no-op per-iteration shadow:
    /// `=` binds immutably. The error points at `:=` — accumulators are opt-in.
    #[test]
    fn test_plain_accumulator_requires_mut() {
        let code = indoc::indoc! {r#"
            x = 0
            for i in [1, 2, 3]:
                x = x + i
            x"#};
        let err = expect_one_lowering_error(code);
        let LoweringError::Unsupported { message: msg, .. } = &err else {
            panic!("expected an unsupported error, got {err:?}")
        };
        assert!(
            msg.contains("mutation") && msg.contains("`x`") && msg.contains(":="),
            "error should hint at `:=`: {msg}"
        );
    }

    /// Mutation of an outer-scope variable nested inside an `if` in a
    /// for-loop body is rejected with a targeted message that names the
    /// variable and points at the nesting, rather than falling through
    /// to the generator-for fallback's generic "must end in yield".
    #[test]
    fn test_mutation_nested_in_if_else_now_lowers() {
        // A mutation nested under an `if`/`else` is a conditional induction
        // write — no longer rejected. Both legs become branches of the
        // statement-position filter-`Case`, which `mut_elim::WriterWalk`
        // merges into one writer decision with a per-accumulator value-`Case`.
        let code = indoc::indoc! {r#"
            x := 0
            for i in [1, 2]:
                if i > 0:
                    x := x + i
                else:
                    x := x - i
            x"#};
        let stmts = parse_module(code);
        let ccl = lower_stmts(&stmts, &mut std_context())
            .into_result()
            .expect("conditional if/else induction write should lower");
        let s = symbolic(&ccl);
        assert_eq!(
            s,
            indoc::indoc! {r#"
                x : Mut(_, _) := 0
                in for i in [1, 2] ▷ Iterable::elements do { i > 0 → x := x + i; unit; true → x := x - i; unit }; unit; x"#},
            "if/else conditional write lowers to a two-branch filter-Case, each \
             leg carrying its own MutWrite: {s}"
        );
    }

    /// `if/else` inside a generator for-loop body lowers: the `else` becomes the
    /// trailing `true`-guarded `Case` arm (its first-match predicate `¬(x > 0)`),
    /// which `channelize` fans out as its own feeding channel.
    #[test]
    fn test_generator_if_else_in_body_lowers() {
        let code = indoc::indoc! {r#"
            def bad(xs):
                for x in xs:
                    if x > 0:
                        yield x
                    else:
                        yield 0
            bad"#};
        let stmts = parse_module(code);
        lower_stmts(&stmts, &mut std_context())
            .into_result()
            .expect("if/else in a generator for-loop body should lower");
    }

    /// A for/yield loop preceded by assignments is supported: the preceding
    /// lets wrap the generator expression.
    #[test]
    fn test_generator_with_preloop_let() {
        let code = indoc::indoc! {r#"
            def f(xs):
                a = 5
                for x in xs:
                    yield x + a
            f"#};
        let stmts = parse_module(code);
        let ccl = lower_stmts(&stmts, &mut std_context())
            .into_result()
            .expect("lowering failed");
        let s = symbolic(&ccl);
        assert!(
            s.contains("let a = 5") && s.contains("x + a"),
            "should have pre-loop let and body referencing it: {s}"
        );
    }

    /// A conditional induction write `if p: x += i` lowers the loop body to
    /// a statement-position filter-`Case` — the write leg under the guard and an
    /// implicit `true → unit` carry-forward branch — with the accumulator write a
    /// `MutWrite` marker inside the guarded branch. `mut_elim::WriterWalk`
    /// merges these branches into one writer decision with a per-accumulator value-`Case`.
    #[test]
    fn test_lower_conditional_induction_write() {
        let code = indoc::indoc! {r#"
            x := 0
            for i in [1, 2, 3]:
                if i > 1:
                    x += i
            x"#};
        let stmts = parse_module(code);
        let ccl = lower_stmts(&stmts, &mut std_context())
            .into_result()
            .expect("conditional induction write should lower");
        let s = symbolic(&ccl);
        assert_eq!(
            s,
            indoc::indoc! {r#"
                x : Mut(_, _) := 0
                in for i in [1, 2, 3] ▷ Iterable::elements do { i > 1 → x := x + i; unit; true → unit }; unit; x"#},
            "conditional write lowers to a statement-position filter-Case with the \
             MutWrite in the guarded leg and a `true → unit` carry-forward complement"
        );
    }
}
