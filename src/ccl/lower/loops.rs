//! `for`-loop lowering: every `for`, a generator's (`yield`) included, lowers to a direct-mirror
//! `For` node.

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

/// Lower a `for` statement to the direct-mirror `For` node ([`lower_direct_mirror_loop`]),
/// sequenced before `rest`, the statements after it. A loop with no `rest` ends its block, and its
/// value is the block's: the unit, or the collection of its yields for a loop whose body yields.
/// Such a generator loop feeds each yield to a defer bound around it, so
/// ```text
/// for i in src:
///     yield e
/// ```
/// at the end of a block becomes
/// ```text
/// let __result = Defer in (for i in src do feed(__result, e); unit); __result
/// ```
pub(super) fn lower_for_loop(
    site: &ForSite<'_>,
    rest: Option<Expr>,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    if !for_body_has_yield(site.body_stmts) {
        let rest = rest.unwrap_or_else(|| {
            ctx.tag_machinery(Expr::lit(Lit::Unit), site.for_span, "lower.loop_unit")
        });
        return lower_direct_mirror_loop(site, rest, None, ctx);
    }
    let defer_name = ctx.fresh_result_name();
    let rest = rest.unwrap_or_else(|| {
        ctx.tag_machinery(
            Expr::var(defer_name.clone()),
            site.for_span,
            "lower.generator_defer",
        )
    });
    let inner = lower_direct_mirror_loop(site, rest, Some(&defer_name), ctx)?;
    Ok(generator_defer_binding(
        defer_name,
        inner,
        site.for_span,
        ctx,
    ))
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
/// around it, and one in a loop that writes no mutable variable declared before it, which has
/// no recurrence for the introduction to nest in.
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

/// Refuse a statement of `body` that binds with `=`, a `def` or a declaration a name bound
/// outside the loop body, `mutation_scope` (`docs/chl-spec.md`, "4.6 `for` — iteration").
///
/// `=` binds immutably, so such a binding is a per-iteration shadow that silently discards each
/// update, almost always a mistaken accumulator. `frame` holds the names the body has bound so
/// far, starting with the loop's target, which the body may rebind. A nested loop's body sits
/// under the enclosing frame as well, less the names its own target binds; an `if` branch, a
/// `try` block and a `match` arm sit in the enclosing frame, and a `match` arm's payload binders
/// join the scope it may not rebind.
fn refuse_outer_rebinding(
    body: &[Spanned<ChlStmt>],
    mutation_scope: &HashSet<String>,
    mut frame: HashSet<String>,
) -> Result<(), LoweringError> {
    for stmt in body {
        let bound: Vec<String> = match &stmt.node {
            ChlStmt::Assign { target, value, .. } if type_alias_decl(target, value).is_some() => {
                Vec::new()
            }
            ChlStmt::Assign { target, .. } => target
                .node
                .bound_names()
                .into_iter()
                .map(|n| n.to_string())
                .collect(),
            ChlStmt::AnnAssign { target, .. } | ChlStmt::Declare { target, .. } => {
                name_target_as_name(target)
                    .into_iter()
                    .map(str::to_string)
                    .collect()
            }
            ChlStmt::FunctionDef {
                owner: None, name, ..
            } => vec![name.node.to_string()],
            _ => Vec::new(),
        };
        if let Some(name) = bound.iter().find(|n| mutation_scope.contains(*n)) {
            return Err(outer_binding_write_error(stmt.span, name));
        }
        frame.extend(bound);
        match &stmt.node {
            ChlStmt::For { target, body, .. } => {
                let own: Vec<String> = target
                    .node
                    .bound_names()
                    .into_iter()
                    .map(|n| n.to_string())
                    .collect();
                let scope = mutation_scope
                    .union(&frame)
                    .filter(|n| !own.contains(n))
                    .cloned()
                    .collect();
                refuse_outer_rebinding(body, &scope, own.into_iter().collect())?;
            }
            ChlStmt::Match { arms, .. } => {
                for arm in arms {
                    let mut scope = mutation_scope.clone();
                    scope.extend(arm_binders(arm));
                    refuse_outer_rebinding(&arm.body, &scope, frame.clone())?;
                }
            }
            node => {
                for block in node.branch_blocks() {
                    refuse_outer_rebinding(block, mutation_scope, frame.clone())?;
                }
            }
        }
    }
    Ok(())
}

/// The names a `match` arm's pattern binds over its body.
fn arm_binders(arm: &chl_parser::ast::MatchArm) -> Vec<String> {
    use chl_parser::ast::{ArmPattern, PayloadPattern};
    match &arm.pattern {
        Some(ArmPattern::Tag(p)) => match &p.payload {
            PayloadPattern::Named(n) => vec![n.node.to_string()],
            PayloadPattern::Ignored | PayloadPattern::Absent => Vec::new(),
        },
        Some(ArmPattern::Constructor(p)) => p
            .binders
            .iter()
            .flatten()
            .filter_map(|b| b.node.as_ref().map(|n| n.to_string()))
            .collect(),
        None => Vec::new(),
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
/// qualify here. (A plain `=` to a name bound *outside* the loop is then refused
/// by [`refuse_outer_rebinding`] — the author must use `:=` to write a mutable
/// variable.) `<<=` is a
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
/// A commit site anywhere inside an inner loop is one the nested `Transact` cannot key.
fn body_has_with(stmts: &[Spanned<ChlStmt>]) -> bool {
    any_stmt_beneath(stmts, &|stmt| {
        matches!(stmt.node, ChlStmt::With { .. })
            || block_value_stmt(stmt)
                .is_some_and(|inner| body_has_with(std::slice::from_ref(inner)))
    })
}

/// Lower an inner `for` in a loop body to the direct-mirror `For` node every loop lowers to, so
/// `mut_elim` meets it inside the enclosing loop's body chain and folds one recurrence against the
/// other.
///
/// The source is lowered before the inner binder is shadowed, so it reads the enclosing loop's
/// binder: the inner source may depend on it. The direct-mirror body carries the enclosing
/// loop's accumulators, and the nest sequences a write to one.
fn lower_nested_loop(
    site: &ForSite<'_>,
    enclosing: EnclosingLoop<'_>,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    let yield_defer = enclosing.yield_defer;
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
    // The mutable variables of the loops around it that the loop writes.
    let mut writes = Vec::new();
    collect_mutation_loop_vars(
        body_stmts,
        &acc_names.iter().cloned().collect(),
        &mut writes,
        &mut HashSet::new(),
    );
    let feeds = for_body_has_feed(body_stmts) || for_body_has_yield(body_stmts);
    let iter_var = extract_name_target(target, "for-loop target")?;
    let source = lower_loop_source(iter, ctx)?;
    // A loop that writes no mutable variable declared before it has no recurrence of the loops
    // around it for a variable it introduces to live in, as a flat loop writing none has none
    // ([`lower_loop_body_chain`]; `docs/chl-spec.md`, "4.6 `for` — iteration").
    if writes.is_empty()
        && let Some((name, &at)) = body_introduced_mut_vars(body_stmts, acc_names)
            .iter()
            .min_by_key(|&(_, &at)| at)
    {
        return Err(in_loop_mut_var_error(body_stmts[at].span, name));
    }
    // A nested loop that feeds states its rows over its source's positions, so a source that
    // reads the recurrence would give the rows a type reading the history that holds them. A
    // source reading a binding of an enclosing body may or may not read it, which the
    // outermost loop judges once the bindings before this loop are lowered.
    if feeds {
        let names: Vec<Name> = crate::ccl::ccl_utils::free_names(&source)
            .into_iter()
            .filter(|n| {
                !ctx.is_shadowed(n.base())
                    && (!outer_bindings.contains(n.base())
                        || enclosing.written.iter().any(|w| w == n.base()))
            })
            .collect();
        if !names.is_empty() {
            ctx.nested_feeding_sources.push(NestedFeedingSource {
                names,
                span: for_span,
            });
        }
    }
    let chain = ctx.with_shadowed([iter_var.clone()], |ctx| {
        // A `yield` in the inner body feeds the generator the enclosing loop is in, one
        // value per inner iteration.
        lower_loop_body_chain(
            body_stmts,
            acc_names,
            EnclosingLoop {
                yield_defer,
                written: enclosing.written,
            },
            outer_bindings,
            for_span,
            false,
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
    for (i, stmt) in body_stmts.iter().enumerate() {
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

/// Lower a `for` loop to the direct-mirror shape `ExprStmt(For { target, iter, body },
/// continuation)` that `mut_elim` consumes (`src/ccl/design/lowering.md`, "Loops and generator
/// functions").
///
/// The body lowers statement-by-statement without read-your-writes
/// shadowing: writes to `acc_names` become [`TypedExprNode::MutWrite`]
/// markers, `<<` feeds and `yield`s become [`TypedExprNode::Feed`] markers,
/// a bare expression statement (e.g. a call to a writer that borrows
/// `bump(cnt)`) becomes a side-effect `ExprStmt`, and their embedded reads
/// stay bare `Var`s. The phase threads the recurrence, the read-your-writes
/// shadowing, and hoists each in-loop feed to an ordinary feed of the loop's
/// history for channelize to route. Other assignments are per-iteration `Let`s. A `=`, `def` or
/// declaration in the body, at any depth, that binds a name of `outer_bindings` is refused
/// ([`refuse_outer_rebinding`]).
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
    refuse_outer_rebinding(
        body_stmts,
        outer_bindings,
        HashSet::from([iter_var.clone()]),
    )?;
    let source = lower_loop_source(iter, ctx)?;
    let mut written = acc_names.to_vec();
    written.extend(
        chl_parser::places::lent_roots(body_stmts)
            .into_iter()
            .map(String::from),
    );
    let nested_sources_from = ctx.nested_feeding_sources.len();

    // Build the statement chain right-to-left, ending in Unit (the For's
    // body is a statement, not a value). The loop target is in scope over the
    // body — shadow it so a body read of a like-named root cell is
    // read as the loop local, not gated as a mutable variable read outside a transaction.
    let chain = ctx.with_shadowed([iter_var.clone()], |ctx| {
        lower_loop_body_chain(
            body_stmts,
            acc_names,
            EnclosingLoop {
                yield_defer,
                written: &written,
            },
            outer_bindings,
            for_span,
            false,
            ctx,
        )
    })?;
    let nested_sources = ctx.nested_feeding_sources.split_off(nested_sources_from);
    refuse_sources_reading_written_state(&chain, &written, &nested_sources)?;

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
    Ok(ctx.loop_before(for_node, continuation, for_span))
}

/// A loop nested in a mutation loop that feeds, whose source reads `names`: each a name an
/// enclosing loop's body binds, or a mutable variable the loops write.
pub(crate) struct NestedFeedingSource {
    names: Vec<Name>,
    span: Span,
}

/// Refuse a loop nested in the mutation loop whose body is `chain` that feeds and whose source
/// reads a mutable variable the loops write, or a binding computed from one. The loop states its
/// rows over its source's positions, so their type would read the history that holds them
/// (`crate::ccl::mut_elim`, `read_at_position`). `written` holds what the loops write besides
/// the writes `chain` holds, and `nested` the loops whose sources read names `chain` binds or
/// the loops write, recorded as [`lower_nested_loop`] lowered them.
///
/// A binding counts as computed from a written variable wherever one of its name is: lowering
/// lets a body rebind a name, so the test reads a name rather than a binder, and refuses the
/// more for it.
fn refuse_sources_reading_written_state(
    chain: &Expr,
    written: &[String],
    nested: &[NestedFeedingSource],
) -> Result<(), LoweringError> {
    if nested.is_empty() {
        return Ok(());
    }
    fn collect(e: &Expr, written: &mut HashSet<String>, lets: &mut Vec<(String, HashSet<String>)>) {
        match &e.node {
            TypedExprNode::MutWrite {
                place:
                    crate::ccl::place::Place {
                        root: crate::ccl::place::PlaceRoot::Binding(name),
                        ..
                    },
                ..
            } => {
                written.insert(name.base().to_string());
            }
            TypedExprNode::Let {
                binding,
                bound_expr,
                ..
            } => lets.push((
                binding.name.base().to_string(),
                crate::ccl::ccl_utils::free_names(bound_expr)
                    .iter()
                    .map(|n| n.base().to_string())
                    .collect(),
            )),
            _ => {}
        }
        e.walk_children(|c| collect(c, written, lets));
    }
    let mut state: HashSet<String> = written.iter().cloned().collect();
    let mut lets = Vec::new();
    collect(chain, &mut state, &mut lets);
    // Computed from a written variable: a fixpoint over the bindings, which a chain lowered
    // from statements lists in no order the test can rely on.
    loop {
        let before = state.len();
        for (name, reads) in &lets {
            if !state.contains(name) && reads.iter().any(|r| state.contains(r)) {
                state.insert(name.clone());
            }
        }
        if state.len() == before {
            break;
        }
    }
    match nested
        .iter()
        .find(|s| s.names.iter().any(|n| state.contains(n.base())))
    {
        Some(source) => Err(LoweringError::internal(
            source.span,
            "a loop whose source reads a mutable variable the loops write, or a binding computed \
             from one, nested in a mutation loop and feeding, is not compiled yet",
        )),
        None => Ok(()),
    }
}

/// The loop whose body a statement chain is ([`lower_loop_body_chain`]).
#[derive(Clone, Copy)]
struct EnclosingLoop<'a> {
    /// The generator's deferred collection a `yield` in the body feeds, if the loop is in one.
    yield_defer: Option<&'a str>,
    /// The mutable variables the loops around the body may write: each one a loop writes, and
    /// each place a call lends with `&`, which the call may write through
    /// ([`chl_parser::places::lent_roots`]).
    written: &'a [String],
}

/// Lower a for-loop body's statement list to the direct-mirror statement chain
/// (right-to-left). Shared by [`lower_direct_mirror_loop`] and the `if`, `match` and `try`
/// arms below, which recurse through it to lower each branch's body identically — so a `+=`
/// under an `if` produces the same `MutWrite` marker it would at top level, just nested inside
/// a `Case`.
///
/// A loop body's value is never read, so where `valued` does not hold the chain ends in `Unit`.
/// A branch's body is `valued`: an expression ending it is the branch's value, as it is in any
/// block ([`ends_in_value`]), and any other last statement leaves it the value `()`.
fn lower_loop_body_chain(
    body_stmts: &[Spanned<ChlStmt>],
    acc_names: &[String],
    enclosing: EnclosingLoop<'_>,
    outer_bindings: &HashSet<String>,
    for_span: Span,
    valued: bool,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    // The body, and each `if`-branch it recurses into, is a block, so each
    // declares its own type aliases.
    with_block_type_aliases(body_stmts, ctx, |ctx| {
        lower_loop_body_chain_scoped(
            body_stmts,
            acc_names,
            enclosing,
            outer_bindings,
            for_span,
            valued,
            ctx,
        )
    })
}

/// [`lower_loop_body_chain`] with the body's type aliases already in scope.
fn lower_loop_body_chain_scoped(
    body_stmts: &[Spanned<ChlStmt>],
    acc_names: &[String],
    enclosing: EnclosingLoop<'_>,
    outer_bindings: &HashSet<String>,
    for_span: Span,
    valued: bool,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    refuse_nested_cells(body_stmts)?;
    let yield_defer = enclosing.yield_defer;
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
    // nest in, so the introduction is refused.
    if acc_names.is_empty()
        && let Some((name, &at)) = introduced.iter().min_by_key(|&(_, &at)| at)
    {
        return Err(in_loop_mut_var_error(body_stmts[at].span, name));
    }
    let declared_before = acc_names;
    // The mutable variables in scope at the statement at `i`.
    let in_scope_at = |i: usize| -> Vec<String> {
        declared_before
            .iter()
            .cloned()
            .chain(
                introduced
                    .iter()
                    .filter(|&(_, &at)| at <= i)
                    .map(|(name, _)| name.clone()),
            )
            .collect()
    };
    let (stmts, mut chain) = match body_stmts.split_last() {
        Some((last, above)) if valued && ends_in_value(last) => {
            let in_scope = in_scope_at(above.len());
            let value = lower_loop_body_value(last, &in_scope, enclosing, outer_bindings, ctx)?;
            (above, value)
        }
        _ => (
            body_stmts,
            ctx.tag_machinery(Expr::lit(Lit::Unit), for_span, "lower.loop_unit"),
        ),
    };
    for (i, stmt) in stmts.iter().enumerate().rev() {
        let in_scope = in_scope_at(i);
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
            // `Mut(…)` accumulator must be declared before the loop).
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
            ChlStmt::Match { .. } => {
                let case = lower_loop_branching(stmt, acc_names, enclosing, outer_bindings, ctx)?;
                ctx.expression_before(case, chain, stmt.span)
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
            ChlStmt::Try { .. } => {
                let attempt =
                    lower_loop_branching(stmt, acc_names, enclosing, outer_bindings, ctx)?;
                ctx.expression_before(attempt, chain, stmt.span)
            }
            // `if p: … [else: …]` — a conditional write path. Lowered to a
            // statement-position filter-`Case` (`[gᵢ → branchᵢ; true → else|unit]`).
            // `mut_elim::WriterWalk` merges its branches into one writer
            // decision with a per-accumulator value-`Case`. See
            // `src/ccl/design/mutability.md`, "Value-selecting `Case` and
            // conditional induction writes".
            ChlStmt::If { .. } => {
                let case = lower_loop_branching(stmt, acc_names, enclosing, outer_bindings, ctx)?;
                ctx.expression_before(case, chain, stmt.span)
            }
            // A bare expression statement — the `Feed`/`Yield` guards above
            // did not match, so this is an ordinary side-effect (e.g. a call
            // to a writer that borrows, `bump(cnt)`). Sequence it before
            // the rest; its value is discarded (the loop body is a statement),
            // so it is an expression statement, which inference refuses when it
            // causes nothing ([`EXPRESSION_STATEMENT`]).
            ChlStmt::Expr(value) => {
                let lowered = lower_expr(value, ctx)?;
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
                let inner = lower_nested_loop(&site, enclosing, ctx)?;
                ctx.loop_before(inner, chain, stmt.span)
            }
            // `def f(…): …` — a function local to one iteration, bound over the rest of it.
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
            } => {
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
                let occurrence = ctx.occurrence_at(name.span);
                let name = name.node.as_str().to_string();
                // A `def`'s polymorphic annotation is built from its signature.
                let bound = match annotation {
                    Some(poly) => Expr::let_bind_annotated(
                        name,
                        occurrence,
                        func_expr,
                        chain,
                        Annotation::new(poly, Occurrence::mint()),
                    ),
                    None => Expr::let_bind(name, occurrence, func_expr, chain),
                };
                ctx.tag_image(bound, stmt.span)
            }
            ChlStmt::FunctionDef {
                builtin: Some(builtin),
                ..
            } => return Err(builtin_misplaced(*builtin)),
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
            // `d <<= value` defines a deferred collection once, so it is not a statement of a
            // loop body, which runs once per element.
            ChlStmt::Define { .. } => {
                return Err(LoweringError::unsupported(
                    stmt.span,
                    "`<<=` in a for-loop body is not supported: it defines its collection once, \
                     and the body runs once per element",
                ));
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

/// The last statement of a loop body's branch, as the branch's value ([`ends_in_value`]): a bare
/// expression or a `raise` is the value, an `if`, `match` or `try` is a `Case` whose branches each
/// end in theirs, and a `with begin():` block is a `Begin` whose body ends in its own.
fn lower_loop_body_value(
    last: &Spanned<ChlStmt>,
    acc_names: &[String],
    enclosing: EnclosingLoop<'_>,
    outer_bindings: &HashSet<String>,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    match &last.node {
        ChlStmt::Expr(value) => lower_expr(value, ctx),
        ChlStmt::Raise(value) => {
            let value = lower_expr(value, ctx)?;
            Ok(ctx.tag_image(
                Expr::new(TypedExprNode::Raise {
                    value: Box::new(value),
                }),
                last.span,
            ))
        }
        ChlStmt::With { .. } => lower_with_block(last, outer_bindings, ctx),
        _ => lower_loop_branching(last, acc_names, enclosing, outer_bindings, ctx),
    }
}

/// The `Case` an `if`, `match` or `try` in a loop body lowers to, each of its blocks lowered as
/// a branch of the body ([`lower_loop_body_chain`]), its value the selected block's.
fn lower_loop_branching(
    stmt: &Spanned<ChlStmt>,
    acc_names: &[String],
    enclosing: EnclosingLoop<'_>,
    outer_bindings: &HashSet<String>,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    let branch = |body: &[Spanned<ChlStmt>], scope: &HashSet<String>, ctx: &mut LoweringContext| {
        lower_loop_body_chain(body, acc_names, enclosing, scope, stmt.span, true, ctx)
    };
    match &stmt.node {
        ChlStmt::Match { scrutinee, arms } => {
            lower_match_over(stmt.span, scrutinee, arms, outer_bindings, ctx, branch)
        }
        ChlStmt::Try { body, handlers } => {
            lower_try_over(stmt.span, body, handlers, outer_bindings, ctx, branch)
        }
        ChlStmt::If {
            branches,
            else_body,
        } => build_loop_if_case(
            branches,
            else_body.as_deref(),
            acc_names,
            enclosing,
            outer_bindings,
            stmt.span,
            ctx,
        ),
        _ => unreachable!("lower_loop_branching: only an `if`, `match` or `try` branches"),
    }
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
    enclosing: EnclosingLoop<'_>,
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
            enclosing,
            outer_bindings,
            br.cond.span,
            true,
            ctx,
        )?;
        out.push(Branch {
            pattern: None,
            guard,
            body,
        });
    }
    let else_chain = match else_body {
        Some(eb) => lower_loop_body_chain(
            eb,
            acc_names,
            enclosing,
            outer_bindings,
            stmt_span,
            true,
            ctx,
        )?,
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
            in for x in xs ▷ Iterable::elements do feed(__result_0, x * 2); unit; __result_0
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
            in for x in xs ▷ Iterable::elements do feed(__result_0, x + n); unit; __result_0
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
            in for x in xs ▷ Iterable::elements do { x > 0 → feed(__result_0, x); unit; true → unit }; unit; __result_0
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
            in for x in xs ▷ Iterable::elements do for y in ys ▷ Iterable::elements do feed(__result_0, x + y); unit; unit; __result_0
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
            in for x in xs ▷ Iterable::elements do for y in ys ▷ Iterable::elements do for z in zs ▷ Iterable::elements do feed(__result_0, x + y + z); unit; unit; unit; __result_0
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
            in for x in xs ▷ Iterable::elements do { x > 0 → for y in ys ▷ Iterable::elements do feed(__result_0, y); unit; unit; true → unit }; unit; __result_0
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
            in for x in xs ▷ Iterable::elements do let y = x + 1
            in feed(__result_0, y * 2); unit; __result_0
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
            in for x in xs ▷ Iterable::elements do let x = x + 1
            in feed(__result_0, x); unit; __result_0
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
            in for xs in xss ▷ Iterable::elements do for x in xs ▷ Iterable::elements do feed(__result_0, x); unit; unit; __result_0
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
            in for x in xs ▷ Iterable::elements do { x > 0 → let y = x * 2
            in feed(__result_0, y); unit; true → unit }; unit; __result_0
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

    /// A feeding loop nested in a mutation loop lowers, whatever its filters and a `match`
    /// read, and is refused with an internal error where its source reads a mutable variable the
    /// loops write.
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
        None
    )]
    #[case::a_filter_reading_a_mutable_variable_the_enclosing_loop_writes(
        indoc::indoc! {"
            if j > t:
                out << j
        "},
        None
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
        None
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
        None
    )]
    #[case::a_source_reading_a_mutable_variable_the_enclosing_loop_writes(
        indoc::indoc! {"
            for k in [z for z in [1, 2] if z > t]:
                out << k + j
        "},
        Some("a loop whose source reads a mutable variable the loops write")
    )]
    #[case::a_match(
        indoc::indoc! {"
            match `some(j):
                case `some(v):
                    out << v
                case `none:
                    out << 0
        "},
        None
    )]
    #[case::a_filter_reading_its_own_loop_and_the_outer_scope(
        indoc::indoc! {"
            if j > lim:
                out << j + t
        "},
        None
    )]
    fn a_feeding_loop_in_a_mutation_loop(#[case] inner: &str, #[case] gap: Option<&str>) {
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

    /// A generator with loop-carried state lowers to a `__result` defer bound around a `For` whose
    /// body writes `total` and feeds the defer with each yield. `mut_elim` turns the loop into a
    /// causal `LetRec` and hoists the feed (`src/ccl/design/mutability.md`).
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

    /// A plain `=` in a nested generator loop to a name the outer loop's body binds is refused:
    /// `y` is bound outside the inner loop's body ([`refuse_outer_rebinding`]).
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

    /// A mutation nested under an `if`/`else` in a loop body is a conditional induction write.
    /// Both legs become branches of the statement-position filter-`Case`, which
    /// `mut_elim::WriterWalk` merges into one writer decision with a per-accumulator value-`Case`.
    #[test]
    fn test_mutation_nested_in_if_else_now_lowers() {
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
