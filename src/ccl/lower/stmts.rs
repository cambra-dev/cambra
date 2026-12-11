//! Statement-block lowering: `Let` chains, `if`/`else`, sink-declaration dispatch, and
//! mutation-loop dispatch.

use crate::ccl::Annotation;
use crate::ccl::Occurrence;
use crate::ccl::RecordEntry;
use crate::ccl::infer::solver::Closed;
use crate::ccl::infer::solver::traits::StdTrait;
use crate::ccl::module_type::{AliasType, ModuleEntry, ModuleType, TypeEntry, TypeEntryForm};
use crate::ccl::provenance::NodeId;
use std::{collections::HashSet, rc::Rc};

use super::modules::Reached;
use super::modules::{MODULE_BODY, fill_module_body, is_module_body, module_body};
use super::*;
use crate::primitive::{Primitive, ResultType};
use crate::{
    ccl::{
        BaseType, BindingTransparency, Branch, Builtin, Expr, FieldKey, Label, Lit, Pattern,
        PatternHead, Reading, ReadingKind, Type, TypedBinding, TypedExprNode,
    },
    chl_parser::ast::{
        AnnotationMode, ArmPattern, AssignTarget, BinOp as ChlBinOp, Clause, EntryForm, IfBranch,
        KindAnnotation, MatchArm, ModuleTypeEntry, Param, PayloadPattern, Requirement, Span,
        Spanned, Stmt as ChlStmt, TraitType, TypeAnnotation, TypeParam, is_type_name,
    },
};

/// [`lower_stmts_recovering`] for a module other than the root, which has no final value:
/// every statement wraps the next, and the last wraps
/// [`MODULE_BODY`](super::modules::MODULE_BODY), the placeholder for the code below a run of
/// the module.
pub(super) fn lower_chain_recovering(
    module: &ChlModule,
    ctx: &mut LoweringContext,
    errors: &mut Vec<LoweringError>,
) -> Option<Expr> {
    let stmts = &module.body[..];
    if !declare_top_level_types(stmts, ctx, errors) {
        return None;
    }
    if !declare_module_instances(stmts, ctx, errors) {
        return None;
    }
    let outer_bindings = HashSet::new();
    pre_register_cell_decls(stmts, ctx);
    let span = match (stmts.first(), stmts.last()) {
        (Some(first), Some(last)) => first.span.join(last.span),
        _ => Span::new(module.file, 0, 0),
    };
    let ordered = value_parameters_first(stmts);
    let stmts = &ordered[..];
    let placeholder = ctx.tag_machinery(module_body(), span, "lower.module_body");
    let body = contributing_stmts(stmts)
        .rev()
        .fold(
            placeholder,
            |acc, (i, stmt)| match lower_around_module_body(stmt, &stmts[..i], &outer_bindings, ctx)
            {
                Ok(e) => fill_module_body(e, acc),
                Err(e) => {
                    errors.push(e.with_stand_in());
                    stand_in_for_failed(stmt, &stmts[..i], &outer_bindings, acc, ctx)
                }
            },
        );
    // The program's tail reads each sink a run declares through its binding, so no other
    // top-level statement of the module binds the name, as `finish_program` holds the
    // root's.
    let declared: HashSet<&str> = ctx
        .declared_sinks
        .iter()
        .map(DeclaredSink::binding)
        .collect();
    errors.extend(sink_rebindings(stmts, &declared));
    let body = bind_unreached_uses(body, ctx);
    let body = nominal::bind_constructors(body, ctx);
    let (associated, reaches) = nominal::associated_reach(&body, ctx);
    nominal::settle_implicit(&reaches.associated, ctx);
    errors.extend(associated);
    errors.extend(nominal::instances_reaching_parameters(&reaches, ctx));
    Some(body)
}

/// The top-level statement `stmt` lowered around [`MODULE_BODY`](super::modules::MODULE_BODY),
/// which stands for the chain lowered from the statements after it.
///
/// Lowering places the continuation once, at the end of the statement's spine. [`Expr::new`]
/// reads its capabilities when building a parent. Inference recomputes them on every node.
/// On success, [`fill_module_body`] replaces the placeholder with the chain below the statement.
/// On failure, that chain is available for recovery.
fn lower_around_module_body(
    stmt: &Spanned<ChlStmt>,
    preceding: &[Spanned<ChlStmt>],
    outer_bindings: &HashSet<String>,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    let placeholder = Expr::throwaway(TypedExprNode::Var(Name::raw(MODULE_BODY)));
    let lowered = lower_middle_stmt(stmt, preceding, placeholder, outer_bindings, ctx, true)?;
    debug_assert_eq!(
        placeholders_in(&lowered),
        1,
        "a statement's lowering places its continuation exactly once"
    );
    Ok(lowered)
}

/// How many [`MODULE_BODY`](super::modules::MODULE_BODY) placeholders `e` holds.
fn placeholders_in(e: &Expr) -> usize {
    let mut count = usize::from(e.node_id() == NodeId::PLACEHOLDER && is_module_body(e));
    e.walk_children(|child| count += placeholders_in(child));
    count
}

/// Declare the instances among a module's top-level `stmts`, then check the requirements
/// lowered before them against the instances; `false`, with `errors` extended, where either
/// fails. Every module declares its instances before its statements lower, the root's as any
/// other's.
fn declare_module_instances(
    stmts: &[Spanned<ChlStmt>],
    ctx: &mut LoweringContext,
    errors: &mut Vec<LoweringError>,
) -> bool {
    let instances = traits::declare_instances(stmts, ctx);
    if !instances.is_empty() {
        errors.extend(instances);
        return false;
    }
    ctx.instances_declared = true;
    let before = errors.len();
    let applications = std::mem::take(&mut ctx.pending_nominal_applications);
    for (span, decl, mut args) in applications {
        for arg in &mut args {
            nominal::complete_omitted_arguments(arg, &mut |_| Type::Hole);
        }
        args.resize(decl.params().len(), Type::Hole);
        if let Err(error) = application_may_satisfy(span, &decl, &args, ctx) {
            errors.push(error);
        }
    }
    let unsatisfiable = check_pending_requirements(ctx);
    if !unsatisfiable.is_empty() || errors.len() != before {
        errors.extend(unsatisfiable);
        return false;
    }
    true
}

/// `stmts`, a module's top level in the order written, with its value parameters first. A
/// value parameter is in scope throughout its module, so its `let` heads the module's chain
/// (`docs/chl-spec.md`, "9.4 Parameters"). A type parameter stays at its statement, from
/// which it is in scope, as a type alias is. The passes that declare ahead of lowering read
/// the order written.
fn value_parameters_first(stmts: &[Spanned<ChlStmt>]) -> Vec<Spanned<ChlStmt>> {
    let (parameters, rest): (Vec<_>, Vec<_>) = stmts.iter().cloned().partition(
        |stmt| matches!(&stmt.node, ChlStmt::Param { name, .. } if !is_type_name(&name.node)),
    );
    parameters.into_iter().chain(rest).collect()
}

/// Declare the types a module's top-level `stmts` declare, its nominal types and its type
/// aliases, before its statements lower. A nominal type's head is declared before the
/// aliases, which may name it, and its constructors after them, since a constructor's
/// parameter type may name an alias. Answers `false` when a nominal declaration is in
/// error, which leaves the module unlowered, as a module-syntax refusal does: every use of
/// the type would otherwise report again.
fn declare_top_level_types(
    stmts: &[Spanned<ChlStmt>],
    ctx: &mut LoweringContext,
    errors: &mut Vec<LoweringError>,
) -> bool {
    ctx.constants = constants::ModuleConstants::of(stmts);
    let declared = nominal::declare_nominal_types(stmts, ctx);
    if !declared.is_empty() {
        errors.extend(declared);
        return false;
    }
    ctx.declaring_nominal_types = true;
    errors.extend(pre_declare_module_types(stmts, ctx));
    // A constructor's refinement reads the terms of the constants it names, and the
    // interface records which public members are constants.
    ctx.settle_constants();
    let defined = nominal::define_nominal_types(stmts, ctx);
    ctx.declaring_nominal_types = false;
    if !defined.is_empty() {
        errors.extend(defined);
        return false;
    }
    ctx.complete_omitted_parameter_types();
    // A trait's signatures name the module's types, and an instance names a trait and
    // shares its type's namespace with the type's own functions, so traits are declared
    // after the types and instances after the associated functions.
    let traits = traits::declare_traits(stmts, ctx);
    if !traits.is_empty() {
        errors.extend(traits);
        return false;
    }
    let requirements = nominal::declare_nominal_requirements(stmts, ctx);
    if !requirements.is_empty() {
        errors.extend(requirements);
        return false;
    }
    let associated = nominal::declare_associated_functions(stmts, ctx);
    if !associated.is_empty() {
        errors.extend(associated);
        return false;
    }
    true
}

/// Top-level statement-iteration with per-statement error recovery.
///
/// Differs from [`lower_stmts_inner`] (used by nested blocks) in that an error
/// on any single statement is recorded into `errors`, a placeholder
/// [`TypedExprNode::Error`] is substituted, and lowering continues on the
/// remaining statements. Each failed statement is the placeholder
/// [`stand_in_for_failed`] builds, and inference reads the result when every error has one.
///
/// The sink-bindings record-wrap is still applied around the recovered tree.
pub(super) fn lower_stmts_recovering(
    module: &ChlModule,
    ctx: &mut LoweringContext,
    errors: &mut Vec<LoweringError>,
) -> Option<Expr> {
    let stmts = &module.body[..];
    if stmts.is_empty() {
        // Defensive catch-all for callers that bypass [`compile_program`]'s
        // empty-program short-circuit (which emits a properly-spanned error).
        // We cannot synthesise a meaningful span here because we don't see the
        // source string — the file's only feature is its emptiness.
        errors.push(LoweringError::unsupported(
            Span::new(module.file, 0, 0),
            "empty program: file contains no top-level statements",
        ));
        return None;
    }
    let outer_bindings = HashSet::new();
    if !declare_top_level_types(stmts, ctx, errors) {
        return None;
    }
    if !declare_module_instances(stmts, ctx, errors) {
        return None;
    }
    // A later statement can use a cell before its declaration is lowered.
    pre_register_cell_decls(stmts, ctx);
    let ordered = value_parameters_first(stmts);
    let stmts = &ordered[..];
    // This block's value is its last *contributing* statement ([`contributing_stmts`]),
    // and the statements above that one are its prefix.
    let terminal = contributing_stmts(stmts).next_back();
    let rest = &stmts[..terminal.map_or(0, |(ix, _)| ix)];

    // Final statement: recover by substituting Expr::error() on failure.
    let final_expr = match terminal {
        Some((_, last)) => match lower_final_stmt(last, rest, &outer_bindings, ctx) {
            Ok(e) => e,
            Err(e) => {
                errors.push(e.with_stand_in());
                ctx.tag_image(Expr::error(), last.span)
            }
        },
        None => {
            let error = block_contributes_nothing(stmts);
            let failed = ctx.tag_image(Expr::error(), error.span());
            errors.push(error.with_stand_in());
            failed
        }
    };

    // Middle statements, each over the chain below it ([`lower_around_module_body`]); a failed one
    // is a stand-in over that chain.
    let body = contributing_stmts(rest)
        .rev()
        .fold(final_expr, |acc, (i, stmt)| match lower_around_module_body(
            stmt,
            &rest[..i],
            &outer_bindings,
            ctx,
        ) {
            Ok(e) => fill_module_body(e, acc),
            Err(e) => {
                errors.push(e.with_stand_in());
                stand_in_for_failed(stmt, &rest[..i], &outer_bindings, acc, ctx)
            }
        });
    let body = bind_unreached_uses(body, ctx);
    let body = nominal::bind_constructors(body, ctx);
    let (associated, reaches) = nominal::associated_reach(&body, ctx);
    nominal::settle_implicit(&reaches.associated, ctx);
    errors.extend(associated);
    errors.extend(nominal::instances_reaching_parameters(&reaches, ctx));
    Some(body)
}

/// The program `body`, the root module's tree with every run it declares in
/// place, with the sinks the root declares, `sinks`, registered and every
/// program's sink read at its tail. `stmts` are the root's statements.
///
/// The final expression is wrapped so the program ends in
/// `ExprStmt(<body>, Record{sink: Var(sink), …})`, built from the sink-bound
/// names in sorted order for determinism. A run's sink is read through the
/// binder its chain minted, since its key is qualified by the run path
/// ([`LoweringContext::sink_reads`]).
pub(super) fn finish_program(
    stmts: &[Spanned<ChlStmt>],
    body: Expr,
    sinks: &[DeclaredSink],
    ctx: &mut LoweringContext,
) -> (Expr, Vec<LoweringError>) {
    let (registered, mut errors) = ctx.register_sinks(sinks, SinkOwner::Root);
    if ctx.sink_bindings.is_empty() {
        return (body, errors);
    }
    let own: HashSet<&str> = registered.iter().map(|sink| sink.key.as_str()).collect();
    errors.extend(sink_rebindings(stmts, &own));
    for sink in &registered {
        let name = Name::raw(sink.binding.as_str());
        if sink.required {
            ctx.required_definitions.insert(name.clone());
        }
        ctx.sink_reads
            .insert(sink.key.clone(), (name, sink.label.clone()));
    }

    // The node, its output `Var`s, and the tail `ExprStmt` are program-owned
    // plumbing with no owning statement; they carry the whole-program span.
    let program_span = stmts[0].span.join(stmts[stmts.len() - 1].span);
    let mut sink_names: Vec<String> = ctx.sink_bindings.keys().cloned().collect();
    sink_names.sort();
    let outs = sink_names
        .iter()
        .map(|n| {
            let (name, label) = ctx.sink_reads.get(n).cloned().unwrap_or_else(|| {
                let name = Name::raw(n.as_str());
                let label = name.field_key();
                (name, label)
            });
            let var = ctx.tag_machinery(Expr::var(name), program_span, "lower.sink_outputs");
            (label, var)
        })
        .collect::<Vec<_>>();
    let outputs = ctx.tag_machinery(
        Expr::new(TypedExprNode::Record(RecordEntry::minted(outs))),
        program_span,
        "lower.sink_outputs",
    );
    // Place ExprStmt(body, outputs) at the innermost position of the Let* chain
    // so the outputs `Record` has the sink `Var` references in scope.
    let body = append_outputs_at_tail(body, outputs, program_span, ctx);
    (body, errors)
}

/// Walk to the innermost continuation below the program's `Let`, `MutDecl`, `DefGroup`,
/// `ExprStmt` and `LetType` nodes and wrap it with `ExprStmt(current_tail, outputs)`.
///
/// Recurses through each of them: a for-loop in the middle
/// of the program produces an `ExprStmt(effect, continuation)` where the
/// continuation may contain further `Let` bindings from later
/// statements.  Stopping at the first `ExprStmt` would place the outputs `Record`
/// outside those inner bindings, making its names unbound.
///
/// The `ExprStmt` node "drives the feed": [`crate::ccl::channelize`] collapses
/// it to its body once it has extracted all `Feed` nodes, leaving a clean
/// `Let* Record{…}` shape that `compile_program` compiles one output at a
/// time.
fn append_outputs_at_tail(
    expr: Expr,
    outputs: Expr,
    program_span: Span,
    ctx: &mut LoweringContext,
) -> Expr {
    match expr.node {
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => {
            let new_body = append_outputs_at_tail(*body, outputs, program_span, ctx);
            Expr {
                node: TypedExprNode::Let {
                    binding,
                    bound_expr,
                    body: Box::new(new_body),
                },
                ..expr
            }
        }
        TypedExprNode::MutDecl {
            storage,
            binding,
            init,
            body,
        } => {
            let new_body = append_outputs_at_tail(*body, outputs, program_span, ctx);
            Expr {
                node: TypedExprNode::MutDecl {
                    storage,
                    binding,
                    init,
                    body: Box::new(new_body),
                },
                ..expr
            }
        }
        TypedExprNode::DefGroup { bindings, body } => {
            let new_body = append_outputs_at_tail(*body, outputs, program_span, ctx);
            Expr {
                node: TypedExprNode::DefGroup {
                    bindings,
                    body: Box::new(new_body),
                },
                ..expr
            }
        }
        TypedExprNode::ExprStmt { expr: effect, body } => {
            let new_body = append_outputs_at_tail(*body, outputs, program_span, ctx);
            Expr {
                node: TypedExprNode::ExprStmt {
                    expr: effect,
                    body: Box::new(new_body),
                },
                ..expr
            }
        }
        // A type alias declared above a sink holds the sink's binding in its body.
        TypedExprNode::LetType { name, ty, body } => {
            let new_body = append_outputs_at_tail(*body, outputs, program_span, ctx);
            Expr {
                node: TypedExprNode::LetType {
                    name,
                    ty,
                    body: Box::new(new_body),
                },
                ..expr
            }
        }
        // Terminal continuation: wrap with ExprStmt so simplify can drop it.
        _ => ctx.tag_machinery(
            Expr::expr_stmt(expr, outputs),
            program_span,
            "lower.sink_outputs",
        ),
    }
}

/// Lower a nonempty block with the lexical names in `outer_bindings` available to it.
/// The names distinguish outer-variable writes from local introductions; type checking
/// establishes mutability later. `is_top_level` permits sink declarations only at program scope.
pub(super) fn lower_stmts_inner(
    stmts: &[Spanned<ChlStmt>],
    outer_bindings: &HashSet<String>,
    ctx: &mut LoweringContext,
    is_top_level: bool,
) -> Result<Expr, LoweringError> {
    // The CHL `block` parser uses `.at_least(1)`, so nested blocks always have
    // at least one statement by the time they reach us.
    assert!(
        !stmts.is_empty(),
        "lower_stmts_inner: empty nested block (parser invariant violated)"
    );

    if !is_top_level {
        refuse_nested_cells(stmts)?;
    }

    // Filter `pass` before selecting the result; an all-pass value block has no result.
    let Some((last_ix, last)) = contributing_stmts(stmts).next_back() else {
        return Err(block_contributes_nothing(stmts));
    };
    let rest = &stmts[..last_ix];
    // A `type` inside a block is refused as a nested declaration wherever it stands, its
    // last statement included.
    if let ChlStmt::TypeDecl(decl) = &last.node
        && !is_top_level
    {
        return Err(nominal::refuse_nested(last.span, decl));
    }

    // These registries use pre-uniquify names. Local declarations and unreadable heads
    // must stop affecting those names when the block exits, on success and error alike.
    // Induction mutability has no lowering registry; its history type is checked later.
    let snapshot = ctx.snapshot_cells();
    let saved_unreadable = ctx.unreadable.clone();
    let saved_unreadable_module = ctx.unreadable_module;

    // Lower the terminal before wrapping preceding statements, innermost first.
    let result = with_block_type_aliases(stmts, ctx, |ctx| {
        pre_register_cell_decls(stmts, ctx);
        lower_final_stmt(last, rest, outer_bindings, ctx).and_then(|final_expr| {
            contributing_stmts(rest)
                .rev()
                .try_fold(final_expr, |acc, (i, stmt)| {
                    lower_middle_stmt(stmt, &rest[..i], acc, outer_bindings, ctx, is_top_level)
                })
        })
    });
    ctx.restore_cells(snapshot);
    ctx.unreadable = saved_unreadable;
    ctx.unreadable_module = saved_unreadable_module;
    result
}

/// Lower the block's last contributing statement.
/// Value expressions and conditionals produce their result. Supported terminal loops,
/// writes and transactions use their effect/Unit paths. A fresh binding is not a result.
pub(super) fn lower_final_stmt(
    last: &Spanned<ChlStmt>,
    preceding: &[Spanned<ChlStmt>],
    outer_bindings: &HashSet<String>,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    match &last.node {
        ChlStmt::Expr(value) => lower_expr(value, ctx),
        ChlStmt::If {
            branches,
            else_body,
        } => {
            // Propagate outer bindings + rest names so that generator-fors
            // inside the if branches can check for mutation correctly.
            let mut scope = outer_bindings.clone();
            collect_stmt_names(preceding, &mut scope);
            lower_if(
                last.span,
                branches,
                else_body.as_deref(),
                false,
                &scope,
                ctx,
            )
        }
        ChlStmt::Match { scrutinee, arms } => {
            let mut scope = outer_bindings.clone();
            collect_stmt_names(preceding, &mut scope);
            lower_match(last.span, scrutinee, arms, &scope, ctx)
        }
        ChlStmt::Raise(value) => {
            let value = lower_expr(value, ctx)?;
            Ok(ctx.tag_image(
                Expr::new(TypedExprNode::Raise {
                    value: Box::new(value),
                }),
                last.span,
            ))
        }
        ChlStmt::Try { body, handlers } => {
            let mut scope = outer_bindings.clone();
            collect_stmt_names(preceding, &mut scope);
            lower_try(last.span, body, handlers, &scope, ctx)
        }
        ChlStmt::Define { target, value } => {
            let value = lower_assigned_value(value, preceding, outer_bindings, ctx)?;
            let definition = lower_define(target, value, ctx)?;
            Ok(ctx.tag_image(definition, last.span))
        }
        ChlStmt::For {
            target,
            iter,
            body: for_body,
        } => {
            // Build outer bindings: caller's bindings + all names from rest.
            let mut scope = outer_bindings.clone();
            collect_stmt_names(preceding, &mut scope);
            // A pattern binder lowers as the plain-name loop it means (`ForPattern`).
            let pattern = ForPattern::of(target, for_body, ctx);
            let (target, for_body, scope) = match &pattern {
                Some(p) => (&p.target, p.body.as_slice(), p.shadow(&scope)),
                None => (target, for_body.as_slice(), scope),
            };
            // A non-yielding loop that mutates a declared `Mut(…)`
            // accumulator is a valid *final* statement — the loop runs and its
            // final mutable-variable value is simply unobserved (`Unit`). Mirror
            // `lower_middle_stmt`'s mutation-loop dispatch here, with `Unit` as
            // the continuation. This subsumes the feed-only accumulator (an
            // HTTP loop whose `<<` reply is not a `yield`, which
            // `lower_generator_for`'s yield-gated mutation path would miss). (A
            // *yielding* loop — a generator, with or without loop-carried
            // mutation — falls through to `lower_generator_for`, whose value is
            // the collected yields; a bare non-accumulating loop keeps its
            // existing "must end in a yield/feed" rejection there too.)
            if !for_body_has_yield(for_body) {
                // Any `:=` / `+=` to an outer-scope name is a loop-carried mutable
                // write (mutability is checked post-inference; a non-mutable write
                // is rejected there, not here). A plain `=` to an outer name is
                // caught separately by the generator path below.
                let acc_names = find_mutation_loop_vars(for_body, &scope);
                if !acc_names.is_empty()
                    || for_body_has_with(for_body)
                    || for_body_has_exceptions(for_body)
                {
                    let unit =
                        ctx.tag_machinery(Expr::lit(Lit::Unit), last.span, "lower.loop_unit");
                    let site = ForSite {
                        target,
                        iter,
                        body_stmts: for_body,
                        acc_names: &acc_names,
                        outer_bindings: &scope,
                        for_span: last.span,
                    };
                    return lower_generator_or_mutation_loop(&site, unit, ctx);
                }
                // A *plain* `=` to an outer name is a mistaken accumulator (`=` binds
                // immutably, so it would be a per-iteration shadow silently discarding each
                // update). It would otherwise reach the bare-effect hidden-writer path below
                // and compile to a silent no-op — the gap the generator path catches when a
                // trailing read makes the loop non-final.
                if let Some(name) = first_outer_plain_assign(for_body, &scope) {
                    return Err(outer_binding_write_error(last.span, name));
                }
                // A non-yielding, non-feeding loop whose body's terminal
                // statement is a bare *effect* expression — a call that may hide
                // a write to a borrowed place (`for x in xs: bump(&cnt)`),
                // invisible pre-inference — is a valid final statement: the loop
                // runs and its mutable-variable value is simply unobserved (`Unit`). Mirror
                // `lower_middle_stmt`'s hidden-writer path (with `Unit` as the
                // continuation) and let the letrec phase classify it (a call that
                // beta-reduces to a `MutWrite` → an accumulator; a pure body → a
                // dropped no-op). Without this it wrongly hit the generator path's
                // "must end in a yield/feed" rejection. A terminal that reassigns
                // the loop variable (`x += 1`) or a non-mutable is *not* a bare
                // effect, so it stays rejected by the generator path below — it is
                // a likely-mistaken no-op, not a hidden writer.
                if !for_body_has_feed(for_body) && for_body_terminal_is_bare_effect(for_body) {
                    let unit =
                        ctx.tag_machinery(Expr::lit(Lit::Unit), last.span, "lower.loop_unit");
                    let site = ForSite {
                        target,
                        iter,
                        body_stmts: for_body,
                        acc_names: &[],
                        outer_bindings: &scope,
                        for_span: last.span,
                    };
                    return lower_direct_mirror_loop(&site, unit, None, ctx);
                }
            }
            lower_generator_for(target, iter, for_body, &scope, last.span, ctx)
        }
        // A `+=` as the final statement is a mutable write — a borrowing
        // writer body (`def bump(c): c += 1`) or a program ending in a mutable-variable
        // update with no trailing read. Emit a *bare* `MutWrite` (no
        // continuation) so inlining splices it into the caller's sequence and
        // the letrec phase normalizes it; the check requires the target to be a
        // mutable variable. (A plain `=` is an immutable binding and reaches the
        // "must end in a value" error below, never this arm.)
        ChlStmt::AugAssign { target, op, value } => {
            let rhs = lower_assigned_value(value, preceding, outer_bindings, ctx)?;
            if let AssignTarget::Projected(path) = &target.node {
                return lower_projected_aug_write(path, *op, rhs, last.span, ctx);
            }
            let name = mut_target_name(target, "augmented assignment", ctx)?;
            let val = lower_aug_binop(&name, *op, rhs, last.span, ctx)?;
            let occurrence = ctx.occurrence_at(target.span);
            Ok(ctx.tag_image(Expr::mut_write(name, occurrence, val), last.span))
        }
        // A bare `x := e` as the final statement is a mutable-variable *write* when `x` is
        // already in scope (a mutation-loop body's terminal write, an inlined
        // borrowing writer, or a program ending in a mutable-variable update): a bare
        // `MutWrite` the letrec phase normalizes. A `:=` *introduction* (a fresh
        // name) can't be a value-producing final statement — it falls through to
        // the "must end in a value" error. Mutability is checked post-inference.
        ChlStmt::MutAssign {
            target,
            annotation: None,
            value,
        } if matches!(target.node, AssignTarget::Qualified(_))
            || name_target_as_name(target).is_some_and(|n| {
                let mut scope = outer_bindings.clone();
                collect_stmt_names(preceding, &mut scope);
                scope.contains(n)
            }) =>
        {
            let name = mut_target_name(target, "mutable assignment", ctx)?;
            let val = lower_assigned_value(value, preceding, outer_bindings, ctx)?;
            let occurrence = ctx.occurrence_at(target.span);
            Ok(ctx.tag_image(Expr::mut_write(name, occurrence, val), last.span))
        }
        // A projected write declares nothing. It needs no in-scope guard and always
        // produces `Unit`, like a whole-place write.
        ChlStmt::MutAssign {
            target,
            annotation,
            value,
        } if matches!(target.node, AssignTarget::Projected(_)) => {
            let AssignTarget::Projected(path) = &target.node else {
                unreachable!("guarded by the match arm above")
            };
            lower_projected_write(
                path,
                annotation.as_ref(),
                value,
                preceding,
                outer_bindings,
                last.span,
                ctx,
            )
        }
        // A standalone `with begin():` as the program's final statement: one
        // transaction whose value is `Unit` (a trailing transaction produces no
        // value — its replies ride the feed, and a program that wants a committed
        // value reads it inside a `with begin():` block that feeds it out).
        ChlStmt::With { .. } => {
            let unit = ctx.tag_machinery(Expr::lit(Lit::Unit), last.span, "lower.txn_unit");
            let mut scope = outer_bindings.clone();
            collect_stmt_names(preceding, &mut scope);
            lower_standalone_transaction(last, unit, &scope, ctx)
        }
        // A run as the program's final statement: its chain around `Unit`, since
        // a run has no value of its own.
        ChlStmt::Run { .. } => {
            let unit = ctx.tag_machinery(Expr::lit(Lit::Unit), last.span, "lower.run_unit");
            lower_middle_stmt(last, preceding, unit, outer_bindings, ctx, true)
        }
        // Parse-recovery placeholder: silently substitute. See `ChlExpr::Error`.
        ChlStmt::Error { .. } => Ok(ctx.tag_image(Expr::error(), last.span)),
        // A `type` inside a block is refused before this ([`lower_stmts_inner`]), so one
        // here ends the module.
        ChlStmt::TypeDecl(decl) => Err(LoweringError::unsupported(
            last.span,
            format!(
                "`type {}` binds no value, so it cannot end a module; a module ends in the \
                 value it computes",
                decl.name.node
            ),
        )),
        _ => Err(LoweringError::unsupported(
            last.span,
            "last statement must be a bare expression, if/else, or \
                 for/yield generator loop",
        )),
    }
}

/// Lower an assignment's value in its enclosing lexical scope.
/// Block values use [`lower_block_value`]. Statement, loop and transaction callers must
/// supply preceding and outer names so branch-local introductions remain distinguishable
/// from writes to enclosing variables.
pub(super) fn lower_assigned_value(
    value: &Spanned<ChlExpr>,
    preceding: &[Spanned<ChlStmt>],
    outer_bindings: &HashSet<String>,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    match &value.node {
        ChlExpr::Block(stmt) => lower_block_value(stmt, preceding, outer_bindings, ctx),
        _ => lower_expr(value, ctx),
    }
}

/// Lower [`ChlExpr::Block`] through the terminal-statement path in the supplied scope.
/// Scope determines whether `:=` introduces a local or writes an enclosing variable,
/// including loop-carried writes inside a branch. Later, `mut_elim` merges the branches'
/// writes into the value the block binds (`src/ccl/design/mutability.md`, "Loop-body
/// bindings").
/// See `src/ccl/design/lowering.md`, "`if` and `match` in value position".
pub(super) fn lower_block_value(
    stmt: &Spanned<ChlStmt>,
    preceding: &[Spanned<ChlStmt>],
    outer_bindings: &HashSet<String>,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    debug_assert!(
        matches!(
            stmt.node,
            ChlStmt::If { .. } | ChlStmt::Match { .. } | ChlStmt::Try { .. } | ChlStmt::With { .. }
        ),
        "Expr::Block wraps an `if`, a `match`, a `try` or a `with`; the parser builds no other \
         block value"
    );
    if let ChlStmt::With { .. } = stmt.node {
        let mut scope = outer_bindings.clone();
        collect_stmt_names(preceding, &mut scope);
        return lower_valued_with_block(stmt, &scope, ctx);
    }
    lower_final_stmt(stmt, preceding, outer_bindings, ctx)
}

/// Lower a single statement in the middle of a block.
/// This is usually some sort of let-binding, but can also be a bare expression
///
/// `stmt` is the current statement to be lowered
/// `preceding` are the statements that come before `stmt` in the block
/// `body` is the already-lowered expression for the rest of the block after `stmt`
/// `outer_bindings` are the names already in scope above this block (e.g., function parameters)
/// `is_top_level` is `false` inside if/else arms, match arms and function bodies; a `@Builtin`
/// and `test_sink` are only permitted at the top level of a program.
pub(super) fn lower_middle_stmt(
    stmt: &Spanned<ChlStmt>,
    preceding: &[Spanned<ChlStmt>],
    body: Expr,
    outer_bindings: &HashSet<String>,
    ctx: &mut LoweringContext,
    is_top_level: bool,
) -> Result<Expr, LoweringError> {
    match &stmt.node {
        // A statement that declares a sink binds a name the program's sink record reads, so it
        // is lowered only here, at the top level.
        #[cfg(test)]
        ChlStmt::Assign { target, value, .. }
            if let Some(SinkDecl::Test { name }) = sink_declaration(target, value) =>
        {
            if !is_top_level {
                return Err(sink_not_top_level(stmt.span));
            }
            lower_test_sink(name, target.span, stmt.span, body, ctx)
        }
        // `@Builtin x: T` — a value the compiler supplies (`docs/chl-spec.md`, "9.16 The std
        // root").
        ChlStmt::Declare {
            target,
            annotation,
            builtin: Some(at),
        } => {
            let module = builtin_module(*at, is_top_level, ctx)?;
            let name = extract_name_target(target, "`@Builtin` declaration")?;
            if let Some(StdioBuiltin::Stdout) = StdioBuiltin::supplied_by(&module, &name) {
                return lower_stdout_feed(target, annotation, stmt.span, body, ctx);
            }
            match HttpBuiltin::supplied_by(&module, &name) {
                Some(builtin @ (HttpBuiltin::Requests | HttpBuiltin::Responses)) => {
                    lower_http_builtin(builtin, target, annotation, stmt.span, body, ctx)
                }
                _ => Err(LoweringError::unsupported(
                    *at,
                    format!("the compiler supplies no value `{module}::{name}`"),
                )),
            }
        }
        // `@Builtin type T` — `pre_declare_module_types` declared it as an alias for the whole
        // module, or reported why it could not, and the alias is held where it is declared, as
        // a written one's is.
        ChlStmt::BuiltinType { builtin, .. } if !is_top_level => Err(builtin_misplaced(*builtin)),
        ChlStmt::BuiltinType { name, .. } => {
            Ok(match ctx.declared_type_alias(&name.node, stmt.span) {
                Some(ty) => {
                    let declared = Expr::let_type(name.node.as_str(), ty.clone(), body);
                    ctx.tag_image(declared, stmt.span)
                }
                None => body,
            })
        }
        // `x = e` — a plain immutable binding: a shadowing `let`. `=` is never a
        // mutable write (the mutation operators are `:=` and `+=`), so even a
        // top-level `=` to a name that is *also* a live mutable variable just shadows it.
        ChlStmt::Assign { target, value, .. } if type_alias_decl(target, value).is_some() => {
            Ok(lower_type_alias_decl(target, stmt.span, body, ctx))
        }
        // A nominal type binds no value either: `declare_nominal_types` declared it for
        // the whole module, and its constructors are bound around the whole module
        // (`nominal::bind_constructors`).
        ChlStmt::TypeDecl(_) if is_top_level => Ok(body),
        ChlStmt::TypeDecl(decl) => Err(nominal::refuse_nested(stmt.span, decl)),
        // A member bound to a module binds no value: it is a name of the module
        // that reaches its members (`modules`).
        ChlStmt::Assign {
            target:
                Spanned {
                    node: AssignTarget::Name(name),
                    ..
                },
            ..
        } if is_top_level && ctx.binds_module(name, stmt.span) => Ok(body),
        // A trait binds no value: `traits::declare_traits` declared it for the whole module.
        ChlStmt::TraitDecl(_) if is_top_level => Ok(body),
        ChlStmt::TraitDecl(decl) => Err(LoweringError::unsupported(
            stmt.span,
            format!(
                "`trait {}` is declared inside a block; a trait is declared at a module's top \
                 level",
                decl.name.node
            ),
        )),
        // `x = e` and `Price::new(r) = p`: each name a shadowing `let`.
        ChlStmt::Assign {
            target,
            value,
            transparency,
        } => {
            let bindings = AssignmentBindings::of(target, *transparency, stmt.span, ctx)?;
            let val = lower_assigned_value(value, preceding, outer_bindings, ctx)?;
            Ok(bindings.wrap(val, body, stmt.span, ctx))
        }
        ChlStmt::AnnAssign {
            target,
            annotation,
            value,
        } => {
            let name = extract_name_target(target, "annotated assignment")?;
            if mut_annotation_value(&annotation.ty, ctx).is_some() {
                return Err(mut_decl_with_assign_error(stmt.span, &name));
            }
            let annotation_ty = Annotation::new(
                lower_let_annotation(&name, annotation, value, ctx)?,
                ctx.occurrence_at(annotation.ty.span),
            );
            let val = lower_assigned_value(value, preceding, outer_bindings, ctx)?;
            let occurrence = ctx.occurrence_at(target.span);
            Ok(ctx.tag_image(
                Expr::let_bind_annotated(name, occurrence, val, body, annotation_ty),
                stmt.span,
            ))
        }
        // `out: Feed(V)` — a feed declaration, the channel its feeds and its
        // `<<=` give a value.
        ChlStmt::Declare {
            target,
            annotation,
            builtin: None,
        } => {
            let (name, occurrence, channel, ty) =
                feed_declaration(target, annotation, stmt.span, ctx)?;
            Ok(ctx.tag_image(
                Expr::let_bind_annotated(name, occurrence, channel, body, ty),
                stmt.span,
            ))
        }
        // `@LoadFrom(x)` / `y: T` — `y` is the value the version this source
        // replaces held for `x`, as a plain binding. The decorator supplies the
        // value, so this is the one declaration that carries an annotation and
        // no initialiser; it lowers exactly as `y: T = <that value>` would.
        //
        // `y` is an ordinary `let`. Nothing requires it to be mutable, and a
        // version that only wants to read what its predecessor held declares
        // nothing mutable at all.
        ChlStmt::LoadFrom {
            target,
            annotation,
            source,
        } => {
            let name = extract_name_target(target, "`@LoadFrom` declaration")?;
            // A load binds an ordinary `let`, so a `Mut(…)` annotation on one is a
            // contradiction rather than an unknown type. Named here for the same reason
            // `x: Mut(…) = e` is: falling through to `lower_type_annotation` reports
            // `Mut` as a type application nothing defines, which is wrong about a type
            // constructor the language has.
            if mut_annotation_value(&annotation.ty, ctx).is_some() {
                return Err(LoweringError::unsupported(
                    stmt.span,
                    format!(
                        "`{name}: Mut(…)` under `@LoadFrom` declares a mutable, but a load \
                         binds a plain value; annotate it with the value type (e.g. \
                         `{name}: V`) and introduce a mutable from it with `:=`"
                    ),
                ));
            }
            let annotation_ty = Annotation::new(
                lower_type_annotation(annotation, ctx)?,
                ctx.occurrence_at(annotation.ty.span),
            );
            // The source names a variable of the previous version, so it is
            // resolved against what that version *declared* rather than against
            // this scope, and not against what it currently holds a value for —
            // see `src/ccl/design/program-evolution.md`, "Which variable a load
            // site addresses". It is a spelling here, not a reference, which is
            // why it never goes through `lower_expr`.
            // The load produces a value of the declared type: what the predecessor holds is
            // checked against it at reload, so it is the value's type, not only a bound the
            // binding places on it. A bounded annotation states the same type as a bound.
            let produced = match &annotation_ty.ty {
                Type::BoundedHole(t) => (**t).clone(),
                t => t.clone(),
            };
            let mut val = ctx.tag_image(
                Expr::load_from(source.node.as_str()).with_ty(produced),
                source.span,
            );
            let occurrence = ctx.occurrence_at(target.span);
            // The declaration's place, whose scope the load's address is resolved from.
            val.site = Some(ctx.places.site(target.span));
            Ok(ctx.tag_image(
                Expr::let_bind_annotated(name, occurrence, val, body, annotation_ty),
                stmt.span,
            ))
        }
        // `x := e` — a mutable **introduction** or **write**, split by scope:
        //  - a bare `x := e` where `x` is already in scope is a *write* — a
        //    `MutWrite` marker (which the check requires to target a mutable variable, and
        //    the unified phase normalizes: a recurrence in a loop, a shadowing
        //    advance at the top level);
        //  - otherwise (a fresh name, or an annotated `x: T := e` / `x: Mut(V) := e`
        //    declaration) it is an *introduction* — a `let` whose binding is
        //    stamped `Mut(V, _)` so inference binds `x` at `Mut` and reads deref
        //    (domain inferred for an induction accumulator).
        // In-loop writes are handled by `lower_direct_mirror_loop`, not here.
        // `m[k] := v` — a write to one key, handled before the name cases because it
        // is the one `:=` that binds nothing.
        ChlStmt::MutAssign {
            target,
            annotation,
            value,
        } if matches!(target.node, AssignTarget::Projected(_)) => {
            let AssignTarget::Projected(path) = &target.node else {
                unreachable!("guarded by the match arm above")
            };
            let write = lower_projected_write(
                path,
                annotation.as_ref(),
                value,
                preceding,
                outer_bindings,
                stmt.span,
                ctx,
            )?;
            Ok(ctx.tag_machinery(Expr::expr_stmt(write, body), stmt.span, "lower.stmt_seq"))
        }
        ChlStmt::MutAssign {
            target,
            annotation,
            value,
        } => {
            let name = mut_target_name(target, "mutable assignment", ctx)?;
            let val = lower_assigned_value(value, preceding, outer_bindings, ctx)?;
            // A bare `x := e` where `x` is already in scope, or where `x` is a
            // root cell a function body captures, is a *write*,
            // not a declaration: emit a `MutWrite` marker (mutability checked
            // post-inference; the unified phase turns it into a recurrence in a
            // loop or a shadowing advance at the top level). A transactional write
            // requires `Transaction`, which inference refuses where no `with
            // begin():` block supplies it.
            if annotation.is_none() {
                let mut scope = outer_bindings.clone();
                collect_stmt_names(preceding, &mut scope);
                if scope.contains(&name)
                    || matches!(target.node, AssignTarget::Qualified(_))
                    || ctx.is_root_cell(&name)
                {
                    // The `MutWrite` is the image of `x := e`; the `ExprStmt`
                    // that sequences it onto the rest of the block is
                    // manufactured — the user wrote no sequencing operator. Two
                    // `"lower.image"` tags at one `stmt.span` would have two
                    // nodes each claiming to be the image of one statement.
                    let occurrence = ctx.occurrence_at(target.span);
                    let write = ctx.tag_image(Expr::mut_write(name, occurrence, val), stmt.span);
                    return Ok(ctx.tag_machinery(
                        Expr::expr_stmt(write, body),
                        stmt.span,
                        "lower.stmt_seq",
                    ));
                }
            }
            // Otherwise this is an *introduction*. Resolve the optional
            // annotation to its content type and storage kind. An unannotated
            // declaration or `Mut(V)` introduces local storage. `Cell(V)` declares run-owned storage.
            let (value_ty, domain, storage) = match annotation {
                None => (Type::Hole, Type::Hole, crate::ccl::StorageKind::Induction),
                Some(ann) => check_mut_decl_annotation(&name, ann, stmt.span, ctx)?,
            };
            // Stamp the binding `Mut(V, D)` (so inference binds `x` at `Mut` and
            // its references deref to `V`). `D = Txn` for a root cell
            // (fixed here, never inferred), which also registers `x` so its
            // `with begin():` writes lower to `MutWrite` and its bare reads are
            // gated. An induction accumulator gets `D = Hole` and carries *no* lowering
            // registry — its mutability is this `Mut` type, checked
            // post-inference; its domain is the loop it accumulates over, which
            // the unified phase resolves. See src/ccl/design/mutability.md.
            assert!(
                is_top_level || !storage.is_cell(),
                "`refuse_nested_cells` refuses a cell declared in a nested block"
            );
            if storage.is_cell() {
                ctx.register_cell(name.clone());
            }
            let mut_ty = Type::mutable(domain, value_ty);
            let occurrence = ctx.occurrence_at(target.span);
            let decl = Expr::storage_decl(storage, name, occurrence, mut_ty, val, body)
                .declared_at(ctx.places.site(target.span));
            Ok(ctx.tag_image(decl, stmt.span))
        }
        // Desugar `x op= e` → `MutWrite(x, x op e)`. `+=` is a mutable write: the
        // check requires `x` to be a mutable variable (never a shadowing rebind of
        // an immutable), and the unified phase turns the marker into a recurrence
        // (in a loop) or a shadowing advance (outside one). Only simple name
        // targets are supported; tuple-destructuring `(a, b) += …` is Unsupported.
        ChlStmt::AugAssign { target, op, value } => {
            let rhs = lower_assigned_value(value, preceding, outer_bindings, ctx)?;
            let write = if let AssignTarget::Projected(path) = &target.node {
                lower_projected_aug_write(path, *op, rhs, stmt.span, ctx)?
            } else {
                let name = mut_target_name(target, "augmented assignment", ctx)?;
                let val = lower_aug_binop(&name, *op, rhs, stmt.span, ctx)?;
                let occurrence = ctx.occurrence_at(target.span);
                ctx.tag_image(Expr::mut_write(name, occurrence, val), stmt.span)
            };
            Ok(ctx.tag_image(Expr::expr_stmt(write, body), stmt.span))
        }
        // `x <<= e` — defer-define statement, distinct from AugAssign.
        ChlStmt::Define { target, value } => {
            let rhs = lower_assigned_value(value, preceding, outer_bindings, ctx)?;
            let lowered = lower_define(target, rhs, ctx)?;
            let define = ctx.tag_image(lowered, stmt.span);
            Ok(ctx.tag_image(Expr::expr_stmt(define, body), stmt.span))
        }
        // An associated function, `def N::f`, or an `impl` block of them: bindings at the
        // statement's position, as a module function's is (`nominal::lower_associated_def`).
        ChlStmt::Instance(_) if !is_top_level => Err(LoweringError::unsupported(
            stmt.span,
            "an instance is declared at a module's top level",
        )),
        ChlStmt::FunctionDef { owner: Some(_), .. } | ChlStmt::Impl(_) if !is_top_level => {
            Err(LoweringError::unsupported(
                stmt.span,
                "an associated function is declared at a module's top level",
            ))
        }
        // An instance's functions: bindings at the block's position, as a module function's
        // is (`traits::lower_instance`).
        ChlStmt::Instance(block) => traits::lower_instance(block, stmt.span, body, ctx),
        ChlStmt::FunctionDef { owner: Some(_), .. } | ChlStmt::Impl(_) => {
            let mut lowered = Vec::new();
            for def in nominal::associated_defs(stmt, ctx)? {
                let decl = ctx
                    .nominal_type(&def.owner.node)
                    .expect("`declare_associated_functions` checked the owner");
                let (name, func_expr, annotation) =
                    nominal::lower_associated_def(&decl, &def, ctx)?;
                // The binder is `N::f` while the source writes `f`, at `def.name`.
                let occurrence = ctx.occurrence_at(def.name.span);
                let binding = match annotation {
                    Some(poly) => TypedBinding::new_annotated(
                        name,
                        occurrence,
                        Annotation::new(poly, Occurrence::mint()),
                    ),
                    None => TypedBinding::new_unannotated(name, occurrence),
                };
                lowered.push((binding, func_expr));
            }
            let lowered = match (&stmt.node, <[_; 1]>::try_from(lowered)) {
                (ChlStmt::FunctionDef { .. }, Ok([(binding, func_expr)])) => {
                    Expr::new(TypedExprNode::Let {
                        binding,
                        bound_expr: Box::new(func_expr),
                        body: Box::new(body),
                    })
                }
                // The block's functions reach each other in any order: inference binds each
                // after the functions it calls (`TypedExprNode::DefGroup`).
                (_, Ok(one)) => Expr::def_group(Vec::from(one), body),
                (_, Err(lowered)) => Expr::def_group(lowered, body),
            };
            Ok(ctx.tag_image(lowered, stmt.span))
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
            builtin,
        } => {
            let supplied = match builtin {
                None => None,
                Some(at) => Some(builtin_body(
                    *at,
                    &name.node,
                    params,
                    output.as_ref(),
                    is_top_level,
                    ctx,
                )?),
            };
            let (mut func_expr, annotation) = lower_def(
                stmt.span,
                type_params,
                ParameterList::new(params),
                output.as_ref(),
                requires,
                causes,
                match &supplied {
                    None => DefBody::Written(fn_body),
                    Some(body) => DefBody::Supplied(body),
                },
                ctx,
            )?;
            if let Some(at) = builtin
                && let Some(primitive) = supplied.as_ref().and_then(|body| match &body.node {
                    TypedExprNode::Apply { function, .. } => match &function.node {
                        TypedExprNode::Builtin(Builtin::Primitive(p)) => Some(*p),
                        _ => None,
                    },
                    _ => None,
                })
            {
                stamp_primitive(
                    *at,
                    primitive,
                    params,
                    output.as_ref().expect("builtin result").span,
                    &mut func_expr,
                    ctx,
                )?;
            }
            Ok(bind_lowered_function(
                name, func_expr, annotation, body, stmt.span, ctx,
            ))
        }
        // For a for-loop in the middle of a block, check whether it is a mutation
        // accumulation loop (lowered to `Loop`) or a side-effecting streaming
        // loop (lowered to Compose + expr_stmt).
        ChlStmt::For {
            target,
            iter,
            body: for_body,
            ..
        } => {
            let mut scope = outer_bindings.clone();
            collect_stmt_names(preceding, &mut scope);
            // A pattern binder lowers as the plain-name loop it means (`ForPattern`).
            let pattern = ForPattern::of(target, for_body, ctx);
            let (target, for_body, scope) = match &pattern {
                Some(p) => (&p.target, p.body.as_slice(), p.shadow(&scope)),
                None => (target, for_body.as_slice(), scope),
            };

            // Detect a mutation loop: at least one `:=` / `+=` to a variable
            // from the outer scope.  Yields are not a barrier — a generator with
            // loop-carried state (the mutability design notes' §4b `running_totals` shape) is
            // just a mutation loop whose body also feeds an auto-generated defer.
            // The surrounding `body` (the continuation) is threaded into
            // `lower_mutation_loop` so it can lift post-mutation feeds outside
            // the loop and wrap the continuation. Mutability of each write is
            // checked post-inference; a `:=` / `+=` to a non-mutable surfaces there.
            let acc_names = find_mutation_loop_vars(for_body, &scope);
            if !acc_names.is_empty()
                || for_body_has_with(for_body)
                || for_body_has_exceptions(for_body)
            {
                // All such loops — mutation accumulators, per-iteration
                // `with begin():` transactions, and mixes of both (plus their
                // feeds/yields) — take the direct-mirror `For` path; the unified
                // phases (src/ccl/design/mutability.md) build the recurrence,
                // strip each `Begin` into a commit site, and hoist feeds.
                let site = ForSite {
                    target,
                    iter,
                    body_stmts: for_body,
                    acc_names: &acc_names,
                    outer_bindings: &scope,
                    for_span: stmt.span,
                };
                return lower_generator_or_mutation_loop(&site, body, ctx);
            }
            // A plain `=` to a name bound *outside* the loop is not a mutable variable
            // write — `=` binds immutably, so it would be a per-iteration
            // shadow that silently discards each update (a mistaken
            // accumulator). The hidden-writer path below would accept it as a
            // no-op `For`, so reject it here and point at `:=`, mirroring the
            // generator-loop guard in `lower_for_body_stmts`.
            if let Some(name) = first_outer_plain_assign(for_body, &scope) {
                return Err(outer_binding_write_error(stmt.span, name));
            }

            // A loop with no visible accumulator, no `<<` feed, and no `yield`
            // still may mutate a `Mut` variable through a *call* — `for x:
            // bump(cnt)`, where `bump(c: Mut(…))` writes `c`. Lowering runs
            // before inference, so we can't see the write hidden inside the
            // call; emit a direct-mirror `For` marker (its body a plain
            // side-effect statement) and let the post-inline letrec phase
            // classify it: a call that beta-reduces to a `MutWrite` makes it an
            // accumulator loop; a genuinely pure body leaves it write-free and
            // the phase drops it as a no-op. (`Expr::for_loop` builds a
            // *`Compose`*, a stateless map that cannot thread the accumulator,
            // so a hidden writer must take the `For` path, not that one.)
            if !for_body_has_yield(for_body) && !for_body_has_feed(for_body) {
                let site = ForSite {
                    target,
                    iter,
                    body_stmts: for_body,
                    acc_names: &[],
                    outer_bindings: &scope,
                    for_span: stmt.span,
                };
                return lower_direct_mirror_loop(&site, body, None, ctx);
            }

            // A feed/yield loop with no accumulator is a side-effecting
            // `Compose` (channelize routes its feeds).
            let for_expr = lower_generator_for(target, iter, for_body, &scope, stmt.span, ctx)?;
            Ok(ctx.tag_machinery(Expr::expr_stmt(for_expr, body), stmt.span, "lower.stmt_seq"))
        }
        // An `if` whose value nothing reads needs no `else`: where no branch's guard holds, it
        // does nothing.
        ChlStmt::If {
            branches,
            else_body: None,
        } => {
            let mut scope = outer_bindings.clone();
            collect_stmt_names(preceding, &mut scope);
            let effect = lower_if(stmt.span, branches, None, true, &scope, ctx)?;
            Ok(ctx.tag_machinery(Expr::expr_stmt(effect, body), stmt.span, "lower.stmt_seq"))
        }
        ChlStmt::Expr { .. }
        | ChlStmt::If { .. }
        | ChlStmt::Match { .. }
        | ChlStmt::Raise(_)
        | ChlStmt::Try { .. } => {
            let effect = lower_final_stmt(stmt, preceding, outer_bindings, ctx)?;
            let label = match stmt.node {
                ChlStmt::Expr { .. } if ctx.root_value != Some(stmt.span) => EXPRESSION_STATEMENT,
                _ => "lower.stmt_seq",
            };
            Ok(ctx.tag_machinery(Expr::expr_stmt(effect, body), stmt.span, label))
        }
        // A standalone `with begin():` transaction — one commit over a
        // synthesized singleton source, which `transact_phase` folds into the commit
        // store holding the mutable variables it touches (see src/ccl/design/mutability.md).
        ChlStmt::With { .. } => {
            let mut scope = outer_bindings.clone();
            collect_stmt_names(preceding, &mut scope);
            lower_standalone_transaction(stmt, body, &scope, ctx)
        }
        // A run stands at its statement, with its arguments bound above it
        // (`docs/chl-spec.md`, "9.3 Runs").
        ChlStmt::Run {
            path, alias, args, ..
        } => {
            let (Some(module), Some(name)) =
                (path.to_path(), modules::run_name(path, alias.as_ref()))
            else {
                return Ok(body);
            };
            let arguments = ctx.run_arguments(&name, args)?;
            Ok(ctx.take_run(&name, module, stmt.span, arguments, body))
        }
        // A value parameter is a `let` of its default, or, with none, of an
        // `Abstract`. Each run of the module binds it to the run's argument, and
        // refuses one with neither (`docs/modules.md`, "Runs").
        ChlStmt::Param {
            name,
            annotation,
            default,
            constant,
        } => {
            // A Module-typed parameter binds a `let` per value its Module type
            // names, each run binding it to the argument's member
            // (`LoweringContext::declare_module_parameter`).
            // A type parameter binds no value: it is an alias of its parameter
            // (`pre_declare_module_types`).
            if is_type_name(&name.node) {
                return Ok(body);
            }
            if let Some(parameter) = ctx
                .parameters
                .iter()
                .find(|p| p.name == name.node && p.module().is_some())
            {
                if let Some(keyword) = constant {
                    return Err(LoweringError::unsupported(
                        *keyword,
                        format!(
                            "`{}` is of Module type, which is fixed at link time already; \
                             `const` marks a value parameter",
                            name.node
                        ),
                    ));
                }
                let lets = parameter.entry_lets();
                return Ok(lets.into_iter().rev().fold(body, |body, (binder, ty)| {
                    let value = ctx.tag_image(Expr::new(TypedExprNode::Abstract), stmt.span);
                    // Each member is a binder the parameter's Module type names, not
                    // one the statement writes, so it records at the statement.
                    let bound = Expr::let_bind_annotated(
                        binder.raw(),
                        Occurrence::mint(),
                        value,
                        body,
                        Annotation::new(ty, Occurrence::mint()),
                    );
                    ctx.tag_image(bound, stmt.span)
                }));
            }
            let value = match default {
                Some(default) => lower_expr(default, ctx)?,
                None => ctx.tag_image(Expr::new(TypedExprNode::Abstract), stmt.span),
            };
            // A `const` parameter's default is a constant over the parameters above it.
            let constant = match constant {
                Some(_) => {
                    let param = ctx
                        .constants
                        .param(&name.node)
                        .expect("each `const param` is recorded before the module lowers")
                        .clone();
                    let default = match default {
                        Some(default) => match ctx.required_const(default.span, |ctx| {
                            ctx.const_term(default, stmt.span.start)
                        }) {
                            Ok(term) => Some(term),
                            Err(constants::Refused(Some(error))) => return Err(error),
                            // A member of a module with errors of its own: the parameter
                            // takes no default value, and reports nothing more.
                            Err(constants::Refused(None)) => None,
                        },
                        None => None,
                    };
                    Some(modules::ConstParameter { param, default })
                }
                None => None,
            };
            // The annotation is the whole annotation of the parameter's `let`, so it may be
            // polymorphic (`docs/chl-spec.md`, "Polymorphic type annotations").
            let annotation = match (annotation, default) {
                (Some(annotation), Some(default)) => {
                    let ty =
                        match mut_parameter_type(name.node.as_str(), name.span, annotation, ctx) {
                            Some(result) => result?,
                            None => lower_let_annotation(&name.node, annotation, default, ctx)?,
                        };
                    Some(Annotation::new(ty, ctx.occurrence_at(annotation.ty.span)))
                }
                (Some(annotation), None) => {
                    let ty =
                        match mut_parameter_type(name.node.as_str(), name.span, annotation, ctx) {
                            Some(result) => result?,
                            None => lower_type_expr_or_poly(&annotation.ty, ctx)?,
                        };
                    Some(Annotation::new(ty, ctx.occurrence_at(annotation.ty.span)))
                }
                (None, _) => None,
            };
            ctx.parameters.push(modules::Parameter {
                name: name.node.clone(),
                declared: stmt.span,
                default: default.is_some(),
                kind: modules::ParameterKind::Value {
                    ty: annotation.as_ref().map(|a| a.ty.clone()),
                    constant,
                },
            });
            let occurrence = ctx.occurrence_at(name.span);
            let borrows = annotation.as_ref().is_some_and(|a| a.ty.is_place());
            let bound = match annotation {
                Some(annotation) => Expr::let_bind_annotated(
                    name.node.as_str(),
                    occurrence,
                    value,
                    body,
                    annotation,
                ),
                None => Expr::let_bind(name.node.as_str(), occurrence, value, body),
            };
            Ok(ctx.tag_image(
                if borrows {
                    bound.binding_a_place()
                } else {
                    bound
                },
                stmt.span,
            ))
        }
        // Parse-recovery placeholder: the statement stands in as one lowering failed in
        // does, binding the names its head does. Its parse error reports it.
        ChlStmt::Error { .. } => Ok(stand_in_for_failed(
            stmt,
            preceding,
            outer_bindings,
            body,
            ctx,
        )),
        _ => Err(LoweringError::unsupported(
            stmt.span,
            "only assignment and function definition statements are supported \
             before the final expression",
        )),
    }
}

/// The statement `stmt` stands for when its lowering failed, or the parser could not read
/// it, over its continuation `body`: each name it introduces bound at the
/// [`Error`](crate::ccl::TypedExprNode::Error) placeholder, or, when it introduces none, the
/// placeholder as an expression statement. A statement the parser could not read introduces
/// what its head binds ([`ChlStmt::Error`]).
///
/// The continuation was lowered first and names what `stmt` binds, so inference, which runs
/// on a tree lowering failed in, keeps a usable annotation or declared history and otherwise
/// binds each name at a poison, whose uses report nothing (`src/ccl/design/type-inference.md`, "An error stops its statement, not the
/// pass"). A write, `+=` or a bare `:=` to a name in scope, introduces nothing.
fn stand_in_for_failed(
    stmt: &Spanned<ChlStmt>,
    preceding: &[Spanned<ChlStmt>],
    outer_bindings: &HashSet<String>,
    body: Expr,
    ctx: &mut LoweringContext,
) -> Expr {
    debug_assert!(
        !matches!(stmt.node, ChlStmt::Pub { .. }),
        "lower_module_body unwraps `pub` before lowering",
    );
    let writes = match &stmt.node {
        ChlStmt::AugAssign { .. } => true,
        ChlStmt::MutAssign {
            annotation: None, ..
        }
        | ChlStmt::Error {
            mut_assign: true, ..
        } => {
            let mut scope = outer_bindings.clone();
            collect_stmt_names(preceding, &mut scope);
            let mut names = HashSet::new();
            collect_stmt_names(std::slice::from_ref(stmt), &mut names);
            names.iter().all(|name| scope.contains(name))
        }
        _ => false,
    };
    // A failed right-hand side leaves explicit constraints usable. If the declaration
    // itself fails to lower, the unannotated placeholder below states no type.
    match &stmt.node {
        ChlStmt::FunctionDef {
            owner: None,
            name,
            type_params,
            params,
            output,
            requires,
            causes,
            ..
        } => {
            let omitted = [Spanned::new(
                stmt.span,
                ChlStmt::Error {
                    binds: Vec::new(),
                    mut_assign: false,
                    modules: Vec::new(),
                    unknown_module: false,
                },
            )];
            if let Ok((function, annotation)) = lower_def(
                stmt.span,
                type_params,
                ParameterList::new(params),
                output.as_ref(),
                requires,
                causes,
                DefBody::Written(&omitted),
                ctx,
            ) {
                return bind_lowered_function(name, function, annotation, body, stmt.span, ctx);
            }
        }
        ChlStmt::AnnAssign {
            target,
            annotation,
            value,
        } => {
            if let Ok(name) = extract_name_target(target, "annotated assignment")
                && mut_annotation_value(&annotation.ty, ctx).is_none()
                && let Ok(ty) = lower_let_annotation(&name, annotation, value, ctx)
            {
                let annotation = Annotation::new(ty, ctx.occurrence_at(annotation.ty.span));
                let failed = ctx.tag_image(Expr::error(), value.span);
                let occurrence = ctx.occurrence_at(target.span);
                return ctx.tag_image(
                    Expr::let_bind_annotated(name, occurrence, failed, body, annotation),
                    stmt.span,
                );
            }
        }
        ChlStmt::MutAssign {
            target,
            annotation,
            value,
        } if !writes => {
            if let Ok(name) = extract_name_target(target, "mutable declaration") {
                let declared = match annotation {
                    Some(annotation) => {
                        check_mut_decl_annotation(&name, annotation, stmt.span, ctx)
                    }
                    None => Ok((Type::Hole, Type::Hole, crate::ccl::StorageKind::Induction)),
                };
                if let Ok((value_ty, domain, storage)) = declared {
                    if storage.is_cell() {
                        ctx.register_cell(name.clone());
                    }
                    let failed = ctx.tag_image(Expr::error(), value.span);
                    let occurrence = ctx.occurrence_at(target.span);
                    return ctx.tag_image(
                        Expr::storage_decl(
                            storage,
                            name,
                            occurrence,
                            Type::mutable(domain, value_ty),
                            failed,
                            body,
                        ),
                        stmt.span,
                    );
                }
            }
        }
        _ => {}
    }
    let mut names = HashSet::new();
    if !writes {
        collect_stmt_names(std::slice::from_ref(stmt), &mut names);
    }
    if let ChlStmt::Param { name, .. } = &stmt.node {
        names.insert(name.node.to_string());
    }
    if names.is_empty() {
        let failed = ctx.tag_image(Expr::error(), stmt.span);
        return ctx.tag_machinery(Expr::expr_stmt(failed, body), stmt.span, "lower.stmt_seq");
    }
    // Sorted, so the tree does not depend on the set's order.
    let mut names: Vec<String> = names.into_iter().collect();
    names.sort();
    names.into_iter().fold(body, |body, name| {
        let failed = ctx.tag_image(Expr::error(), stmt.span);
        ctx.tag_machinery(
            Expr::let_bind(name, Occurrence::mint(), failed, body),
            stmt.span,
            "lower.failed_stmt",
        )
    })
}

fn bind_lowered_function(
    name: &Spanned<SmolStr>,
    function: Expr,
    annotation: Option<Type>,
    body: Expr,
    span: Span,
    ctx: &mut LoweringContext,
) -> Expr {
    let occurrence = ctx.occurrence_at(name.span);
    // A polymorphic def annotation describes its signature rather than one written type.
    let binding = match annotation {
        Some(poly) => Expr::let_bind_annotated(
            name.node.as_str(),
            occurrence,
            function,
            body,
            Annotation::new(poly, ctx.occurrence_at(span)),
        ),
        None => Expr::let_bind(name.node.as_str(), occurrence, function, body),
    };
    ctx.tag_image(binding, span)
}

/// `body` with each value `use` name of an import that reaches nothing, its module having
/// errors of its own, bound at the [`Error`](crate::ccl::TypedExprNode::Error) placeholder:
/// as a statement that failed binds its names, so the uses of one report nothing, and the
/// module's errors account for it.
fn bind_unreached_uses(body: Expr, ctx: &mut LoweringContext) -> Expr {
    let mut unreached: Vec<(SmolStr, Span)> = ctx
        .module
        .uses
        .iter()
        .filter(|(name, used)| {
            used.run.is_none()
                && (matches!(used.reached, Reached::Value(None))
                    || (matches!(used.reached, Reached::Unavailable { .. }) && !is_type_name(name)))
        })
        .map(|(name, used)| (name.clone(), used.item))
        .collect();
    // Sorted, so the tree does not depend on the map's order.
    unreached.sort_by(|(a, _), (b, _)| a.cmp(b));
    unreached.into_iter().fold(body, |body, (name, item)| {
        let failed = ctx.tag_image(Expr::error(), item);
        ctx.tag_machinery(
            Expr::let_bind(name.as_str(), Occurrence::mint(), failed, body),
            item,
            "lower.failed_stmt",
        )
    })
}

/// Collect the names assignment and function-def statements bind into `names`, every name
/// a destructuring pattern binds included. Used to build `outer_bindings` for mutation
/// checks.
///
/// A type alias binds no value and so contributes no name: nothing a mutation
/// check asks about can be answered by a type. A statement the parser could not read binds
/// what its head does ([`ChlStmt::Error`]).
pub(super) fn collect_stmt_names(stmts: &[Spanned<ChlStmt>], names: &mut HashSet<String>) {
    for stmt in stmts {
        match &stmt.node {
            ChlStmt::Assign { target, value, .. } if type_alias_decl(target, value).is_some() => {}
            ChlStmt::Assign { target, .. }
            | ChlStmt::AnnAssign { target, .. }
            | ChlStmt::AugAssign { target, .. }
            | ChlStmt::MutAssign { target, .. }
            | ChlStmt::LoadFrom { target, .. }
            | ChlStmt::Declare { target, .. }
            | ChlStmt::Define { target, .. } => {
                names.extend(target.node.bound_names().into_iter().map(|n| n.to_string()));
            }
            ChlStmt::FunctionDef { name, .. } | ChlStmt::Param { name, .. } => {
                names.insert(name.node.as_str().to_string());
            }
            ChlStmt::Error { binds, .. } => {
                names.extend(binds.iter().map(|n| n.to_string()));
            }
            _ => {}
        }
    }
}

/// What the target of an `=` assignment binds: one name, or the names a constructor
/// pattern takes a value apart into (`docs/chl-spec.md`, "4.3.1 Destructuring patterns").
///
/// Every statement site lowers `=` through this, as one shape: check each of
/// [`names`](Self::names) as the site checks a binder, lower the value once, and bind each of
/// [`bindings`](Self::bindings) in the site's own form.
pub(super) enum AssignmentBindings {
    Name {
        name: String,
        /// Where the target writes the name, or `None` for the name lowering mints for `_`.
        span: Option<Span>,
        transparency: BindingTransparency,
    },
    Constructor(Box<nominal::ConstructorAssignment>),
    /// `𝑝₀, …, 𝑝ₙ = 𝑣`: each component pattern binds its position of the tuple.
    Tuple(TupleAssignment),
}

/// The provenance label of the reads that take a tuple pattern's value apart. Each carries
/// the pattern's width as its annotation, so a mismatch there is a pattern's, which
/// `Blame::infer` reports as one.
pub(crate) const TUPLE_ASSIGNMENT_LABEL: &str = "lower.tuple_assignment";

/// A tuple pattern checked for an assignment, ready to take a value apart.
///
/// Its names are minted in [`AssignmentBindings::of`] so that
/// [`names`](AssignmentBindings::names) lists every binder before the value is lowered.
pub(super) struct TupleAssignment {
    /// Binds the whole value, when it is not a tuple literal, for each component to project.
    payload: String,
    /// One per component, binding that component's value for its pattern to take apart.
    components: Vec<String>,
    /// The component patterns, in order.
    elements: Vec<AssignmentBindings>,
    transparency: BindingTransparency,
}

impl TupleAssignment {
    /// The bindings `value` means, in order.
    ///
    /// Every component's value is bound to a minted name before any name of the pattern binds,
    /// so `b, a = (a, b)` reads the old `a` and `b`. A tuple literal under the pattern binds each
    /// element directly, at every depth of nesting, so the statement builds no tuple it only
    /// takes apart. Any other value is bound once and each component reads its projection `.𝑖`.
    fn bindings(
        self,
        value: Expr,
        span: Span,
        ctx: &mut LoweringContext,
    ) -> Vec<(AssignedBinder, Expr)> {
        let mut out = Vec::new();
        let mut leaves = Vec::new();
        self.split(value, span, ctx, &mut out, &mut leaves);
        for (pattern, read) in leaves {
            out.extend(pattern.bindings(read, span, ctx));
        }
        out
    }

    /// Push onto `minted` the binding of each component's value, and onto `leaves` each
    /// component pattern that is not a tuple with the read of the name its value is under.
    fn split(
        self,
        value: Expr,
        span: Span,
        ctx: &mut LoweringContext,
        minted: &mut Vec<(AssignedBinder, Expr)>,
        leaves: &mut Vec<(AssignmentBindings, Expr)>,
    ) {
        let label = TUPLE_ASSIGNMENT_LABEL;
        let TupleAssignment {
            payload,
            components,
            elements,
            transparency,
        } = self;
        let values = match value.node {
            TypedExprNode::Tuple(values) if values.len() == elements.len() => values,
            node => {
                // The payload's and the components' names are minted, written nowhere.
                let binder = AssignedBinder {
                    name: payload.clone(),
                    span: None,
                    transparency,
                };
                minted.push((binder, Expr { node, ..value }));
                // The pattern takes apart a tuple of exactly its width, and a projection
                // fixes no width (`docs/chl-spec.md`, "Tuple width"), so each read states it.
                let width = Type::Tuple(vec![Type::Hole; elements.len()]);
                (0..elements.len())
                    .map(|i| {
                        let read = ctx
                            .tag_machinery(Expr::var(payload.as_str()), span, label)
                            .with_user_annotation(width.clone());
                        let proj = ctx.tag_machinery(Expr::proj_index(i), span, label);
                        ctx.tag_machinery(Expr::apply(read, proj), span, label)
                    })
                    .collect()
            }
        };
        for ((element, component), value) in elements.into_iter().zip(components).zip(values) {
            match element {
                AssignmentBindings::Tuple(inner) => inner.split(value, span, ctx, minted, leaves),
                leaf => {
                    let binder = AssignedBinder {
                        name: component.clone(),
                        span: None,
                        transparency,
                    };
                    minted.push((binder, value));
                    let read = ctx.tag_machinery(Expr::var(component.as_str()), span, label);
                    leaves.push((leaf, read));
                }
            }
        }
    }
}

/// The pattern that binds nothing, `_` (`docs/chl-spec.md`, "4.3.1 Destructuring patterns").
pub(super) const WILDCARD: &str = "_";

/// Refuse a tuple pattern that binds one name in two components: it would say two values are
/// one name. A constructor pattern refuses its own repeats
/// (`nominal::check_constructor_assignment`).
fn refuse_a_name_bound_twice(target: &Spanned<AssignTarget>) -> Result<(), LoweringError> {
    fn binders<'a>(target: &'a Spanned<AssignTarget>, out: &mut Vec<(&'a str, Span)>) {
        match &target.node {
            AssignTarget::Name(n) if n.as_str() != WILDCARD => out.push((n.as_str(), target.span)),
            AssignTarget::Tuple(elts) => elts.iter().for_each(|e| binders(e, out)),
            AssignTarget::Constructor(pattern) => out.extend(
                pattern
                    .binders
                    .iter()
                    .flatten()
                    .filter_map(|b| b.node.as_ref().map(|n| (n.as_str(), b.span))),
            ),
            _ => {}
        }
    }
    let mut spelled = Vec::new();
    binders(target, &mut spelled);
    let mut seen: HashMap<&str, Span> = HashMap::new();
    for (name, at) in spelled {
        if let Some(first) = seen.insert(name, at) {
            return Err(LoweringError::unsupported(
                at,
                format!("`{name}` is bound twice in this pattern; a pattern binds each name once"),
            )
            .with_related(first, "first bound here"));
        }
    }
    Ok(())
}

impl AssignmentBindings {
    /// The bindings `target` means, an assignment of `transparency` at `span`.
    pub(super) fn of(
        target: &Spanned<AssignTarget>,
        transparency: chl_parser::ast::BindingTransparency,
        span: Span,
        ctx: &mut LoweringContext,
    ) -> Result<Self, LoweringError> {
        Ok(match &target.node {
            // `_` binds the value to a name no program spells, so the value is still
            // computed, and a call writing through a `Mut` parameter still writes.
            AssignTarget::Name(n) if n.as_str() == WILDCARD => AssignmentBindings::Name {
                name: ctx.fresh_ignored_payload(),
                span: None,
                transparency: binding_transparency(transparency),
            },
            AssignTarget::Constructor(pattern) => AssignmentBindings::Constructor(Box::new(
                nominal::check_constructor_assignment(pattern, span, ctx)?,
            )),
            AssignTarget::Tuple(elts) => {
                refuse_a_name_bound_twice(target)?;
                let elements = elts
                    .iter()
                    .map(|e| AssignmentBindings::of(e, transparency, span, ctx))
                    .collect::<Result<Vec<_>, _>>()?;
                AssignmentBindings::Tuple(TupleAssignment {
                    payload: ctx.fresh_tuple_payload(),
                    components: elements.iter().map(|_| ctx.fresh_tuple_payload()).collect(),
                    elements,
                    transparency: binding_transparency(transparency),
                })
            }
            _ => AssignmentBindings::Name {
                name: extract_name_target(target, "assignment")?,
                span: Some(target.span),
                transparency: binding_transparency(transparency),
            },
        })
    }

    /// The names the assignment binds, in binding order ([`ConstructorAssignment::names`]).
    ///
    /// [`ConstructorAssignment::names`]: nominal::ConstructorAssignment::names
    pub(super) fn names(&self) -> Vec<String> {
        match self {
            AssignmentBindings::Name { name, .. } => vec![name.clone()],
            AssignmentBindings::Constructor(a) => a.names(),
            AssignmentBindings::Tuple(t) => std::iter::once(t.payload.clone())
                .chain(t.components.iter().cloned())
                .chain(t.elements.iter().flat_map(AssignmentBindings::names))
                .collect(),
        }
    }

    /// The bindings the assignment means once its value is lowered, in order, each a
    /// binder and its value. A constructor pattern's are transparent.
    pub(super) fn bindings(
        self,
        value: Expr,
        span: Span,
        ctx: &mut LoweringContext,
    ) -> Vec<(AssignedBinder, Expr)> {
        match self {
            AssignmentBindings::Name {
                name,
                span,
                transparency,
            } => vec![(
                AssignedBinder {
                    name,
                    span,
                    transparency,
                },
                value,
            )],
            AssignmentBindings::Constructor(a) => a
                .bindings(value, span, ctx)
                .into_iter()
                .map(|(name, span, value)| {
                    (
                        AssignedBinder {
                            name,
                            span,
                            transparency: BindingTransparency::Transparent,
                        },
                        value,
                    )
                })
                .collect(),
            AssignmentBindings::Tuple(t) => t.bindings(value, span, ctx),
        }
    }

    /// `body` under the assignment's bindings, each a shadowing `let`.
    pub(super) fn wrap(
        self,
        value: Expr,
        body: Expr,
        span: Span,
        ctx: &mut LoweringContext,
    ) -> Expr {
        let bindings = self.bindings(value, span, ctx);
        bindings
            .into_iter()
            .rev()
            .fold(body, |acc, (binder, value)| {
                let occurrence = binder.occurrence(ctx);
                ctx.tag_image(
                    Expr::let_bind_with(binder.name, occurrence, value, acc, binder.transparency),
                    span,
                )
            })
    }
}

/// One name an assignment binds: its spelling, where the target writes it, and its
/// transparency. A constructor pattern of several parameters binds its payload under a
/// minted name, which the source writes nowhere.
pub(super) struct AssignedBinder {
    pub(super) name: String,
    pub(super) span: Option<Span>,
    pub(super) transparency: BindingTransparency,
}

impl AssignedBinder {
    /// The binding occurrence: recorded at the name, or minted for lowering's own name.
    pub(super) fn occurrence(&self, ctx: &mut LoweringContext) -> Occurrence {
        match self.span {
            Some(span) => ctx.occurrence_at(span),
            None => Occurrence::mint(),
        }
    }
}

pub(super) fn extract_name_target(
    target: &Spanned<AssignTarget>,
    context: &str,
) -> Result<String, LoweringError> {
    match &target.node {
        // `Caps` means type, so a capitalized binder names no value. `X = T`
        // declares a type alias and every other statement form wants a value
        // binder, which is why this is the one message the case rule needs.
        AssignTarget::Name(id) if is_type_name(id.as_str()) => Err(LoweringError::unsupported(
            target.span,
            format!(
                "{context}: `{id}` is capitalized, so it names a type, not a value \
                 (a capitalized name is bound only by the type alias `{id} = T`)"
            ),
        )),
        AssignTarget::Name(id) => Ok(id.as_str().to_string()),
        AssignTarget::Tuple(_) => Err(LoweringError::unsupported(
            target.span,
            format!("{context}: only simple name targets are supported"),
        )),
        // A projected target names a place, not a binder. Only mutable assignment
        // and compound assignment accept it.
        AssignTarget::Projected(_) => Err(LoweringError::unsupported(
            target.span,
            format!(
                "{context}: a projected target writes a place, not a binding; write the place \
                 as the target of a `:=` statement"
            ),
        )),
        // Another module's public mutable variable is written only where a block's statements
        // and a function body's are lowered, which resolve it (`mut_target_name`).
        AssignTarget::Qualified(_) => Err(LoweringError::unsupported(
            target.span,
            format!(
                "{context}: another module's mutable variable is written in a `with begin():` \
                 block, or in a function a block calls"
            ),
        )),
        AssignTarget::Constructor(_) => Err(LoweringError::unsupported(
            target.span,
            format!(
                "{context}: a constructor pattern takes a value apart only in a plain `=` \
                 assignment, a `for` binder or a `match` arm"
            ),
        )),
    }
}

/// The variable a `:=` or a compound assignment writes: [`extract_name_target`]'s name, or
/// another module's public mutable variable, `inv::stock`, spelled as a reference to it lowers
/// (`docs/chl-spec.md`, "9.9 Running"). A qualified target is always a write.
pub(super) fn mut_target_name(
    target: &Spanned<AssignTarget>,
    context: &str,
    ctx: &LoweringContext,
) -> Result<String, LoweringError> {
    match &target.node {
        AssignTarget::Qualified(q) => Ok(match ctx.member(q, target.span)? {
            Some(member) => member.name.to_string(),
            None => q.name.node.to_string(),
        }),
        _ => extract_name_target(target, context),
    }
}

/// The local root of a write target, whether whole or projected.
///
/// Distinct from [`name_target_as_name`]: a projected target writes the root but
/// binds no name.
pub(super) fn write_target_name(target: &Spanned<AssignTarget>) -> Option<&str> {
    match &target.node {
        AssignTarget::Name(id) => Some(id.as_str()),
        AssignTarget::Projected(path) => path.node.place_root_name(),
        AssignTarget::Tuple(_) | AssignTarget::Constructor(_) | AssignTarget::Qualified(_) => None,
    }
}

/// A projected write never introduces a variable.
pub(super) fn lower_projected_write(
    path: &Spanned<ChlExpr>,
    annotation: Option<&TypeAnnotation>,
    value: &Spanned<ChlExpr>,
    preceding: &[Spanned<ChlStmt>],
    outer_bindings: &HashSet<String>,
    span: Span,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    if annotation.is_some() {
        return Err(LoweringError::unsupported(
            span,
            "a projected write takes no annotation: the type belongs on the place's introduction",
        ));
    }
    let place = lower_write_place(path, chl_parser::ast::WriteForm::Assign, ctx)?;
    let val = lower_assigned_value(value, preceding, outer_bindings, ctx)?;
    Ok(ctx.tag_image(Expr::mut_write_place(place, val), span))
}

/// Infallible variant of [`extract_name_target`]: returns the name when
/// `target` is an [`AssignTarget::Name`], or [`None`] for tuple-destructuring
/// patterns.  Used by predicates that want to detect a "simple assignment
/// to a particular name" without producing an error message.
pub(super) fn name_target_as_name(target: &Spanned<AssignTarget>) -> Option<&str> {
    if let AssignTarget::Name(id) = &target.node {
        Some(id.as_str())
    } else {
        None
    }
}

/// Rejection for `x: Mut(V) = init`, a `Mut` annotation with
/// the *immutable* `=` operator.
///
/// Contradictory wherever it is written: `=` is a plain immutable binding, and every
/// mutable variable is introduced solely with `:=`. The message points at `:=` rather than
/// at the context, because the context does not change the answer — a loop body may
/// introduce a mutable variable, and this spelling is wrong there too.
pub(super) fn mut_decl_with_assign_error(span: Span, name: &str) -> LoweringError {
    LoweringError::unsupported(
        span,
        format!(
            "`{name}: Mut(…) = …` introduces a mutable with the immutable `=` operator; \
             use `:=` instead (e.g. `{name}: Mut(V) := init`, or a bare `{name} := init` to infer the value type)"
        ),
    )
}

/// Resolve the content type, domain and storage kind of a mutable declaration.
pub(super) fn check_mut_decl_annotation(
    name: &str,
    ann: &TypeAnnotation,
    span: Span,
    ctx: &mut LoweringContext,
) -> Result<(Type, Type, crate::ccl::StorageKind), LoweringError> {
    use crate::ccl::StorageKind;
    if let Some(value) = cell_annotation_value(&ann.ty, ctx) {
        let (value, domain) = value?;
        if ann.mode != AnnotationMode::Exact {
            return Err(LoweringError::unsupported(
                span,
                format!(
                    "a Cell declaration has an exact type; write `{name}: Cell({value}) := init`"
                ),
            ));
        }
        return Ok((value, domain, StorageKind::Cell));
    }
    let content = mut_annotation_value(&ann.ty, ctx).transpose()?;
    let (value, is_mut) = match content {
        Some(value) if ann.mode == AnnotationMode::Exact => {
            return Ok((value, Type::Hole, StorageKind::Induction));
        }
        Some(value) => (value, true),
        None => (lower_type_expr(&ann.ty, ctx)?, false),
    };
    let op = match ann.mode {
        AnnotationMode::Exact => ":",
        AnnotationMode::Bounded => "<:",
    };
    let written = if is_mut {
        format!("Mut({value})")
    } else {
        value.to_string()
    };
    Err(LoweringError::unsupported(
        span,
        format!(
            "`{name} {op} {written} := …` is not a valid mutable-variable annotation: a \
             `:=` binder's type is `Mut(V)`, and `Mut` is invariant in `V`, so the \
             annotation names the whole variable and is always exact. Write \
             `{name}: Mut({value}) := init`, or drop the annotation to infer the value type \
             (`{name} := init`)"
        ),
    ))
}

/// Lower the content type of a `Mut(V)` annotation.
pub(super) fn mut_annotation_value(
    annotation: &Spanned<ChlExpr>,
    ctx: &mut LoweringContext,
) -> Option<Result<Type, LoweringError>> {
    if !is_mut_type(annotation) {
        return None;
    }
    let ChlExpr::Call { args, .. } = &annotation.node else {
        unreachable!("`is_mut_type` matched a call")
    };
    Some(match args.as_slice() {
        [value] => place_value_type(value, ctx),
        _ => Err(LoweringError::unsupported(
            annotation.span,
            if matches!(args.as_slice(), [_, domain]
                if matches!(&domain.node, ChlExpr::Name(name) if name.as_str() == "Txn"))
            {
                "a run-owned variable is declared `x: Cell(V) := init`, not `Mut(V, Txn)`"
            } else {
                "`Mut` takes one type argument: `Mut(V)`"
            },
        )),
    })
}

/// Lower the content and commit domain of a cell declaration.
fn cell_annotation_value(
    annotation: &Spanned<ChlExpr>,
    ctx: &mut LoweringContext,
) -> Option<Result<(Type, Type), LoweringError>> {
    if !is_cell_type(annotation) {
        return None;
    }
    let ChlExpr::Call { args, .. } = &annotation.node else {
        unreachable!()
    };
    Some((|| match args.as_slice() {
        [value] => Ok((
            place_value_type(value, ctx)?,
            Type::txn(ctx.default_realm(annotation.span)?),
        )),
        [value, realm] => Ok((
            place_value_type(value, ctx)?,
            Type::txn(lower_realm(realm, ctx)?),
        )),
        _ => Err(LoweringError::unsupported(
            annotation.span,
            "`Cell` takes a content type and an optional realm: `Cell(V)` or `Cell(V, R)`",
        )),
    })())
}

pub(super) fn is_cell_type(ty: &Spanned<ChlExpr>) -> bool {
    matches!(&ty.node, ChlExpr::Call { func, .. }
        if matches!(&func.node, ChlExpr::Name(head) if head.as_str() == "Cell"))
}

/// Reject a cell declared in a nested statement block: a cell belongs to the run, so it is
/// declared at a module's top level. Every lowerer of a nested block calls this at its entry
/// ([`lower_stmts_inner`] and the loop-body and transaction-block lowerers), before it can
/// mistake the annotated introduction for a local binding or a write, so no lowerer of a
/// statement repeats the check.
pub(super) fn refuse_nested_cells(stmts: &[Spanned<ChlStmt>]) -> Result<(), LoweringError> {
    for stmt in stmts {
        if let ChlStmt::MutAssign {
            annotation: Some(annotation),
            ..
        } = &stmt.node
            && is_cell_type(&annotation.ty)
        {
            return Err(LoweringError::unsupported(
                stmt.span,
                "a Cell belongs to the run and must be declared at a module's top level",
            ));
        }
    }
    Ok(())
}

/// Register cell names before lowering uses of their places.
pub(super) fn pre_register_cell_decls(stmts: &[Spanned<ChlStmt>], ctx: &mut LoweringContext) {
    for stmt in stmts {
        match &stmt.node {
            // A statement the parser could not read may have declared a root
            // cell among the names it binds.
            ChlStmt::Error {
                binds,
                modules,
                unknown_module,
                ..
            } => {
                ctx.unreadable.extend(binds.iter().map(ToString::to_string));
                ctx.unreadable
                    .extend(modules.iter().map(ToString::to_string));
                ctx.unreadable_module |= unknown_module;
            }
            ChlStmt::AnnAssign {
                target, annotation, ..
            }
            | ChlStmt::MutAssign {
                target,
                annotation: Some(annotation),
                ..
            }
            | ChlStmt::Declare {
                target, annotation, ..
            } if matches!(annotation.ty.node, ChlExpr::Error) => {
                if let AssignTarget::Name(name) = &target.node {
                    ctx.unreadable.insert(name.to_string());
                }
            }
            ChlStmt::MutAssign {
                target,
                annotation: Some(annotation),
                ..
            } => {
                let AssignTarget::Name(id) = &target.node else {
                    continue;
                };
                if is_cell_type(&annotation.ty) {
                    ctx.register_cell(id.as_str());
                }
            }
            _ => {}
        }
    }
}

/// Whether a binder annotation is the `Mut(…)` form of a borrowed parameter.
///
/// Reads the annotation's *type* only. This runs during pre-registration, before
/// the mode is validated, so a bounded `Mut(…)` still answers `true` here and is
/// rejected where the parameter is lowered
/// (`lower::functions::mut_parameter_type`) — registering it either way is
/// harmless, since the rejection is what the program sees.
pub(super) fn is_mut_annotation(annotation: &TypeAnnotation) -> bool {
    is_mut_type(&annotation.ty)
}

/// Whether `ty` is a `Mut(…)` type. `Mut(…)` is type application, a call with a bare-name head
/// (application is parenthesised at both levels; see `lower_type_annotation`), and no alias
/// can name it.
fn is_mut_type(ty: &Spanned<ChlExpr>) -> bool {
    matches!(&ty.node, ChlExpr::Call { func, .. }
        if matches!(&func.node, ChlExpr::Name(head) if head.as_str() == "Mut"))
}

/// Lower a binder's type annotation, applying its [`AnnotationMode`].
///
/// `x: T` lowers to `T`; `x <: T` lowers to [`Type::BoundedHole`], the marker
/// `normalize_annotation` turns into an inference variable bounded above by `T`.
/// The mode is a property of the *binder*, not of a type: `<:` is grammatical only
/// where a binder is introduced, so nested positions inside `T` are always exact
/// and [`lower_type_expr`] needs no mode parameter. (Design:
/// `src/ccl/design/type-inference.md`, "Annotation kinds: exact and bounded".)
pub(super) fn lower_type_annotation(
    annotation: &TypeAnnotation,
    ctx: &mut LoweringContext,
) -> Result<Type, LoweringError> {
    Ok(match annotation.mode {
        AnnotationMode::Exact => lower_type_expr(&annotation.ty, ctx)?,
        AnnotationMode::Bounded => {
            Type::BoundedHole(Box::new(lower_type_bound(&annotation.ty, ctx)?))
        }
    })
}

/// Lower `bound`, the type written after `<:` on a value parameter or a binding: an ordinary
/// type, or one with an open tuple `{A, ..}` at a position that stays on the right of the
/// bound's check, a tuple or record component or a function's result (`docs/chl-spec.md`,
/// "Tuple width").
pub(super) fn lower_type_bound(
    bound: &Spanned<ChlExpr>,
    ctx: &mut LoweringContext,
) -> Result<Type, LoweringError> {
    ctx.open_tuples = OpenTuples::Bound;
    lower_type_expr(bound, ctx)
}

/// Lower `bound`, a type parameter's bound: an ordinary type, or an open tuple `{A, ..}` as
/// the whole bound (`docs/chl-spec.md`, "Tuple width").
pub(super) fn lower_type_parameter_bound(
    bound: &Spanned<ChlExpr>,
    ctx: &mut LoweringContext,
) -> Result<Type, LoweringError> {
    ctx.open_tuples = OpenTuples::TypeParameterBound;
    lower_type_expr(bound, ctx)
}

/// `out: Feed(V)` declared at `span`: the name, the channel bound to it, and the type the
/// binding is annotated with.
///
/// A feed is the one binding a declaration introduces with no value: the statements that
/// feed it, or its `<<=`, give it one. Any other annotation without a value is refused, and
/// a `Mut` one points at the seed a mutable variable is introduced with.
pub(super) fn feed_declaration(
    target: &Spanned<AssignTarget>,
    annotation: &TypeAnnotation,
    span: Span,
    ctx: &mut LoweringContext,
) -> Result<(String, Occurrence, Expr, Annotation), LoweringError> {
    let name = extract_name_target(target, "declaration")?;
    match feed_annotation_type(annotation, &name, target.span, ctx) {
        // The channel images the annotation, the declaration's counterpart of an
        // assignment's right-hand side, and the `let` the whole statement.
        Some(ty) => {
            let channel = ctx.tag_image(Expr::new(TypedExprNode::Defer), annotation.ty.span);
            let annotation = Annotation::new(ty?, ctx.occurrence_at(annotation.ty.span));
            Ok((name, ctx.occurrence_at(target.span), channel, annotation))
        }
        None if is_cell_type(&annotation.ty) => Err(LoweringError::unsupported(
            span,
            format!("`{name}` is a Cell and needs its initial value: `{name}: Cell(V) := init`"),
        )),
        None if mut_annotation_value(&annotation.ty, ctx).is_some() => {
            Err(LoweringError::unsupported(
                span,
                format!(
                    "`{name}` is declared with no value, and a mutable variable is introduced \
                     with its first value: `{name}: Mut(…) := e`"
                ),
            ))
        }
        None => Err(LoweringError::unsupported(
            span,
            format!(
                "`{name}` is declared with no value, which only a feed is: declare it \
                 `{name}: Feed(T)`, or give the binding its value, `{name}: T = e`"
            ),
        )),
    }
}

/// Lower a `let` binder's annotation. An exact annotation may be a polymorphic
/// type, and then the right-hand side must be one that can be polymorphic: a
/// lambda, or a name, which inference refuses if it names a monomorphic binding
/// (`docs/chl-spec.md`, "Polymorphic type annotations"). A bounded
/// polymorphic annotation, whose meaning the spec leaves open, is refused here. A place type,
/// written or reached through an alias, is refused: an ordinary binding holds a value
/// (`docs/chl-spec.md`, "Places and values").
pub(super) fn lower_let_annotation(
    name: &str,
    annotation: &TypeAnnotation,
    value: &Spanned<ChlExpr>,
    ctx: &mut LoweringContext,
) -> Result<Type, LoweringError> {
    let ty = lower_let_annotation_type(annotation, value, ctx)?;
    let stated = match &ty {
        Type::BoundedHole(bound) => bound,
        ty => ty,
    };
    if stated.is_place() {
        return Err(LoweringError::unsupported(
            annotation.ty.span,
            format!(
                "`{name}` cannot hold a `Mut` or `Feed` place: an ordinary binding holds a \
                 value. Declare a feed with `{name}: Feed(T)` or a mutable variable with \
                 `{name} := e`, and bind a place's value with `{name} = x`"
            ),
        ));
    }
    Ok(ty)
}

fn lower_let_annotation_type(
    annotation: &TypeAnnotation,
    value: &Spanned<ChlExpr>,
    ctx: &mut LoweringContext,
) -> Result<Type, LoweringError> {
    ctx.open_tuples = match annotation.mode {
        AnnotationMode::Bounded => OpenTuples::Bound,
        AnnotationMode::Exact => OpenTuples::Refused,
    };
    let ty = lower_type_expr_or_poly(&annotation.ty, ctx)?;
    if annotation.mode == AnnotationMode::Bounded {
        if matches!(ty, Type::Poly(_)) {
            return Err(LoweringError::unsupported(
                annotation.ty.span,
                "a bounded polymorphic annotation `g <: forall (T) V` is not supported; an \
                 exact one, `g: forall (T) V = …`, is",
            ));
        }
        return Ok(Type::BoundedHole(Box::new(ty)));
    }
    if matches!(ty, Type::Poly(_))
        && !matches!(value.node, ChlExpr::Lambda { .. } | ChlExpr::Name(_))
    {
        return Err(LoweringError::unsupported(
            value.span,
            "a binding annotated with a polymorphic type must be polymorphic: its \
             right-hand side is a lambda or a name of a polymorphic binding, and a call or \
             a collection is monomorphic",
        ));
    }
    Ok(ty)
}

/// Declare `type_params` in the current alias scope, in order, each as an alias of
/// a declared [`Type::Param`], which inference replaces with the parameter it mints
/// when it opens the `Poly`, and each kind lowered with the parameters before it in
/// scope. Each is also pushed onto [`LoweringContext::type_params_in_scope`]. Return
/// them as a `Poly`'s parameter list. The caller owns both scopes and restores them.
#[expect(
    clippy::mutable_key_type,
    reason = "a `Capability` reaches a `Type` only through its requirement's trait declaration, \
              and a trait hashes and orders by its module path and name"
)]
pub(super) fn declare_type_params(
    type_params: &[TypeParam],
    ctx: &mut LoweringContext,
) -> Result<Vec<crate::ccl::ty::PolyParam>, LoweringError> {
    let mut declared: Vec<crate::ccl::ty::PolyParam> = Vec::new();
    for (i, tp) in type_params.iter().enumerate() {
        let name = tp.name.as_str();
        if let Some(what) = reserved_name(name) {
            return Err(LoweringError::unsupported(
                tp.name_span,
                format!("`{name}` is a built-in {what} and cannot name a type parameter"),
            ));
        }
        if declared.iter().any(|p| p.param.spelling == name) {
            return Err(LoweringError::unsupported(
                tp.name_span,
                format!("type parameter `{name}` is declared twice"),
            ));
        }
        // A family parameter is written applied, `V(k)`, and names no type alone
        // (`docs/chl-spec.md`, "Family parameters").
        // A bound covering all its values is recorded in the kind. A bound
        // on a subdomain keeps the quantifiers of its requirement.
        if let Some(family) = nominal::family_kind(tp)? {
            let domains = family
                .indices
                .into_iter()
                .map(|d| lower_type_expr(d, ctx))
                .collect::<Result<Vec<_>, _>>()?;
            let declaration = if let Some(of_causes) = family.of_causes {
                let declaration =
                    crate::ccl::capabilities::ClauseParam::family(name, of_causes, domains.clone());
                ctx.clause_params.insert(declaration.param.id, of_causes);
                declaration
            } else {
                crate::ccl::ty::PolyParam {
                    param: crate::ccl::ty::TypeParam::declared_family(name, domains.len()),
                    kind: crate::ccl::ty::TypeKind::family(domains.clone(), None),
                    bound_at: None,
                    lower: Vec::new(),
                    upper: Vec::new(),
                }
            };
            ctx.family_params.push(FamilyParameter {
                param: Rc::clone(&declaration.param),
                domains,
                nominal: false,
            });
            ctx.type_params_in_scope.push(name.to_string());
            declared.push(declaration);
            continue;
        }
        let mut kind = lower_kind(tp, &type_params[i..], ctx)?;
        let clause_bound = match &kind {
            crate::ccl::ty::TypeKind::SubtypesOf(bound) => match &**bound {
                Type::Nominal(decl, _) if *decl == crate::ccl::nominal::effect() => Some(true),
                Type::Nominal(decl, _) if *decl == crate::ccl::nominal::context() => Some(false),
                Type::Param(parameter) => ctx.clause_params.get(&parameter.id).copied(),
                _ => None,
            },
            _ => None,
        };
        let except = match (clause_bound, tp.except.first()) {
            (_, None) => Default::default(),
            (Some(of_causes), Some(_)) => clauses::bound_except(&tp.except, of_causes, ctx)?,
            (None, Some(first)) => {
                return Err(LoweringError::unsupported(
                    first.span,
                    "`except` takes capabilities out of a bound of `Effect` or `Context`",
                ));
            }
        };
        let bound_at = tp.annotation.as_ref().map(|a| match a {
            KindAnnotation::Kind(k) | KindAnnotation::Bound(k) => k.span,
        });
        let mut upper = Vec::new();
        if let Some(of_causes) = clause_bound
            && let crate::ccl::ty::TypeKind::SubtypesOf(bound) = &kind
            && matches!(&**bound, Type::Param(_))
        {
            let lattice = if of_causes {
                crate::ccl::nominal::effect()
            } else {
                crate::ccl::nominal::context()
            };
            upper.push(((**bound).clone(), bound_at));
            kind = crate::ccl::ty::TypeKind::SubtypesOf(Box::new(Type::Nominal(lattice, vec![])));
        }
        let param = crate::ccl::ty::TypeParam::declared_except(name, except, bound_at);
        if let Some(of_causes) = clause_bound {
            ctx.clause_params.insert(param.id, of_causes);
        }
        ctx.declare_type_throughout(
            name,
            Some(tp.name_span),
            AliasType::Type(Type::Param(Rc::clone(&param))),
        );
        ctx.type_params_in_scope.push(name.to_string());
        declared.push(crate::ccl::ty::PolyParam {
            param,
            kind,
            bound_at,
            lower: Vec::new(),
            upper,
        });
    }
    Ok(declared)
}

/// Lower the kind of type parameter `tp`, the first of `unopened`: `Type` when it has no
/// annotation, and `SubtypesOf(𝐵)` for a bound `<: 𝐵` or a kind `: SubtypesOf(𝐵)`
/// (`docs/chl-spec.md`, "Kinds and bounds"). Every other kind is refused.
pub(super) fn lower_kind(
    tp: &TypeParam,
    unopened: &[TypeParam],
    ctx: &mut LoweringContext,
) -> Result<crate::ccl::ty::TypeKind, LoweringError> {
    use crate::ccl::ty::TypeKind;
    let bound = match &tp.annotation {
        None => return Ok(TypeKind::Type),
        Some(KindAnnotation::Bound(bound)) => bound,
        Some(KindAnnotation::Kind(kind)) => match &kind.node {
            ChlExpr::Name(n) if n == "Type" => return Ok(TypeKind::Type),
            ChlExpr::Call { func, args } if matches!(&func.node, ChlExpr::Name(n) if n == "SubtypesOf") =>
            {
                let [bound] = args.as_slice() else {
                    return Err(LoweringError::unsupported(
                        kind.span,
                        format!(
                            "`SubtypesOf` takes one type, but it is given {}",
                            args.len()
                        ),
                    ));
                };
                bound
            }
            _ => {
                return Err(LoweringError::unsupported(
                    kind.span,
                    format!(
                        "the kind of `{0}` is `Type`, `SubtypesOf(U)`, also written \
                         `{0} <: U`, or a family's `K => Type`; no other kind is supported",
                        tp.name
                    ),
                ));
            }
        },
    };
    // `Effect` and `Context` bound a parameter standing for a clause, and are no type a
    // value has, so a bound is the one place they are written.
    if let ChlExpr::Name(n) = &bound.node
        && let Some(decl) = clause_bound(n)
    {
        return Ok(TypeKind::SubtypesOf(Box::new(Type::Nominal(
            decl,
            Vec::new(),
        ))));
    }
    Ok(TypeKind::SubtypesOf(Box::new(lower_bound(
        bound, &tp.name, unopened, ctx,
    )?)))
}

/// Whether `e` is written as a kind: `Type`, `SubtypesOf(U)`, or a kind arrow to a kind,
/// `K => Type` (`docs/chl-spec.md`, "Kinds and bounds").
pub(super) fn is_kind(e: &ChlExpr) -> bool {
    match e {
        ChlExpr::Name(n) => n == "Type",
        ChlExpr::Call { func, .. } => matches!(&func.node, ChlExpr::Name(n) if n == "SubtypesOf"),
        ChlExpr::FunctionType { codomain, .. } => is_kind(&codomain.node),
        _ => false,
    }
}

/// `ty`, a function type `T => U`, stating the clauses written after it. A function value's
/// trait requirements are resolved where it is made, so the `requires` clause names only
/// context. `params` names the parameters as the clauses spell them: a key naming one closes
/// to its reference, whatever name the type's own binder keeps.
fn with_written_clauses(
    mut ty: Type,
    params: &crate::ccl::FunBinder,
    requires: &Clause<Requirement>,
    causes: &Clause<TraitType>,
    at: Span,
    ctx: &mut LoweringContext,
) -> Result<Type, LoweringError> {
    if let Some(item) = requires
        .items
        .iter()
        .find(|r| !clauses::is_context_item(r, ctx))
    {
        return Err(LoweringError::unsupported(
            item.span,
            "a function type's `requires` clause names only `Transaction`, `ObserveWorld`, \
             `ReadCell(x)`, `Read(x)`, the tops `Context`, `ReadCell(*)` and `Read(*)`, \
             clause variables bounded by `Context` and `_`: \
             a function value's trait requirements are resolved where it is made, and a \
             polymorphic type `forall (…)` states its own",
        ));
    }
    let written = clauses::lower_clauses(requires, causes, clauses::Site::Type, at, ctx)?
        .expect("a function type's clauses are always stated");
    let Type::Fun {
        binder,
        capabilities,
        ..
    } = &mut ty
    else {
        unreachable!("clauses annotate a function")
    };
    *capabilities =
        crate::ccl::capabilities::Capabilities::from_clause(written).close_written_keys(params);
    // The result may ignore every argument while a clause still indexes
    // a context or effect family by one of them.
    if capabilities.has_argument_key() && binder.names().next().is_none() {
        *binder = params.map_names(Name::fresh_like);
    }
    Ok(ty)
}

/// An inferred collection domain can be the witness of a boxed collection.
fn collection_kind_for_domain(domain: &Type) -> crate::ccl::FunKind {
    if matches!(domain, Type::Hole) {
        crate::ccl::FunKind::data_hole()
    } else {
        crate::ccl::FunKind::Data(None)
    }
}

/// Refuses a clause on a data-function type `D |=> V`, a collection, which requires and causes
/// nothing.
fn refuse_collection_clauses(
    requires: &Clause<Requirement>,
    causes: &Clause<TraitType>,
) -> Result<(), LoweringError> {
    match requires
        .items
        .first()
        .map(|r| r.span)
        .or_else(|| causes.items.first().map(|c| c.span))
    {
        Some(span) => Err(LoweringError::unsupported(
            span,
            "a data-function type `D |=> V` is a collection, which requires and causes \
             nothing, so it states no `requires` or `causes` clause",
        )),
        None => Ok(()),
    }
}

/// The declaration `Effect` or `Context` names, which bound a type parameter standing for a
/// `causes` or a `requires` clause.
fn clause_bound(name: &str) -> Option<Rc<NominalDecl>> {
    match name {
        crate::ccl::nominal::EFFECT => Some(crate::ccl::nominal::effect()),
        crate::ccl::nominal::CONTEXT => Some(crate::ccl::nominal::context()),
        _ => None,
    }
}
/// Lower the bound of type parameter `name`, refusing one that names `name` itself or a
/// parameter declared after it (`docs/chl-spec.md`, "Kinds and bounds").
///
/// `unopened` is `name`'s parameter and the ones after it. Each is declared for the
/// bound as a placeholder, so a bound naming one lowers to a type mentioning the
/// placeholder, refused by name rather than as an unknown type.
fn lower_bound(
    bound: &Spanned<ChlExpr>,
    name: &str,
    unopened: &[TypeParam],
    ctx: &mut LoweringContext,
) -> Result<Type, LoweringError> {
    let snapshot = ctx.snapshot_type_aliases();
    let placeholders: Vec<(crate::ccl::ty::TypeParamId, &str)> = unopened
        .iter()
        .map(|tp| {
            let p = crate::ccl::ty::TypeParam::declared(tp.name.as_str());
            ctx.declare_type_throughout(
                tp.name.as_str(),
                Some(tp.name_span),
                AliasType::Type(Type::Param(Rc::clone(&p))),
            );
            (p.id, tp.name.as_str())
        })
        .collect();
    let lowered = lower_type_parameter_bound(bound, ctx);
    ctx.restore_type_aliases(snapshot);
    let lowered = lowered?;
    fn named(ty: &Type, ids: &[(crate::ccl::ty::TypeParamId, &str)]) -> Option<usize> {
        if let Type::Param(p) = ty
            && let Some(i) = ids.iter().position(|(id, _)| *id == p.id)
        {
            return Some(i);
        }
        let mut found = None;
        ty.walk_children(|c| found = found.or_else(|| named(c, ids)));
        found
    }
    match named(&lowered, &placeholders) {
        None => Ok(lowered),
        Some(0) => Err(LoweringError::unsupported(
            bound.span,
            format!(
                "the bound of `{name}` names `{name}` itself, which would make it a recursive \
                 type, and a recursive type cannot be written"
            ),
        )),
        Some(i) => Err(LoweringError::unsupported(
            bound.span,
            format!(
                "the bound of `{name}` names `{}`, which is declared after it; a bound names \
                 only the type parameters before it",
                placeholders[i].1
            ),
        )),
    }
}

/// A requirement a `requires` clause names, `a: Area(S)`: the name, and the requirement at
/// the types the clause writes, which `a::f` reads (`docs/chl-spec.md`, "Summoning an
/// instance").
pub(crate) type NamedRequirement = (SmolStr, Rc<crate::ccl::ty::TraitRequirement>);

pub(super) fn lower_catch_bounds(
    requires: Vec<Spanned<Requirement>>,
    binder: &crate::ccl::FunBinder,
    ctx: &mut LoweringContext,
) -> Result<
    (
        Vec<Spanned<Requirement>>,
        crate::ccl::capabilities::CapabilityScheme,
    ),
    LoweringError,
> {
    use crate::ccl::capabilities::{CapabilityPremise, CapabilityScheme, Catch};
    let mut rest = Vec::new();
    let mut scheme = CapabilityScheme::default();
    for requirement in requires {
        if let Requirement::Subtype { sub, sup } = &requirement.node
            && let ChlExpr::Call { func, args } = &sup.node
            && matches!(&func.node, ChlExpr::Name(n) if n == "CatchableBy")
        {
            let (family, indices) = match &sub.node {
                ChlExpr::Call { func, args } => (&func.node, args.as_slice()),
                name => (name, &[][..]),
            };
            let parameter = match family {
                ChlExpr::Name(n) => ctx.clause_param(n, sub.span),
                _ => None,
            }
            .filter(|p| p.of_causes)
            .ok_or_else(|| {
                LoweringError::unsupported(
                    sub.span,
                    "`CatchableBy` bounds an effect parameter or an application of an effect family",
                )
            })?;
            if args.is_empty() {
                return Err(LoweringError::unsupported(
                    sup.span,
                    "`CatchableBy` takes one or more handler types",
                ));
            }
            let clauses = args
                .iter()
                .map(|ty| lower_type_expr(ty, ctx))
                .collect::<Result<Vec<_>, _>>()?;
            let catch = Rc::new(Catch::new(NodeId::PLACEHOLDER, clauses));
            let parameter = clauses::apply_clause_param(parameter, indices, sub.span, ctx)?;
            scheme
                .premises
                .push(CapabilityPremise::catchable_by(parameter, catch, binder));
        } else {
            rest.push(requirement);
        }
    }
    Ok((rest, scheme))
}

/// [`lower_named_requirements`] for a clause that names none of its requirements: an instance
/// function's restatement of its trait's.
pub(super) fn lower_requirements(
    requires: &[Spanned<Requirement>],
    ctx: &mut LoweringContext,
) -> Result<Vec<Rc<crate::ccl::ty::TraitRequirement>>, LoweringError> {
    if let Some(binder) = requires.iter().find_map(|r| match &r.node {
        Requirement::Trait { binder, .. } => binder.as_ref(),
        Requirement::Bound { instance, .. } => Some(instance),
        Requirement::OrderableIfRequiredBy { .. }
        | Requirement::Subtype { .. }
        | Requirement::Forall { .. } => None,
    }) {
        return Err(LoweringError::unsupported(
            binder.span,
            format!(
                "`{}` names a requirement's instance, which only the `requires` clause of a \
                 `def`, a `trait` or an `instance` does",
                binder.node
            ),
        ));
    }
    lower_named_requirements(requires, None, ctx).map(|(requires, _)| requires)
}

pub(super) fn lower_function_requirements(
    requires: &[Spanned<Requirement>],
    members: &mut Vec<crate::ccl::ty::PolyParam>,
    binder: &crate::ccl::FunBinder,
    annotations: &[(Name, &Spanned<ChlExpr>)],
    ctx: &mut LoweringContext,
) -> Result<LoweredRequirements, LoweringError> {
    use crate::ccl::{FunBinder, Ids, subst::close_at_binder};

    if binder.names().next().is_none() || requires.is_empty() {
        return lower_requirements_in(requires, Some(members), None, ctx);
    }
    let names = binder.names().map(|name| (name.base(), &Type::Hole));
    let mut lowered = ctx.with_type_binders(names, |ctx| {
        lower_requirements_in(requires, Some(members), Some((binder, annotations)), ctx)
    })?;
    for requirement in &mut lowered.traits {
        let shadowed = |name: &Name| requirement.binders.iter().any(|(bound, _)| bound == name);
        let outer = match binder {
            FunBinder::Whole(name) if shadowed(name) => FunBinder::None,
            FunBinder::Parameters(names) => FunBinder::Parameters(
                names
                    .iter()
                    .map(|name| name.clone().filter(|name| !shadowed(name)))
                    .collect(),
            ),
            binder => binder.clone(),
        };
        if !outer.names().any(|name| {
            requirement
                .types()
                .any(|ty| crate::ccl::ccl_utils::is_free_in_type(name, ty))
        }) {
            continue;
        }
        *requirement = Rc::new(
            requirement
                .map_types(|ty| close_at_binder(&mut Closed::default(), &outer, ty, Ids::Fresh)),
        );
    }
    Ok(lowered)
}

/// Lower a `requires` clause over the type parameters in scope, and the requirements it
/// names (`docs/chl-spec.md`, "Trait requirements").
///
/// Each requirement names a trait the table has, with that trait's operand count and
/// associated types. An `Equatable` over products is read componentwise, as `==` reads
/// two products, so it lowers to one requirement per component. After that every
/// operand is a type parameter or a base type, and one that no instance could accept,
/// alone or with the other operands' bases, is refused here, since no use could
/// satisfy it. A requirement on bases only states nothing about a parameter: it is
/// checked against the table and dropped. A named requirement is named as written, at
/// the types the clause writes, its associated types read as below.
///
/// A requirement states nothing of what its trait requires of every instance
/// (`docs/chl-spec.md`, "Declaring a trait").
///
/// `members` are the type parameters of the definition the clause belongs to, where it
/// belongs to one that binds parameters (a `def`, a `forall`, an instance's head, a trait
/// function's signature): the clause adds a member parameter for each associated type a
/// requirement names, and for each one its trait bounds ([`lower_requirement_item`]). Without
/// `members`, a clause reads no associated type.
pub(super) fn lower_named_requirements(
    requires: &[Spanned<Requirement>],
    members: Option<&mut Vec<crate::ccl::ty::PolyParam>>,
    ctx: &mut LoweringContext,
) -> Result<
    (
        Vec<Rc<crate::ccl::ty::TraitRequirement>>,
        Vec<NamedRequirement>,
    ),
    LoweringError,
> {
    let lowered = lower_requirements_in(requires, members, None, ctx)?;
    if let Some((span, _)) = lowered.ordering.first() {
        return Err(LoweringError::unsupported(
            *span,
            "an ordering requirement belongs to a function's context clause",
        ));
    }
    if let Some(subtype) = lowered.subtypes.first()
        && let Some(crate::ccl::infer_var::Origin::Written(at)) = subtype.origins.1
    {
        return Err(LoweringError::unsupported(
            at,
            "a restricted family bound needs a polymorphic function or annotation",
        ));
    }
    Ok((lowered.traits, lowered.named))
}

#[derive(Default)]
pub(super) struct LoweredRequirements {
    pub(super) traits: Vec<Rc<crate::ccl::ty::TraitRequirement>>,
    pub(super) named: Vec<NamedRequirement>,
    pub(super) ordering: Vec<(Span, crate::ccl::capabilities::Requirement)>,
    pub(super) subtypes: Vec<crate::ccl::ty::SubtypeRequirement>,
}

type CallBinders<'a> = (
    &'a crate::ccl::FunBinder,
    &'a [(Name, &'a Spanned<ChlExpr>)],
);

fn lower_requirements_in(
    requires: &[Spanned<Requirement>],
    mut members: Option<&mut Vec<crate::ccl::ty::PolyParam>>,
    arguments: Option<CallBinders<'_>>,
    ctx: &mut LoweringContext,
) -> Result<LoweredRequirements, LoweringError> {
    let mut out = LoweredRequirements::default();
    // A requirement the clause names is in scope in the items after it, so a bound or an
    // operand there may write its associated types, `a::Output`.
    let in_scope = ctx.named_requirements.len();
    let mut lowered = Ok(());
    for req in requires {
        lowered = lower_requirement_item(req, members.as_deref_mut(), &mut out, arguments, ctx);
        if lowered.is_err() {
            break;
        }
    }
    ctx.named_requirements.truncate(in_scope);
    lowered?;
    if let Some(members) = members {
        let mut used = HashSet::new();
        for param in members.iter() {
            for ty in param
                .kind
                .children()
                .iter()
                .chain(param.lower.iter().chain(&param.upper).map(|(ty, _)| ty))
            {
                collect_params(ty, &mut used);
            }
        }
        for requirement in &out.traits {
            for ty in requirement
                .args
                .iter()
                .chain(requirement.assoc.iter().map(|(_, ty)| ty))
            {
                collect_params(ty, &mut used);
            }
        }
        // A written member bound replaces its trait's default bound. Its bound-hole
        // parameters have no source spelling and disappear when that bound no longer uses them.
        members.retain(|p| !p.param.bound_hole || used.contains(&p.param.id));
        if ctx.instances_declared {
            check_bounds_satisfiable(&out.named, members, &ctx.instances)?;
        }
    }
    Ok(out)
}

/// Refuse a bound on an associated type that no instance's type meets, as a requirement no
/// instance accepts is refused: `r: Addable(T, Int), r::Output <: String`. Only a bound with
/// no type parameter in it is judged. The instance's associated type must be able to
/// meet the bound at the requested operands.
fn check_bounds_satisfiable(
    named: &[NamedRequirement],
    members: &[crate::ccl::ty::PolyParam],
    instances: &crate::ccl::infer::solver::traits::InstanceTable,
) -> Result<(), LoweringError> {
    for (binder, r) in named {
        if r.trait_.is_std(StdTrait::Join) {
            continue;
        }
        for (name, ty) in &r.assoc {
            let Type::Param(member) = ty else { continue };
            let Some(declared) = members.iter().find(|m| m.param.id == member.id) else {
                continue;
            };
            let Some(bound) = declared.bound() else {
                continue;
            };
            // The collection rule answers a type parameter with whatever collection it is.
            if !is_closed(bound) || (r.trait_.reads_collections() && !r.args.iter().all(is_closed))
            {
                continue;
            }
            if !requirement_satisfiable(
                &r.trait_,
                &r.args,
                &[],
                &[(name.clone(), bound.clone())],
                instances,
            ) {
                let args: Vec<String> =
                    r.args.iter().map(crate::ccl::chl_print::chl_type).collect();
                return Err(LoweringError::unsupported(
                    declared
                        .bound_at
                        .unwrap_or_else(|| r.written_at().expect("a written requirement")),
                    format!(
                        "no instance of `{}` accepts ({}) with an `{name}` below `{}`, so no use \
                         could satisfy `{binder}::{name} <: {}`",
                        r.trait_,
                        args.join(", "),
                        crate::ccl::chl_print::chl_type(bound),
                        crate::ccl::chl_print::chl_type(bound),
                    ),
                ));
            }
        }
    }
    Ok(())
}

/// Lower one item of a `requires` clause ([`lower_named_requirements`]). A trait requirement
/// that names its instance gives each associated type its trait declares a type parameter of
/// the definition, spelled `a::Output`, into `members`, which the instance a call passes
/// determines; a bound on one bounds that parameter (`docs/chl-spec.md`, "Trait
/// requirements"). Without `members`, a clause names no associated type.
fn lower_requirement_item(
    req: &Spanned<Requirement>,
    members: Option<&mut Vec<crate::ccl::ty::PolyParam>>,
    out: &mut LoweredRequirements,
    arguments: Option<CallBinders<'_>>,
    ctx: &mut LoweringContext,
) -> Result<(), LoweringError> {
    // An operand can need a parameter's type to form the operand itself,
    // as Element(g, k) needs the type of g. Only read annotations mentioned
    // here. Other parameters may themselves name a later requirement.
    let mut inputs = Vec::new();
    if let Some((binder, annotations)) = arguments {
        let mut names = HashSet::new();
        modules::requirement_names(&req.node, &mut names);
        for name in binder.names().filter(|n| names.contains(n.base())) {
            let domain = annotations
                .iter()
                .find(|(n, _)| n == name)
                .map(|(_, ty)| lower_type_expr(ty, ctx))
                .transpose()?
                .unwrap_or(Type::Hole);
            inputs.push((name.clone(), domain));
        }
    }
    ctx.with_type_binders(inputs.iter().map(|(n, ty)| (n.base(), ty)), |ctx| {
        lower_scoped_requirement(req, members, out, arguments.map(|(b, _)| b), &inputs, ctx)
    })
}

fn lower_scoped_requirement(
    req: &Spanned<Requirement>,
    members: Option<&mut Vec<crate::ccl::ty::PolyParam>>,
    out: &mut LoweredRequirements,
    arguments: Option<&crate::ccl::FunBinder>,
    inputs: &[(Name, Type)],
    ctx: &mut LoweringContext,
) -> Result<(), LoweringError> {
    match &req.node {
        Requirement::OrderableIfRequiredBy { .. } => Ok(()),
        Requirement::Trait { binder, ty } => {
            let mut stated = lower_trait_type(ty, req.span, ctx)?;
            let indices = inputs
                .iter()
                .filter(|(name, _)| stated.args.iter().any(|ty| reads_name(ty, name)))
                .cloned()
                .collect::<Vec<_>>();
            let mut members = members;
            // Each associated effect type of the trait stands, at this requirement, for what
            // the instance each use passes does: a parameter of the definition, `s::Writes`,
            // bounded as the trait's is (`docs/chl-spec.md`, "Effects in traits").
            if let Some(members) = members.as_deref_mut() {
                // An unnamed requirement's member is spelled `_::Writes`, and printing names
                // the requirement ([`crate::ccl::ty::PolyType::with_member_names`]).
                let owner = binder
                    .as_ref()
                    .map_or_else(|| "_".to_string(), |b| b.node.to_string());
                for p in &stated.trait_.effect_assocs {
                    let param = crate::ccl::ty::TypeParam::declared(
                        format!("{owner}::{}", p.param.spelling).as_str(),
                    );
                    let bound = if p.of_causes {
                        crate::ccl::nominal::effect()
                    } else {
                        crate::ccl::nominal::context()
                    };
                    members.push(crate::ccl::ty::PolyParam {
                        param: Rc::clone(&param),
                        kind: crate::ccl::ty::TypeKind::SubtypesOf(Box::new(Type::Nominal(
                            bound,
                            Vec::new(),
                        ))),
                        bound_at: None,
                        lower: Vec::new(),
                        upper: Vec::new(),
                    });
                    ctx.clause_params.insert(param.id, p.of_causes);
                    stated.effect_assoc.push((
                        p.param.id,
                        crate::ccl::capabilities::ClauseParam::whole(param, p.of_causes),
                    ));
                }
            }
            if let Some(binder) = binder {
                if is_type_name(&binder.node) {
                    return Err(LoweringError::unsupported(
                        binder.span,
                        format!(
                            "`{}` is capitalized, so it names a type; a requirement's instance \
                             is named in lowercase, as a module is",
                            binder.node
                        ),
                    ));
                }
                if out.named.iter().any(|(n, _)| *n == binder.node) {
                    return Err(LoweringError::unsupported(
                        binder.span,
                        format!("`{}` names two requirements of this clause", binder.node),
                    ));
                }
            }
            // A named requirement's associated types are the definition's member parameters,
            // and so is each one an unnamed requirement's trait bounds, which the body reads
            // through that bound: a loop over a parameter `Iterable` holds of reads its
            // `Elements` as a collection. A bound may name a sibling the trait leaves
            // unbounded, which is then a member too, so the bound names no parameter of the
            // trait's own.
            if let Some(members) = members {
                if !indices.is_empty() {
                    declare_member_families(
                        &mut stated,
                        binder.as_ref(),
                        &indices,
                        members,
                        req.span,
                        ctx,
                    );
                } else {
                    let trait_ = &stated.trait_;
                    let assocs = if binder.is_some() {
                        trait_.assocs()
                    } else {
                        trait_.assocs_in_bounds().cloned().collect()
                    };
                    for assoc in assocs {
                        let owner = binder.as_ref().map_or("_", |b| b.node.as_str());
                        let param = crate::ccl::ty::TypeParam::declared(
                            format!("{owner}::{}", assoc.name()).as_str(),
                        );
                        members.push(crate::ccl::ty::PolyParam {
                            param: Rc::clone(&param),
                            kind: crate::ccl::ty::TypeKind::Type,
                            bound_at: None,
                            lower: Vec::new(),
                            upper: Vec::new(),
                        });
                        stated.assoc.push((assoc, Type::Param(param)));
                    }
                    bound_members_by_their_trait(&stated, members);
                }
            }
            if let Some(binder) = binder {
                let stated = Rc::new(stated.clone());
                out.named.push((binder.node.clone(), Rc::clone(&stated)));
                ctx.named_requirements.push((binder.node.clone(), stated));
            }
            let crate::ccl::ty::TraitRequirement {
                trait_,
                args,
                assoc,
                effect_assoc,
                ..
            } = stated;
            // Before the module's instances are declared, a requirement of a trait, of one of
            // its signatures or of an instance's head is checked once they are.
            let check = if ctx.instances_declared {
                Satisfiable::Now(&ctx.instances)
            } else {
                Satisfiable::Later(&mut ctx.pending_requirements)
            };
            let before = out.traits.len();
            expand_requirement(trait_, args, assoc, req.span, check, &mut out.traits)?;
            for r in &mut out.traits[before..] {
                Rc::get_mut(r)
                    .expect("a requirement just expanded has no other holder")
                    .effect_assoc
                    .clone_from(&effect_assoc);
            }
            Ok(())
        }
        Requirement::Bound {
            instance,
            member,
            bound,
        } => {
            let Some((_, r)) = out.named.iter().find(|(n, _)| *n == instance.node) else {
                return Err(LoweringError::unsupported(
                    instance.span,
                    format!(
                        "`{}` names no requirement before this bound in its clause; a bound \
                         reads an associated type of an instance the clause names, `requires \
                         {}: Trait(…), {}::{} <: …`",
                        instance.node, instance.node, instance.node, member.node
                    ),
                ));
            };
            let Some(assoc) = r.trait_.assoc_named(member.node.as_str()) else {
                return Err(LoweringError::unsupported(
                    member.span,
                    format!("`{}` associates no type named `{}`", r.trait_, member.node),
                ));
            };
            let Some(members) = members else {
                return Err(LoweringError::internal(
                    req.span,
                    "a bound on an associated type in this `requires` clause is not supported \
                     yet; only a `def`'s or an `instance`'s clause bounds one",
                ));
            };
            if !r.binders.is_empty() {
                return Err(LoweringError::unsupported(
                    req.span,
                    format!(
                        "`{0}` is a requirement under `forall`, whose `{0}::{1}` is a type for each \
                         value it binds; it is bounded inside that `forall`, \
                         `forall (…) ({0}: …, {0}::{1} <: …)`",
                        instance.node, member.node
                    ),
                ));
            }
            let param = match r.assoc_ty(&assoc) {
                Some(Type::Param(param)) => param,
                Some(Type::FamilyApp(app)) => {
                    let slot = members
                        .iter_mut()
                        .find(|d| d.param.id == app.param.id)
                        .expect("the family of a named requirement's associated type is a member");
                    if slot.bound_at.is_some() {
                        return Err(LoweringError::unsupported(
                            req.span,
                            format!("`{}::{}` is bounded twice", instance.node, member.node),
                        ));
                    }
                    let ty = lower_type_expr(bound, ctx)?;
                    let domains = slot
                        .kind
                        .family_domains()
                        .expect("the member is a family")
                        .to_vec();
                    let indices: Vec<_> = app
                        .args
                        .iter()
                        .zip(&domains)
                        .map(|(arg, domain)| {
                            let TypedExprNode::Var(name) = &arg.term.node else {
                                unreachable!("a declared member family is applied to its binders");
                            };
                            (name.clone(), domain.clone())
                        })
                        .collect();
                    if let Some(binder) = arguments
                        && let Some(name) = binder.names().find(|name| {
                            !indices.iter().any(|(n, _)| n == *name) && reads_name(&ty, name)
                        })
                    {
                        return Err(LoweringError::unsupported(
                            bound.span,
                            format!(
                                "this bound reads `{name}`, which the requirement for `{}::{}` does not read",
                                instance.node, member.node,
                            ),
                        ));
                    }
                    let family = Type::family(&mut Closed::default(), indices, ty);
                    slot.kind = crate::ccl::ty::TypeKind::family(domains, Some(family));
                    slot.bound_at = Some(bound.span);
                    return Ok(());
                }
                _ => unreachable!("a named requirement gives each associated type a parameter"),
            };
            let slot = members
                .iter_mut()
                .find(|d| d.param.id == param.id)
                .expect("the parameter of a named requirement's associated type is a member");
            if slot.bound_at.is_some() {
                return Err(LoweringError::unsupported(
                    req.span,
                    format!("`{}::{}` is bounded twice", instance.node, member.node),
                ));
            }
            let ty = lower_type_expr(bound, ctx)?;
            // Keep holes scoped to the bound unless they can be parameters of the definition.
            let at = members
                .iter()
                .position(|d| d.param.id == param.id)
                .expect("the member is declared");
            let ty = holes_to_params(&ty, param, members, at);
            let slot = members
                .iter_mut()
                .find(|d| d.param.id == param.id)
                .expect("the member is still declared");
            slot.kind = crate::ccl::ty::TypeKind::SubtypesOf(Box::new(ty));
            slot.bound_at = Some(bound.span);
            Ok(())
        }
        Requirement::Forall {
            binders,
            requirements,
        } => {
            let mut scope = Vec::new();
            lower_forall_requirement(
                binders,
                requirements,
                req.span,
                members,
                &mut scope,
                out,
                ctx,
            )
        }
        Requirement::Subtype { sub, sup } => {
            let Some(members) = members else {
                return Err(LoweringError::unsupported(
                    req.span,
                    "a subtype requirement bounds a type parameter of the definition its \
                     clause belongs to, and this clause belongs to none",
                ));
            };
            if let ChlExpr::Call { func, .. } = &sub.node
                && matches!(&func.node, ChlExpr::Name(n) if n == "Element")
                && let Some(binder) = arguments
            {
                let lower = lower_type_expr(sub, ctx)?;
                let upper = lower_type_expr(sup, ctx)?;
                let relation = crate::ccl::ty::SubtypeRequirement::new(lower, upper)
                    .at((None, Some(crate::ccl::infer_var::Origin::Written(sup.span))));
                out.subtypes.push(relation.map_types(|ty| {
                    crate::ccl::subst::close_at_binder(
                        &mut Closed::default(),
                        binder,
                        ty,
                        crate::ccl::Ids::Fresh,
                    )
                }));
                return Ok(());
            }
            bound_type_param(sub, sup, req.span, members, ctx)
        }
    }
}

/// A `forall` requirement, `forall (k: K) R` or `forall (k: K) (R₀, R₁, …)`: requirements at
/// every value of the binders (`docs/chl-spec.md`, "Family parameters").
///
/// - `V(k) <: U` bounds the values of a family parameter of the definition, which the
///   parameter's kind records ([`crate::ccl::ty::TypeKind::family`]).
/// - A trait requirement, `i: Iterable(V(k))`, is a [`TraitRequirement`] whose `binders` are
///   the `forall`'s. Each associated type it gives a parameter is a member **family**
///   parameter, a type for each value of the binders, applied to them, `i::Elements(k)`.
/// - `i::Elements <: U` bounds such a member's values, as `V(k) <: U` bounds `V`'s.
///
/// A value binder keeps the spelling written, which `V(k)` reads. A type binder ranging over
/// a family, `forall (G: V)`, names the family's application at fresh value binders. Each use
/// renames the binders apart before proving the requirement.
///
/// [`TraitRequirement`]: crate::ccl::ty::TraitRequirement
fn lower_forall_requirement(
    binders: &[(Spanned<SmolStr>, Spanned<ChlExpr>)],
    requirements: &[Spanned<Requirement>],
    span: Span,
    members: Option<&mut Vec<crate::ccl::ty::PolyParam>>,
    scope: &mut Vec<(Name, Type)>,
    out: &mut LoweredRequirements,
    ctx: &mut LoweringContext,
) -> Result<(), LoweringError> {
    let Some(members) = members else {
        for (name, ty) in binders {
            refuse_misannotated_type_binder(name, ty)?;
        }
        return Err(LoweringError::unsupported(
            span,
            "a `forall` requirement states requirements of a definition's family parameters, \
             and this clause belongs to no definition with type parameters",
        ));
    };
    let in_scope = ctx.named_requirements.len();
    let outermost = scope.is_empty();
    let mut group: Vec<NamedRequirement> = Vec::new();
    let lowered = under_requirement_binders(binders, scope, members, ctx, |scope, members, ctx| {
        for req in requirements {
            match &req.node {
                Requirement::Subtype { sub, sup } => {
                    bound_family_value(scope, sub, sup, members, out, ctx)?;
                }
                Requirement::Trait { binder, ty } => {
                    let r = lower_quantified_trait(
                        binder.as_ref(),
                        ty,
                        req.span,
                        scope,
                        members,
                        &group,
                        &out.named,
                        ctx,
                    )?;
                    if let Some(binder) = binder {
                        let r = Rc::new(r.clone());
                        group.push((binder.node.clone(), Rc::clone(&r)));
                        ctx.named_requirements.push((binder.node.clone(), r));
                    }
                    out.traits.push(Rc::new(r));
                }
                Requirement::Bound {
                    instance,
                    member,
                    bound,
                } => {
                    bound_quantified_member(scope, &group, instance, member, bound, members, ctx)?;
                }
                Requirement::Forall {
                    binders,
                    requirements,
                } => {
                    lower_forall_requirement(
                        binders,
                        requirements,
                        req.span,
                        Some(members),
                        scope,
                        out,
                        ctx,
                    )?;
                }
                Requirement::OrderableIfRequiredBy { positions, effects } => {
                    let ordering = clauses::lower_quantified_ordering(
                        positions, effects, req.span, scope, ctx,
                    )?;
                    let order = ordering
                        .ordering()
                        .expect("a conditional ordering requirement");
                    // The trait premise and the ordering operand each bind the indices.
                    // Their domain terms must carry the IDs of their own binders.
                    let mut positions = order.positions.clone();
                    crate::ccl::scope::freshen_type_binders(&mut positions, crate::ccl::Ids::Fresh);
                    out.ordering.push((
                        req.span,
                        ordering.with_ordering(positions, order.capabilities.clone()),
                    ));
                }
            }
        }
        Ok(())
    });
    ctx.named_requirements.truncate(in_scope);
    lowered?;
    if outermost {
        out.named.extend(group);
    }
    Ok(())
}

pub(super) fn under_requirement_binders<T>(
    binders: &[(Spanned<SmolStr>, Spanned<ChlExpr>)],
    scope: &mut Vec<(Name, Type)>,
    members: &mut Vec<crate::ccl::ty::PolyParam>,
    ctx: &mut LoweringContext,
    f: impl FnOnce(
        &mut Vec<(Name, Type)>,
        &mut Vec<crate::ccl::ty::PolyParam>,
        &mut LoweringContext,
    ) -> Result<T, LoweringError>,
) -> Result<T, LoweringError> {
    let depth = ctx.type_binders.len();
    let outer = scope.len();
    let outer_binders = ctx.requirement_binders.len();
    let aliases = binders
        .iter()
        .any(|(name, _)| is_type_name(&name.node))
        .then(|| ctx.snapshot_type_aliases());
    let result = (|| {
        scope.extend(lower_requirement_binders(binders, members, ctx)?);
        ctx.requirement_binders
            .extend(scope[outer..].iter().map(|(name, _)| name.clone()));
        f(scope, members, ctx)
    })();
    ctx.type_binders.truncate(depth);
    ctx.requirement_binders.truncate(outer_binders);
    scope.truncate(outer);
    if let Some(aliases) = aliases {
        ctx.restore_type_aliases(aliases);
    }
    result
}

/// Lower a requirement's universal binders to the existing typed value telescope.
/// A type name ranging over a family denotes that family's result at fresh
/// indices. Its clause cannot observe those indices except through the result.
fn lower_requirement_binders(
    binders: &[(Spanned<SmolStr>, Spanned<ChlExpr>)],
    members: &mut [crate::ccl::ty::PolyParam],
    ctx: &mut LoweringContext,
) -> Result<Vec<(Name, Type)>, LoweringError> {
    let mut scope = Vec::new();
    let mut seen = HashSet::new();
    for (name, domain) in binders {
        if !seen.insert(&name.node)
            || ctx
                .requirement_binders
                .contains(&Name::raw(name.node.clone()))
        {
            return Err(LoweringError::unsupported(
                name.span,
                format!("`forall` binds `{}` twice", name.node),
            ));
        }
        if is_type_name(&name.node)
            && let Some((indices, result)) = requirement_range(domain, members, ctx)?
        {
            if reserved_name(&name.node).is_some() || ctx.is_type_param(&name.node) {
                return Err(LoweringError::unsupported(
                    name.span,
                    format!(
                        "`{}` already names a type parameter or built-in type",
                        name.node
                    ),
                ));
            }
            scope.extend(indices);
            ctx.declare_type_throughout(
                name.node.to_string(),
                Some(name.span),
                AliasType::Type(result),
            );
        } else {
            refuse_misannotated_type_binder(name, domain)?;
            let ty = lower_type_expr(domain, ctx)?;
            ctx.type_binders.push((name.node.clone(), ty.clone()));
            scope.push((Name::raw(name.node.clone()), ty));
        }
    }
    Ok(scope)
}

/// The index telescope and the type a quantified family range reads in it.
type FamilyRange = (Vec<(Name, Type)>, Type);

/// A named family supplies its indices. A collection supplies a value and one
/// of that value's keys. The range reads the exact lookup at those indices.
fn requirement_range(
    domain: &Spanned<ChlExpr>,
    members: &mut [crate::ccl::ty::PolyParam],
    ctx: &mut LoweringContext,
) -> Result<Option<FamilyRange>, LoweringError> {
    use crate::ccl::ty::{CollectionProjection, FamilyApp};
    let held = |ctx: &mut LoweringContext, name: &Name, ty: &Type| {
        crate::ccl::HeldTerm::new(ctx.tag_machinery(
            Expr::var(name.clone()).with_ty(ty.clone()),
            domain.span,
            "lower.requirement_range",
        ))
    };
    if let ChlExpr::Name(family) = &domain.node {
        let family = ctx
            .family_params
            .iter()
            .rev()
            .find(|f| &f.param.spelling == family)
            .map(|f| (Rc::clone(&f.param), f.domains.clone()));
        return Ok(family.map(|(parameter, domains)| {
            let indices: Vec<_> = domains
                .into_iter()
                .map(|ty| (Name::fresh("key"), ty))
                .collect();
            let args = indices
                .iter()
                .map(|(name, ty)| held(ctx, name, ty))
                .collect();
            (indices, Type::FamilyApp(FamilyApp::new(parameter, args)))
        }));
    }
    let ChlExpr::Call { func, args } = &domain.node else {
        return Ok(None);
    };
    if !matches!(&func.node, ChlExpr::Name(n) if n == "Codomain") {
        return Ok(None);
    }
    let [source] = args.as_slice() else {
        return Err(LoweringError::unsupported(
            domain.span,
            "`Codomain` takes one collection type",
        ));
    };
    let collections = lower_type_expr(source, ctx)?;
    let Some((parameter, indices)) = collections.applied_parameter() else {
        return Err(LoweringError::unsupported(
            source.span,
            "`Codomain` requires a collection parameter of the definition",
        ));
    };
    let Some(at) = members
        .iter()
        .position(|decl| decl.param.id == parameter.id)
    else {
        return Err(LoweringError::unsupported(
            domain.span,
            "`Codomain` must constrain a type parameter of this definition",
        ));
    };
    if indices.is_empty() {
        require_collection_shape(&mut members[at], Type::Hole, domain.span);
    } else if !matches!(members[at].kind.family_bound(), Some(Type::Family { body, .. })
        if body.fun_kind().is_some_and(|kind| kind.resolved().is_data()))
    {
        return Err(LoweringError::unsupported(
            source.span,
            "`Codomain` requires a collection bound on the family's values",
        ));
    }
    let collection = Name::fresh("collection");
    let value = held(ctx, &collection, &collections);
    let key = Name::fresh("key");
    let keys = Type::CollectionProjection(CollectionProjection::keys(Rc::clone(&value)));
    let index = held(ctx, &key, &keys);
    let result = Type::FamilyApp(FamilyApp::collection_lookup(value, index));
    Ok(Some((vec![(collection, collections), (key, keys)], result)))
}

/// An upper shape checks that the operand supplies collection keys and values.
fn require_collection_shape(member: &mut crate::ccl::ty::PolyParam, result: Type, at: Span) {
    use crate::ccl::ty::TypeKind;
    if matches!(result, Type::Hole)
        && member
            .bound()
            .into_iter()
            .chain(member.upper.iter().map(|(ty, _)| ty))
            .any(|bound| {
                bound
                    .fun_kind()
                    .is_some_and(|kind| kind.resolved().is_data())
            })
    {
        return;
    }
    if let TypeKind::SubtypesOf(bound) = &mut member.kind
        && let Type::Fun {
            fun_kind, codomain, ..
        } = bound.as_mut()
        && fun_kind.resolved().is_data()
        && matches!(**codomain, Type::Hole)
    {
        **codomain = result;
        member.bound_at = Some(at);
        return;
    }
    let shape = Type::pi_kinded(
        Name::fresh("key"),
        Type::Hole,
        result,
        crate::ccl::FunKind::data_hole(),
    );
    if member.bound_at.is_none() && matches!(member.kind, TypeKind::Type) {
        member.kind = TypeKind::SubtypesOf(Box::new(shape));
        member.bound_at = Some(at);
    } else {
        member.upper.push((shape, Some(at)));
    }
}

/// Declare the associated types of a requirement that reads value binders.
fn declare_member_families(
    stated: &mut crate::ccl::ty::TraitRequirement,
    binder: Option<&Spanned<SmolStr>>,
    binders: &[(Name, Type)],
    members: &mut Vec<crate::ccl::ty::PolyParam>,
    span: Span,
    ctx: &mut LoweringContext,
) {
    let trait_ = stated.trait_.clone();
    let domains: Vec<Type> = binders.iter().map(|(_, t)| t.clone()).collect();
    let terms: Vec<Rc<crate::ccl::HeldTerm>> = binders
        .iter()
        .map(|(n, t)| {
            let term = Expr::var(n.clone()).with_ty(t.clone());
            crate::ccl::HeldTerm::new(ctx.tag_machinery(term, span, "lower.member_family"))
        })
        .collect();
    let mut declared: Vec<(
        crate::ccl::infer::solver::traits::Assoc,
        Rc<crate::ccl::ty::TypeParam>,
    )> = Vec::new();
    let assocs = if binder.is_some() {
        trait_.assocs()
    } else {
        trait_.assocs_in_bounds().cloned().collect()
    };
    for assoc in assocs {
        let owner = binder.map_or("_", |b| b.node.as_str());
        let param = crate::ccl::ty::TypeParam::declared_family(
            format!("{owner}::{}", assoc.name()).as_str(),
            binders.len(),
        )
        .with_index_names(binders.iter().map(|(name, _)| name.clone()));
        members.push(crate::ccl::ty::PolyParam {
            param: Rc::clone(&param),
            kind: crate::ccl::ty::TypeKind::family(domains.clone(), None),
            bound_at: None,
            lower: Vec::new(),
            upper: Vec::new(),
        });
        stated.assoc.push((
            assoc.clone(),
            Type::FamilyApp(crate::ccl::ty::FamilyApp::new(
                Rc::clone(&param),
                terms.clone(),
            )),
        ));
        declared.push((assoc, param));
    }
    // The trait's bound on each associated type, at the requirement's operands and members:
    // a family over the binders, its holes inferred at each value.
    let at = trait_.params_at(&stated.args, &stated.assoc);
    for (assoc, param) in &declared {
        let Some(bound) = trait_.assoc_bound(assoc) else {
            continue;
        };
        let bound = crate::ccl::infer::solver::traits::replace_params(bound, &at);
        let slot = members
            .iter_mut()
            .find(|m| m.param.id == param.id)
            .expect("the member was just declared");
        slot.kind = crate::ccl::ty::TypeKind::family(
            domains.clone(),
            Some(Type::family(
                &mut Closed::default(),
                binders.to_vec(),
                bound,
            )),
        );
    }
}

/// A trait requirement under a `forall` binding `binders`, `i: Iterable(V(k))`
/// ([`lower_forall_requirement`]). Its operands read the binders through family parameters
/// applied to them. Each associated type its trait declares is a member family parameter of
/// the definition, `i::Elements`, over the binders' types and applied to them, bounded at each
/// value by the trait's bound on it at the requirement's operands; a hole in that bound is
/// inferred at each value.
#[expect(
    clippy::too_many_arguments,
    reason = "the clause's state the requirement is lowered into"
)]
fn lower_quantified_trait(
    binder: Option<&Spanned<SmolStr>>,
    ty: &TraitType,
    span: Span,
    binders: &[(Name, Type)],
    members: &mut Vec<crate::ccl::ty::PolyParam>,
    group: &[NamedRequirement],
    named: &[NamedRequirement],
    ctx: &mut LoweringContext,
) -> Result<crate::ccl::ty::TraitRequirement, LoweringError> {
    let mut stated = lower_trait_type(ty, span, ctx)?;
    stated.binders = binders.to_vec();
    if let Some(binder) = binder {
        if is_type_name(&binder.node) {
            return Err(LoweringError::unsupported(
                binder.span,
                format!(
                    "`{}` is capitalized, so it names a type; a requirement's instance is named \
                     in lowercase, as a module is",
                    binder.node
                ),
            ));
        }
        if named.iter().chain(group).any(|(n, _)| *n == binder.node) {
            return Err(LoweringError::unsupported(
                binder.span,
                format!("`{}` names two requirements of this clause", binder.node),
            ));
        }
    }
    let reads_a_binder = stated
        .args
        .iter()
        .any(|a| binders.iter().any(|(b, _)| reads_name(a, b)));
    if !reads_a_binder {
        return Err(LoweringError::unsupported(
            span,
            "a requirement under `forall` reads the `forall`'s binders, as \
             `forall (k: K) Iterable(V(k))` does; one that reads none states nothing per value \
             and is written without the `forall`",
        ));
    }
    declare_member_families(&mut stated, binder, binders, members, span, ctx);
    if stated.trait_.is_std(StdTrait::Join) {
        return Ok(stated);
    }
    // An operand that reads no type parameter leaves the requirement nothing to state of a
    // parameter; a family application is one.
    let check = if ctx.instances_declared {
        Satisfiable::Now(&ctx.instances)
    } else {
        Satisfiable::Later(&mut ctx.pending_requirements)
    };
    check.requirement(&stated, span)?;
    if !stated.args.iter().all(is_requirement_operand) {
        return Err(unsatisfiable_requirement(
            &stated.trait_,
            &stated.args,
            span,
        ));
    }
    Ok(stated)
}

/// Replace family applications by type parameters, preserving equality of repeated
/// applications across operands and associated types. Satisfiability must require one type
/// at every occurrence of the same application.
#[allow(clippy::mutable_key_type)]
// Identity and hashing skip mutable type slots: the key is the parameter and its argument terms.
fn family_apps_as_params(
    requirement: &crate::ccl::ty::TraitRequirement,
) -> crate::ccl::ty::TraitRequirement {
    fn go(ty: &Type, params: &mut HashMap<crate::ccl::ty::FamilyApp, Type>) -> Type {
        if let Type::FamilyApp(app) = ty {
            return params
                .entry(app.clone())
                .or_insert_with(|| {
                    Type::Param(crate::ccl::ty::TypeParam::declared(
                        app.param.spelling.as_str(),
                    ))
                })
                .clone();
        }
        let mut out = ty.clone();
        out.walk_children_mut(|c| *c = go(c, params));
        out
    }
    let mut params = HashMap::new();
    requirement.map_types(|t| go(t, &mut params))
}

/// Whether `ty` reads the value `name`, through a family application or a refinement.
fn reads_name(ty: &Type, name: &Name) -> bool {
    crate::ccl::subst::type_free_vars(ty).contains(name)
}

/// `i::Name <: U` under a `forall` binding `scope`: `i` names a requirement of the group, whose
/// associated type `Name` is a member family parameter, and `U` bounds its values at each value
/// of the binders, which `U` may read ([`lower_forall_requirement`]).
fn bound_quantified_member(
    scope: &[(Name, Type)],
    group: &[NamedRequirement],
    instance: &Spanned<SmolStr>,
    member: &Spanned<SmolStr>,
    bound: &Spanned<ChlExpr>,
    members: &mut [crate::ccl::ty::PolyParam],
    ctx: &mut LoweringContext,
) -> Result<(), LoweringError> {
    let Some((_, r)) = group.iter().find(|(n, _)| *n == instance.node) else {
        return Err(LoweringError::unsupported(
            instance.span,
            format!(
                "`{0}` names no requirement before this bound in its `forall`; a bound under \
                 `forall` reads an associated type of an instance the same `forall` names, \
                 `forall (k: K) ({0}: Trait(…), {0}::{1} <: …)`",
                instance.node, member.node
            ),
        ));
    };
    let Some(assoc) = r.trait_.assoc_named(member.node.as_str()) else {
        return Err(LoweringError::unsupported(
            member.span,
            format!("`{}` associates no type named `{}`", r.trait_, member.node),
        ));
    };
    let Some((_, Type::FamilyApp(app))) = r.assoc.iter().find(|(n, _)| *n == assoc) else {
        unreachable!("a named requirement under `forall` gives each associated type a family")
    };
    let slot = members
        .iter_mut()
        .find(|d| d.param.id == app.param.id)
        .expect("the family of a named requirement's associated type is a member");
    if slot.bound_at.is_some() {
        return Err(LoweringError::unsupported(
            bound.span,
            format!("`{}::{}` is bounded twice", instance.node, member.node),
        ));
    }
    let lowered = lower_type_expr(bound, ctx)?;
    refuse_reading_binders(scope, &lowered, bound.span)?;
    let domains: Vec<Type> = scope.iter().map(|(_, t)| t.clone()).collect();
    slot.kind = crate::ccl::ty::TypeKind::family(
        domains,
        Some(Type::family(
            &mut Closed::default(),
            scope.to_vec(),
            lowered,
        )),
    );
    slot.bound_at = Some(bound.span);
    Ok(())
}

/// Refuse a bound under a `forall` binding `scope` that reads one of its binders, written at
/// `span`.
fn refuse_reading_binders(
    scope: &[(Name, Type)],
    bound: &Type,
    span: Span,
) -> Result<(), LoweringError> {
    let free = crate::ccl::subst::type_free_vars(bound);
    match scope.iter().find(|(b, _)| free.contains(b)) {
        Some((b, _)) => Err(LoweringError::unsupported(
            span,
            format!(
                "a bound that reads the `forall`'s binder `{}` is not supported yet",
                b
            ),
        )),
        None => Ok(()),
    }
}

/// `sub <: sup` under a `forall` binding `scope`: `sub` is a family parameter of the definition
/// applied to distinct binders of `scope`, each ranging over its index type, and `sup` reads
/// none of them. A hole in `sup` stays a hole: opening the parameter mints one
/// variable for it at each value (`src/ccl/design/type-parameters.md`, "Lowering").
fn bound_family_value(
    scope: &[(Name, Type)],
    sub: &Spanned<ChlExpr>,
    sup: &Spanned<ChlExpr>,
    members: &mut [crate::ccl::ty::PolyParam],
    out: &mut LoweredRequirements,
    ctx: &mut LoweringContext,
) -> Result<(), LoweringError> {
    if let ChlExpr::Name(name) = &sub.node
        && let AliasAt::InScope(AliasType::Type(Type::FamilyApp(app))) =
            ctx.type_alias(name, sub.span)
    {
        if let Some((collection, _)) = app.lookup_arguments()
            && let Type::Param(source) = &collection.ty
        {
            let source = source.id;
            let bound = lower_type_expr(sup, ctx)?;
            refuse_reading_binders(scope, &bound, sup.span)?;
            let member = members
                .iter_mut()
                .find(|m| m.param.id == source)
                .expect("a codomain names a parameter of this definition");
            require_collection_shape(member, bound, sup.span);
            return Ok(());
        }
        let Some(at) = members.iter().position(|m| m.param.id == app.param.id) else {
            return Err(LoweringError::unsupported(
                sub.span,
                "a bound under `forall` bounds a family parameter of this definition",
            ));
        };
        let applied_to = app
            .args
            .iter()
            .map(|arg| {
                let TypedExprNode::Var(name) = &arg.term.node else {
                    return None;
                };
                scope.iter().find(|(b, _)| b == name).cloned()
            })
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| {
                LoweringError::unsupported(
                    sub.span,
                    "the family's indices are not bound by this `forall`",
                )
            })?;
        return set_family_value_bound(
            &mut members[at],
            applied_to,
            scope,
            sub.span,
            sup,
            out,
            ctx,
        );
    }
    let applied = match &sub.node {
        ChlExpr::Call { func, args } => match &func.node {
            ChlExpr::Name(v) => Some((v, func.span, args)),
            _ => None,
        },
        _ => None,
    };
    let Some((v, v_span, args)) = applied else {
        return Err(LoweringError::unsupported(
            sub.span,
            "a bound under `forall` bounds a family parameter's values, `V(k) <: U`",
        ));
    };
    let Some(at) = members
        .iter()
        .position(|m| m.param.spelling == *v && m.kind.family_domains().is_some())
    else {
        return Err(LoweringError::unsupported(
            v_span,
            format!(
                "`{v}` is not a family parameter of this definition; `forall (k: K) V(k) <: U` \
                 bounds the values of one, `V: K => Type`"
            ),
        ));
    };
    let domains = members[at]
        .kind
        .family_domains()
        .expect("found as a family")
        .to_vec();
    if args.len() != domains.len() {
        return Err(LoweringError::unsupported(
            sub.span,
            format!(
                "`{v}` is a family over {} value{}, applied here to {}",
                domains.len(),
                if domains.len() == 1 { "" } else { "s" },
                args.len()
            ),
        ));
    }
    let mut applied_to: Vec<(Name, Type)> = Vec::new();
    for arg in args {
        let ChlExpr::Name(n) = &arg.node else {
            return Err(LoweringError::unsupported(
                arg.span,
                format!(
                    "`{v}` is applied to the `forall`'s binders, `forall (k: K) {v}(k) <: U`, \
                     and not to a computed value"
                ),
            ));
        };
        let Some((_, ty)) = scope.iter().find(|(b, _)| *b == Name::raw(n.clone())) else {
            return Err(LoweringError::unsupported(
                arg.span,
                format!("`{n}` is not bound by this `forall`: `forall ({n}: K) {v}({n}) <: U`"),
            ));
        };
        if applied_to.iter().any(|(b, _)| *b == Name::raw(n.clone())) {
            return Err(LoweringError::unsupported(
                arg.span,
                format!("`{v}` is applied to `{n}` twice; each of its values is a distinct binder"),
            ));
        }
        applied_to.push((Name::raw(n.clone()), ty.clone()));
    }
    set_family_value_bound(&mut members[at], applied_to, scope, sub.span, sup, out, ctx)
}

/// Install a pointwise upper bound, whether the requirement named the indices
/// or bound the family's result type directly.
fn set_family_value_bound(
    member: &mut crate::ccl::ty::PolyParam,
    applied_to: Vec<(Name, Type)>,
    scope: &[(Name, Type)],
    span: Span,
    sup: &Spanned<ChlExpr>,
    out: &mut LoweredRequirements,
    ctx: &mut LoweringContext,
) -> Result<(), LoweringError> {
    use crate::ccl::ty::{FamilyApp, SubtypeRequirement, cmp_type_for_term};

    let bound = lower_type_expr(sup, ctx)?;
    refuse_reading_binders(scope, &bound, sup.span)?;
    let domains = member.kind.family_domains().expect("a family bound");
    // Only a bijective renaming of the declaration's entire index telescope
    // is a bound on the family itself. Keep every other quantifier in place,
    // including unused ones whose domain might be empty.
    if scope.len() != applied_to.len()
        || applied_to
            .iter()
            .zip(domains)
            .any(|((_, ty), domain)| cmp_type_for_term(ty, domain).is_ne())
    {
        let args = applied_to
            .into_iter()
            .map(|(name, ty)| {
                crate::ccl::HeldTerm::new(ctx.tag_machinery(
                    Expr::var(name).with_ty(ty),
                    span,
                    "lower.family_application",
                ))
            })
            .collect();
        let lower = Type::FamilyApp(FamilyApp::new(Rc::clone(&member.param), args));
        out.subtypes.push(
            SubtypeRequirement::new(lower, bound)
                .under_binders(scope.to_vec())
                .at((None, Some(crate::ccl::infer_var::Origin::Written(sup.span)))),
        );
        return Ok(());
    }
    if member.kind.family_bound().is_some() {
        return Err(LoweringError::unsupported(
            span,
            format!("`{}`'s values are bounded twice", member.param.spelling),
        ));
    }
    member.kind = crate::ccl::ty::TypeKind::family(
        domains.to_vec(),
        Some(Type::family(&mut Closed::default(), applied_to, bound)),
    );
    member.bound_at = Some(sup.span);
    Ok(())
}

/// A trait type written at `span`, `Container(C)`, lowered over the type parameters
/// in scope to the requirement it states: the trait and its operand types, with refinements
/// stripped, since an instance row matches a base whatever its refinements
/// (`docs/chl-spec.md`, "Trait requirements"). A requirement and a summon write one.
pub(super) fn lower_trait_type(
    ty: &TraitType,
    span: Span,
    ctx: &mut LoweringContext,
) -> Result<crate::ccl::ty::TraitRequirement, LoweringError> {
    let name = ty.name.as_str();
    if name == "Transaction" && ty.qualifier.is_empty() {
        return Err(LoweringError::unsupported(
            ty.name_span,
            "`Transaction` is a context trait whose instance the enclosing `with begin():` \
             block supplies, rather than one instance search finds, so no summon or trait \
             requirement names it",
        ));
    }
    let Some(trait_) = ctx.resolve_trait(
        &ty.qualifier,
        &Spanned::new(ty.name_span, ty.name.clone()),
        span,
    )?
    else {
        return Err(LoweringError::unsupported(
            ty.name_span,
            format!(
                "`{name}` is not a trait; a requirement names a trait the module declares \
                 or one of Addable, Subtractable, Multipliable, Divisible, Exponentiable, \
                 Negatable, Equatable, Orderable, Iterable, Join, or a context requirement: `Transaction`, \
                 `ObserveWorld`, `ReadCell(x)` or `Read(x)`"
            ),
        ));
    };
    if ty.args.len() != trait_.arity() {
        return Err(LoweringError::unsupported(
            span,
            format!(
                "`{trait_}` is over {} type(s), and this requirement names {}",
                trait_.arity(),
                ty.args.len()
            ),
        ));
    }
    let args = ty
        .args
        .iter()
        .map(|a| lower_type_expr(a, ctx))
        .collect::<Result<Vec<_>, _>>()?;
    let args = if trait_.is_std(StdTrait::Join) {
        if !matches!(args.as_slice(), [Type::Tuple(operands)] if operands.len() >= 2) {
            return Err(LoweringError::unsupported(
                span,
                "Join expects a tuple of at least two alternative types, as in Join({A, B})",
            ));
        }
        args
    } else {
        args.iter()
            .map(crate::ccl::ccl_utils::strip_refinements)
            .collect()
    };
    Ok(crate::ccl::ty::TraitRequirement {
        trait_,
        args,
        terms: Vec::new(),
        effect_assoc: Vec::new(),
        assoc: Vec::new(),
        binders: Vec::new(),
        output_refinement: None,
        at: Some(crate::ccl::infer_var::Origin::Written(span)),
        obligation_source: None,
    })
}

/// `ty`, the bound on the member `bounded`, with each hole outside a schematic collection a
/// fresh parameter of the definition. Insert those parameters at `at`, before the member.
///
/// A parameter minted for a hole is spelled `_𝑛 of 𝑚`, the hole's place among the bound's holes
/// and the member it bounds, so a diagnostic names where a type no program wrote comes from.
///
/// A collection with an anonymous domain admits a sum. Its domain can be a witness, and
/// holes in its value type can depend on the key. Elaborate those holes within the bound,
/// where they have the collection's scope.
fn holes_to_params(
    ty: &Type,
    bounded: &crate::ccl::ty::TypeParam,
    params: &mut Vec<crate::ccl::ty::PolyParam>,
    at: usize,
) -> Type {
    fn go(ty: &Type, fresh: &mut Vec<crate::ccl::ty::PolyParam>, bounded: &str) -> Type {
        if let Type::Fun {
            fun_kind: crate::ccl::FunKind::Var(k),
            domain,
            ..
        } = ty
            && k.is_hole()
            && matches!(**domain, Type::Hole)
        {
            return ty.clone();
        }
        if matches!(ty, Type::Hole) {
            let spelling = format!("_{} of {bounded}", fresh.len() + 1);
            let param = crate::ccl::ty::TypeParam::bound_hole(spelling.as_str());
            fresh.push(crate::ccl::ty::PolyParam {
                param: Rc::clone(&param),
                kind: crate::ccl::ty::TypeKind::Type,
                bound_at: None,
                lower: Vec::new(),
                upper: Vec::new(),
            });
            return Type::Param(param);
        }
        let mut out = ty.clone();
        out.walk_children_mut(|c| *c = go(c, fresh, bounded));
        out
    }
    let mut fresh = Vec::new();
    let out = go(ty, &mut fresh, &bounded.spelling);
    let at = at.min(params.len());
    params.splice(at..at, fresh);
    out
}

/// Bound each member parameter `requirement` gives an associated type its trait declares
/// with a bound by that bound, at the requirement's operands and associated types: what a
/// definition reads of the type until its clause bounds it otherwise (`docs/chl-spec.md`,
/// "Declaring a trait"). Hoisted holes precede the member they bound.
fn bound_members_by_their_trait(
    requirement: &crate::ccl::ty::TraitRequirement,
    members: &mut Vec<crate::ccl::ty::PolyParam>,
) {
    use crate::ccl::ty::TypeKind;
    let trait_ = &requirement.trait_;
    let at = trait_.params_at(&requirement.args, &requirement.assoc);
    for (name, ty) in &requirement.assoc {
        let (Some(bound), Type::Param(member)) = (trait_.assoc_bound(name), ty) else {
            continue;
        };
        let Some(i) = members.iter().position(|d| d.param.id == member.id) else {
            continue;
        };
        let bound = crate::ccl::infer::solver::traits::replace_params(bound, &at);
        let bound = holes_to_params(&bound, member, members, i);
        let i = members
            .iter()
            .position(|d| d.param.id == member.id)
            .expect("the bounded member is still declared");
        members[i].kind = TypeKind::SubtypesOf(Box::new(bound));
    }
}

/// Whether `ty` may stand at a requirement's position: a type parameter in scope, a base
/// type, or a nominal type applied to such types.
fn is_requirement_operand(ty: &Type) -> bool {
    match ty {
        Type::Param(_) | Type::Base(_) | Type::FamilyApp(_) => true,
        Type::Nominal(_, args) => args.iter().all(is_requirement_operand),
        _ => false,
    }
}

/// Whether `ty` names no type parameter.
fn is_closed(ty: &Type) -> bool {
    !ty.holds_type(&|t| matches!(t, Type::Param(_) | Type::FamilyApp(_)))
}

fn is_product(ty: &Type) -> bool {
    matches!(ty, Type::Tuple(_) | Type::Record(_))
}

/// Whether one of the type parameters `params` occurs in `ty`.
fn mentions_param(ty: &Type, params: &[crate::ccl::ty::TypeParamId]) -> bool {
    ty.holds_type(&|ty| matches!(ty, Type::Param(p) if params.contains(&p.id)))
}

/// When [`expand_requirement`] checks that some instance can satisfy a requirement: now, against
/// the module's instances, or once they are declared.
pub(super) enum Satisfiable<'a> {
    Now(&'a crate::ccl::infer::solver::traits::InstanceTable),
    Later(&'a mut Vec<PendingRequirement>),
}

impl Satisfiable<'_> {
    /// The same family application must stand for the same type across all
    /// operands, whether its indices come from the call or a quantifier.
    fn requirement(
        self,
        r: &crate::ccl::ty::TraitRequirement,
        span: Span,
    ) -> Result<(), LoweringError> {
        let wildcards;
        let check = if r
            .types()
            .any(|ty| ty.holds_type(&|ty| matches!(ty, Type::FamilyApp(_))))
        {
            wildcards = family_apps_as_params(r);
            &wildcards
        } else {
            r
        };
        match self {
            Self::Now(instances) => {
                if !requirement_satisfiable(
                    &check.trait_,
                    &check.args,
                    &check.assoc,
                    &[],
                    instances,
                ) {
                    return Err(unsatisfiable_requirement(&r.trait_, &r.args, span));
                }
            }
            Self::Later(pending) => pending.push(PendingRequirement {
                trait_: check.trait_.clone(),
                args: check.args.clone(),
                assoc: check.assoc.clone(),
                below: Vec::new(),
                span,
            }),
        }
        Ok(())
    }

    fn reborrow(&mut self) -> Satisfiable<'_> {
        match self {
            Satisfiable::Now(instances) => Satisfiable::Now(instances),
            Satisfiable::Later(pending) => Satisfiable::Later(pending),
        }
    }
}

/// A requirement lowered before the module's instances are declared, which some instance must
/// still be able to satisfy (`docs/chl-spec.md`, "Trait requirements").
pub(crate) struct PendingRequirement {
    trait_: crate::ccl::infer::solver::traits::Trait,
    args: Vec<Type>,
    assoc: Vec<(crate::ccl::infer::solver::traits::Assoc, Type)>,
    /// The bounds on associated types ([`requirement_satisfiable`]).
    below: Vec<(crate::ccl::infer::solver::traits::Assoc, Type)>,
    span: Span,
}

/// Refuse each requirement lowered before the module's instances were declared that none of
/// them can satisfy.
pub(super) fn check_pending_requirements(ctx: &mut LoweringContext) -> Vec<LoweringError> {
    std::mem::take(&mut ctx.pending_requirements)
        .into_iter()
        .filter(|r| {
            !requirement_satisfiable(&r.trait_, &r.args, &r.assoc, &r.below, &ctx.instances)
        })
        .map(|r| unsatisfiable_requirement(&r.trait_, &r.args, r.span))
        .collect()
}

/// Whether some instance of `trait_` can satisfy the requirement: its head and the associated
/// types it fixes unify with the requirement's, so some types are an instance of both, and each
/// associated type `below` bounds, read at the types that unification gives the head's
/// variables, may be below its bound ([`traits::may_be_below`]). The collection rule is a
/// candidate beside the rows ([`Trait::structural_rule_admits`]), and makes the operand its own
/// `Elements`.
///
/// [`Trait::structural_rule_admits`]: crate::ccl::infer::solver::traits::Trait::structural_rule_admits
fn requirement_satisfiable(
    trait_: &crate::ccl::infer::solver::traits::Trait,
    args: &[Type],
    assoc: &[(crate::ccl::infer::solver::traits::Assoc, Type)],
    below: &[(crate::ccl::infer::solver::traits::Assoc, Type)],
    instances: &crate::ccl::infer::solver::traits::InstanceTable,
) -> bool {
    use crate::ccl::infer::solver::traits::{
        Assoc, ITERABLE_ELEMENTS_ASSOC, apply_unifier, unifier,
    };
    let by_rule = trait_.structural_rule_admits(args, assoc)
        && below.iter().all(|(name, bound)| {
            *name != Assoc::Declared(ITERABLE_ELEMENTS_ASSOC.into())
                || traits::may_be_below(&args[0], bound)
        });
    by_rule
        || instances.instances(trait_).iter().any(|row| {
            let mut stated = row.operands.clone();
            let mut wanted = args.to_vec();
            for (name, t) in assoc {
                if let Some(accepted) = row.assoc_ty(name) {
                    stated.push(accepted);
                    wanted.push(t.clone());
                }
            }
            unifier(&stated, &wanted).is_some_and(|at| {
                below.iter().all(|(name, bound)| {
                    row.assoc_ty(name)
                        .is_none_or(|t| traits::may_be_below(&apply_unifier(&t, &at), bound))
                })
            })
        })
}

/// The error for a requirement no instance satisfies, at `span`.
pub(super) fn unsatisfiable_requirement(
    trait_: &crate::ccl::infer::solver::traits::Trait,
    args: &[Type],
    span: Span,
) -> LoweringError {
    let shown: Vec<String> = args.iter().map(crate::ccl::chl_print::chl_type).collect();
    LoweringError::unsupported(
        span,
        format!(
            "no instance of `{trait_}` accepts ({}), so no use could satisfy this requirement",
            shown.join(", ")
        ),
    )
}

/// Push the requirement `trait_(args, assoc)` onto `out`, reading one over products of
/// one shape componentwise. See [`lower_requirements`].
fn expand_requirement(
    trait_: crate::ccl::infer::solver::traits::Trait,
    args: Vec<Type>,
    assoc: Vec<(crate::ccl::infer::solver::traits::Assoc, Type)>,
    span: Span,
    mut check: Satisfiable<'_>,
    out: &mut Vec<Rc<crate::ccl::ty::TraitRequirement>>,
) -> Result<(), LoweringError> {
    let unsatisfiable = |args: &[Type]| unsatisfiable_requirement(&trait_, args, span);
    if trait_.is_structural() && args.iter().any(is_product) {
        if !args.iter().all(|a| trait_.admits_product(a)) {
            return Err(unsatisfiable(&args));
        }
        use crate::ccl::infer::solver::traits::{product_fields, product_shape};
        // The trait's comparison rule is the one instance a product satisfies it by, so a
        // requirement between products of one shape states it of each field's components,
        // paired by field.
        if args.iter().all(is_product) {
            let shape = product_shape(&args[0]);
            if args.iter().any(|a| product_shape(a) != shape) {
                return Err(unsatisfiable(&args));
            }
            for field in &shape {
                let at_field: Vec<Type> = args
                    .iter()
                    .map(|a| {
                        let i = product_fields(a)
                            .iter()
                            .position(|f| f == field)
                            .expect("every operand has the shape's fields");
                        crate::ccl::infer::solver::traits::product_components(a)[i].clone()
                    })
                    .collect();
                expand_requirement(
                    trait_.clone(),
                    at_field,
                    Vec::new(),
                    span,
                    check.reborrow(),
                    out,
                )?;
            }
            return Ok(());
        }
        // A product against a type parameter: satisfiable by any use instantiating the
        // parameter at a product of that shape, unless the parameter occurs inside the
        // product, which no finite type satisfies. It is kept as written, an assumption
        // the comparison rule defers to (`src/ccl/design/type-parameters.md`, "Obligations
        // under assumptions").
        let whole: Vec<_> = args
            .iter()
            .filter_map(|a| match a {
                Type::Param(p) => Some(p.id),
                _ => None,
            })
            .collect();
        let occurs = args
            .iter()
            .filter(|a| is_product(a))
            .any(|a| mentions_param(a, &whole));
        if args
            .iter()
            .all(|a| is_product(a) || matches!(a, Type::Param(_)))
            && !occurs
        {
            out.push(Rc::new(crate::ccl::ty::TraitRequirement {
                trait_,
                args: args.iter().map(Type::canonical).collect(),
                terms: Vec::new(),
                effect_assoc: Vec::new(),
                assoc,
                binders: Vec::new(),
                output_refinement: None,
                at: Some(crate::ccl::infer_var::Origin::Written(span)),
                obligation_source: None,
            }));
            return Ok(());
        }
        return Err(unsatisfiable(&args));
    }
    let requirement = crate::ccl::ty::TraitRequirement {
        trait_,
        args,
        terms: Vec::new(),
        effect_assoc: Vec::new(),
        assoc,
        binders: Vec::new(),
        output_refinement: None,
        at: Some(crate::ccl::infer_var::Origin::Written(span)),
        obligation_source: None,
    };
    if !requirement.trait_.is_std(StdTrait::Join) {
        if !requirement.args.iter().all(is_requirement_operand) {
            return Err(unsatisfiable_requirement(
                &requirement.trait_,
                &requirement.args,
                span,
            ));
        }
        check.requirement(&requirement, span)?;
        // A closed ordinary requirement names an already checked instance. A join
        // performs type checking even where its output is discarded.
        if requirement.args.iter().all(is_closed) && requirement.assoc.is_empty() {
            return Ok(());
        }
    }
    out.push(Rc::new(requirement));
    Ok(())
}

/// Lower a [`ChlStmt::Try`] to a [`TypedExprNode::Try`] (`docs/chl-spec.md`, "Exceptions").
/// Each clause binds its exception in its own body only, under the name it writes or an
/// inaccessible one, as a `match` arm binds its payload.
fn lower_try(
    span: chl_parser::ast::Span,
    body: &[Spanned<ChlStmt>],
    handlers: &[chl_parser::ast::ExceptClause],
    outer_bindings: &HashSet<String>,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    lower_try_over(
        span,
        body,
        handlers,
        outer_bindings,
        ctx,
        |body, scope, ctx| lower_stmts_inner(body, scope, ctx, false),
    )
}

/// [`lower_try`] with a caller-selected block policy, as [`lower_match_over`] takes one: a
/// value block and a loop body's statement chain lower their blocks differently.
pub(super) fn lower_try_over(
    span: chl_parser::ast::Span,
    body: &[Spanned<ChlStmt>],
    handlers: &[chl_parser::ast::ExceptClause],
    outer_bindings: &HashSet<String>,
    ctx: &mut LoweringContext,
    mut lower_body: impl FnMut(
        &[Spanned<ChlStmt>],
        &HashSet<String>,
        &mut LoweringContext,
    ) -> Result<Expr, LoweringError>,
) -> Result<Expr, LoweringError> {
    let body = lower_body(body, outer_bindings, ctx)?;
    let mut lowered = Vec::with_capacity(handlers.len());
    for h in handlers {
        let catches = lower_type_expr(&h.ty, ctx)?;
        let binder = match &h.binding {
            Some(name) => name.node.to_string(),
            None => ctx.fresh_ignored_payload(),
        };
        let mut scope = outer_bindings.clone();
        scope.insert(binder.clone());
        let handler_body =
            ctx.with_shadowed(vec![binder.clone()], |ctx| lower_body(&h.body, &scope, ctx))?;
        lowered.push(crate::ccl::expr::Handler {
            catches,
            binding: TypedBinding {
                parameter_mode: Default::default(),
                name: binder.into(),
                occurrence: h
                    .binding
                    .as_ref()
                    .map_or_else(Occurrence::mint, |name| ctx.occurrence_at(name.span)),
                ty: Type::Hole,
                user_annotation: None,
                transparency: BindingTransparency::Transparent,
                site: None,
            },
            body: handler_body,
        });
    }
    Ok(ctx.tag_image(
        Expr::new(TypedExprNode::Try {
            body: Box::new(body),
            handlers: lowered,
        }),
        span,
    ))
}

/// Lower a CHL type *expression* to a CCL [`Type`].
///
/// Recognised forms:
/// - Capitalized primitive names (`Caps` means type — `docs/chl-spec.md`):
///   `Int`, `UInt`, `String`, `Bool` → [`Type::Base`].
/// - A type alias declared by an enclosing block ([`pre_declare_type_aliases`]),
///   which resolves to the type it names.
/// - The wildcard `_` → [`Type::Hole`] ("infer this slot" — inference
///   normalizes an annotation `Hole` to a fresh variable, so the slot is
///   unconstrained; see `bind_annotation`).
/// - Type application `List(T)` — a type constructor applied to argument types.
///   Application is parenthesised at both the term and type level
///   (`docs/chl-spec.md`).
/// - A record type `{name: T, …}` and a tuple type `{T, U}`
///   (`Expr::BraceGroup`), including the one-element `{T,}` — the trailing
///   comma is what makes it a product, and the parser rejects a comma-free
///   `{T}`.
/// - A variant type `` {`a | `b{Int}} `` — the same brace group, told apart from
///   a tuple type by its arms' backticks.
/// - The empty group `{}` — the unit type, `Unit`.
/// - A function type `T => U` — a [`Type::Fun`] compute function
///   (`docs/chl-spec.md`, "6. Types (informal sketch)").
pub(super) fn lower_type_expr(
    annotation: &Spanned<ChlExpr>,
    ctx: &mut LoweringContext,
) -> Result<Type, LoweringError> {
    let ty = lower_type_expr_or_poly(annotation, ctx)?;
    if matches!(ty, Type::Poly(_)) {
        return Err(LoweringError::unsupported(
            annotation.span,
            "a polymorphic type is written only as a whole `let` annotation or as an \
             alias of one; inside another type it would be a higher-rank type, which is \
             not supported",
        ));
    }
    Ok(ty)
}

/// [`lower_type_expr`], admitting a polymorphic type `forall (T) V` at the root: the
/// one form a `let` annotation and an alias's right-hand side may take that no
/// other type position may (`docs/chl-spec.md`, "Polymorphic type annotations").
/// Every nested position lowers through `lower_type_expr`, so a
/// polymorphic type inside another type, written or reached through an alias, is
/// refused there.
///
/// A written type's root is where a place type may stand, and nowhere else: one nested in another
/// type is refused here (`docs/chl-spec.md`, "Places and values").
pub(super) fn lower_type_expr_or_poly(
    annotation: &Spanned<ChlExpr>,
    ctx: &mut LoweringContext,
) -> Result<Type, LoweringError> {
    ctx.type_depth += 1;
    let lowered = lower_type_expr_inner(annotation, ctx);
    ctx.type_depth -= 1;
    let mut ty = lowered?;
    if !ctx.declaring_nominal_types
        && (ctx.type_depth == 0
            || matches!(annotation.node, ChlExpr::Name(_) | ChlExpr::Qualified(_)))
    {
        nominal::complete_omitted_arguments(&mut ty, &mut |_| Type::Hole);
    }
    if ctx.type_depth == 0 {
        refuse_misplaced_place(&ty, true, annotation.span)?;
    }
    Ok(ty)
}

/// Lower the value type of a `Mut(…)` or `Feed(…)` written apart from it, which is no place's
/// position: a place type is part of no other type.
pub(super) fn place_value_type(
    value: &Spanned<ChlExpr>,
    ctx: &mut LoweringContext,
) -> Result<Type, LoweringError> {
    let ty = lower_type_expr(value, ctx)?;
    refuse_misplaced_place(&ty, false, value.span)?;
    Ok(ty)
}

/// Refuse a place type in `ty` standing where none may ([`crate::ccl::place::misplaced`]);
/// `at_top` says whether `ty` is itself in a place's position.
pub(super) fn refuse_misplaced_place(
    ty: &Type,
    at_top: bool,
    span: Span,
) -> Result<(), LoweringError> {
    match crate::ccl::place::misplaced(ty, at_top) {
        Some(place) => Err(LoweringError::unsupported(
            span,
            crate::ccl::place::nested_place_message(&crate::ccl::chl_print::chl_type(place)),
        )),
        None => Ok(()),
    }
}

fn lower_type_expr_inner(
    annotation: &Spanned<ChlExpr>,
    ctx: &mut LoweringContext,
) -> Result<Type, LoweringError> {
    let open_tuples = std::mem::take(&mut ctx.open_tuples);
    // A position that keeps the bound on the right of its check.
    let covariant = |child: &Spanned<ChlExpr>, ctx: &mut LoweringContext| {
        ctx.open_tuples = match open_tuples {
            OpenTuples::Refused => OpenTuples::Refused,
            OpenTuples::Bound => OpenTuples::Bound,
            OpenTuples::TypeParameterBound | OpenTuples::UnderTypeParameterBound => {
                OpenTuples::UnderTypeParameterBound
            }
        };
        lower_type_expr(child, ctx)
    };
    match &annotation.node {
        // A primitive (`Int`), a type alias, or the wildcard `_`. A lone name is
        // never a variant: a tag is written with its backtick wherever it appears.
        // An alias is substituted by the type it names, so no alias survives this
        // function and nothing downstream of lowering knows the name.
        ChlExpr::Name(id) => {
            if let Some(ty) = name_type(id.as_str()) {
                return Ok(ty);
            }
            if ctx.unavailable_use(id, annotation.span)?.is_some() {
                return Ok(Type::Hole);
            }
            if ctx.family_params.iter().any(|f| &f.param.spelling == id) {
                return Err(LoweringError::unsupported(
                    annotation.span,
                    format!(
                        "`{id}` is a family parameter, a type for each value it ranges over: \
                         apply it to a binder, `{id}(k)`, or pass it to a family parameter"
                    ),
                ));
            }
            if clause_bound(id).is_some() {
                return Err(LoweringError::unsupported(
                    annotation.span,
                    format!(
                        "`{id}` bounds a type parameter standing for a clause, as in \
                         `E <: Effect`; no value has it as its type"
                    ),
                ));
            }
            match ctx.type_alias(id.as_str(), annotation.span) {
                AliasAt::InScope(AliasType::Type(ty)) => Ok(ty.clone()),
                AliasAt::InScope(AliasType::Module(_)) => Err(module_type_as_value_type(
                    annotation.span,
                    &format!("`{id}`"),
                )),
                AliasAt::Below => Err(LoweringError::unsupported(
                    annotation.span,
                    format!(
                        "`{id}` is declared below this use: a type alias is in scope from its \
                         statement to the end of its block"
                    ),
                )),
                AliasAt::Undeclared => match ctx.nominal_type(id.as_str()) {
                    Some(decl) => {
                        ctx.resolved_nominal(annotation.span, id, &decl);
                        nominal_application(annotation.span, decl, &[], ctx)
                    }
                    None => Err(LoweringError::unsupported(
                        annotation.span,
                        format!("unknown type annotation: {id}"),
                    )),
                },
            }
        }
        // An associated type of the instance a requirement names, `a::Output`
        // (`docs/chl-spec.md`, "Trait requirements"). The requirement's name shadows a
        // module of that name.
        ChlExpr::Qualified(q) if traits::reads_named_requirement(q, ctx) => {
            let instance = traits::named_requirement(q, ctx)?;
            let member = q.name.node.as_str();
            match instance.trait_.assoc_named(member) {
                Some(assoc) => match instance.assoc.iter().find(|(n, _)| *n == assoc) {
                    Some((_, ty)) => Ok(ty.clone()),
                    None => Err(LoweringError::internal(
                        annotation.span,
                        format!(
                            "`{}::{member}` is an associated type of a requirement whose clause \
                             gives it no type parameter; only a `def`'s or an `instance`'s \
                             `requires` clause names one yet",
                            q.qualifier[0].node
                        ),
                    )),
                },
                None => Err(LoweringError::unsupported(
                    q.name.span,
                    format!(
                        "`{}` is an instance of `{}`, which associates no type named `{member}`",
                        q.qualifier[0].node, instance.trait_
                    ),
                )),
            }
        }
        // A type member of another module (`docs/chl-spec.md`, "9.6 Qualified
        // references"). One whose module has errors of its own names no type, and
        // stands for any.
        ChlExpr::Qualified(q) if let Some(decl) = qualified_nominal(q, annotation.span, ctx)? => {
            nominal_application(annotation.span, decl, &[], ctx)
        }
        ChlExpr::Qualified(q) => match ctx.type_member(q, annotation.span)? {
            Some(AliasType::Type(ty)) => Ok(ty),
            Some(AliasType::Module(_)) => Err(module_type_as_value_type(
                annotation.span,
                &format!("`{}`", crate::ccl::names::QualifiedName::of(q)),
            )),
            None => Ok(Type::Hole),
        },
        ChlExpr::ModuleType(_) => Err(module_type_as_value_type(annotation.span, "`Module{…}`")),
        // Type application `List(T)`: a type constructor applied to argument
        // types. Application uses parentheses at both levels
        // (`docs/chl-spec.md`).
        ChlExpr::Call { func, args } => {
            if let ChlExpr::Name(name) = &func.node
                && ctx.unavailable_use(name, func.span)?.is_some()
            {
                return Ok(Type::Hole);
            }
            if let ChlExpr::Qualified(q) = &func.node
                && let Some(decl) = qualified_nominal(q, func.span, ctx)?
            {
                return nominal_application(annotation.span, decl, args, ctx);
            }
            let head = type_ctor_head(func)?;
            if let Some(f) = ctx.family_params.iter().find(|f| f.param.spelling == head) {
                let param = Rc::clone(&f.param);
                return family_application(annotation.span, &param, args, ctx);
            }
            match ctx.nominal_type(head) {
                Some(decl) => {
                    ctx.resolved_nominal(func.span, head, &decl);
                    nominal_application(annotation.span, decl, args, ctx)
                }
                None => lower_type_application(annotation.span, head, args, ctx),
            }
        }
        // Record type `{name: T, …}`.
        ChlExpr::BraceRecord(fields) => {
            let mut out = Vec::with_capacity(fields.len());
            for field in fields {
                out.push((
                    ctx.label(&field.qualifier, &field.name, field.name_span)?,
                    covariant(&field.value, ctx)?,
                ));
            }
            Ok(Type::Record(out))
        }
        // The **empty** group `{}` is the **unit type** — not a zero-field
        // product, of which there is none: a product with no fields is unit,
        // and `Tuple([])` is not a valid type (see `docs/chl-spec.md`, "6.6 The
        // empty product is unit").
        ChlExpr::BraceGroup(parts) if parts.is_empty() => Ok(Type::Base(BaseType::Unit)),
        // A colon-free brace group is a tuple type `{T, U}` — and `{T,}` for one
        // element, the trailing comma being what makes it a product — unless its
        // content is a `|`-chain of tags, which makes it the variant type
        // `` {`a | `b} ``. The two forms share a bracket and are told apart by
        // the backtick, the same marker that makes a tag a tag everywhere else.
        //
        // `|` lexes as the logical-or operator, so a chain arrives as nested
        // `BinOp` nodes. The readings never collide: in *type* position there is
        // no boolean to disjoin, and the arms are backticked.
        ChlExpr::BraceGroup(parts) => match parts.as_slice() {
            [only] if only.node.is_variant_arms() => lower_variant_type(only, ctx),
            // Arms are `|`-separated; a comma would make this a tuple *of*
            // variant types, which is a different type and almost never meant.
            _ if parts.iter().any(|p| p.node.is_variant_arms()) => Err(LoweringError::unsupported(
                annotation.span,
                "a variant type separates its arms with `|`: `` {`a | `b{Int}} ``",
            )),
            // An open tuple `{T, ..}`: the parser puts `..` last, after a position.
            [positions @ .., rest] if matches!(rest.node, ChlExpr::Rest) => {
                match open_tuples {
                    OpenTuples::Bound | OpenTuples::TypeParameterBound => {}
                    OpenTuples::Refused => {
                        return Err(LoweringError::unsupported(
                            annotation.span,
                            "an open tuple `{T, ..}` is a bound, not a type: no value has it, \
                             because a tuple value has one width. Write it after `<:`: as a \
                             type parameter's bound (`U <: {T, ..}`), or on a parameter or a \
                             binding (`t <: {T, ..}`), where it may also be a tuple or record \
                             component or a function's result",
                        ));
                    }
                    OpenTuples::UnderTypeParameterBound => {
                        return Err(LoweringError::unsupported(
                            annotation.span,
                            "in a type parameter's bound, an open tuple `{T, ..}` is the whole \
                             bound: what the definition reads through the parameter has the \
                             bound's types, and no value has an open tuple's. Bound a type \
                             parameter of its own by it and name that here: \
                             `B <: {T, ..}, U <: {p: B}`",
                        ));
                    }
                }
                let mut out = Vec::with_capacity(positions.len());
                for part in positions {
                    out.push(covariant(part, ctx)?);
                }
                Ok(Type::OpenTuple(out))
            }
            // A product naming its components, `{(i: A), (j: B(i)), C}`: each component may
            // read the ones named before it, a dependent tuple
            // (`docs/chl-spec.md`, "Named components").
            _ if parts
                .iter()
                .any(|p| matches!(p.node, ChlExpr::TypeBinder { .. })) =>
            {
                let components = lower_named_components(parts, ctx)?;
                Ok(product(components))
            }
            _ => {
                let mut out = Vec::with_capacity(parts.len());
                for part in parts {
                    out.push((None, covariant(part, ctx)?));
                }
                Ok(product(out))
            }
        },
        // Refinement type `{T where p}` (`docs/chl-spec.md`, "6.4 Refinement
        // syntax"): the base type refined by a `Bool` predicate over the
        // anonymous subject `_`. The subject lowers to the reserved binder
        // `__elem` (`REFINEMENT_BINDER`), so the stored predicate is a bare
        // `Bool` term with `__elem` free — the same shape a singleton or a
        // `groupby` refinement carries. Discharge of the predicate is the
        // solver's structural refinement subsumption; this only builds the type.
        //
        // A written base that is itself a refinement (`{{Int where p} where q}`)
        // merges into one set rather than nesting: the two predicates restrict
        // the same element, so the nesting the source spells carries nothing the
        // set does not.
        ChlExpr::BraceRefinement { base, predicate } => {
            let base_ty = lower_type_expr(base, ctx)?;
            let pred = ctx.with_in_refinement_predicate(|ctx| lower_expr(predicate, ctx))?;
            Ok(Type::refined_one(
                base_ty,
                crate::ccl::Refinement::born(crate::ccl::ty::HeldTerm::new(pred)),
            ))
        }
        // A variant type is delimited, so its arms are never bare: without the
        // braces there is nothing to say where the `|`-chain ends. A `|` in type
        // position has no other reading — CHL has no union *of types* — so the
        // same message serves whether or not the operands are tags.
        ChlExpr::VariantCtor { .. }
        | ChlExpr::BinOp {
            op: ChlBinOp::LogicalOr,
            ..
        } => Err(LoweringError::unsupported(
            annotation.span,
            "a variant type is written in braces, and its arms are backticked tags: \
             `` {`a | `b{Int}} ``",
        )),
        // A function type `T => U` (`docs/chl-spec.md`, "6. Types (informal
        // sketch)"). The arrow is the compute arrow `⇒` ([`FunKind::Compute`]) — the
        // funkind a `def`/lambda produces — so an annotated binding
        // `f: (Int => Int) = \x -> …` matches its value. `Type::fun` builds the
        // non-dependent form (`FunBinder::None`): the surface has no binder to make it a Pi
        // type.
        //
        // A function value's trait requirements are resolved where it is made, so its type's
        // `requires` clause names only context; a polymorphic type's trait requirements are
        // split off its body's clause before the body lowers (`split_forall_clause`).
        // A parenthesised binder `(k: K) |=> V(k)` binds the domain's value in the codomain
        // (`docs/chl-spec.md`, "Family parameters").
        ChlExpr::FunctionType {
            domain,
            arrow,
            codomain,
            requires,
            causes,
        } if matches!(domain.node, ChlExpr::TypeBinder { .. }) => {
            let ChlExpr::TypeBinder { name, ty } = &domain.node else {
                unreachable!("matched a binder")
            };
            refuse_misannotated_type_binder(name, ty)?;
            if *arrow == chl_parser::ast::Arrow::Data {
                refuse_collection_clauses(requires, causes)?;
            }
            let domain = lower_type_expr(ty, ctx)?;
            let fun_kind = match arrow {
                chl_parser::ast::Arrow::Compute => crate::ccl::FunKind::Compute,
                chl_parser::ast::Arrow::Data => collection_kind_for_domain(&domain),
            };
            let codomain = under_type_binders(&[(name, domain.clone())], codomain, ctx)?;
            let ty = Type::Fun {
                binder: crate::ccl::FunBinder::Whole(Name::fresh(name.node.clone())),
                fun_kind,
                domain: Box::new(domain),
                codomain: Box::new(codomain),
                capabilities: crate::ccl::capabilities::Capabilities::none(),
            };
            match arrow {
                chl_parser::ast::Arrow::Compute => {
                    let params = crate::ccl::FunBinder::Whole(Name::raw(name.node.clone()));
                    with_written_clauses(ty, &params, requires, causes, annotation.span, ctx)
                }
                chl_parser::ast::Arrow::Data => Ok(ty),
            }
        }
        // A function of a parameter list, `(a: A, B) => C(a)` or `() => C`: a function taking
        // as many arguments as the list is long, the codomain reading each parameter the list
        // names (`docs/chl-spec.md`, "Parameter lists"). A collection is keyed by one value.
        ChlExpr::FunctionType {
            domain,
            arrow,
            codomain,
            requires,
            causes,
        } if matches!(domain.node, ChlExpr::Tuple(_)) => {
            let ChlExpr::Tuple(entries) = &domain.node else {
                unreachable!("matched a parameter list")
            };
            if entries.len() == 1 {
                return Err(LoweringError::unsupported(
                    domain.span,
                    "a one-parameter type is A => C; write {A,} => C for one tuple parameter",
                ));
            }
            if *arrow == chl_parser::ast::Arrow::Data {
                return Err(LoweringError::unsupported(
                    domain.span,
                    "a collection is keyed by one value, not a parameter list: key it by a \
                     tuple, `{K1, K2} |=> V`",
                ));
            }
            let params: Vec<(Name, Type)> = lower_named_components(entries, ctx)?
                .into_iter()
                .map(|(name, ty)| {
                    // A parameter the list does not name is read by none.
                    let name = name.map_or_else(|| Name::fresh("_"), |n| Name::raw(n.node));
                    (name, ty)
                })
                .collect();
            let scope = params.iter().map(|(name, ty)| (name.base(), ty));
            let codomain = ctx.with_type_binders(scope, |ctx| lower_type_expr(codomain, ctx))?;
            let (names, _) = written_function_binder(&annotation.node);
            let ty = Type::fun_of_params(params, codomain, crate::ccl::FunKind::Compute);
            with_written_clauses(ty, &names, requires, causes, annotation.span, ctx)
        }
        // A function of a product naming its components, `{(a: A), (b: B(a))} => C(a, b)`:
        // one parameter, a tuple, whose components the codomain reads each by its name.
        ChlExpr::FunctionType {
            domain,
            arrow,
            codomain,
            requires,
            causes,
        } if matches!(&domain.node, ChlExpr::BraceGroup(parts)
            if parts.iter().any(|p| matches!(p.node, ChlExpr::TypeBinder { .. }))) =>
        {
            let ChlExpr::BraceGroup(parts) = &domain.node else {
                unreachable!("matched a brace group")
            };
            if *arrow == chl_parser::ast::Arrow::Data {
                refuse_collection_clauses(requires, causes)?;
            }
            let components = lower_named_components(parts, ctx)?;
            let fun_kind = match arrow {
                chl_parser::ast::Arrow::Compute => crate::ccl::FunKind::Compute,
                chl_parser::ast::Arrow::Data => crate::ccl::FunKind::Data(None),
            };
            // The codomain reads the components by their names.
            let names: Vec<Option<Name>> = components
                .iter()
                .map(|(n, _)| n.as_ref().map(|n| Name::raw(n.node.clone())))
                .collect();
            let scope = components
                .iter()
                .filter_map(|(n, ty)| n.as_ref().map(|n| (n.node.as_str(), ty)));
            let codomain = ctx.with_type_binders(scope, |ctx| lower_type_expr(codomain, ctx))?;
            let domain = product(components);
            // The one input is the tuple, read whole, and a component's name reads its
            // projection: `{(a: A), (b: B(a))} => C(a)` is `(p: {(a: A), (b: B(a))}) => C(p.0)`.
            // Closed, a read of component `𝑗` is `PiRef { component: Some(𝑗) }` under the whole
            // binder, which opening reads as `p.𝑗`, so the names close straight to it.
            let names = crate::ccl::FunBinder::Parameters(names);
            let codomain = crate::ccl::subst::close_at_binder(
                &mut Closed::default(),
                &names,
                &codomain,
                crate::ccl::Ids::Fresh,
            );
            let binder = if crate::ccl::subst::references_enclosing_function(&codomain) {
                crate::ccl::FunBinder::Whole(Name::fresh("p"))
            } else {
                crate::ccl::FunBinder::None
            };
            let ty = Type::Fun {
                binder,
                fun_kind,
                domain: Box::new(domain),
                codomain: Box::new(codomain),
                capabilities: crate::ccl::capabilities::Capabilities::none(),
            };
            match arrow {
                // A clause's key names a parameter, and this function's one parameter is the
                // tuple: a key naming one of its components is refused, not read as a
                // projection, as a `def`'s clause cannot key by one either.
                chl_parser::ast::Arrow::Compute => {
                    let ty = with_written_clauses(
                        ty,
                        &crate::ccl::FunBinder::None,
                        requires,
                        causes,
                        annotation.span,
                        ctx,
                    )?;
                    let Type::Fun { capabilities, .. } = &ty else {
                        unreachable!("clauses annotate a function")
                    };
                    let mut component = None;
                    if let Some(set) = capabilities.stated_set() {
                        set.any_key(|key| {
                            if !names.names().any(|name| name == key) {
                                return false;
                            }
                            component = Some(key.clone());
                            true
                        });
                    }
                    match component {
                        Some(key) => Err(LoweringError::unsupported(
                            annotation.span,
                            format!(
                                "a clause's key names a parameter, and `{0}` is a component of \
                                 the one tuple this function takes: a parameter list \
                                 `({0}: …, …) => …` takes `{0}` as a parameter",
                                key.base()
                            ),
                        )),
                        None => Ok(ty),
                    }
                }
                chl_parser::ast::Arrow::Data => Ok(ty),
            }
        }
        ChlExpr::TypeBinder { name, .. } => Err(LoweringError::unsupported(
            annotation.span,
            format!(
                "`{0}: K` binds a value only as a function type's domain, `({0}: K) |=> V({0})`, \
                 as a component of a product, `{{({0}: K), V({0})}}`, or as a family's \
                 parameter, `\\{0}: K -> V`",
                name.node
            ),
        )),
        ChlExpr::Lambda { .. } => Err(LoweringError::unsupported(
            annotation.span,
            "a family, `\\k: K -> V`, is written as the argument of a family parameter, \
             `V: K => Type`, or as `FullMap`'s value type",
        )),
        ChlExpr::FunctionType {
            domain,
            arrow: chl_parser::ast::Arrow::Compute,
            codomain,
            requires,
            causes,
        } => {
            let ty = Type::fun(lower_type_expr(domain, ctx)?, covariant(codomain, ctx)?);
            with_written_clauses(
                ty,
                &crate::ccl::FunBinder::None,
                requires,
                causes,
                annotation.span,
                ctx,
            )
        }
        // A data-function type `T |=> U`, a collection over `T` (`docs/chl-spec.md`,
        // "6.3 Direction: collection types [Decided]"). A sum is a data function whose
        // domain is its witness, so a bare `_` domain admits a sum as well as a plain
        // collection, and its funkind is a hole. Any written domain, a type parameter
        // included, names a type, which no witness is, so it makes a plain collection.
        // A collection requires and causes nothing, so it states no clause.
        ChlExpr::FunctionType {
            domain,
            arrow: chl_parser::ast::Arrow::Data,
            codomain,
            requires,
            causes,
        } => {
            refuse_collection_clauses(requires, causes)?;
            let domain = lower_type_expr(domain, ctx)?;
            let fun_kind = collection_kind_for_domain(&domain);
            // A binder as `FullMap(K, V)` has (`Type::full_map_of`): a value whose codomain
            // reads its key, as a group-by's does, fills a hole in `V` under it.
            Ok(Type::pi_kinded(
                Name::fresh("__map_k"),
                domain,
                lower_type_expr(codomain, ctx)?,
                fun_kind,
            ))
        }
        ChlExpr::Tuple(_) => Err(LoweringError::unsupported(
            annotation.span,
            "a tuple type is written with braces: `{T, U}`",
        )),
        // A comparison in type position is a refinement's predicate written
        // without its braces. `Int | _ >= 0` parses this way rather than as a
        // `|`-chain, because comparison binds looser than `|`, so the arm above
        // never sees it.
        ChlExpr::Compare { .. } => Err(LoweringError::unsupported(
            annotation.span,
            "a comparison is a refinement's predicate, and a refinement is written in \
             braces with `where`: `{Int where _ >= 0}`",
        )),
        ChlExpr::Forall {
            type_params,
            body,
            requires,
        } => {
            // The clause after the body's codomain is the polymorphic type's one clause: its
            // trait requirements are the `Poly`'s, and its context requirements the
            // function type's (`docs/chl-spec.md`, "Writing requirements and effects"). An
            // item may name a type parameter, so the clause splits with them in scope.
            let snapshot = ctx.snapshot_type_aliases();
            let scoped = ctx.type_param_scope();
            let poly = declare_type_params(type_params, ctx).and_then(|mut params| {
                let (body, requires) = split_forall_clause(body, requires, ctx);
                let (arguments, annotations) = written_function_binder(&body.node);
                let (requires, capability_scheme) = lower_catch_bounds(requires, &arguments, ctx)?;
                let lowered = lower_function_requirements(
                    &requires,
                    &mut params,
                    &arguments,
                    &annotations,
                    ctx,
                )?;
                // The body reads the associated types of the requirements the clause names.
                let in_scope = ctx.named_requirements.len();
                ctx.named_requirements.extend(lowered.named);
                let body = lower_type_expr(&body, ctx);
                ctx.named_requirements.truncate(in_scope);
                let mut body = body?;
                if !lowered.ordering.is_empty() {
                    let Type::Fun { capabilities, .. } = &mut body else {
                        return Err(LoweringError::unsupported(
                            lowered.ordering[0].0,
                            "an ordering requirement belongs to a function's context clause",
                        ));
                    };
                    let mut written = capabilities
                        .clause()
                        .expect("a lowered function type has a written clause")
                        .clone();
                    written
                        .set
                        .requires
                        .extend(lowered.ordering.into_iter().map(|(_, order)| order));
                    *capabilities = crate::ccl::capabilities::Capabilities::from_clause(written)
                        .close_written_keys(&arguments);
                }
                if (lowered.traits.iter().any(|r| r.reads_function_argument())
                    || lowered.subtypes.iter().any(|r| r.reads_function_argument())
                    || capability_scheme.reads_function_argument())
                    && let Type::Fun { binder, .. } = &mut body
                    && binder.names().next().is_none()
                {
                    *binder = arguments.map_names(Name::fresh_like);
                }
                Ok(Type::Poly(std::rc::Rc::new(crate::ccl::ty::PolyType {
                    subtypes: lowered.subtypes,
                    result_barriers: Vec::new(),
                    memberships: Vec::new(),
                    function_kinds: Default::default(),
                    capability_scheme,
                    params,
                    requires: lowered.traits,
                    body,
                })))
            });
            ctx.end_type_params(scoped);
            ctx.restore_type_aliases(snapshot);
            poly
        }
        // A type the parser could not read, which its parse error reports.
        ChlExpr::Error => Err(LoweringError::parse_hole(annotation.span)),
        other => Err(LoweringError::unsupported(
            annotation.span,
            format!("{} is not a type", describe_type_form(other)),
        )),
    }
}

fn written_function_binder(
    body: &ChlExpr,
) -> (crate::ccl::FunBinder, Vec<(Name, &Spanned<ChlExpr>)>) {
    use crate::ccl::FunBinder;

    let ChlExpr::FunctionType { domain, .. } = body else {
        return (FunBinder::None, Vec::new());
    };
    match &domain.node {
        ChlExpr::TypeBinder { name, ty } => {
            let name = Name::raw(name.node.clone());
            (FunBinder::Whole(name.clone()), vec![(name, ty)])
        }
        ChlExpr::Tuple(entries) => {
            let mut annotations = Vec::new();
            let names = entries
                .iter()
                .map(|entry| {
                    let ChlExpr::TypeBinder { name, ty } = &entry.node else {
                        return None;
                    };
                    let name = Name::raw(name.node.clone());
                    annotations.push((name.clone(), ty.as_ref()));
                    Some(name)
                })
                .collect();
            (FunBinder::Parameters(names), annotations)
        }
        _ => (FunBinder::None, Vec::new()),
    }
}

/// A polymorphic type's body and its trait requirements: those written after the `forall`'s
/// body, and the trait requirements of the clause after its function type's codomain, which
/// the parser gives the arrow. The body keeps its context requirements.
fn split_forall_clause(
    body: &Spanned<ChlExpr>,
    requires: &[Spanned<Requirement>],
    ctx: &LoweringContext,
) -> (Spanned<ChlExpr>, Vec<Spanned<Requirement>>) {
    let mut body = body.clone();
    let mut all = Vec::new();
    if let ChlExpr::FunctionType {
        requires: inner, ..
    } = &mut body.node
    {
        let (context, traits): (Vec<_>, Vec<_>) = std::mem::take(&mut inner.items)
            .into_iter()
            .chain(requires.iter().cloned())
            .partition(|r| clauses::is_context_item(r, ctx));
        if context.is_empty() && inner.only.is_none() {
            inner.span = None;
        } else if inner.span.is_none() {
            inner.span = context.first().map(|r| r.span);
        }
        inner.items = context;
        all.extend(traits);
    } else {
        all.extend_from_slice(requires);
    }
    (body, all)
}

/// The error of a Module type, spelled `what`, written at `span` where a value's
/// type stands (`docs/chl-spec.md`, "9.8 Module types").
fn module_type_as_value_type(span: Span, what: &str) -> LoweringError {
    LoweringError::unsupported(
        span,
        format!(
            "{what} is a Module type, the type of a module, and no value has one: it is \
             written as a parameter's type, an alias, or a member of another Module type"
        ),
    )
}

/// The Module type whose entries are `fields` (`docs/chl-spec.md`, "9.8 Module
/// types"), declaring each type member as an alias for the entries after it.
fn lower_module_type(
    fields: &[ModuleTypeEntry],
    ctx: &mut LoweringContext,
) -> Result<ModuleType, LoweringError> {
    let mut module = ModuleType {
        types: Vec::new(),
        entries: Vec::new(),
    };
    for field in fields {
        if !field.qualifier.is_empty() {
            return Err(LoweringError::unsupported(
                field.name_span,
                "a Module type's entry names a member of the module, which takes no qualifier",
            ));
        }
        if module.entry(&field.name).is_some() || module.type_entry(&field.name).is_some() {
            return Err(LoweringError::unsupported(
                field.name_span,
                format!("`{}` is named twice in this Module type", field.name),
            ));
        }
        if is_type_name(&field.name) {
            let form = match field.form {
                EntryForm::Exact => TypeEntryForm::Exact(lower_type_expr(&field.value, ctx)?),
                EntryForm::Bounded => TypeEntryForm::Abstract {
                    param: crate::ccl::ty::TypeParam::declared(field.name.as_str()),
                    bound: Some(lower_type_expr(&field.value, ctx)?),
                },
                EntryForm::Annotated => TypeEntryForm::Abstract {
                    param: crate::ccl::ty::TypeParam::declared(field.name.as_str()),
                    bound: lower_entry_kind(field, ctx)?,
                },
            };
            let entry = TypeEntry {
                name: field.name.clone(),
                form,
            };
            ctx.declare_type_throughout(
                field.name.as_str(),
                Some(field.name_span),
                AliasType::Type(entry.written()),
            );
            module.types.push(entry);
            continue;
        }
        if field.form != EntryForm::Annotated {
            return Err(LoweringError::unsupported(
                field.name_span,
                format!(
                    "`{0}` is a value member, written `{0}: T`: `=` and `<:` state a type \
                     member",
                    field.name
                ),
            ));
        }
        // A place is never public, so no module could supply one for the entry.
        if matches!(&field.value.node, ChlExpr::Call { func, .. }
            if matches!(&func.node, ChlExpr::Name(head) if head == "Mut" || head == "Feed"))
        {
            return Err(LoweringError::unsupported(
                field.value.span,
                format!(
                    "`{}` is a place, and a Module entry cannot be one: a module exports a \
                     value read or an input function instead",
                    field.name
                ),
            ));
        }
        let ty = lower_alias_type(&field.value, ctx)?;
        module.entries.push(ModuleEntry {
            name: field.name.clone(),
            ty,
        });
    }
    Ok(module)
}

/// The bound the kind of the type member `Name: K`, `field`, gives it: none
/// for `Type`, and `T` for `SubtypesOf(T)` (`docs/chl-spec.md`, "Kinds and
/// bounds"). Every other kind is refused.
fn lower_entry_kind(
    field: &ModuleTypeEntry,
    ctx: &mut LoweringContext,
) -> Result<Option<Type>, LoweringError> {
    match &field.value.node {
        ChlExpr::Name(kind) if kind == "Type" => Ok(None),
        ChlExpr::Call { func, args } if matches!(&func.node, ChlExpr::Name(kind) if kind == "SubtypesOf") => {
            match args.as_slice() {
                [bound] => Ok(Some(lower_type_expr(bound, ctx)?)),
                _ => Err(LoweringError::unsupported(
                    field.value.span,
                    "`SubtypesOf` takes one type",
                )),
            }
        }
        _ => Err(LoweringError::unsupported(
            field.value.span,
            format!(
                "`{0}: …` states the kind of the type member `{0}`, `Type` or `SubtypesOf(T)`: \
                 write `{0} = T` for a member that is `T`",
                field.name
            ),
        )),
    }
}

/// What `annotation` names where a Module type may stand: a parameter's
/// annotation, an alias's right-hand side, and an entry of a Module type. A
/// Module type, written or through an alias, is a [`ModuleType`]; anything else
/// is a type, lowered by [`lower_type_expr_or_poly`].
pub(super) fn lower_alias_type(
    annotation: &Spanned<ChlExpr>,
    ctx: &mut LoweringContext,
) -> Result<AliasType, LoweringError> {
    match &annotation.node {
        ChlExpr::ModuleType(fields) => {
            // A type member is in scope in the entries after it, as a kind names
            // the type parameters before it.
            let aliases = ctx.snapshot_type_aliases();
            ctx.in_module_type += 1;
            let module = lower_module_type(fields, ctx);
            ctx.in_module_type -= 1;
            ctx.restore_type_aliases(aliases);
            Ok(AliasType::Module(Rc::new(module?)))
        }
        ChlExpr::Name(id) if name_type(id.as_str()).is_none() => {
            match ctx.type_alias(id.as_str(), annotation.span) {
                AliasAt::InScope(AliasType::Module(module)) => {
                    Ok(AliasType::Module(Rc::clone(module)))
                }
                _ => Ok(AliasType::Type(lower_type_expr_or_poly(annotation, ctx)?)),
            }
        }
        ChlExpr::Qualified(q) => Ok(ctx
            .type_member(q, annotation.span)?
            .unwrap_or(AliasType::Type(Type::Hole))),
        _ => Ok(AliasType::Type(lower_type_expr_or_poly(annotation, ctx)?)),
    }
}

/// Name a CHL expression form in the surface's own words.
///
/// The alternative is `{:?}` on the parser AST, which puts a multi-line
/// `Spanned`/`Span` dump in a diagnostic a reader has to look past. Every
/// capitalized `=` routes through [`lower_type_expr`], so a plain typo
/// (`Five = 5`) reaches this and the dump would be the whole message.
fn describe_type_form(e: &ChlExpr) -> &'static str {
    match e {
        ChlExpr::Lit(ChlLit::Int(_)) => "an integer literal",
        ChlExpr::Lit(ChlLit::String(_)) => "a string literal",
        ChlExpr::Lit(ChlLit::Bool(_)) => "a boolean literal",
        ChlExpr::BinOp { .. } | ChlExpr::UnaryOp { .. } => "an arithmetic expression",
        ChlExpr::BoolOp { .. } => "a boolean expression",
        ChlExpr::Compare { .. } => "a comparison",
        ChlExpr::Call { .. } => "a call",
        ChlExpr::Summon { .. } => "a function of an instance",
        ChlExpr::List(_) => "a list",
        ChlExpr::Record(_) => "a record value",
        ChlExpr::Subscript { .. } => "a subscript",
        ChlExpr::Unwrap(_) => "an unwrap",
        ChlExpr::Attribute { .. } => "a field access",
        ChlExpr::IfExp { .. } => "a conditional expression",
        ChlExpr::ListComp(_) | ChlExpr::GenExp(_) => "a comprehension",
        ChlExpr::Yield(_) => "a `yield`",
        ChlExpr::Feed { .. } => "a feed",
        ChlExpr::Borrow(_) => "a borrow",
        ChlExpr::Block(_) => "a block",
        // `Error` is a parser recovery placeholder, which the caller surfaces
        // through `ParseResult::errors` before this message is ever read.
        ChlExpr::Error => "a malformed expression",
        ChlExpr::Qualified(_) => "a qualified name",
        ChlExpr::MethodCall { .. } => "a method call",
        ChlExpr::Rest => unreachable!("the parser builds `..` only last in a brace group"),
        // The forms with their own arms in `lower_type_expr` never reach here.
        ChlExpr::Name(_)
        | ChlExpr::BraceRecord(_)
        | ChlExpr::BraceGroup(_)
        | ChlExpr::BraceRefinement { .. }
        | ChlExpr::ModuleType(_)
        | ChlExpr::FunctionType { .. }
        | ChlExpr::Forall { .. }
        | ChlExpr::Lambda { .. }
        | ChlExpr::TypeBinder { .. }
        | ChlExpr::VariantCtor { .. }
        | ChlExpr::Tuple(_) => "this expression",
    }
}

/// Lower a variant type — **one arm, or a `|`-chain of them** — into a
/// [`Type::Variant`].
///
/// Arms are canonicalized into **name order**, the order the solver materializes a
/// coalesced variant in. Without that, an annotation written in another order would not
/// compare equal to what inference produced.
fn lower_variant_type(
    ann: &Spanned<ChlExpr>,
    ctx: &mut LoweringContext,
) -> Result<Type, LoweringError> {
    let mut arms: Vec<(FieldKey, Type)> = Vec::new();
    collect_variant_arms(ann, &mut arms, ctx)?;
    arms.sort_by(|(a, _), (b, _)| a.cmp(b));
    if let Some(dup) = arms.windows(2).find(|w| w[0].0 == w[1].0) {
        return Err(LoweringError::unsupported(
            ann.span,
            format!(
                "variant type names the tag `{}` twice; each tag carries one payload type",
                dup[0].0
            ),
        ));
    }
    Ok(Type::variant(arms))
}

/// Flatten one arm (or a nested `|`) of a variant type into `arms`.
fn collect_variant_arms(
    ann: &Spanned<ChlExpr>,
    arms: &mut Vec<(FieldKey, Type)>,
    ctx: &mut LoweringContext,
) -> Result<(), LoweringError> {
    match &ann.node {
        ChlExpr::BinOp {
            left,
            op: ChlBinOp::LogicalOr,
            right,
        } => {
            collect_variant_arms(left, arms, ctx)?;
            collect_variant_arms(right, arms, ctx)
        }
        ChlExpr::VariantCtor {
            tag,
            tag_span,
            tag_qualifier,
            payload,
        } => {
            let label = ctx.label(tag_qualifier, tag, *tag_span)?;
            let payload = match payload {
                // A bare tag carries no payload, so its payload type is `Unit` —
                // the same type the bare constructor `` `tag `` injects.
                None => Type::Base(BaseType::Unit),
                // The tag's braces are the payload type's own, so the parser has
                // already resolved the elision and this is an ordinary type
                // expression — `Int` from `` `a{Int} ``, the one-tuple `{Int,}`
                // from `` `a{Int,} ``.
                Some(ChlVariantPayload::Fields(ty)) => lower_type_expr(ty, ctx)?,
                // Parens carry a *value*; an arm in a type names the type its
                // tag stores.
                Some(ChlVariantPayload::Term(_)) => {
                    return Err(LoweringError::unsupported(
                        ann.span,
                        format!(
                            "`(…)` after a tag carries a value; a variant arm's payload \
                             is a type in braces: `` `{tag}{{T}} ``"
                        ),
                    ));
                }
            };
            arms.push((FieldKey::Name(label), payload));
            Ok(())
        }
        _ => Err(LoweringError::unsupported(
            ann.span,
            "a variant type's arms are backticked tags: `` `some{Int} | `none ``",
        )),
    }
}

/// The capitalized names the type language spells that are not base types: the
/// constructors [`lower_type_application`] dispatches on, the head `Mut` resolved
/// ahead of it in [`mut_annotation_value`].
///
/// A new type constructor is added here in the same change that teaches
/// [`lower_type_application`] its head. `builtin_type_names_are_refused` iterates
/// this slice, so the test cannot drift from it; nothing catches a constructor
/// added to [`lower_type_application`] and omitted here.
pub const RESERVED_TYPE_NAMES: &[&str] = &[
    "Array",
    "Box",
    "Collection",
    "Context",
    "Effect",
    "Element",
    "Feed",
    "FullMap",
    "Keys",
    "List",
    "Map",
    "Mut",
    "Cell",
    "Set",
];

/// Whether `name` is a capitalized name the type language already spells, and so
/// is refused as a type-alias target.
///
/// The base types come from [`BaseType::from_keyword`], which is their single
/// source; [`RESERVED_TYPE_NAMES`] carries the rest. An alias name and a built-in
/// name therefore never both resolve.
pub fn is_builtin_type_name(name: &str) -> bool {
    BaseType::from_keyword(name).is_some() || RESERVED_TYPE_NAMES.contains(&name)
}

/// What a capitalized name the language already gives a meaning is, `"type"`, for a
/// declaration that would rebind it. The compiler's traits are `std`'s, and a module's own
/// declaration of one's name shadows the prelude's (`docs/chl-spec.md`, "9.16 The std root").
pub(super) fn reserved_name(name: &str) -> Option<&'static str> {
    if name == "OrderableIfRequiredBy" {
        Some("requirement")
    } else if name == "Codomain" {
        Some("family range")
    } else {
        is_builtin_type_name(name).then_some("type")
    }
}

/// The name and right-hand side of a type-alias statement, or `None` when the
/// assignment binds a value.
///
/// `Item = {price: Int}` declares an alias and `item = …` binds a value; the case
/// of the name is the whole discriminator (`docs/chl-spec.md`, "6.7 Type-alias
/// statements"). A tuple or projected target names no single type and so is never
/// an alias.
pub(super) fn type_alias_decl<'a>(
    target: &'a Spanned<AssignTarget>,
    value: &'a Spanned<ChlExpr>,
) -> Option<(&'a str, &'a Spanned<ChlExpr>)> {
    match &target.node {
        AssignTarget::Name(id) if is_type_name(id.as_str()) => Some((id.as_str(), value)),
        _ => None,
    }
}

/// `body` under the type alias `statement` declares, a
/// [`TypedExprNode::LetType`] over `body`. The alias binds no value, and
/// `pre_declare_type_aliases` has already put its name in scope; the node holds
/// its type where it is declared, which is where uniquify resolves the names
/// its predicates read. A declaration that was refused leaves `body` alone.
pub(super) fn lower_type_alias_decl(
    target: &Spanned<AssignTarget>,
    statement: Span,
    body: Expr,
    ctx: &mut LoweringContext,
) -> Expr {
    let AssignTarget::Name(name) = &target.node else {
        unreachable!("a type alias's target is its name");
    };
    match ctx.declared_type_alias(name, statement) {
        Some(ty) => {
            let declared = Expr::let_type(name.as_str(), ty.clone(), body);
            ctx.tag_image(declared, statement)
        }
        None => body,
    }
}

/// Declare every type alias of a block, in source order, before the block's
/// statements are lowered.
///
/// A forward pass, unlike the statement fold it precedes: blocks lower
/// right-to-left, so an alias declared on reaching its own statement would be
/// invisible to every annotation below it. Each declaration records its
/// statement, and a use sees only the declarations whose statements end before
/// it ([`LoweringContext::type_alias`]), so an alias is in scope from its
/// statement to the end of its block. Running in source order is what holds an
/// alias's right-hand side to the aliases above it — `A = A` and a chain naming
/// an alias declared later are unresolved names here.
///
/// The right-hand side is lowered once, at the declaration, so a refinement
/// predicate sees the scope the alias statement sees. Every use substitutes that
/// type.
///
/// Returns every alias the block got wrong rather than stopping at the first, so
/// the aliases after a rejected one are still declared. Only [`lower_stmts_recovering`]
/// reads past the first: it collects per-statement errors, so at the top level a
/// rejected declaration costs the block its own name and nothing else. Through
/// [`with_block_type_aliases`] the first error aborts the block.
pub(super) fn pre_declare_type_aliases(
    stmts: &[Spanned<ChlStmt>],
    ctx: &mut LoweringContext,
) -> Vec<LoweringError> {
    let mut errors = Vec::new();
    let mut declared: HashSet<&str> = HashSet::new();
    for stmt in stmts {
        errors.extend(pre_declare_type_alias(stmt, &mut declared, ctx));
    }
    errors
}

/// [`pre_declare_type_aliases`] for a module's top level, which also declares
/// its type parameters ([`LoweringContext::declare_type_parameter`]), its
/// Module-typed parameters ([`LoweringContext::declare_module_parameter`]) and
/// its members bound to modules ([`LoweringContext::declare_module_binding`]), and
/// lowers its runs' type arguments ([`LoweringContext::declare_run_types`]),
/// each in source order with the aliases: a type parameter is in scope from its
/// statement down, as an alias is, a parameter's annotation sees the aliases
/// above it, and a run's type arguments see the aliases, parameters and
/// bindings above it.
pub(super) fn pre_declare_module_types(
    stmts: &[Spanned<ChlStmt>],
    ctx: &mut LoweringContext,
) -> Vec<LoweringError> {
    let mut errors = Vec::new();
    let mut declared: HashSet<&str> = HashSet::new();
    for stmt in stmts {
        match &stmt.node {
            ChlStmt::Param {
                name,
                annotation,
                default,
                ..
            } if is_type_name(&name.node) => {
                if let Some(clash) = nominal_type_clash(&name.node, stmt.span, ctx) {
                    errors.push(clash);
                    continue;
                }
                if !declared.insert(name.node.as_str()) {
                    errors.push(LoweringError::unsupported(
                        stmt.span,
                        format!("`{}` is already a type this module declares", name.node),
                    ));
                    continue;
                }
                // The parser refuses an exact annotation on a type parameter, so
                // only a bound is read.
                let bound = annotation
                    .as_ref()
                    .filter(|annotation| annotation.mode == AnnotationMode::Bounded)
                    .map(|annotation| &annotation.ty);
                if let Err(error) =
                    ctx.declare_type_parameter(name, stmt.span, bound, default.as_ref())
                {
                    errors.push(error);
                }
            }
            ChlStmt::Param { .. } => errors.extend(ctx.declare_module_parameter(stmt)),
            ChlStmt::Run {
                path,
                alias,
                args,
                uses,
                ..
            } => {
                if let Some(name) = modules::run_name(path, alias.as_ref()) {
                    errors.extend(ctx.declare_run_types(&name, args, uses));
                }
            }
            ChlStmt::BuiltinType { name, builtin } => {
                errors.extend(pre_declare_builtin_type(name, *builtin, stmt.span, ctx).err());
            }
            _ => {
                errors.extend(pre_declare_type_alias(stmt, &mut declared, ctx));
                errors.extend(ctx.declare_module_binding(stmt));
            }
        }
    }
    errors.extend(ctx.module_binder_errors());
    errors
}

/// The error for `name`, bound at `span` as an alias or a module type parameter, when a
/// `type` in this module already binds it: a module binds a type's name once.
fn nominal_type_clash(name: &str, span: Span, ctx: &LoweringContext) -> Option<LoweringError> {
    let decl = ctx.nominal_type(name)?;
    Some(
        LoweringError::unsupported(
            span,
            format!("`{name}` is declared by a `type` in this module, which binds its name once"),
        )
        .with_related(decl.span, "declared by the `type` here"),
    )
}

/// Declare the type alias `stmt` declares, if it declares one, adding its name
/// to `declared`, the names its block declares a type under so far.
fn pre_declare_type_alias<'a>(
    stmt: &'a Spanned<ChlStmt>,
    declared: &mut HashSet<&'a str>,
    ctx: &mut LoweringContext,
) -> Option<LoweringError> {
    let ChlStmt::Assign { target, value, .. } = &stmt.node else {
        return None;
    };
    let (name, rhs) = type_alias_decl(target, value)?;
    if let Some(what) = reserved_name(name) {
        return Some(LoweringError::unsupported(
            stmt.span,
            format!("`{name}` is a built-in {what} and cannot be given another meaning"),
        ));
    }
    if ctx.is_type_param(name) {
        return Some(LoweringError::unsupported(
            stmt.span,
            format!(
                "`{name}` is a type parameter of the enclosing definition, and an alias \
                 of the same name in its body would hide it"
            ),
        ));
    }
    if let Some(clash) = nominal_type_clash(name, stmt.span, ctx) {
        return Some(clash);
    }
    if !declared.insert(name) {
        return Some(LoweringError::unsupported(
            stmt.span,
            format!(
                "`{name}` is declared twice in this block; a type alias names \
                 one type for the whole block"
            ),
        ));
    }
    match lower_alias_type(rhs, ctx) {
        Ok(ty) => {
            ctx.declare_type_alias(name, stmt.span, Some(target.span), ty);
            None
        }
        // The inner error names the form in surface words
        // ([`describe_type_form`]), so it composes into one sentence.
        Err(inner) => Some(LoweringError::unsupported(
            stmt.span,
            format!(
                "`{name}` is capitalized, so `{name} = …` declares a type alias \
                 and its right-hand side must be a type: {inner}"
            ),
        )),
    }
}

/// Every top-level statement that binds a sink's name other than the one declaring it.
///
/// The program's sink record is built at the tail of the `let` chain, so its field for a
/// sink reads whichever binding of the name is innermost there. A later `out = e` would
/// send `e` to the sink `out = test_sink()` declared and drop every write made before it.
/// So a sink name has one binding statement, its declaration, and every other top-level
/// binding of the name is refused at its own span. A second declaration is
/// [`LoweringContext::register_sink_binding`]'s to refuse.
fn sink_rebindings(stmts: &[Spanned<ChlStmt>], sinks: &HashSet<&str>) -> Vec<LoweringError> {
    let mut errors = Vec::new();
    for stmt in stmts {
        let mut bound = Vec::new();
        match &stmt.node {
            #[cfg(test)]
            ChlStmt::Assign { target, value, .. } if sink_declaration(target, value).is_some() => {}
            ChlStmt::Declare {
                builtin: Some(_), ..
            } => {}
            ChlStmt::Assign { target, .. }
            | ChlStmt::AnnAssign { target, .. }
            | ChlStmt::MutAssign { target, .. }
            | ChlStmt::LoadFrom { target, .. }
            | ChlStmt::Declare { target, .. } => {
                bound.extend(target.node.bound_names().into_iter().map(SmolStr::as_str))
            }
            ChlStmt::FunctionDef { name, .. } => bound.push(name.node.as_str()),
            _ => {}
        }
        for name in bound {
            if sinks.contains(name) {
                errors.push(LoweringError::unsupported(
                    stmt.span,
                    format!("`{name}` is a sink, so it cannot be bound again"),
                ));
            }
        }
    }
    errors
}

/// A block's contributing statements, paired with their positions in it.
///
/// `pass` contributes no statement (`docs/chl-spec.md`, "4.7 `pass`"), so no statement
/// grammar has an arm for it: every block walker drops it here. What is left is the one
/// question a block's own shape answers — what a block that contributes nothing is. A
/// value block rejects it ([`block_contributes_nothing`]), a `for`-loop body is `unit`,
/// and a mirror loop body and a `with begin():` block are the manufactured terminal
/// their chain already starts from, which leaves a transaction with no footprint for
/// `lower_tx_block`'s must-do-something rule to report.
///
/// The position is the statement's index in `stmts`. A walker slices the statements
/// above one with it, and those slices stay unfiltered, because they carry binder names
/// ([`collect_stmt_names`]) and a dropped statement binds nothing either way.
pub(super) fn contributing_stmts(
    stmts: &[Spanned<ChlStmt>],
) -> impl DoubleEndedIterator<Item = (usize, &Spanned<ChlStmt>)> + Clone {
    stmts
        .iter()
        .enumerate()
        .filter(|(_, stmt)| !matches!(stmt.node, ChlStmt::Pass))
}

/// The rejection a block whose value is used earns when it contributes no statement.
///
/// Spanned to the block's last statement, which is a `pass` — every statement in the
/// block is one, or [`contributing_stmts`] would have yielded another.
pub(super) fn block_contributes_nothing(stmts: &[Spanned<ChlStmt>]) -> LoweringError {
    let last = stmts
        .last()
        .expect("block_contributes_nothing: a block has at least one statement");
    LoweringError::unsupported(
        last.span,
        "`pass` cannot be all of a block whose value is used; \
         it holds a place only where no value is expected",
    )
}

/// Lower a block with its own type aliases in scope, restoring the enclosing
/// block's on the way out.
///
/// This is what makes an alias block-scoped, so every walker that lowers a block
/// goes through it. The block's first rejected alias short-circuits `lower`, and
/// the restore runs on both paths.
///
/// The top-level block is the exception: it is the outermost scope, with nothing
/// to restore to and an error sink that takes every rejected alias rather than the
/// first ([`lower_stmts_recovering`], which runs the two passes in this order
/// directly).
pub(super) fn with_block_type_aliases<T>(
    stmts: &[Spanned<ChlStmt>],
    ctx: &mut LoweringContext,
    lower: impl FnOnce(&mut LoweringContext) -> Result<T, LoweringError>,
) -> Result<T, LoweringError> {
    let saved = ctx.snapshot_type_aliases();
    let result = match pre_declare_type_aliases(stmts, ctx).into_iter().next() {
        Some(e) => Err(e),
        None => lower(ctx),
    };
    ctx.restore_type_aliases(saved);
    result
}

/// Resolve a capitalized primitive type name (`Caps` means type —
/// `docs/chl-spec.md`), or the
/// inference wildcard `_`. Returns `None` for any other identifier.
fn name_type(id: &str) -> Option<Type> {
    if let Some(base) = BaseType::from_keyword(id) {
        // The unit type is written `{}` — one spelling per type
        // (`docs/chl-spec.md`, "6.6 The empty product is unit"), so the name
        // `BaseType::from_keyword` accepts for the CCL round-trip is not a CHL
        // annotation.
        if matches!(base, BaseType::Unit) {
            return None;
        }
        return Some(Type::Base(base));
    }
    // `_` is the inference wildcard, not a primitive, so it is not a
    // `BaseType`; handle it alongside the primitive round-trip.
    match id {
        "_" => Some(Type::Hole),
        _ => None,
    }
}

/// The nominal type `q` names, `shop::Price`, when the module its qualifier names declares
/// one by that name. `None` leaves `q` to name a type alias, or to report why it names
/// nothing.
pub(super) fn qualified_nominal(
    q: &chl_parser::ast::QualifiedName,
    span: Span,
    ctx: &LoweringContext,
) -> Result<Option<Rc<NominalDecl>>, LoweringError> {
    let Ok(qualifier) = ctx.qualifier_of(q, span, "type") else {
        return Ok(None);
    };
    if !qualifier.declares_nominal(&q.name.node) {
        return Ok(None);
    }
    let mut path = q.qualifier.clone();
    path.push(q.name.clone());
    Ok(nominal::resolve_type(&path, ctx)?.map(|named| named.decl))
}

/// How many arguments an application of `decl` written in the current module supplies. The
/// declaring module writes every declared parameter, and another module writes `decl`'s written
/// parameters ([`NominalDecl::written_params`]).
pub(super) fn nominal_written_arity(
    decl: &NominalDecl,
    ctx: &LoweringContext,
) -> std::ops::RangeInclusive<usize> {
    let own_module = ctx.module.labels.as_ref().map_or(&[][..], |m| m.segments());
    let written_arity = if own_module == decl.module.as_slice() {
        decl.declared_params().len()
    } else {
        decl.written_params().len()
    };
    written_arity..=written_arity
}

/// A nominal type applied to its arguments, one per type parameter.
fn nominal_application(
    span: Span,
    decl: Rc<NominalDecl>,
    args: &[Spanned<ChlExpr>],
    ctx: &mut LoweringContext,
) -> Result<Type, LoweringError> {
    let arity = nominal_written_arity(&decl, ctx);
    let written_arity = *arity.end();
    if !arity.contains(&args.len()) {
        return Err(LoweringError::unsupported(
            span,
            format!(
                "`{}` takes {} type argument{}, got {}",
                decl.name,
                written_arity,
                if written_arity == 1 { "" } else { "s" },
                args.len()
            ),
        ));
    }
    // A family parameter's argument is lowered after the others, whose arguments its index
    // types read.
    let mut lowered: Vec<Option<Type>> = Vec::with_capacity(args.len());
    // The written arguments are the declared parameters', which settle only once every
    // declaration's constructors are lowered.
    for (a, p) in args.iter().zip(decl.declared_params()) {
        lowered.push(if p.arity == 0 {
            Some(lower_type_expr(a, ctx)?)
        } else {
            None
        });
    }
    let mut plain: Vec<Type> = lowered
        .iter()
        .map(|t| t.clone().unwrap_or(Type::Hole))
        .collect();
    for (i, (a, p)) in args.iter().zip(decl.declared_params()).enumerate() {
        if p.arity == 0 {
            continue;
        }
        let domains = decl.family_domains_at(i, &plain);
        let family = family_argument(p, &domains, a, ctx)?;
        // An index type that is a parameter written `_` takes the domain the family writes, so
        // the parameter's argument and the family's domain stay one type.
        let Type::Family { binders, .. } = &family else {
            unreachable!("a family argument lowers to a family: {family}")
        };
        for (declared, (_, written)) in decl.family_domains(i).iter().zip(binders) {
            if let Type::Param(q) = declared
                && let Some(j) = decl.declared_params().iter().position(|r| r.id == q.id)
                && matches!(plain[j], Type::Hole)
            {
                plain[j] = written.clone();
                lowered[j] = Some(written.clone());
            }
        }
        lowered[i] = Some(family);
    }
    let mut args: Vec<Type> = lowered
        .into_iter()
        .map(|t| t.expect("every argument lowered"))
        .collect();
    if !ctx.declaring_nominal_types {
        args.resize(decl.params().len(), Type::Hole);
    }
    for (i, arg) in args.iter().enumerate() {
        if let Type::Family { binders, .. } = arg {
            debug_assert!(
                binders
                    .iter()
                    .map(|(_, d)| d)
                    .eq(&decl.family_domains_at(i, &args)),
                "a family argument's domains are its declaration's index types at the other \
                 arguments: `{}` argument {i} is {arg}",
                decl.name
            );
        }
    }
    if ctx.instances_declared {
        application_may_satisfy(span, &decl, &args, ctx)?;
    } else {
        ctx.pending_nominal_applications
            .push((span, Rc::clone(&decl), args.clone()));
    }
    Ok(Type::Nominal(decl, args))
}

/// Refuse an application of `decl` at `args` that no types its holes could stand for let
/// satisfy the declaration's `requires` clause, as far as the written forms decide
/// (`docs/chl-spec.md`, "Declaring a nominal type"): a family argument whose values are of no
/// form below the bound on the family's values, and a requirement no instance could satisfy at
/// the arguments, with the associated types the clause bounds below their bounds, a family
/// argument read as its value at any value of its binders.
///
/// A type parameter of the definition around the application, or its family's value, could be
/// any type here, as a hole could: a definition taking the type is given the clause of its own
/// parameters ([`super::functions::lower_def_declared`]), and each construction checks the
/// clause at its own types.
fn application_may_satisfy(
    span: Span,
    decl: &NominalDecl,
    written: &[Type],
    ctx: &mut LoweringContext,
) -> Result<(), LoweringError> {
    let Some(stated) = decl.requirements() else {
        return Ok(());
    };
    fn params_as_holes(ty: &Type) -> Type {
        if matches!(ty, Type::Param(_) | Type::FamilyApp(_)) {
            return Type::Hole;
        }
        let mut out = ty.clone();
        out.walk_children_mut(|c| *c = params_as_holes(c));
        out
    }
    let args: Vec<Type> = written.iter().map(params_as_holes).collect();
    let args = &args[..];
    // A type of the clause at the arguments: a parameter's argument in its place, a family's
    // value at any value of its binders where it is applied, and a member parameter any type.
    let at_args = |ty: &Type| -> Type {
        fn go(ty: &Type, decl: &NominalDecl, args: &[Type]) -> Type {
            match ty {
                Type::Param(p) => {
                    return match decl.params().iter().position(|q| q.id == p.id) {
                        Some(i) => args[i].clone(),
                        None => Type::Hole,
                    };
                }
                Type::FamilyApp(app) => {
                    return match decl.params().iter().position(|q| q.id == app.param.id) {
                        Some(i) => match &args[i] {
                            Type::Family { body, .. } => (**body).clone(),
                            constant => constant.clone(),
                        },
                        None => Type::Hole,
                    };
                }
                _ => {}
            }
            let mut out = ty.clone();
            out.walk_children_mut(|c| *c = go(c, decl, args));
            out
        }
        go(ty, decl, args)
    };
    let shown_application = || {
        let written: Vec<String> = written
            .iter()
            .map(crate::ccl::chl_print::chl_type)
            .collect();
        format!("{}({})", decl.name, written.join(", "))
    };
    for (p, arg) in stated.params.iter().zip(args) {
        let (Some(Type::Family { body: bound, .. }), Type::Family { body: value, .. }) =
            (p.kind.family_bound(), arg)
        else {
            continue;
        };
        if !traits::may_be_below(value, &at_args(bound)) {
            return Err(LoweringError::unsupported(
                span,
                format!(
                    "`{}` passes `{}` a family whose values are not below the bound `{}`'s \
                     `requires` clause states on them",
                    shown_application(),
                    p.param.spelling,
                    decl.name,
                ),
            )
            .with_related(p.bound_at.unwrap_or(decl.span), "the bound"));
        }
    }
    // The bound the clause states on an associated type, a member parameter's or a member
    // family's values, at the arguments.
    let member_bound = |t: &Type| -> Option<Type> {
        let id = match t {
            Type::Param(p) => p.id,
            Type::FamilyApp(app) => app.param.id,
            _ => return None,
        };
        let member = stated.params.iter().find(|m| m.param.id == id)?;
        match &member.kind {
            crate::ccl::ty::TypeKind::SubtypesOf(bound) => Some(at_args(bound)),
            kind => match kind.family_bound()? {
                Type::Family { body, .. } => Some(at_args(body)),
                constant => Some(at_args(constant)),
            },
        }
    };
    for r in &stated.requires {
        let wildcard =
            |t: &Type| holes_as_params(&crate::ccl::ccl_utils::strip_refinements(&at_args(t)));
        let operands: Vec<Type> = r.args.iter().map(wildcard).collect();
        let below: Vec<_> = r
            .assoc
            .iter()
            .filter_map(|(name, t)| Some((name.clone(), holes_as_params(&member_bound(t)?))))
            .collect();
        let satisfiable = !ctx.instances_declared
            || requirement_satisfiable(&r.trait_, &operands, &[], &below, &ctx.instances);
        if !satisfiable {
            let error = if requirement_satisfiable(&r.trait_, &operands, &[], &[], &ctx.instances) {
                let shown: Vec<String> = operands
                    .iter()
                    .map(crate::ccl::chl_print::chl_type)
                    .collect();
                LoweringError::unsupported(
                    span,
                    format!(
                        "`{}` passes types whose `{}` instance at ({}) associates a type not below \
                         the bound `{}`'s `requires` clause states on it",
                        shown_application(),
                        r.trait_,
                        shown.join(", "),
                        decl.name,
                    ),
                )
            } else {
                unsatisfiable_requirement(&r.trait_, &operands, span)
            };
            return Err(error.with_related(r.written_at().unwrap_or(decl.span), "the requirement"));
        }
        if !ctx.instances_declared {
            ctx.pending_requirements.push(PendingRequirement {
                trait_: r.trait_.clone(),
                args: operands,
                assoc: Vec::new(),
                below,
                span,
            });
        }
    }
    Ok(())
}

/// `ty` with each hole a type parameter of its own, which an instance's head unifies with
/// anything.
fn holes_as_params(ty: &Type) -> Type {
    if matches!(ty, Type::Hole) {
        return Type::Param(crate::ccl::ty::TypeParam::declared("_"));
    }
    let mut out = ty.clone();
    out.walk_children_mut(|c| *c = holes_as_params(c));
    out
}

/// The family `param`, a family parameter over `domains`, takes as the argument `arg`
/// (`docs/chl-spec.md`, "Family parameters"):
///
/// - `\k: K -> T`, the family written as a lambda over `domains` ([`family_binders`]);
/// - a family parameter of the declaration around it, `V`, passed as the family it applies,
///   `\k -> V(k)`;
/// - `_`, the whole family inferred, its hole under the binders;
/// - any other type `T`, the family constant at it, whose binders are unnamed: `T` reads none,
///   and its holes are inferred outside them.
fn family_argument(
    param: &Rc<crate::ccl::ty::TypeParam>,
    domains: &[Type],
    arg: &Spanned<ChlExpr>,
    ctx: &mut LoweringContext,
) -> Result<Type, LoweringError> {
    if let ChlExpr::Lambda { params, body } = &arg.node {
        let scope = family_binders(
            &format!("`{}`'s family", param.spelling),
            params,
            domains,
            arg.span,
            ctx,
        )?;
        let scope: Vec<_> = scope.iter().map(|(n, t)| (n, t.clone())).collect();
        let lowered = under_type_binders(&scope, body, ctx)?;
        return Ok(closed_family(&scope, lowered));
    }
    // A family parameter in scope, passed on.
    if let Some(PassedOnFamily { binders, app }) =
        passed_on_family(arg, domains, &format!("`{}`'s family", param.spelling), ctx)?
    {
        return Ok(Type::family(&mut Closed::default(), binders, app));
    }
    let body = lower_type_expr(arg, ctx)?;
    // `_` infers the whole family, so its hole stands under the binders.
    if matches!(body, Type::Hole) {
        return Ok(Type::family(
            &mut Closed::default(),
            domains
                .iter()
                .map(|d| (Name::fresh("__family_k"), d.clone()))
                .collect(),
            body,
        ));
    }
    Ok(Type::Family {
        binders: domains.iter().map(|d| (None, d.clone())).collect(),
        body: Box::new(body),
    })
}

/// The binders of a family written as a lambda, `\k: K -> T`, at `domains`, the types `of`
/// ranges over (`docs/chl-spec.md`, "Family parameters"). A binder's annotation states its
/// domain, which agrees with the one the family is taken at; an unannotated binder takes that
/// domain, and a `_` domain takes the binder's.
fn family_binders(
    of: &str,
    params: &[Param],
    domains: &[Type],
    span: Span,
    ctx: &mut LoweringContext,
) -> Result<Vec<(Spanned<SmolStr>, Type)>, LoweringError> {
    refuse_capitalized_lambda_binder(params)?;
    refuse_kind_on_value_params(params)?;
    if params.len() != domains.len() {
        return Err(LoweringError::unsupported(
            span,
            format!(
                "{of} ranges over {} value{}, and this family binds {}",
                domains.len(),
                if domains.len() == 1 { "" } else { "s" },
                params.len()
            ),
        ));
    }
    let mut scope = Vec::with_capacity(params.len());
    for (p, domain) in params.iter().zip(domains) {
        let name = Spanned::new(p.name_span, p.name.clone());
        let domain = match &p.annotation {
            None => domain.clone(),
            Some(TypeAnnotation {
                mode: AnnotationMode::Exact,
                ty,
            }) => {
                let written = lower_type_expr(ty, ctx)?;
                match domain {
                    Type::Hole => written,
                    _ if family_domains_agree(&written, domain) => domain.clone(),
                    _ => {
                        return Err(LoweringError::unsupported(
                            ty.span,
                            format!(
                                "`{}` ranges over `{written}`, and {of} ranges over `{domain}`",
                                p.name
                            ),
                        ));
                    }
                }
            }
            Some(TypeAnnotation {
                mode: AnnotationMode::Bounded,
                ty,
            }) => {
                return Err(LoweringError::unsupported(
                    ty.span,
                    format!(
                        "a family's binder states the type it ranges over, `{0}: K`, not a \
                         bound, `{0} <: K`",
                        p.name
                    ),
                ));
            }
        };
        scope.push((name, domain));
    }
    Ok(scope)
}

/// A family parameter passed on ([`passed_on_family`]): fresh binders, and the parameter applied
/// to them.
struct PassedOnFamily {
    binders: Vec<(Name, Type)>,
    app: Type,
}

/// `arg` read as a family parameter in scope passed on, at `domains`, the types `of` ranges over.
/// `None` where `arg` names no family parameter. Its arity and its declared index types agree with `domains`, up to
/// refinements ([`family_domains_agree`]).
fn passed_on_family(
    arg: &Spanned<ChlExpr>,
    domains: &[Type],
    of: &str,
    ctx: &mut LoweringContext,
) -> Result<Option<PassedOnFamily>, LoweringError> {
    let ChlExpr::Name(n) = &arg.node else {
        return Ok(None);
    };
    let Some((param, declared)) = ctx
        .family_params
        .iter()
        .find(|f| &f.param.spelling == n)
        .map(|f| (Rc::clone(&f.param), f.domains.clone()))
    else {
        return Ok(None);
    };
    if param.arity != domains.len() {
        return Err(LoweringError::unsupported(
            arg.span,
            format!(
                "`{n}` is a family over {} value{}, where one over {} is taken",
                param.arity,
                if param.arity == 1 { "" } else { "s" },
                domains.len()
            ),
        ));
    }
    for (declared, domain) in declared.iter().zip(domains) {
        if !family_domains_agree(declared, domain) {
            return Err(LoweringError::unsupported(
                arg.span,
                format!("`{n}` ranges over `{declared}`, and {of} ranges over `{domain}`"),
            ));
        }
    }
    let binders: Vec<(Name, Type)> = domains
        .iter()
        .map(|d| (Name::fresh("__family_k"), d.clone()))
        .collect();
    let terms = binders
        .iter()
        .map(|(b, d)| {
            crate::ccl::HeldTerm::new(ctx.tag_machinery(
                Expr::var(b.clone()).with_ty(d.clone()),
                arg.span,
                "lower.family_argument",
            ))
        })
        .collect();
    Ok(Some(PassedOnFamily {
        binders,
        app: Type::FamilyApp(crate::ccl::ty::FamilyApp::new(param, terms)),
    }))
}

/// Whether a family's declared index type and the type it is read at agree: equal up to
/// refinements, since a refined key still ranges over its base, or either one unwritten.
fn family_domains_agree(declared: &Type, at: &Type) -> bool {
    matches!(declared, Type::Hole)
        || matches!(at, Type::Hole)
        || crate::ccl::ccl_utils::strip_refinements(declared)
            == crate::ccl::ccl_utils::strip_refinements(at)
}

/// A product's components as a program writes them, outermost first: each its name, where it
/// has one, and its type.
type NamedComponents = Vec<(Option<Spanned<SmolStr>>, Type)>;

/// The components of a product written with names, `{(i: A), (j: B(i)), C}`, outermost first:
/// each its name, where it has one, and its type, which reads the components named before it
/// by name.
fn lower_named_components(
    parts: &[Spanned<ChlExpr>],
    ctx: &mut LoweringContext,
) -> Result<NamedComponents, LoweringError> {
    let depth = ctx.type_binders.len();
    let mut components: NamedComponents = Vec::with_capacity(parts.len());
    let lowered = parts.iter().try_for_each(|part| {
        let (name, ty) = match &part.node {
            ChlExpr::TypeBinder { name, ty } => {
                refuse_misannotated_type_binder(name, ty)?;
                (Some(name.clone()), lower_type_expr(ty, ctx)?)
            }
            _ => (None, lower_type_expr(part, ctx)?),
        };
        if let Some(name) = &name {
            ctx.type_binders.push((name.node.clone(), ty.clone()));
        }
        components.push((name, ty));
        Ok(())
    });
    ctx.type_binders.truncate(depth);
    lowered.map(|()| components)
}

/// A hole can infer a dependency on an earlier component even when the
/// annotation leaves it unnamed. Inference supplies a binder for each slot.
fn product(components: NamedComponents) -> Type {
    let may_read_earlier = components.iter().skip(1).any(|(_, ty)| holds_hole(ty));
    if !may_read_earlier && components.iter().all(|(name, _)| name.is_none()) {
        return Type::Tuple(components.into_iter().map(|(_, ty)| ty).collect());
    }
    let mut components: Vec<(Option<Name>, Type)> = components
        .into_iter()
        .map(|(name, ty)| (name.map(|n| Name::raw(n.node)), ty))
        .collect();
    crate::ccl::subst::close_tuple_components(
        &mut Closed::default(),
        &mut components,
        crate::ccl::Ids::Fresh,
    );
    // Closed, a component's name is its spelling for display, so it is a binder of its own.
    for (name, _) in &mut components {
        if let Some(n) = name {
            *n = Name::fresh(n.base());
        }
    }
    if may_read_earlier {
        Type::DepTuple(components)
    } else {
        Type::closed_dep_tuple(&mut Closed::default(), components, crate::ccl::Ids::Fresh)
    }
}

/// A subtype requirement outside `forall`, `L <: P` or `P <: U`, with `P` a type parameter of
/// the definition (`docs/chl-spec.md`, "Trait requirements"). A type stated below `P` is one of
/// its lower bounds ([`crate::ccl::ty::PolyParam::lower`]). A type stated above an unbounded `P`
/// is its bound, as `P <: U` writes it in the parameter list, and above a bounded one is one of its
/// upper bounds ([`crate::ccl::ty::PolyParam::upper`]). Either names only the parameters declared
/// before `P`, as a bound in the parameter list does, and holds no hole.
fn bound_type_param(
    sub: &Spanned<ChlExpr>,
    sup: &Spanned<ChlExpr>,
    span: Span,
    members: &mut [crate::ccl::ty::PolyParam],
    ctx: &mut LoweringContext,
) -> Result<(), LoweringError> {
    // `V(k) <: U` bounds a family's values, which only a `forall` binding `k` reads.
    if let ChlExpr::Call { func, .. } = &sub.node
        && let ChlExpr::Name(v) = &func.node
        && members
            .iter()
            .any(|m| m.param.spelling == *v && m.kind.family_domains().is_some())
    {
        return Err(LoweringError::unsupported(
            span,
            "a subtype requirement bounds a family parameter's values under a `forall` that \
             binds its index, `requires forall (k: K) V(k) <: U`",
        ));
    }
    let lower = lower_type_expr(sub, ctx)?;
    let upper = lower_type_expr(sup, ctx)?;
    // A type parameter the definition declares, by its position: neither a family, nor an
    // associated type a requirement names, nor one lowering made for a hole.
    let declared = |ty: &Type| match ty {
        Type::Param(p) => members.iter().position(|m| {
            m.param.id == p.id
                && m.param.arity == 0
                && !m.param.anonymous
                && !m.param.spelling.contains("::")
        }),
        _ => None,
    };
    // Between two parameters, the bound is the later one's, which may name the earlier.
    let (at, other, other_span, below) = match (declared(&upper), declared(&lower)) {
        (Some(high), Some(low)) if low > high => (low, &upper, sup.span, false),
        (Some(at), _) => (at, &lower, sub.span, true),
        (None, Some(at)) => (at, &upper, sup.span, false),
        (None, None) => {
            return Err(LoweringError::unsupported(
                span,
                "a subtype requirement bounds a type parameter of the definition, `L <: P` or \
                 `P <: U`, or under a `forall` that binds its index a family parameter's values, \
                 `forall (k: K) V(k) <: U`",
            ));
        }
    };
    if holds_hole(other) {
        return Err(LoweringError::unsupported(
            other_span,
            "a bound a subtype requirement states holds no hole",
        ));
    }
    let mut named = HashSet::new();
    collect_params(other, &mut named);
    if let Some(later) = members[at..].iter().find(|m| named.contains(&m.param.id)) {
        return Err(LoweringError::unsupported(
            other_span,
            format!(
                "`{}` is declared at or after `{}`, and a bound names only the parameters \
                 declared before the one it bounds",
                later.param.spelling, members[at].param.spelling
            ),
        ));
    }
    let clause_direction = |ty: &Type| match ty {
        Type::Param(param) => ctx.clause_params.get(&param.id),
        _ => None,
    };
    let own_direction = ctx.clause_params.get(&members[at].param.id);
    if own_direction != clause_direction(other) {
        return Err(LoweringError::unsupported(
            other_span,
            "a bound relating clause parameters requires both to have the same clause kind",
        ));
    }
    let param = &mut members[at];
    if below {
        param.lower.push((other.clone(), Some(span)));
        return Ok(());
    }
    // A parameter bounded already is below this type as well.
    if param.bound_at.is_some() || !matches!(param.kind, crate::ccl::ty::TypeKind::Type) {
        param.upper.push((other.clone(), Some(span)));
        return Ok(());
    }
    param.kind = crate::ccl::ty::TypeKind::SubtypesOf(Box::new(other.clone()));
    param.bound_at = Some(span);
    Ok(())
}

/// Whether `ty` holds a hole anywhere.
fn holds_hole(ty: &Type) -> bool {
    if matches!(ty, Type::Hole) {
        return true;
    }
    let mut found = false;
    ty.walk_children(|t| found |= holds_hole(t));
    found
}

/// `body` lowered with each of `scope`'s binders in scope at its type, innermost last, and
/// its references to them closed into indices, as the codomain of a function binding them
/// stores them.
fn under_type_binders(
    scope: &[(&Spanned<SmolStr>, Type)],
    body: &Spanned<ChlExpr>,
    ctx: &mut LoweringContext,
) -> Result<Type, LoweringError> {
    let names = scope.iter().map(|(name, ty)| (name.node.as_str(), ty));
    let lowered = ctx.with_type_binders(names, |ctx| lower_type_expr(body, ctx))?;
    let enclosing: Vec<Option<Name>> = scope
        .iter()
        .map(|(name, _)| Some(Name::raw(name.node.clone())))
        .collect();
    Ok(crate::ccl::subst::close_pi_binders(
        &mut Closed::default(),
        &enclosing,
        &lowered,
        crate::ccl::Ids::Fresh,
    ))
}

/// The family over `scope`'s binders whose body, closed over them, is `body`.
fn closed_family(scope: &[(&Spanned<SmolStr>, Type)], body: Type) -> Type {
    Type::Family {
        binders: scope
            .iter()
            .map(|(name, ty)| (Some(Name::fresh(name.node.clone())), ty.clone()))
            .collect(),
        body: Box::new(body),
    }
}

/// `param(args)`, a family parameter applied to binders in scope
/// (`docs/chl-spec.md`, "Family parameters"). Each argument is a distinct binder, so the
/// application names the family's own binders and nothing computed from them.
fn family_application(
    span: Span,
    param: &Rc<crate::ccl::ty::TypeParam>,
    args: &[Spanned<ChlExpr>],
    ctx: &mut LoweringContext,
) -> Result<Type, LoweringError> {
    if ctx.clause_params.contains_key(&param.id) {
        return Err(LoweringError::unsupported(
            span,
            format!(
                "`{}` is a clause family and belongs in a capability clause",
                param.spelling
            ),
        ));
    }
    if args.len() != param.arity {
        return Err(LoweringError::unsupported(
            span,
            format!(
                "`{}` is a family over {} value{}, applied here to {}",
                param.spelling,
                param.arity,
                if param.arity == 1 { "" } else { "s" },
                args.len()
            ),
        ));
    }
    let mut seen: Vec<&str> = Vec::new();
    let mut terms = Vec::with_capacity(args.len());
    for arg in args {
        let ChlExpr::Name(n) = &arg.node else {
            return Err(LoweringError::unsupported(
                arg.span,
                format!(
                    "`{}` is applied to a binder of a type around it, `(k: K) |=> {}(k)`, \
                     and not to a computed value",
                    param.spelling, param.spelling
                ),
            ));
        };
        let Some((_, ty)) = ctx.type_binders.iter().rev().find(|(b, _)| b == n) else {
            return Err(LoweringError::unsupported(
                arg.span,
                format!(
                    "`{n}` is not a binder of a type around this application: `{}` is applied \
                     to one, as in `({n}: K) |=> {}({n})`",
                    param.spelling, param.spelling
                ),
            ));
        };
        if seen.contains(&n.as_str()) {
            return Err(LoweringError::unsupported(
                arg.span,
                format!(
                    "`{}` is applied to `{n}` twice; each of its values is a distinct binder",
                    param.spelling
                ),
            ));
        }
        seen.push(n.as_str());
        let declared = ctx
            .family_params
            .iter()
            .find(|f| f.nominal && Rc::ptr_eq(&f.param, param))
            .and_then(|f| f.domains.get(terms.len()));
        if let Some(declared) = declared
            && !family_domains_agree(declared, ty)
        {
            return Err(LoweringError::unsupported(
                arg.span,
                format!(
                    "`{n}` ranges over `{ty}`, and `{}` is a family over `{declared}`",
                    param.spelling
                ),
            ));
        }
        let term = Expr::var(Name::raw(n.clone())).with_ty(ty.clone());
        terms.push(crate::ccl::HeldTerm::new(ctx.tag_machinery(
            term,
            arg.span,
            "lower.family_application",
        )));
    }
    Ok(Type::FamilyApp(crate::ccl::ty::FamilyApp::new(
        Rc::clone(param),
        terms,
    )))
}

/// Extract the simple-name head of a type application (`List` in `List(T)`).
/// A non-name head is unsupported.
fn type_ctor_head(head: &Spanned<ChlExpr>) -> Result<&str, LoweringError> {
    match &head.node {
        ChlExpr::Name(id) => Ok(id.as_str()),
        _ => Err(LoweringError::unsupported(
            head.span,
            "a type application must have a simple name head (e.g. `List(…)`)",
        )),
    }
}

/// Lower a box over finitely many plain collection types sharing an element type.
fn lower_boxed_collection(
    alternatives: &Spanned<ChlExpr>,
    ctx: &mut LoweringContext,
) -> Result<Type, LoweringError> {
    use crate::ccl::ty::{TypeKind, alpha_eq};
    use crate::ccl::{FunBinder, FunKind};

    let mut pending = vec![alternatives];
    let mut domains = Vec::new();
    let mut body: Option<(FunBinder, Type)> = None;
    while let Some(alternative) = pending.pop() {
        if let ChlExpr::BinOp {
            left,
            op: ChlBinOp::LogicalOr,
            right,
        } = &alternative.node
        {
            pending.push(right);
            pending.push(left);
            continue;
        }
        let collection = lower_type_expr(alternative, ctx)?;
        let Type::Fun {
            binder,
            fun_kind: FunKind::Data(None),
            domain,
            codomain,
            ..
        } = collection.lets_distributed().into_owned()
        else {
            return Err(LoweringError::unsupported(
                alternative.span,
                "a `Box` alternative must be a plain collection type",
            ));
        };
        if domain.witness_kind().is_some() {
            return Err(LoweringError::unsupported(
                alternative.span,
                "a `Box` key domain cannot itself be a boxed collection",
            ));
        }
        if let Some((_, previous)) = &body {
            if !alpha_eq(previous, &codomain) {
                return Err(LoweringError::unsupported(
                    alternative.span,
                    "the alternatives of a `Box` must share an element type",
                ));
            }
        } else {
            body = Some((binder, *codomain));
        }
        domains.push(*domain);
    }
    let (binder, codomain) = body.expect("at least one collection type was written");
    Ok(Type::sum_over(
        TypeKind::Enumerated(domains),
        binder,
        codomain,
    ))
}

/// The value that supplies the keys. An iterable's instance can return a
/// collection with its own witnesses even when the argument has none.
fn lower_key_source(
    head: &str,
    collection: &Spanned<ChlExpr>,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    use crate::ccl::infer::solver::traits::{ITERABLE_ELEMENTS, ITERABLE_ELEMENTS_ASSOC};

    let (argument, method) = match &collection.node {
        ChlExpr::Call { func, args }
            if let ChlExpr::Qualified(q) = &func.node
                && traits::reads_named_requirement(q, ctx)
                && let [argument] = args.as_slice() =>
        {
            let instance = traits::named_requirement(q, ctx)?;
            if !instance.trait_.reads_collections() || q.name.node != ITERABLE_ELEMENTS {
                return Err(LoweringError::unsupported(
                    func.span,
                    format!(
                        "`{head}` expects the `elements` function of an `Iterable` requirement"
                    ),
                ));
            }
            (argument, Some((instance, &q.name)))
        }
        _ => (collection, None),
    };
    let ChlExpr::Name(name) = &argument.node else {
        return Err(LoweringError::unsupported(
            argument.span,
            format!(
                "`{head}` takes a binder or the collection a named `Iterable` requirement supplies, as in `r::elements(xs)`"
            ),
        ));
    };
    let Some((_, ty)) = ctx.type_binders.iter().rev().find(|(n, _)| n == name) else {
        return Err(LoweringError::unsupported(
            argument.span,
            format!("`{name}` is not a binder in scope for `{head}`"),
        ));
    };
    let term = Expr::var(Name::raw(name.clone())).with_ty(ty.clone());
    let term = ctx.tag_machinery(term, argument.span, "lower.collection_keys");
    let Some((instance, member)) = method else {
        if !matches!(term.ty, Type::Param(_) | Type::FamilyApp(_))
            && !term
                .ty
                .fun_kind()
                .is_some_and(|kind| kind.resolved().is_data())
        {
            return Err(LoweringError::unsupported(
                argument.span,
                format!("`{name}` has type `{}`, which is not a collection", term.ty),
            ));
        }
        return Ok(term);
    };

    // An index in a quantified requirement needs its declared type
    // before a call supplies the actual collection.
    let input = &instance.args[0];
    if !family_domains_agree(input, &term.ty) {
        return Err(LoweringError::unsupported(
            argument.span,
            format!(
                "Type mismatch for Iterable::elements: expected {input}, found {}",
                term.ty
            ),
        ));
    }
    let Some((_, output)) = instance
        .assoc
        .iter()
        .find(|(assoc, _)| assoc.name() == ITERABLE_ELEMENTS_ASSOC)
    else {
        return Err(LoweringError::unsupported(
            member.span,
            format!("`{head}` needs an Iterable requirement with an `Elements` type"),
        ));
    };
    let method = traits::lower_instance_member(&instance, member, ctx)?
        .with_ty(Type::fun(input.clone(), output.clone()));
    Ok(ctx.tag_source(
        Expr::apply(term, method).with_ty(output.clone()),
        collection.span,
        CALL,
    ))
}

/// Lower a type constructor `head` applied to `args`.
fn lower_type_application(
    span: Span,
    head: &str,
    args: &[Spanned<ChlExpr>],
    ctx: &mut LoweringContext,
) -> Result<Type, LoweringError> {
    let arity_err = |want: &str| {
        LoweringError::unsupported(
            span,
            format!("`{head}(…)` type takes {want}, got {}", args.len()),
        )
    };
    match head {
        "Element" => {
            use crate::ccl::ty::{FamilyApp, HeldTerm};
            let [collection, key] = args else {
                return Err(arity_err("a collection and a key"));
            };
            let source = lower_key_source(head, collection, ctx)?;
            let index = match &key.node {
                ChlExpr::Name(name) => {
                    let Some((_, ty)) = ctx.type_binders.iter().rev().find(|(n, _)| n == name)
                    else {
                        return Err(LoweringError::unsupported(
                            key.span,
                            format!("`{name}` is not a binder in scope for `Element`"),
                        ));
                    };
                    Expr::var(Name::raw(name.clone())).with_ty(ty.clone())
                }
                ChlExpr::Lit(lit) => lower_constant(lit)?,
                _ => {
                    return Err(LoweringError::unsupported(
                        key.span,
                        "an `Element` key must be a binder or a literal",
                    ));
                }
            };
            let index = ctx.tag_machinery(index, key.span, "lower.collection_key");
            Ok(Type::FamilyApp(FamilyApp::collection_lookup(
                HeldTerm::new(source),
                HeldTerm::new(index),
            )))
        }
        "Keys" => {
            let [collection] = args else {
                return Err(arity_err("one collection"));
            };
            let source = lower_key_source(head, collection, ctx)?;
            Ok(Type::CollectionProjection(
                crate::ccl::ty::CollectionProjection::keys(crate::ccl::HeldTerm::new(source)),
            ))
        }
        "Box" => {
            let [alternatives] = args else {
                return Err(arity_err(
                    "one collection type or a list of alternatives joined by `|`",
                ));
            };
            lower_boxed_collection(alternatives, ctx)
        }
        "Feed" => {
            let [value] = args else {
                return Err(arity_err("one value type"));
            };
            Ok(Type::feed(Type::Hole, lower_type_expr(value, ctx)?))
        }
        // `Array(n, T)` = `0..n ⤇ T` — a static index range. `n` is an integer
        // literal (the length is known at annotation time).
        "Array" => {
            let [n_arg, elem] = args else {
                return Err(arity_err("a length and an element type"));
            };
            let ChlExpr::Lit(ChlLit::Int(n)) = &n_arg.node else {
                return Err(LoweringError::unsupported(
                    n_arg.span,
                    "`Array(n, T)` needs an integer-literal length `n`",
                ));
            };
            let n = n.to_u64().ok_or_else(|| {
                let why = if n.is_negative() {
                    "`Array` length must be non-negative".to_owned()
                } else {
                    format!(
                        "`Array` length must be at most {}, the most elements a list holds",
                        u64::MAX
                    )
                };
                LoweringError::unsupported(n_arg.span, why)
            })?;
            Ok(Type::data_fun(
                Type::UIntRange(n),
                lower_type_expr(elem, ctx)?,
            ))
        }
        // `List(T)` = `Σ (D: UIntRanges). D ⤇ T` — the sum over every index range.
        // A list literal of extent `k` reaches it as `box(lit)`, whose one-candidate sum
        // is contained by the kind premise because `0..k` is a member of that kind. The `box` is
        // required: a bare `0..k ⤇ T` is not below the sum
        // (`Type::list_of`, `src/ccl/design/type-inference.md`, "Only a term builds a sum").
        "List" => {
            let [elem] = args else {
                return Err(arity_err("one element type"));
            };
            Ok(Type::list_of(lower_type_expr(elem, ctx)?))
        }
        // `Map(K, V)` = `Σ (𝐷 : SubtypesOf(K)). 𝐷 ⤇ V` — a sum over the kind of every key
        // domain on `K` (`Type::map_of`, `src/ccl/design/collections.md`,
        // "Collection type annotations").
        "Map" => {
            let [k, v] = args else {
                return Err(arity_err("a key and a value type"));
            };
            Ok(Type::map_of(
                lower_type_expr(k, ctx)?,
                lower_type_expr(v, ctx)?,
            ))
        }
        // `FullMap(K, V)` = `(𝑘: K) ⤇ V` — a *total* map, and not a sum: its key set is
        // readable from `K` instead of hidden behind a witness (`Type::full_map_of`,
        // `src/ccl/design/collections.md`, "Collection type annotations"). Reaching a
        // `Map(K, V)` from here is `box`, which is where that readability is given up.
        "FullMap" => {
            let [k, v] = args else {
                return Err(arity_err("a key and a value type"));
            };
            let key = lower_type_expr(k, ctx)?;
            // The value type is a family over the key: written as a lambda, `\k: K -> V`,
            // its binder is the map's (`docs/chl-spec.md`, "Family parameters").
            if let ChlExpr::Lambda { params, body } = &v.node {
                let scope = family_binders(
                    "the map's key",
                    params,
                    std::slice::from_ref(&key),
                    v.span,
                    ctx,
                )?;
                let [(name, key)] = scope.as_slice() else {
                    unreachable!("one binder per key")
                };
                let value = under_type_binders(&[(name, key.clone())], body, ctx)?;
                return Ok(Type::Fun {
                    binder: crate::ccl::FunBinder::Whole(Name::fresh(name.node.clone())),
                    fun_kind: crate::ccl::FunKind::Data(None),
                    domain: Box::new(key.clone()),
                    codomain: Box::new(value),
                    capabilities: crate::ccl::capabilities::Capabilities::none(),
                });
            }
            // A family parameter passed on is the family it applies, read at the key.
            if let Some(PassedOnFamily { mut binders, app }) =
                passed_on_family(v, std::slice::from_ref(&key), "the map's key", ctx)?
            {
                let (k, key) = binders.pop().expect("one binder per key");
                return Ok(Type::pi_kinded(
                    k,
                    key,
                    app,
                    crate::ccl::FunKind::Data(None),
                ));
            }
            Ok(Type::full_map_of(
                &mut Closed::default(),
                key,
                lower_type_expr(v, ctx)?,
            ))
        }
        // `Set(K)` = `Map(K, unit)` — a map whose codomain is `unit`, so the
        // key domain is the payload (`Type::set_of`).
        "Set" => {
            let [k] = args else {
                return Err(arity_err("one key type"));
            };
            Ok(Type::set_of(lower_type_expr(k, ctx)?))
        }
        // `Collection(T)` = `Σ (𝐷: Any). 𝐷 ⤇ T` — the whole-domain-witness sum (a
        // `TypeKind::Type` type-witness): an unordered, opaque-extent collection, the ⊤
        // of the kind order (`Type::collection_of`, design/collections.md).
        "Collection" => {
            let [elem] = args else {
                return Err(arity_err("one element type"));
            };
            Ok(Type::collection_of(lower_type_expr(elem, ctx)?))
        }
        // A binder or a trait signature's parameter states a `Mut(…)` (`mut_annotation_value`,
        // `lower::traits::signature_input`), and no other type position spells one.
        "Cell" => Err(LoweringError::unsupported(
            span,
            "`Cell(V)` is only the type of a run-owned declaration: `x: Cell(V) := init`",
        )),
        "Mut" => Err(LoweringError::unsupported(
            span,
            "a `Mut(…)` type is written only as the whole type of a declaration or a parameter",
        )),
        other => Err(LoweringError::unsupported(
            span,
            format!("unknown type application: `{other}(…)`"),
        )),
    }
}

/// Lower a value-producing match, checking each arm as a nested value block.
/// Inference checks scrutinee coverage; this entry point supplies the arm-body lowering
/// policy to [`lower_match_over`].
/// See `src/ccl/design/lowering.md`, "Variants and match" and "The default arm".
pub(super) fn lower_match(
    match_span: Span,
    scrutinee: &Spanned<ChlExpr>,
    arms: &[MatchArm],
    outer_bindings: &HashSet<String>,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    lower_match_over(
        match_span,
        scrutinee,
        arms,
        outer_bindings,
        ctx,
        |body, scope, ctx| lower_stmts_inner(body, scope, ctx, false),
    )
}

/// Lower tag dispatch with a caller-selected arm-body policy.
/// Value blocks and loop statement chains share tag validation and pattern construction.
/// Reject duplicate tags, repeated defaults and a non-final default. Tagged payload binders
/// shadow outer names, including transactional names, while lowering their arm.
pub(super) fn lower_match_over(
    match_span: Span,
    scrutinee: &Spanned<ChlExpr>,
    arms: &[MatchArm],
    outer_bindings: &HashSet<String>,
    ctx: &mut LoweringContext,
    mut lower_body: impl FnMut(
        &[Spanned<ChlStmt>],
        &HashSet<String>,
        &mut LoweringContext,
    ) -> Result<Expr, LoweringError>,
) -> Result<Expr, LoweringError> {
    // The parser's `.at_least(1)` guarantees this; a zero-arm `match` would
    // lower to a `Case` with no branches, which has no value to denote.
    assert!(
        !arms.is_empty(),
        "lower_match: `match` with no `case` arms (parser invariant violated)"
    );
    let constructor_arms = arms
        .iter()
        .filter(|a| matches!(a.pattern, Some(ArmPattern::Constructor(_))))
        .count();
    let tag_arms = arms
        .iter()
        .filter(|a| matches!(a.pattern, Some(ArmPattern::Tag(_))))
        .count();
    if constructor_arms > 0 && tag_arms > 0 {
        return Err(LoweringError::unsupported(
            match_span,
            "`match` mixes variant tags and constructors of a nominal type; the arms of one \
             `match` name constructors of one type, or tags of one variant",
        ));
    }
    // The default arm must be last and unique. It matches whatever the tagged arms
    // did not, so an arm after it could never be selected, and two of them would
    // make the second unreachable.
    let defaults = arms.iter().filter(|a| a.pattern.is_none()).count();
    if defaults > 1 {
        return Err(LoweringError::unsupported(
            match_span,
            "`match` has more than one `case _:` arm; the first would match \
             everything the tagged arms did not, leaving the rest unreachable",
        ));
    }
    if defaults == 1 && arms.last().is_some_and(|a| a.pattern.is_some()) {
        return Err(LoweringError::unsupported(
            match_span,
            "`case _:` must be the last arm: it matches whatever the tagged arms \
             did not, so an arm after it could never be selected",
        ));
    }
    // The type constructor arms name, checked against the arms before anything lowers.
    let nominal = if constructor_arms > 0 {
        Some(nominal::constructor_arms_type(arms, ctx)?)
    } else {
        None
    };
    // After the one-type check, so two arms naming same-spelled constructors of two types
    // are reported as two types rather than as a repeated constructor.
    if let Some(dup) = first_duplicate_tag(arms, ctx)? {
        return Err(LoweringError::unsupported(
            match_span,
            format!(
                "`match` has two `case {dup}` arms; each tag is handled by exactly \
                 one arm (the arms partition the scrutinee's tags)"
            ),
        ));
    }
    let scrutinee_expr = lower_expr(scrutinee, ctx)?;
    // Retain the scrutinee for type checking without requiring it to be a variant.
    // Channelization removes this sequence after inference.
    if arms.len() == 1 && defaults == 1 {
        let body = lower_body(&arms[0].body, outer_bindings, ctx)?;
        return Ok(ctx.tag_image(Expr::expr_stmt(scrutinee_expr, body), match_span));
    }
    let mut branches = Vec::with_capacity(arms.len());
    for arm in arms {
        if let (Some(ArmPattern::Constructor(pattern)), Some(decl)) = (&arm.pattern, &nominal) {
            let (pattern, _, binds) = nominal::constructor_arm_pattern(decl, pattern, ctx);
            // Every name the arm binds shadows an outer one in its body, as a tag arm's
            // binder does: the payload's, which is the parameter's own name for a
            // constructor of one parameter, and each projected parameter's.
            let mut names: Vec<String> = binds.iter().map(|bind| bind.name.clone()).collect();
            names.push(pattern.binding.name.base().to_string());
            let mut arm_scope = outer_bindings.clone();
            arm_scope.extend(names.iter().cloned());
            let body = ctx.with_shadowed(names, |ctx| lower_body(&arm.body, &arm_scope, ctx))?;
            let body = nominal::bind_parameters(&pattern.binding.name, binds, body, ctx);
            branches.push(Branch {
                pattern: Some(pattern),
                guard: ctx.tag_machinery(
                    Expr::lit(Lit::Bool(true)),
                    match_span,
                    "lower.match_guard",
                ),
                body,
            });
            continue;
        }
        let Some(ArmPattern::Tag(pat)) = &arm.pattern else {
            // The default arm binds nothing — the tags it covers have different
            // payload types, so there is no single thing to bind — and lowers to a
            // tag-less `Branch`, which is what makes it the fallback.
            let body = lower_body(&arm.body, outer_bindings, ctx)?;
            branches.push(Branch {
                pattern: None,
                // Tag dispatch carries no boolean test, so every arm's guard is
                // manufactured encoding — what makes `match` and the guarded
                // `if`/`elif` chain one first-match rule over one node.
                guard: ctx.tag_machinery(
                    Expr::lit(Lit::Bool(true)),
                    match_span,
                    "lower.match_guard",
                ),
                body,
            });
            continue;
        };
        // Every Pattern needs a payload binder. Reserve an inaccessible name for absent
        // or ignored payloads so source code cannot refer to them.
        let (binder, binder_occurrence) = match &pat.payload {
            PayloadPattern::Named(name) => {
                (name.node.as_str().to_string(), ctx.occurrence_at(name.span))
            }
            PayloadPattern::Ignored | PayloadPattern::Absent => {
                (ctx.fresh_ignored_payload(), Occurrence::mint())
            }
        };
        // `emit_case` constrains an absent payload to Unit. An ignored payload has no
        // such constraint: declining to read it does not require its absence.
        let empty_payload = matches!(pat.payload, PayloadPattern::Absent);
        let mut arm_scope = outer_bindings.clone();
        arm_scope.insert(binder.clone());
        let body = ctx.with_shadowed(vec![binder.clone()], |ctx| {
            lower_body(&arm.body, &arm_scope, ctx)
        })?;
        let head = PatternHead::Tag(ctx.label(&pat.tag_qualifier, &pat.tag, pat.tag_span)?);
        branches.push(Branch {
            pattern: Some(Pattern {
                head,
                head_occurrence: ctx.occurrence_at(pat.tag_span),
                binding: TypedBinding {
                    parameter_mode: Default::default(),
                    name: binder.into(),
                    occurrence: binder_occurrence,
                    ty: Type::Hole,
                    user_annotation: None,
                    transparency: BindingTransparency::Transparent,
                    site: None,
                },
                empty_payload,
            }),
            guard: ctx.tag_machinery(Expr::lit(Lit::Bool(true)), match_span, "lower.match_guard"),
            body,
        });
    }
    // The `Case` images the `match` statement. A statement is not a
    // `Spanned<ChlExpr>`, so it has no `Source` node — `tag_image` is the image
    // marker at `Nature::Machinery` (`src/ccl/design/provenance.md`, "The seam").
    Ok(ctx.tag_image(
        Expr::new(TypedExprNode::Case {
            scrutinee: Some(Box::new(scrutinee_expr)),
            branches,
            refuted: Vec::new(),
        }),
        match_span,
    ))
}

/// The first tag or constructor appearing on more than one arm, if any: a tag by its
/// label, so two arms match one tag when their labels agree whatever their spellings,
/// and a constructor qualified by its type.
fn first_duplicate_tag(
    arms: &[MatchArm],
    ctx: &LoweringContext,
) -> Result<Option<String>, LoweringError> {
    /// What an arm matches: a tag, or a constructor of the type it names.
    #[derive(PartialEq, Eq, Hash)]
    enum Matched<'a> {
        Tag(Label),
        Constructor { ty: &'a SmolStr, ctor: &'a SmolStr },
    }
    let mut seen = HashSet::new();
    for pattern in arms.iter().filter_map(|arm| arm.pattern.as_ref()) {
        let matched = match pattern {
            ArmPattern::Tag(pat) => {
                Matched::Tag(ctx.label(&pat.tag_qualifier, &pat.tag, pat.tag_span)?)
            }
            ArmPattern::Constructor(pat) => {
                let ty = pat
                    .type_path
                    .last()
                    .expect("a constructor pattern names its type");
                Matched::Constructor {
                    ty: &ty.node,
                    ctor: &pat.ctor.node,
                }
            }
        };
        if seen.contains(&matched) {
            return Ok(Some(match matched {
                Matched::Tag(label) => label.to_string(),
                Matched::Constructor { ty, ctor } => format!("{ty}::{ctor}"),
            }));
        }
        seen.insert(matched);
    }
    Ok(None)
}

/// Lower a [`ChlStmt::If`] (a flattened `if`/`elif`/`else` chain) to a
/// [`TypedExprNode::Case`] expression.
///
/// Each [`IfBranch`] becomes one [`Branch`] (with the branch's `cond` as guard
/// and `body` lowered as a nested statement block). A trailing `else_body`
/// becomes the final branch with an always-`true` guard.
///
/// A bare `if` without an `else` clause is not value-returning and is rejected
/// with [`LoweringError::Unsupported`].
pub(super) fn lower_if(
    if_span: Span,
    branches: &[IfBranch],
    else_body: Option<&[Spanned<ChlStmt>]>,
    statement: bool,
    outer_bindings: &HashSet<String>,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    if else_body.is_none() && !statement {
        return Err(LoweringError::unsupported(
            if_span,
            "if without else is not supported as a value-returning expression",
        ));
    }
    // A sink declaration is not permitted inside if/else arms.
    let mut out_branches = Vec::with_capacity(branches.len() + 1);
    for branch in branches {
        let guard = lower_expr(&branch.cond, ctx)?;
        let body = lower_stmts_inner(&branch.body, outer_bindings, ctx, false)?;
        out_branches.push(Branch {
            pattern: None,
            guard,
            body,
        });
    }
    // A statement's missing `else` does nothing.
    let else_expr = match else_body {
        Some(else_body) => lower_stmts_inner(else_body, outer_bindings, ctx, false)?,
        None => ctx.tag_machinery(Expr::lit(Lit::Unit), if_span, "lower.if_no_else"),
    };
    // The `else` arm's always-true guard is manufactured encoding; the `Case`
    // itself images the if/else statement.
    out_branches.push(Branch {
        pattern: None,
        guard: ctx.tag_machinery(Expr::lit(Lit::Bool(true)), if_span, "lower.if_else"),
        body: else_expr,
    });
    Ok(ctx.tag_image(
        Expr::new(TypedExprNode::Case {
            scrutinee: None,
            branches: out_branches,
            refuted: Vec::new(),
        }),
        if_span,
    ))
}

/// The std module that declares the `@Builtin` marked at `at`, or the refusal of one declared
/// elsewhere ([`builtin_misplaced`]).
pub(super) fn builtin_module(
    at: Span,
    is_top_level: bool,
    ctx: &LoweringContext,
) -> Result<String, LoweringError> {
    match ctx.module.labels.as_ref().filter(|m| m.is_std()) {
        Some(module) if is_top_level => Ok(module.to_string()),
        _ => Err(builtin_misplaced(at)),
    }
}

/// The refusal of the `@Builtin` marked at `at` outside a std module's top level, the one place
/// a `@Builtin` stands (`docs/chl-spec.md`, "9.16 The std root").
pub(super) fn builtin_misplaced(at: Span) -> LoweringError {
    LoweringError::unsupported(
        at,
        "a `@Builtin` declaration stands only at a std module's top level, and the compiler \
         supplies its value",
    )
}

/// Declare the `@Builtin type` `name`, marked at `at` and declared at `span`, for the whole
/// module.
fn pre_declare_builtin_type(
    name: &Spanned<SmolStr>,
    at: Span,
    span: Span,
    ctx: &mut LoweringContext,
) -> Result<(), LoweringError> {
    let module = builtin_module(at, true, ctx)?;
    if let Some(StdioBuiltin::Positions) = StdioBuiltin::supplied_by(&module, &name.node) {
        declare_positions(name, span, ctx);
        return Ok(());
    }
    match HttpBuiltin::supplied_by(&module, &name.node) {
        Some(HttpBuiltin::Keys) => declare_http_keys(name, span, ctx),
        _ => Err(LoweringError::unsupported(
            at,
            format!("the compiler supplies no type `{module}::{}`", name.node),
        )),
    }
}

/// The body the compiler supplies for the `@Builtin` function `name` of a std module's top level,
/// marked at `at`, which the compiler knows by its path (`docs/chl-spec.md`, "9.16 The std root").
/// `std::io::stdin::lines` acquires standard input. Any other function of no parameters is a
/// reading keyed by the function's site. A function of parameters runs a primitive, applied to
/// its one parameter or to the tuple of its parameters, whose type is the one the declaration
/// writes ([`stamp_primitive`]).
fn builtin_body(
    at: Span,
    name: &str,
    params: &[Param],
    output: Option<&Spanned<ChlExpr>>,
    is_top_level: bool,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    let module = builtin_module(at, is_top_level, ctx)?;
    if let Some(StdioBuiltin::Lines) = StdioBuiltin::supplied_by(&module, name) {
        return lines_body(at, params, output, ctx);
    }
    if let Some(kind) = ReadingKind::supplied_by(&module, name) {
        if let Some(param) = params.first() {
            return Err(LoweringError::unsupported(
                param.name_span,
                format!("`{module}::{name}` is a reading, which takes no parameters"),
            ));
        }
        let reading = Expr::new(TypedExprNode::Reading(Reading {
            kind,
            site: ctx.places.site(at),
        }))
        .with_ty(Type::Base(BaseType::Int));
        return Ok(ctx.tag_image(reading, at));
    }
    let Some(primitive) = Primitive::supplied_by(&module, name) else {
        return Err(LoweringError::unsupported(
            at,
            format!("the compiler supplies no function `{module}::{name}`"),
        ));
    };
    if params.len() != primitive.arity() {
        let count = |n: usize| match n {
            0 => "no parameters".to_string(),
            1 => "one parameter".to_string(),
            2 => "two parameters".to_string(),
            n => format!("{n} parameters"),
        };
        return Err(LoweringError::unsupported(
            at,
            format!(
                "`{module}::{name}` takes {}, and its declaration writes {}",
                count(primitive.arity()),
                count(params.len())
            ),
        ));
    }
    let mut args: Vec<Expr> = params
        .iter()
        .map(|p| {
            let read = Expr::var(p.name.as_str().to_string());
            ctx.tag_machinery(read, p.name_span, "lower.builtin_def")
        })
        .collect();
    let argument = match args.len() {
        1 => args.pop().expect("one argument"),
        _ => ctx.tag_machinery(Expr::tuple(args), at, "lower.builtin_def"),
    };
    for param in params {
        if param.annotation.is_none() {
            return Err(LoweringError::unsupported(
                param.name_span,
                format!(
                    "`{module}::{name}` is a `@Builtin def`, so its declaration writes the type of each parameter, and `{}` has none",
                    param.name
                ),
            ));
        }
    }
    if output.is_none() {
        return Err(LoweringError::unsupported(
            at,
            format!(
                "`{module}::{name}` is a `@Builtin def`, so its declaration writes its result type"
            ),
        ));
    }
    let function = ctx.tag_machinery(
        Expr::builtin(Builtin::Primitive(primitive)),
        at,
        "lower.builtin_def",
    );
    Ok(ctx.tag_image(Expr::apply(argument, function), at))
}

/// The nominal type `ty` names where it is the single-constructor form `type N = R` of a module
/// with no type parameters over a base type `R`, with its declaration and `R`. A `@Builtin def`
/// may take and answer such a type: its primitive reads and answers `R`, and the definition
/// unwraps each such argument with `N::extract` and wraps such a result with `N::new`
/// ([`stamp_primitive`]).
fn scalar_nominal(ty: &Type) -> Option<(Rc<NominalDecl>, Type)> {
    let Type::Nominal(decl, args) = ty.peel_refinements() else {
        return None;
    };
    if !args.is_empty() || !decl.declares_extract {
        return None;
    }
    let [ctor] = decl.body().ctors.as_slice() else {
        return None;
    };
    let [(_, payload)] = ctor.params.as_slice() else {
        return None;
    };
    matches!(payload.peel_refinements(), Type::Base(_)).then(|| (Rc::clone(decl), payload.clone()))
}

/// Stamp the primitive from the lowered function's declaration. The parameter and result
/// annotations are lowered by the ordinary definition path. Their refinements are trusted;
/// the implementation's signature checks only their underlying types.
///
/// A parameter or result that is a [`scalar_nominal`] declares the primitive's type at the
/// nominal type's representation: the body reads such a parameter through `N::extract` and
/// builds such a result with `N::new`, so the runtime still runs the primitive over base columns.
fn stamp_primitive(
    at: Span,
    primitive: Primitive,
    params: &[Param],
    output: Span,
    func: &mut Expr,
    ctx: &mut LoweringContext,
) -> Result<(), LoweringError> {
    let (module, name) = primitive.declared_at();
    let TypedExprNode::Lambda {
        params: bindings,
        body,
    } = &mut func.node
    else {
        unreachable!("a definition lowers to a lambda");
    };
    let mut domain: Vec<Type> = bindings
        .iter()
        .map(|b| b.annotation_ty().expect("builtin parameter type").clone())
        .collect();
    let TypedExprNode::Let {
        binding,
        bound_expr,
        ..
    } = &mut body.node
    else {
        unreachable!("a result annotation lowers to a let");
    };
    let result = binding
        .annotation_ty()
        .expect("builtin result type")
        .clone();
    if let Some(param) = params
        .iter()
        .find(|p| crate::ccl::subst::type_free_vars(&result).contains(&Name::from(p.name.as_str())))
    {
        return Err(LoweringError::unsupported(
            output,
            format!(
                "the result type of the `@Builtin def` `{module}::{name}` reads its parameter `{}`; a primitive's result type reads none of its parameters",
                param.name
            ),
        ));
    }
    let written_domain = domain.clone();
    let written_result = result.clone();
    let unwrapped_params: Vec<Option<Rc<NominalDecl>>> = domain
        .iter_mut()
        .map(|ty| {
            scalar_nominal(ty).map(|(decl, payload)| {
                *ty = payload;
                decl
            })
        })
        .collect();
    let (result, wrapped_result) = match scalar_nominal(&result) {
        Some((decl, payload)) => (payload, Some(decl)),
        None => (result, None),
    };
    let signature = primitive.signature();
    let base = |t: crate::primitive::ScalarType| match t {
        crate::primitive::ScalarType::Int => BaseType::Int,
        crate::primitive::ScalarType::Bool => BaseType::Bool,
        crate::primitive::ScalarType::String => BaseType::String,
    };
    let reads = |ty: &Type, t| matches!(ty.peel_refinements(), Type::Base(b) if *b == base(t));
    let answers = |ty: &Type| match signature.result {
        ResultType::Base(t) => reads(ty, t),
        ResultType::Option(t) => ty
            .peel_refinements()
            .option_payload()
            .is_some_and(|payload| reads(payload, t)),
    };
    let answered = match signature.result {
        ResultType::Base(t) => base(t).to_string(),
        ResultType::Option(t) => format!("{}({})", crate::ccl::nominal::OPTION, base(t)),
    };
    let agrees = domain.len() == signature.params.len()
        && domain
            .iter()
            .zip(signature.params)
            .all(|(ty, t)| reads(ty, *t))
        && answers(&result);
    if !agrees {
        let written = |types: &mut dyn Iterator<Item = String>, result: String| {
            let types: Vec<String> = types.collect();
            match types.as_slice() {
                [one] => format!("`{one} => {result}`"),
                _ => format!("`({}) => {result}`", types.join(", ")),
            }
        };
        return Err(LoweringError::unsupported(
            at,
            format!(
                "the compiler's `{module}::{name}` is {}, and its declaration writes {}",
                written(
                    &mut signature.params.iter().map(|t| base(*t).to_string()),
                    answered
                ),
                written(
                    &mut written_domain
                        .iter()
                        .map(|ty| ty.peel_refinements().to_string()),
                    written_result.peel_refinements().to_string()
                ),
            ),
        ));
    }
    let domain = match domain.len() {
        1 => domain.pop().expect("one parameter"),
        _ => Type::Tuple(domain),
    };
    let TypedExprNode::Apply { function, .. } = &mut bound_expr.node else {
        unreachable!("a primitive body applies its compiler-supplied function");
    };
    assert!(
        matches!(function.node, TypedExprNode::Builtin(Builtin::Primitive(p)) if p == primitive)
    );
    function.ty = Type::fun(domain, result);
    // The arguments the definition passes are its parameters, one or a tuple of them.
    let label = "lower.builtin_def";
    let TypedExprNode::Apply { argument, .. } = &mut bound_expr.node else {
        unreachable!("a primitive body applies its compiler-supplied function");
    };
    for (param, decl) in params.iter().zip(&unwrapped_params) {
        let Some(decl) = decl else { continue };
        let extract = format!("{}::extract", decl.name);
        let unwrap = |read: &mut Expr, ctx: &mut LoweringContext| {
            let name = Name::from(param.name.as_str());
            if matches!(&read.node, TypedExprNode::Var(n) if *n == name) {
                let function =
                    ctx.tag_machinery(Expr::var(extract.as_str()), param.name_span, label);
                let argument = std::mem::replace(read, crate::ccl::ccl_utils::unit_expr());
                *read = ctx.tag_machinery(Expr::apply(argument, function), param.name_span, label);
            }
        };
        match &mut argument.node {
            TypedExprNode::Tuple(elements) => elements.iter_mut().for_each(|e| unwrap(e, ctx)),
            _ => unwrap(argument, ctx),
        }
    }
    if let Some(decl) = wrapped_result {
        let build = ctx.tag_machinery(Expr::var(format!("{}::new", decl.name)), output, label);
        let payload = std::mem::replace(bound_expr.as_mut(), crate::ccl::ccl_utils::unit_expr());
        **bound_expr = ctx.tag_machinery(Expr::apply(payload, build), output, label);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::test_helpers::*;
    use super::super::*;
    use crate::ccl::symbolic::symbolic;
    use indoc::indoc;
    use rstest::rstest;

    #[rstest]
    #[case(
        "forall (C, A) C => A requires r: Iterable(C), forall (G: Codomain(r::Elements)) G <: A",
        "r::Elements"
    )]
    #[case(
        "forall (A, C <: _ |=> _) (C => Int) requires forall (G: Codomain(C)) G <: A",
        "C"
    )]
    fn a_codomain_bound_fills_the_existing_collection_result(
        #[case] annotation: &str,
        #[case] source: &str,
    ) {
        let Type::Poly(poly) = lower_type(annotation) else {
            panic!("expected a polymorphic type");
        };
        let member = poly
            .params
            .iter()
            .find(|parameter| parameter.param.spelling == source)
            .expect("the source of the codomain is declared");
        let Some(Type::Fun { codomain, .. }) = member.bound() else {
            panic!("expected a collection bound");
        };
        assert!(matches!(&**codomain, Type::Param(result) if result.spelling == "A"));
        assert!(member.upper.is_empty());
    }

    #[test]
    fn a_source_reference_with_the_module_body_spelling_survives_lowering() {
        let module = parse_module(indoc! {"
            x = __module_body
            x
        "});
        let expr = lower_stmts(&module, &mut std_context())
            .into_result()
            .expect("the source reference lowers");
        let TypedExprNode::Let {
            bound_expr, body, ..
        } = expr.node
        else {
            panic!("the assignment lowers to a let");
        };
        assert_eq!(symbolic(&bound_expr), "__module_body");
        assert_eq!(symbolic(&body), "x");
    }

    /// The funkind of each data-function type in `ty`, outermost first: `Some(true)` for a
    /// funkind hole, `Some(false)` for a plain collection.
    fn data_kinds(ty: &Type, out: &mut Vec<bool>) {
        if let Type::Fun { fun_kind, .. } = ty {
            match fun_kind {
                crate::ccl::FunKind::Var(v) => out.push(v.is_hole()),
                crate::ccl::FunKind::Data(None) => out.push(false),
                _ => {}
            }
        }
        ty.walk_children(|c| data_kinds(c, out));
    }

    /// A data-function type's funkind is a hole where its domain is a bare `_`, and a plain
    /// collection's where the program writes any other domain, a type parameter included
    /// (`docs/chl-spec.md`, "6.3 Direction: collection types \[Decided\]").
    #[rstest]
    #[case::a_written_domain("Int |=> Int", &[false])]
    #[case::a_hole("_ |=> Int", &[true])]
    #[case::a_hole_inside_the_domain("{_, Int} |=> Int", &[false])]
    #[case::a_parameter_at_one_position("forall (D) (D |=> Int) => Int", &[false])]
    #[case::a_parameter_at_two(
        "forall (D) {D |=> Int, D |=> Int} => Int",
        &[false, false]
    )]
    #[case::a_parameter_beside_its_result("forall (D) (D |=> Int) => D |=> Int", &[false, false])]
    fn a_data_function_types_kind_follows_its_domain(#[case] code: &str, #[case] holes: &[bool]) {
        let mut out = Vec::new();
        data_kinds(&lower_type(code), &mut out);
        assert_eq!(out, holes, "{code}");
    }

    /// Each hole in a written bound becomes a bound-hole parameter, which a written member bound
    /// replacing that bound drops where nothing uses it. The mark is the parameter's own, so a
    /// declared parameter is never dropped that way, whatever its spelling.
    #[test]
    fn a_hole_in_a_bound_is_a_bound_hole_parameter() {
        let member = crate::ccl::ty::TypeParam::declared("r::Elements");
        let mut params = Vec::new();
        super::holes_to_params(&lower_type("{_, Int} => _"), &member, &mut params, 0);
        let spellings: Vec<&str> = params.iter().map(|p| p.param.spelling.as_str()).collect();
        assert_eq!(spellings, ["_1 of r::Elements", "_2 of r::Elements"]);
        assert!(
            params
                .iter()
                .all(|p| p.param.bound_hole && !p.param.anonymous)
        );
        assert!(!crate::ccl::ty::TypeParam::declared("_1 of r::Elements").bound_hole);
    }

    // -----------------------------------------------------------------------
    // Statement block tests (let bindings)
    // -----------------------------------------------------------------------

    #[rstest]
    #[case(
        indoc::indoc! {r#"
            x = 2
            x"#},
        indoc::indoc! {r#"
            let x = 2
            in x"#}
    )]
    #[case(
        indoc::indoc! {r#"
            x = 2
            y = x
            y"#},
        indoc::indoc! {r#"
            let x = 2
            in let y = x
            in y"#}
    )]
    #[case(
        indoc::indoc! {r#"
            x = 2 + 3
            y = x * 4
            y"#},
        indoc::indoc! {r#"
            let x = 2 + 3
            in let y = x * 4
            in y"#}
    )]
    // Note: SSA and ANF disallow this sort of redefinition; our less-normalised
    // representation allows shadowing the same binding name.
    #[case(
        indoc::indoc! {r#"
            x = 2 + 3
            x = x * 4
            x"#},
        indoc::indoc! {r#"
            let x = 2 + 3
            in let x = x * 4
            in x"#}
    )]
    // Augmented assignment: `x op= e` is a mutable write (`MutWrite`) — the target
    // must be introduced mutable with `:=`.
    #[case(
        indoc::indoc! {r#"
            x := 0
            x += 1
            x"#},
        indoc::indoc! {r#"
            x : Mut(_, _) := 0
            in x := x + 1; x"#}
    )]
    #[case(
        indoc::indoc! {r#"
            x := 10
            x -= 3
            x"#},
        indoc::indoc! {r#"
            x : Mut(_, _) := 10
            in x := x - 3; x"#}
    )]
    #[case(
        indoc::indoc! {r#"
            x := 2
            x *= 5
            x"#},
        indoc::indoc! {r#"
            x : Mut(_, _) := 2
            in x := x * 5; x"#}
    )]
    #[case(
        indoc::indoc! {r#"
            x := 7
            x //= 2
            x"#},
        indoc::indoc! {r#"
            x : Mut(_, _) := 7
            in x := x // 2; x"#}
    )]
    // Chained augmented assignments are a sequence of mutable writes.
    #[case(
        indoc::indoc! {r#"
            x := 0
            x += 1
            x += 2
            x"#},
        indoc::indoc! {r#"
            x : Mut(_, _) := 0
            in x := x + 1; x := x + 2; x"#}
    )]
    // A feed declaration introduces a Defer node.
    #[case(
        indoc::indoc! {r#"
            x: Feed(_)
            x"#},
        indoc::indoc! {r#"
            let x = defer
            in x"#}
    )]
    // x <<= expr (AugAssign LShift) lowers to ExprStmt(Define(x, expr), body).
    #[case(
        indoc::indoc! {r#"
            x: Feed(_)
            x <<= 1
            x"#},
        indoc::indoc! {r#"
            let x = defer
            in define(x, 1); x"#}
    )]
    // x << expr as a middle statement lowers to ExprStmt(Feed(x, expr), body).
    #[case(
        indoc::indoc! {r#"
            x: Feed(_)
            x << 1
            x"#},
        indoc::indoc! {r#"
            let x = defer
            in feed(x, 1); x"#}
    )]
    // defer with an intervening let binding before the define.
    #[case(
        indoc::indoc! {r#"
            x: Feed(_)
            y = 5
            x <<= y + 1
            x"#},
        indoc::indoc! {r#"
            let x = defer
            in let y = 5
            in define(x, y + 1); x"#}
    )]
    // Two independent defers each get their own Let/Defer node.
    #[case(
        indoc::indoc! {r#"
            x: Feed(_)
            y: Feed(_)
            x <<= 1
            y <<= 2
            x"#},
        indoc::indoc! {r#"
            let x = defer
            in let y = defer
            in define(x, 1); define(y, 2); x"#}
    )]
    fn test_lower_stmts(#[case] code: &str, #[case] expected: &str) {
        let stmts = parse_module(code);
        let ccl = lower_stmts(&stmts, &mut std_context())
            .into_result()
            .expect("lowering failed");
        assert_eq!(symbolic(&ccl), expected);
    }

    // -----------------------------------------------------------------------
    // Future construct tests — ignored until lowering is implemented.
    //
    // These are CHL expressions that will produce Expr::Let nodes in value
    // position once supported. They must be promoted to end-to-end pipeline
    // tests (CHL → CCL → Operators) at that point: operator conversion binds
    // each Let in a scope entered through `OpConversionContext::enter_scope`
    // (the `Let` arm of `operator_conversion::convert_impl_inner`), and only
    // converting a Let in a new position checks it against that.
    // -----------------------------------------------------------------------

    /// `if/else` with branch-local variables lowers to
    /// `let result = { cond → let tmp = … in …; true → let tmp = … in … } in result`.
    /// Each branch binds its own `tmp`, which operator conversion scopes to that
    /// branch through the `Let` arm's `OpConversionContext::enter_scope`.
    #[test]
    #[ignore = "if/else as a non-final statement (assignment-binding desugaring) is not yet \
                implemented; if/else as a final value-returning statement is now supported"]
    fn test_lower_if_else_branch_locals() {
        let code = indoc::indoc! {r#"
            if cond:
                tmp = 1
                result = tmp + 1
            else:
                tmp = 2
                result = tmp + 2
            result"#};
        let stmts = parse_module(code);
        let ccl = lower_stmts(&stmts, &mut std_context())
            .into_result()
            .expect("lowering failed");
        // Non-final if/else with assignment desugaring: this test remains ignored.
        // When implemented, the expected structure is:
        // let result = { cond → let tmp = 1 in tmp + 1; true → let tmp = 2 in tmp + 2 } in result
        assert_eq!(symbolic(&ccl), "");
    }

    /// Walrus operator `(y := expr)` lowers to `Expr::Let` in expression position,
    /// placing a Let directly in the value field of an outer Let:
    /// `let x = (let y = 5 in y) + 1 in x`.
    /// This is the only planned CHL construct that puts a Let directly in
    /// Let.value (not inside a Case branch). Operator conversion converts the
    /// inner Let in a scope of its own, entered while the outer binding's value
    /// is converted and exited before the outer body is.
    #[test]
    #[ignore = "walrus operator (:=) not yet in the CHL grammar"]
    fn test_lower_walrus_let_in_value_position() {
        let code = indoc::indoc! {r#"
            x = (y := 5) + 1
            x"#};
        let stmts = parse_module(code);
        let ccl = lower_stmts(&stmts, &mut std_context())
            .into_result()
            .expect("lowering failed");
        // Fill in the expected string when `:=` is added to the CHL grammar
        // and lowering. Structure: let x = (let y = 5 in y) + 1 in x.
        assert_eq!(symbolic(&ccl), "");
    }

    // -----------------------------------------------------------------------
    // if/else lowering tests
    //
    // TODO: CHL if/else is currently only supported in *tail position*, where
    // the whole block is treated as an expression. Non-tail if/else statements
    // (where bindings from inside the block are used by subsequent statements)
    // require a statement-level IR pass that doesn't yet exist; see
    // `test_lower_if_else_branch_locals` and `test_lower_non_tail_if` below.
    // -----------------------------------------------------------------------

    #[rstest]
    // Simple if/else as the final statement.
    #[case(indoc::indoc! {r#"
        if x:
            1
        else:
            0"#}, "{ x → 1; true → 0 }")]
    // Scrutinee from an outer let binding.
    #[case(
        indoc::indoc! {r#"
            x = 5
            if x > 3:
                10
            else:
                0"#},
        indoc::indoc! {r#"
            let x = 5
            in { x > 3 → 10; true → 0 }"#}
    )]
    // elif chain: CHL's flat `Stmt::If { branches, else_body }` lowers to a single Case
    // with one branch per `if`/`elif` plus a true-guard for the `else`.
    #[case(
        indoc::indoc! {r#"
            if c1:
                1
            elif c2:
                2
            else:
                3"#},
        "{ c1 → 1; c2 → 2; true → 3 }"
    )]
    // Multi-statement arm body: last stmt must be a bare expression.
    #[case(
        indoc::indoc! {r#"
            if x:
                a = 1
                a
            else:
                0"#},
        indoc::indoc! {r#"
            { x → let a = 1
            in a; true → 0 }"#}
    )]
    fn test_lower_if(#[case] code: &str, #[case] expected: &str) {
        let stmts = parse_module(code);
        let ccl = lower_stmts(&stmts, &mut std_context())
            .into_result()
            .expect("lowering failed");
        assert_eq!(symbolic(&ccl), expected);
    }

    /// A bare `if` (no `else`) in non-tail position: rejected today because
    /// CHL has no side effects, so a branch that produces no value on the
    /// false path has no well-typed CCL representation. Requires a
    /// statement-level IR to handle correctly.
    #[test]
    #[ignore = "non-tail if/else requires a statement-level IR pass (not yet implemented)"]
    fn test_lower_non_tail_if() {
        let code = indoc::indoc! {r#"
            x = 1
            if x > 0:
                x = x + 1
            result = x
            result"#};
        let stmts = parse_module(code);
        let _ccl = lower_stmts(&stmts, &mut std_context())
            .into_result()
            .expect("lowering failed");
        // Expected once implemented:
        // let x = 1 in let x = { x > 0 → x + 1; true → x } in let result = x in result
    }

    #[test]
    fn test_lower_if_without_else_rejected() {
        let err = expect_one_lowering_error(indoc::indoc! {r#"
            if x:
                1"#});
        assert!(matches!(err, LoweringError::Unsupported { .. }));
    }

    // -----------------------------------------------------------------------
    // `if`/`match` in value position: a block right-hand side, and the one-line
    // `match`. Both arrive as `ChlExpr::Block` and lower to the `Case` the
    // ternary and the tail-position statement forms already produce.
    // -----------------------------------------------------------------------

    #[rstest]
    // A block `if` on the right of an assignment is the `Case` the tail-position
    // form lowers to, bound by the assignment's `let`.
    #[case(
        indoc! {"
            x = if c:
                    1
                else:
                    2
            x"},
        indoc! {"
            let x = { c → 1; true → 2 }
            in x"}
    )]
    // The elif chain is one `Case`, exactly as at statement level.
    #[case(
        indoc! {"
            x = if a:
                    1
                elif b:
                    2
                else:
                    3
            x"},
        indoc! {"
            let x = { a → 1; b → 2; true → 3 }
            in x"}
    )]
    // A branch is a full block: its own bindings, and its last statement's value.
    #[case(
        indoc! {"
            x = if c:
                    a = 1
                    a + 1
                else:
                    2
            x"},
        indoc! {"
            let x = { c → let a = 1
            in a + 1; true → 2 }
            in x"}
    )]
    // A block `match` right-hand side, and the one-line spelling of the same
    // dispatch, lower alike.
    #[case(
        indoc! {"
            x = match v:
                case `a(n):
                    n
                case `b:
                    0
            x"},
        indoc! {"
            let x = match v { `a(n) → n; `b(__match_payload_0) → 0 }
            in x"}
    )]
    #[case(
        indoc! {"
            x = (match v: case `a(n): n case `b: 0)
            x"},
        indoc! {"
            let x = match v { `a(n) → n; `b(__match_payload_0) → 0 }
            in x"}
    )]
    // A nested one-line `match` carries its own bracket, and nests in the IR.
    #[case(
        indoc! {"
            x = (match v: case `a(w): (match w: case `p: 1) case `b: 0)
            x"},
        indoc! {"
            let x = match v { `a(w) → match w { `p(__match_payload_0) → 1 }; \
            `b(__match_payload_1) → 0 }
            in x"}
    )]
    fn test_lower_block_value(#[case] code: &str, #[case] expected: &str) {
        let stmts = parse_module(code);
        let ccl = lower_stmts(&stmts, &mut std_context())
            .into_result()
            .expect("lowering failed");
        assert_eq!(symbolic(&ccl), expected);
    }

    /// A block right-hand side is the same `Case` the ternary builds, so the two
    /// spellings of a two-way choice lower to one node.
    #[test]
    fn test_block_if_and_ternary_agree() {
        let lower = |code: &str| {
            let stmts = parse_module(code);
            symbolic(
                &lower_stmts(&stmts, &mut std_context())
                    .into_result()
                    .expect("lowering failed"),
            )
        };
        assert_eq!(
            lower(indoc! {"
                x = if c:
                        1
                    else:
                        2
                x"}),
            lower(indoc! {"
                x = 1 if c else 2
                x"})
        );
    }

    /// A `for` inside a branch of a block right-hand side sees the names bound
    /// above the assignment, so `acc += i` reads as a write to the accumulator
    /// rather than as a `+=` to a non-mutable. Without the scope the loop
    /// rejects `acc` as not a mutable variable.
    #[test]
    fn test_block_right_hand_side_sees_the_enclosing_scope() {
        let stmts = parse_module(indoc! {"
            acc := 0
            x = if c:
                    for i in [1, 2]:
                        acc += i
                    acc
                else:
                    0
            x"});
        let ccl = lower_stmts(&stmts, &mut std_context())
            .into_result()
            .expect("lowering failed");
        let rendered = symbolic(&ccl);
        assert!(
            rendered.contains("acc :="),
            "the loop writes the outer accumulator, got: {rendered}"
        );
    }

    /// A mutable variable a block right-hand side declares itself is written
    /// normally: the declaration and every write share the block's scope, so
    /// the advance reaches every read of it.
    #[test]
    fn test_block_right_hand_side_writes_its_own_mutable() {
        let stmts = parse_module(indoc! {"
            x = if c:
                    s := 0
                    for i in [1, 2]:
                        s += i
                    s
                else:
                    0
            x"});
        let ccl = lower_stmts(&stmts, &mut std_context())
            .into_result()
            .expect("lowering failed");
        let rendered = symbolic(&ccl);
        assert!(
            rendered.contains("s :="),
            "the loop writes the block-local accumulator, got: {rendered}"
        );
    }

    /// A bare `if` has no value on the false path, in an assignment as anywhere
    /// else that requires one.
    #[test]
    fn test_block_right_hand_side_without_else_rejected() {
        let err = expect_one_lowering_error(indoc! {"
            x = if c:
                    1
            x"});
        let LoweringError::Unsupported { message, .. } = &err else {
            panic!("expected an unsupported error, got {err:?}")
        };
        assert!(
            message.contains("if without else"),
            "expected the missing-else rejection, got: {message}"
        );
    }

    /// A colon-free brace group `{T, U}` is structural *type* syntax; it has no
    /// term-level value, so it is rejected in value position (it is accepted as
    /// a tuple type in annotation position — see `lower_type_annotation`).
    #[test]
    fn test_brace_group_as_value_rejected() {
        let err = expect_one_lowering_error("{1, 2}");
        let LoweringError::Unsupported { message, .. } = &err else {
            panic!("expected an unsupported error, got {err:?}")
        };
        assert!(
            message.contains("type syntax"),
            "expected a type-syntax hint, got: {message}"
        );
    }

    /// A brace record `{name: T}` is a record *type*; a record *value* is
    /// `(name=value)`, so the brace form is rejected in value position.
    #[test]
    fn test_brace_record_as_value_rejected() {
        let err = expect_one_lowering_error("{name: 1}");
        let LoweringError::Unsupported { message, .. } = &err else {
            panic!("expected an unsupported error, got {err:?}")
        };
        assert!(
            message.contains("(name=value)"),
            "expected a paren-record hint, got: {message}"
        );
    }

    /// A refinement type annotation `{T where p}` lowers to a
    /// [`Type::Refinement`], and — the rule that distinguishes it from an
    /// ordinary predicate — the anonymous subject `_` in `p` lowers to the
    /// reserved refinement binder `__elem` (`REFINEMENT_BINDER`), *not* a
    /// variable named `_`. That resolution is what the
    /// `in_refinement_predicate` flag buys: `_` denotes "the value being
    /// refined" only inside a predicate.
    ///
    /// `symbolic` renders only a binding's inferred `ty`, and the annotation
    /// rides `user_annotation` (still `Hole`-typed pre-inference), so the test
    /// reads the annotation back off the `Let` and renders *its* type — one
    /// string that surfaces the base, the predicate, and the resolved subject.
    ///
    /// Each case is the annotated binding alone; the trailing `x` that makes it
    /// a program is appended below.
    #[rstest]
    // Flat refinement: the predicate's `_` becomes `__elem`.
    #[case("x: {Int where _ != 0} = 5", "{Int | __elem != 0}")]
    // Nested refinement: both levels' `_` resolve to `__elem`, and the
    // save/restore of `in_refinement_predicate` around the inner annotation
    // keeps the flag from leaking — the outer `_` still lowers to `__elem`
    // after the inner predicate closes. The two written levels land as one
    // refinement set: both predicates restrict the same element, so the source's
    // nesting carries nothing the set does not.
    #[case(
        "x: { {Int where _ != 1} where _ != 0} = 5",
        "{Int | __elem != 0, __elem != 1}"
    )]
    // A one-line `match` as the predicate. The refinement's braces are the
    // bracket that closes the arm list, so the predicate needs no parentheses of
    // its own; `{…}` suppresses newlines, which is what puts the indented `match`
    // out of reach here (`docs/chl-spec.md`, "6.4 Refinement syntax").
    #[case(
        "x: {{`a | `b} where match _: case `a: True case `b: False} = v",
        "{{`a | `b} | match __elem { `a(__match_payload_0) → true; \
         `b(__match_payload_1) → false }}"
    )]
    fn test_lower_refinement_annotation(#[case] code: &str, #[case] expected_ty: &str) {
        use crate::ccl::{Type, TypedExprNode};

        let stmts = parse_module(&format!("{code}\nx"));
        let ccl = lower_stmts(&stmts, &mut std_context())
            .into_result()
            .expect("lowering failed");
        let TypedExprNode::Let { binding, .. } = &ccl.node else {
            panic!("expected a top-level Let, got {:?}", ccl.node);
        };
        let ann = binding
            .annotation_ty()
            .expect("an annotated assignment must carry a user annotation");
        assert!(
            matches!(ann, Type::Refinement(..)),
            "expected a Type::Refinement, got {ann:?}"
        );
        assert_eq!(format!("{ann}"), expected_ty);
    }

    // -----------------------------------------------------------------------
    // Provenance side-table population (S2b)
    // -----------------------------------------------------------------------

    /// Lowering records a leaf `LoweringStep` per node, so after the fold every
    /// node resolves back to its exact source span — and the `Nature` each node
    /// carries follows the structural rule on `LoweringContext::tag_source`:
    /// `Source` ⟺ the node is the root of a lowered `Spanned<ChlExpr>`.
    ///
    /// This pins both sides of that rule on one program. The root `Let` images
    /// the assignment *statement* `x = 1` — a statement is not a
    /// `Spanned<ChlExpr>`, so it resolves to its span with the `"lower.image"`
    /// label but **not** `Nature::Source`. The final `x + 2` *is* an expression
    /// root, so it is `Source`.
    #[test]
    fn lowering_tags_nodes_with_source_spans() {
        use crate::ccl::TypedExprNode;
        use crate::ccl::provenance::NodeId;
        use crate::ccl::provenance::{LoweringSession, Nature, fold_lowering};
        use crate::chl_parser::ast::Span;
        use std::collections::HashSet;

        // `x = 1` is the first statement (spans bytes 0..5); `x + 2` is the
        // final bare expression (spans bytes 6..11). The source-byte offsets are
        // load-bearing: the test asserts the exact origin span of each node.
        let src = indoc::indoc! {r#"
            x = 1
            x + 2
            "#};
        let module = parse_module(src);
        assert_eq!(
            module.body[0].span,
            Span::new(module.file, 0, 5),
            "stmt `x = 1` span"
        );
        let final_expr_span = module.body[1].span;
        assert_eq!(
            final_expr_span,
            Span::new(module.file, 6, 11),
            "expr `x + 2` span"
        );

        // Install the always-on lowering session, lower, then fold the log into
        // the lowering projection — the same handoff `compile_program` runs.
        let mut ctx = std_context();
        let session = LoweringSession::install();
        let lowered = lower_stmts(&module, &mut ctx)
            .into_result()
            .expect("lowering succeeds");
        let log = session.into_log();
        let mut output_ids: HashSet<NodeId> = HashSet::new();
        fn ids(e: &Expr, acc: &mut HashSet<NodeId>) {
            acc.insert(e.node_id());
            e.walk_children(|c| ids(c, acc));
        }
        ids(&lowered, &mut output_ids);
        let (seed, leaks) = fold_lowering(&log, &output_ids);
        assert!(leaks.is_empty(), "lowering fold is leak-free: {leaks:?}");

        // Root node is the `let x = 1 in (x + 2)` binding, tagged with the
        // assignment statement's span.
        let TypedExprNode::Let {
            bound_expr, body, ..
        } = &lowered.node
        else {
            panic!("expected a Let at the root, got {:?}", lowered.node);
        };
        let root_attr = seed
            .get(&lowered.node_id())
            .expect("root Let node has a projection entry");
        assert_eq!(
            root_attr.rewritten.nature,
            Nature::Machinery,
            "a statement image is not an expression root, so not Source"
        );
        assert_eq!(
            root_attr.rewritten.label, "lower.image",
            "it is still an image of source text, not manufactured plumbing"
        );
        assert_eq!(root_attr.spans, vec![Span::new(module.file, 0, 5)]);

        // The bound expression `1` is tagged with the RHS literal's span.
        assert_eq!(
            seed.get(&bound_expr.node_id()).map(|a| a.spans.as_slice()),
            Some(&[Span::new(module.file, 4, 5)][..]),
            "bound `1` traces to its literal span"
        );

        // The other side of the rule: the final `x + 2` BinOp is the root of a
        // lowered `Spanned<ChlExpr>`, so it carries that expression's span *and*
        // `Nature::Source`.
        let nested_attr = seed
            .get(&body.node_id())
            .expect("nested `x + 2` node has a projection entry");
        assert_eq!(
            nested_attr.rewritten.nature,
            Nature::Source,
            "an expression root is Source"
        );
        assert_eq!(nested_attr.spans, vec![final_expr_span]);
    }
}
