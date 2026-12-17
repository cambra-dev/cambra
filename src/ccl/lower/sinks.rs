//! Sink declarations.
//!
//! A sink's binding is a field of the program's sink record, which reads only the top-level
//! block's bindings. `sink_declaration` recognizes `name = test_sink()`:
//! [`lower_middle_stmt`](super::lower_middle_stmt) dispatches on it, the loop body and the
//! `with` block refuse through `refuse_nested_sink`, and
//! `sink_rebindings` (in `stmts`) exempts the declaration from the rebinding check.
//! An HTTP route's sink is a `@Builtin` Feed of `std::http::serve` ([`super::http`]), and standard
//! output's is one of `std::io::stdout` ([`super::stdio`]). Both declare it through
//! [`sink_feed_declaration`].

use crate::ccl::Annotation;
#[cfg(test)]
use crate::chl_parser::ast::Expr as ChlExpr;
use crate::chl_parser::ast::{AssignTarget, Spanned, TypeAnnotation};

use super::*;

/// A statement that declares a sink: `name = test_sink()`.
#[cfg(test)]
pub(super) enum SinkDecl {
    Test { name: String },
}

/// The sink `target = value` declares, if it declares one.
#[cfg(test)]
pub(super) fn sink_declaration(
    target: &Spanned<AssignTarget>,
    value: &Spanned<ChlExpr>,
) -> Option<SinkDecl> {
    test_sink_name(target, value).map(|name| SinkDecl::Test { name })
}

/// The refusal for a sink declared outside the top-level block.
#[cfg(test)]
pub(super) fn sink_not_top_level(span: Span) -> LoweringError {
    LoweringError::unsupported(
        span,
        "test_sink is only supported at the top level of a program, not inside an if/else \
         branch, match arm, loop body, `with` block or function body",
    )
}

/// Refuse a sink declared in a loop body or a `with` block, which lower their statements
/// without [`lower_middle_stmt`](super::lower_middle_stmt)'s top-level check.
#[cfg(test)]
pub(super) fn refuse_nested_sink(
    target: &Spanned<AssignTarget>,
    value: &Spanned<ChlExpr>,
    span: Span,
) -> Result<(), LoweringError> {
    match sink_declaration(target, value) {
        Some(_) => Err(sink_not_top_level(span)),
        None => Ok(()),
    }
}

/// [`feed_declaration`] for a Feed the compiler binds to a sink: an HTTP route's responses or
/// standard output. Its `Defer` is marked a sink binding ([`SINK_BINDING`]), so a contribution to
/// it causes `AffectWorld` rather than `Append` (`docs/chl-spec.md`, "Output outside the
/// program").
pub(super) fn sink_feed_declaration(
    target: &Spanned<AssignTarget>,
    annotation: &TypeAnnotation,
    span: Span,
    ctx: &mut LoweringContext,
) -> Result<(String, Occurrence, Expr, Annotation), LoweringError> {
    let (name, occurrence, channel, annotation) = feed_declaration(target, annotation, span, ctx)?;
    // The mark replaces the image tag `feed_declaration` gave the `Defer`.
    let channel = ctx.tag_machinery(channel, span, SINK_BINDING);
    Ok((name, occurrence, channel, annotation))
}

impl LoweringContext {
    /// Check sink domains once Feed assembly has replaced every rigid channel domain.
    /// Inference defers comparisons against those domains; the sink retains its contract.
    ///
    /// The contracts are this compile's, so the check takes them: a later compile of an edited
    /// program records its own. Its SMT queries go through `smt`, the compile's SMT state.
    pub(crate) fn check_sink_domains(
        &mut self,
        program: &Expr,
        smt: &Rc<crate::ccl::infer::solver::smt::Smt>,
    ) -> Result<(), crate::ccl::provenance::Located<String>> {
        use crate::ccl::{infer::solver, provenance::Located};
        let mut sink_domains = std::mem::take(&mut self.sink_domains);
        if sink_domains.is_empty() {
            return Ok(());
        }
        let mut tail = program;
        while let TypedExprNode::Let { body, .. }
        | TypedExprNode::LetRec { body, .. }
        | TypedExprNode::ExprStmt { body, .. } = &tail.node
        {
            tail = body;
        }
        let TypedExprNode::Record(fields) = &tail.node else {
            unreachable!(
                "a sink program ends in its output record, got {}",
                crate::ccl::symbolic::symbolic(tail)
            )
        };
        for field in fields {
            let Some((required, route)) = sink_domains.remove(&field.label) else {
                continue;
            };
            let actual = field
                .value
                .ty
                .read_view()
                .domain()
                .expect("a sink receives a data function");
            let mut solver = solver::Solver::sharing(smt);
            let mut cache = solver::ConstrainCache::new();
            let agrees = solver::constrain_subtype_in(
                &mut solver,
                &actual,
                &required,
                &mut cache,
                &solver::smt::NoScope,
            )
            .and_then(|()| {
                solver::constrain_subtype_in(
                    &mut solver,
                    &required,
                    &actual,
                    &mut cache,
                    &solver::smt::NoScope,
                )
            });
            if agrees.is_err() {
                return Err(Located::new(
                    format!(
                        "the responses of the route {route} do not answer exactly its requests: \
                         `respond` takes a collection keyed by every request of this route, \
                         and by nothing else"
                    ),
                    field.value.node_id,
                ));
            }
        }
        debug_assert!(
            sink_domains.is_empty(),
            "every registered sink contract matches an output field"
        );
        Ok(())
    }
}
