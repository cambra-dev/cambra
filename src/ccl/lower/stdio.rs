//! The `@Builtin` declarations of `std::io::stdin` and `std::io::stdout`: the type of standard
//! input's positions, the function that acquires standard input, and the Feed that standard
//! output receives.

use super::*;
use crate::ccl::SourceName;
use crate::chl_parser::ast::{AssignTarget, Param, Span, Spanned, TypeAnnotation};
use crate::interpreter::StdinDataSource;

/// What the compiler supplies for one of the `@Builtin` declarations of `std::io`'s modules.
pub(super) enum StdioBuiltin {
    /// `std::io::stdin::StdinPositions`, the key type of standard input's lines.
    Positions,
    /// `std::io::stdin::lines`, which acquires standard input.
    Lines,
    /// `std::io::stdout::_stdout`, the Feed whose rows the process writes to standard output.
    Stdout,
}

impl StdioBuiltin {
    /// The declaration `module` declares as `name`, if the compiler supplies one.
    pub(super) fn supplied_by(module: &str, name: &str) -> Option<Self> {
        match (module, name) {
            ("std::io::stdin", "StdinPositions") => Some(Self::Positions),
            ("std::io::stdin", "lines") => Some(Self::Lines),
            ("std::io::stdout", "_stdout") => Some(Self::Stdout),
            _ => None,
        }
    }
}

/// Declare `name`, the `@Builtin type` at `span`, as the key type of standard input's source.
pub(super) fn declare_positions(name: &Spanned<SmolStr>, span: Span, ctx: &mut LoweringContext) {
    ctx.declare_type_alias(
        name.node.as_str(),
        span,
        Some(name.span),
        AliasType::Type(Type::DataSource(SourceName::spelled(
            StdinDataSource::ID,
            name.node.clone(),
        ))),
    );
}

/// The body of `lines`, declared at `at`. Every call acquires the same process-owned source,
/// including after a reload.
pub(super) fn lines_body(
    at: Span,
    params: &[Param],
    output: Option<&Spanned<ChlExpr>>,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    if !params.is_empty() || output.is_none() {
        return Err(LoweringError::unsupported(
            at,
            "`std::io::stdin::lines` takes no parameters and declares its result type",
        ));
    }
    ctx.sources
        .entry(StdinDataSource::ID.into())
        .or_insert_with(|| Arc::new(std::sync::RwLock::new(StdinDataSource::new())).into());
    Ok(ctx.tag_image(
        Expr::new(TypedExprNode::Source(
            StdinDataSource::ID.into(),
            Vec::new(),
        )),
        at,
    ))
}

/// Bind `_stdout`, declared `target: annotation` at `span`, before `body`. It is a declared Feed
/// bound to the process's standard output. Every import of `std::io::stdout` reaches one shared
/// import, so a program has one standard output.
pub(super) fn lower_stdout_feed(
    target: &Spanned<AssignTarget>,
    annotation: &TypeAnnotation,
    span: Span,
    body: Expr,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    let (name, occurrence, channel, annotation) =
        sink_feed_declaration(target, annotation, span, ctx)?;
    ctx.declared_sinks.push(DeclaredSink::Stdout {
        feed: name.clone(),
        span,
        name_span: target.span,
    });
    Ok(ctx.tag_image(
        Expr::let_bind_annotated(name, occurrence, channel, body, annotation),
        span,
    ))
}
