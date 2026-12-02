//! Owned parser diagnostics, partial results and source-context rendering.
//!
//! `ParseResult` does not equate a returned AST with a successful parse.
//! See `chl-parser/design-chl-parser.md`, "Recovery API" and "Error message quality".

use std::fmt;

use ariadne::{Color, Label, Report, ReportKind};
use chumsky::error::{Rich, RichPattern, RichReason};

use crate::ast::Span;
use crate::lexer::{LexError, Token};
use crate::source_map::{SourceMap, report_config};

/// Errors produced by [`parse_module`](super::parse_module) /
/// [`parse_expression`](super::parse_expression).
#[derive(Debug, Clone, PartialEq)]
pub enum ParseError {
    /// The lexer rejected the input before parsing could begin.
    Lex(LexError),
    /// A chumsky parser error, preserved in a `'src`-free structured form so
    /// it can be rendered later (with or without an ariadne source code
    /// context, see [`ParseResult::render_errors`]).
    Parse(ParseErrorInfo),
}

impl From<LexError> for ParseError {
    fn from(e: LexError) -> Self {
        ParseError::Lex(e)
    }
}

/// Structured payload for [`ParseError::Parse`].
///
/// Carries the same information chumsky's `Rich<Token, Span>` carries, but
/// dropped of `'src` lifetime and pre-categorised so the renderer doesn't
/// have to do the work twice.
#[derive(Debug, Clone, PartialEq)]
pub struct ParseErrorInfo {
    /// Primary span — the source range where the parser failed.
    pub span: Span,
    /// A rule-raised message, used instead of derived found/expected text.
    /// Preserve it even when those fields are empty; see
    /// `chl-parser/design-chl-parser.md`, "Error message quality".
    pub custom: Option<String>,
    /// Token actually found at the failure point, or `None` for EOF.
    pub found: Option<Token>,
    /// What the parser would have accepted at this position, post-collapse:
    /// complete operator/postfix categories are merged into a single
    /// [`Expected::Category`] entry, the rest stay as [`Expected::Token`] /
    /// [`Expected::Label`] / [`Expected::EndOfInput`] / [`Expected::Other`].
    pub expected: Vec<Expected>,
    /// Surrounding-context labels populated by `.as_context()` on labelled
    /// productions, each paired with the span of the in-progress
    /// production. Outer contexts come *later* in the vector (chumsky
    /// pushes them inside-out as the call stack unwinds).
    pub context: Vec<(String, Span)>,
}

/// One entry in [`ParseErrorInfo::expected`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expected {
    /// A specific token. Rendered via [`Token`]'s `Display` impl.
    Token(Token),
    /// A named label attached with `.labelled(...)`, e.g. `"expression"`,
    /// `"identifier"`, `"function name"`.
    Label(String),
    /// A category produced by [`lex_then_grammar_errors`]'s collapsing pass when
    /// every member of the category appeared in the expected set. Static
    /// strings: `"binary operator"`, `"comparison operator"`,
    /// `"postfix operation"`, `"augmented-assignment operator"`.
    Category(&'static str),
    /// End-of-input.
    EndOfInput,
    /// Catch-all for chumsky's `Any` / `SomethingElse` / `Identifier`
    /// patterns we don't otherwise specialise. Rendered as
    /// `"something else"`.
    Other,
}

impl fmt::Display for Expected {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Expected::Token(t) => write!(f, "'{t}'"),
            Expected::Label(l) => f.write_str(l),
            Expected::Category(c) => f.write_str(c),
            Expected::EndOfInput => f.write_str("end of input"),
            Expected::Other => f.write_str("something else"),
        }
    }
}

impl fmt::Display for ParseError {
    /// Single-line human-readable rendering. For source-context output
    /// (ariadne reports), call [`ParseResult::render_errors`] instead.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ParseError::Lex(e) => write!(f, "lex error: {e}"),
            ParseError::Parse(info) => {
                f.write_str(&info.message())?;
                for (label, span) in &info.context {
                    write!(f, " (in {label} at {span})")?;
                }
                Ok(())
            }
        }
    }
}

/// Output of [`parse_module`](super::parse_module) /
/// [`parse_expression`](super::parse_expression).
///
/// An AST can accompany errors from recovery or validation. Lexical and unrecovered
/// grammar failures can return no AST. Inspect both fields or use [`Self::into_result`].
/// See `chl-parser/design-chl-parser.md`, "Recovery API".
#[derive(Debug, Clone)]
pub struct ParseResult<T> {
    /// The complete or partial AST, when parsing produced one.
    pub value: Option<T>,
    /// Collected errors. Validation errors need not introduce AST error nodes.
    pub errors: Vec<ParseError>,
}

impl<T> ParseResult<T> {
    /// `true` iff parsing succeeded with no errors at all.
    pub fn is_ok(&self) -> bool {
        self.errors.is_empty() && self.value.is_some()
    }

    /// Collapse into a `Result`, treating any errors as failure. Convenient
    /// for call sites that don't care about partial output.
    pub fn into_result(self) -> Result<T, Vec<ParseError>> {
        if !self.errors.is_empty() {
            Err(self.errors)
        } else {
            Ok(self
                .value
                .expect("a parse that reported no errors produced a value"))
        }
    }

    /// Render every error as an ariadne report and return the combined
    /// output as a plain-ASCII string (ANSI colour codes stripped).
    /// `sources` holds the file the errors' spans lie in; the report header
    /// shows its path.
    ///
    /// Each [`ParseError::Parse`] becomes one [`Report`] with a red
    /// primary label at the failure span plus one yellow secondary label
    /// per context entry (from `.as_context()` on labelled productions),
    /// showing the enclosing production. Lex errors get a single red
    /// label at the failure location.
    ///
    /// For interactive use, prefer [`Self::eprint_errors`] which writes directly
    /// to stderr with colour.
    pub fn render_errors(&self, sources: &SourceMap) -> String {
        let mut buf: Vec<u8> = Vec::new();
        for err in &self.errors {
            err.to_report(false)
                .write(sources, &mut buf)
                .expect("ariadne write should not fail on Vec<u8>");
        }
        String::from_utf8_lossy(&buf).into_owned()
    }

    /// Print every error to stderr via ariadne with colour.
    pub fn eprint_errors(&self, sources: &SourceMap) {
        for err in &self.errors {
            err.to_report(true)
                .eprint(sources)
                .expect("ariadne eprint should not fail on stderr");
        }
    }
}

/// A span for an ariadne [`Label`], normalized so `start <= end`.
///
/// ariadne panics ("Label start is after its end") on an inverted range, and
/// chumsky hands us one for the `.as_context()` spans of an error raised by
/// `emitter.emit(…)` inside a `validate`: the context's start is recorded where
/// the labelled parser opened, while the error's own offset has not advanced
/// past it, so an outer context can come out as e.g. `3..2`. An inverted span
/// carries no extent, only a position, so collapse it to an empty span at the
/// context's start — that still points the "while parsing …" note at the right
/// place instead of aborting the whole report.
fn label_span(span: Span) -> Span {
    Span::new(span.file, span.start, span.end.max(span.start))
}

impl ParseError {
    /// The source span this error points at — the failure position for a parse
    /// error, the offending range for a lex error.
    ///
    /// [`to_report`](Self::to_report) underlines this range; a caller rendering
    /// the error some other way (a JSON diagnostic, an editor squiggle) needs it
    /// on its own.
    pub fn span(&self) -> Span {
        match self {
            ParseError::Lex(e) => e.span(),
            ParseError::Parse(info) => info.span,
        }
    }

    /// Build an ariadne [`Report`], coloured when `color` is set.
    /// [`ParseResult::render_errors`] turns colour off for snapshot-style
    /// output; [`ParseResult::eprint_errors`] turns it on. Every other setting
    /// is [`report_config`]'s, so the report reads the span's offsets as bytes.
    pub fn to_report(&self, color: bool) -> Report<'static, Span> {
        let config = report_config(color);
        match self {
            ParseError::Lex(e) => {
                let span = e.span();
                let msg = e.to_string();
                let mut report = Report::build(ReportKind::Error, span.file, span.start)
                    .with_config(config)
                    .with_message("lex error")
                    .with_label(
                        Label::new(label_span(span))
                            .with_message(msg)
                            .with_color(Color::Red),
                    );
                if let Some((related, what)) = e.related() {
                    report = report.with_label(
                        Label::new(label_span(related))
                            .with_message(what)
                            .with_color(Color::Yellow),
                    );
                }
                report.finish()
            }
            ParseError::Parse(info) => {
                let mut report = Report::build(ReportKind::Error, info.span.file, info.span.start)
                    .with_config(config)
                    .with_message("parse error")
                    .with_label(
                        Label::new(label_span(info.span))
                            .with_message(info.message())
                            .with_color(Color::Red),
                    );
                // chumsky pushes contexts inside-out as the parse stack
                // unwinds; reverse so the report reads outside-in.
                for (label, span) in info.context.iter().rev() {
                    report = report.with_label(
                        Label::new(label_span(*span))
                            .with_message(format!("while parsing {label}"))
                            .with_color(Color::Yellow),
                    );
                }
                report.finish()
            }
        }
    }
}

impl ParseErrorInfo {
    /// What went wrong, without where: the custom message, or the found and
    /// expected tokens. The context spans are left to the caller, which
    /// renders them as labels or as text.
    pub fn message(&self) -> String {
        // A rule that rejected what it parsed already said why, in a sentence
        // aimed at the construct; the derived found/expected pair would only
        // restate the tokens it accepted.
        if let Some(msg) = &self.custom {
            return msg.clone();
        }
        let mut s = match &self.found {
            Some(t) => format!("found '{t}'"),
            None => "found end of input".to_owned(),
        };
        if !self.expected.is_empty() {
            s.push_str(", expected ");
            for (i, exp) in self.expected.iter().enumerate() {
                if i > 0 {
                    if i + 1 == self.expected.len() {
                        s.push_str(", or ");
                    } else {
                        s.push_str(", ");
                    }
                }
                s.push_str(&exp.to_string());
            }
        }
        s
    }
}

// ---------------------------------------------------------------------------
// Conversion from chumsky's `Rich` to our `ParseError` (with categorisation)
// ---------------------------------------------------------------------------

/// The report for a parse that fails at a `->` the grammar did not expect there.
///
/// `->` ends a lambda's binders and reads a field through a reference, `r->f`, so an
/// unexpected one is a function type, a `def`'s return type, or a pair, written with another
/// language's arrow.
pub(crate) const STRAY_ARROW: &str = "`->` separates a lambda's parameters from its body and \
                                      reads a field through a reference, `r->f`: write `=>` for a \
                                      function type `T => U` or a `def`'s return type, and write a \
                                      pair as `(k, v)`, or as `k: v` in a list or comprehension";

/// Non-overlapping expected-token categories, collapsed only when every member is present.
/// Partial categories and tokens outside the table remain individual entries.
/// See `chl-parser/design-chl-parser.md`, "Error message quality".
const CATEGORIES: &[(&str, &[Token])] = &[
    (
        "binary operator",
        &[
            Token::Plus,
            Token::Minus,
            Token::Star,
            Token::DoubleSlash,
            Token::Amp,
            Token::Pipe,
            Token::Caret,
            Token::PlusPlus,
            Token::CaretPlus,
            Token::CaretMinus,
            Token::CaretStar,
        ],
    ),
    (
        "comparison operator",
        &[
            Token::EqEq,
            Token::NotEq,
            Token::Lt,
            Token::LtE,
            Token::Gt,
            Token::GtE,
            Token::CaretEqEq,
            Token::CaretLt,
            Token::CaretLtE,
            Token::CaretGt,
            Token::CaretGtE,
        ],
    ),
    (
        "boolean operator",
        &[Token::And, Token::Or, Token::CaretAnd, Token::CaretOr],
    ),
    (
        "postfix operation",
        &[Token::Dot, Token::LParen, Token::LBracket],
    ),
    (
        "augmented-assignment operator",
        &[
            Token::PlusEq,
            Token::MinusEq,
            Token::StarEq,
            Token::DoubleSlashEq,
            Token::LShiftEq,
        ],
    ),
];

/// Turn one chumsky `Rich` error into our `ParseErrorInfo`, applying the
/// category collapsing described on [`CATEGORIES`].
fn rich_to_info(err: Rich<'_, Token, Span>) -> ParseErrorInfo {
    let span = *err.span();
    let found = err.found().cloned();
    let expects_arrow = err
        .expected()
        .any(|pat| matches!(pat, RichPattern::Token(t) if **t == Token::Arrow));
    let custom = match err.reason() {
        RichReason::Custom(msg) => Some(msg.clone()),
        _ if found == Some(Token::Arrow) && !expects_arrow => Some(STRAY_ARROW.to_string()),
        _ => None,
    };

    // Bucket each `RichPattern` entry.
    let mut tokens: Vec<Token> = Vec::new();
    let mut labels: Vec<String> = Vec::new();
    let mut has_eoi = false;
    let mut has_other = false;
    for pat in err.expected() {
        match pat {
            RichPattern::Token(t) => tokens.push((**t).clone()),
            RichPattern::Label(l) => labels.push(l.to_string()),
            RichPattern::EndOfInput => has_eoi = true,
            // `Any` / `SomethingElse` / `Identifier` fold into the
            // "something else" catch-all to avoid noise.
            _ => has_other = true,
        }
    }

    // Deduplicate.
    tokens.sort();
    tokens.dedup();
    labels.sort();
    labels.dedup();

    // Apply category collapsing: for each category, if every member is
    // present in `tokens`, remove them and emit a single category entry.
    let mut categories: Vec<&'static str> = Vec::new();
    for (name, members) in CATEGORIES {
        if members.iter().all(|m| tokens.contains(m)) {
            tokens.retain(|t| !members.contains(t));
            categories.push(name);
        }
    }

    // Assemble the final expected list: labels first (most semantic),
    // then categories, then specific tokens, then catch-alls.
    let mut expected: Vec<Expected> = Vec::new();
    expected.extend(labels.into_iter().map(Expected::Label));
    expected.extend(categories.into_iter().map(Expected::Category));
    expected.extend(tokens.into_iter().map(Expected::Token));
    if has_eoi {
        expected.push(Expected::EndOfInput);
    }
    if has_other {
        expected.push(Expected::Other);
    }

    let context = err
        .contexts()
        .map(|(pat, span)| {
            let label = match pat {
                RichPattern::Label(l) => l.to_string(),
                RichPattern::Token(t) => format!("'{}'", **t),
                _ => "...".to_string(),
            };
            (label, *span)
        })
        .collect();

    ParseErrorInfo {
        span,
        custom,
        found,
        expected,
        context,
    }
}

/// A parse's errors in the public [`ParseError`] form: the lexer's errors, then
/// the grammar's (as returned by `into_output_errors`) with category
/// collapsing applied.
///
/// A grammar error the lexer's recovery explains is dropped
/// (`chl-parser/design-chl-parser.md`, "One diagnostic per lexical error"):
///
/// - one found at a [`Token::Error`] or at a zero-width closer: the lexer synthesised that
///   token and reported the lexical error at that place. No source text lexes to a
///   zero-width closer.
/// - one at the token after a zero-width closer, which stands where the lexer guessed the
///   bracket's statement ends: `def f(a:` reads as `def f(a:)`, and the line's end is no
///   place for that.
/// - one inside a bracket the lexer closed with a zero-width closer, on a line after the
///   bracket's: the lexer kept that line inside the bracket by indentation alone
///   ("Later: parser-driven recovery for unclosed brackets").
pub(super) fn lex_then_grammar_errors(
    lex: Vec<LexError>,
    grammar: Vec<Rich<'_, Token, Span>>,
    tokens: &[(Token, Span)],
    source: &str,
) -> Vec<ParseError> {
    // Each zero-width closer with the open bracket it closes. The stream's brackets balance.
    let mut open: Vec<Span> = Vec::new();
    let mut closed: Vec<(Span, Span)> = Vec::new();
    for (token, span) in tokens {
        match token {
            Token::LParen | Token::LBracket | Token::LBrace => open.push(*span),
            Token::RParen | Token::RBracket | Token::RBrace => {
                let opener = open.pop();
                if span.start == span.end
                    && let Some(opener) = opener
                {
                    closed.push((opener, *span));
                }
            }
            _ => {}
        }
    }
    let line_of = |offset: usize| source[..offset.min(source.len())].matches('\n').count();
    let explained_by_lexer = |err: &Rich<'_, Token, Span>| {
        let at = err.span();
        match err.found() {
            Some(Token::Error) => return true,
            Some(Token::RParen | Token::RBracket | Token::RBrace) if at.start == at.end => {
                return true;
            }
            _ => {}
        }
        closed.iter().any(|(opener, closer)| {
            at.start == closer.end
                || (opener.end <= at.start
                    && at.start < closer.start
                    && line_of(at.start) > line_of(opener.start))
        })
    };
    lex.into_iter()
        .map(ParseError::Lex)
        .chain(
            grammar
                .into_iter()
                .filter(|err| !explained_by_lexer(err))
                .map(rich_to_info)
                .map(ParseError::Parse),
        )
        .collect()
}
