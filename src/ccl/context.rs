// ---------------------------------------------------------------------------
// Context object for state shared across all phases of compilation like
// builtins
// ---------------------------------------------------------------------------

use crate::ccl::Annotation;
use crate::ccl::Duplicate;
use crate::ccl::Occurrence;
use crate::ccl::infer::solver::Closed;
use crate::ccl::lower::ResolvedName;
use smol_str::SmolStr;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;
use std::sync::PoisonError;

use crate::ccl::load::{LoadError, LoadedProgram};
use crate::chl_parser::ast::Span;
use crate::chl_parser::parser::ParseError;
use crate::chl_parser::source_map::{SourceMap, report_config};
use crate::chl_parser::{FileId, ModulePath};
use log::debug;

use crate::{
    ccl::{
        Expr, Home, Name, Type, TypedExprNode, anf, channelize, comprehension, erase_refinements,
        infer::{
            CheckMode, Contract, InferError, LocatedInferError, TypeInferenceContext, check_module,
            check_pre_channelize, infer, solver::traits::InstanceTable, typecheck,
            typecheck_planned,
        },
        inline, lambda_elim,
        lower::{
            LoweredRoute, LoweringContext, LoweringError,
            modules::{InferredArgument, ModuleCheck, RunSites, lower_for_check, lower_program},
        },
        mut_elim, mut_read, opaque_output,
        panes::gate_leaks,
        planning,
        provenance::{
            DerivationLog, DerivationSession, Leak, Located, LoweringSession, NodeId, PhaseScope,
            ProvenanceTable, SourceProjection, TableSession, fold, fold_derivation, fold_lowering,
            with_active_table,
        },
        symbolic::{symbolic, symbolic_typed},
        transact_phase, uniquify,
    },
    interpreter::{
        Consumer, DataSink, SourceRegistry, SubscribeContext,
        http_server::SharedHttpServer,
        operator_conversion::{
            ConversionError, OpConversionContext, OperatorMap, convert_outputs_to_operators,
            convert_to_operators,
        },
        operator_graph::{BoundarySession, OperatorGraph, assert_graph_invariants},
        sinks::{DoneNotifier, SinkConsumer},
        tile_operators::{TileOperator, TileProducer},
    },
    pretty_graph::{VizOptions, pretty_tile_producer_with},
};

// ---------------------------------------------------------------------------
// CompileError
// ---------------------------------------------------------------------------

/// One error a user can hit when compiling a CHL program.
///
/// Every variant but [`CompileError::Internal`] carries a [`Span`], so every
/// error in the program renders as an ariadne report pointing into its source.
/// The front end raises errors holding a span. Every pass after lowering raises
/// a [`Located`] error, whose node resolves to a span at the pipeline boundary
/// (`Blame`, in this module). Phase-internal consistency checks (`typecheck` and
/// `check_pre_channelize` between phases) are invariants: they panic, because
/// firing one is a compiler bug, not a user error.
///
/// [`compile_program`] returns `Result<_, Vec<CompileError>>`: the parser and
/// lowering each report every error they find, and lowering runs on the parser's
/// partial tree, so one pass returns all of both. Type inference runs only on a
/// program both accept, and reports one error per failing statement. Each entry
/// is single-phase; the parser's multi-error output is flattened into one
/// [`CompileError::Parse`] per [`ParseError`].
///
/// [`eprint_errors`] and [`render_errors`] render for a terminal; the web
/// [`Diagnostic`](crate::inspector_model::Diagnostic) JSON path reads
/// [`Self::message`] and [`Self::span`] — one error model, two renderers.
#[derive(Debug)]
pub enum CompileError {
    /// The parser rejected one token / token sequence.
    Parse(ParseError),
    /// Loading rejected the program: a statement names a module with no file,
    /// or the module graph has a cycle.
    Load(LoadError),
    /// The (parseable) AST uses a construct the lowering phase does not
    /// support yet.
    Lower(LoweringError),
    /// Type inference rejected one expression, or a post-inference check that
    /// reports an [`InferError`] did: the second-class `Mut` discipline, a write
    /// to a binding that is not a mutable variable, or an ambiguous program.
    Infer {
        /// The underlying inference error (its `Debug` impl is the human message).
        error: InferError,
        /// Where it was raised.
        span: Span,
        /// The other positions the error involves, each with its label's text
        /// (`src/ccl/design/diagnostics.md`, "Secondary labels").
        related: Vec<(Span, String)>,
    },
    /// Defer/Feed/Define channelization rejected the program (e.g. a defer
    /// binding with no feeds, mixed `<<`/`<<=` on the same feed place, or a
    /// `<<=` inside a non-top-level scope).
    ///
    /// Channelization runs after inference (so type errors report against
    /// the user's program shape); a program with both a type error and a
    /// structural defer error therefore surfaces only the type error.
    ChannelizeDefers {
        /// The underlying channelization error.
        error: channelize::DeferError,
        /// How the message names the deferred binding
        /// ([`LoweringContext::deferred_subject`](crate::ccl::lower::LoweringContext::deferred_subject)).
        subject: String,
        /// The declaration of the deferred binding the error is about.
        span: Span,
        /// The `run` and `import` statements that bring in the runs whose copies
        /// raised it, each with its label's text.
        related: Vec<(Span, String)>,
    },
    /// A post-inference phase rejected the program for a reason that only
    /// becomes visible after inlining and type inference — e.g. a nested
    /// transaction reaching a `with begin():` block via a function call, or a
    /// mutable variable referenced after its `await_final`.
    Unsupported {
        /// Why the program is rejected.
        message: String,
        /// Where.
        span: Span,
        /// The `run` and `import` statements that bring in the runs whose copies
        /// raised it, each with its label's text.
        related: Vec<(Span, String)>,
    },
    /// A phase failed on a program it does not handle yet: a limitation of the
    /// compiler, not a mistake in the program.
    ///
    /// The one variant with no span. These phases (lambda elimination, operator
    /// conversion) run on trees rebuilt from nodes lowering
    /// never saw, so there is no source position to report.
    Internal {
        /// The phase that failed, which the rendered message names.
        stage: &'static str,
        /// What it failed on.
        message: String,
    },
}

impl CompileError {
    /// The error's own message, with no span or stage: what the terminal report
    /// labels its span with.
    pub fn message(&self) -> String {
        match self {
            CompileError::Parse(e) => e.to_string(),
            CompileError::Load(e) => e.to_string(),
            CompileError::Lower(e) => e.to_string(),
            CompileError::Infer { error, .. } => format!("{error:?}"),
            CompileError::ChannelizeDefers { error, subject, .. } => error.message(subject),
            CompileError::Unsupported { message, .. } | CompileError::Internal { message, .. } => {
                message.clone()
            }
        }
    }

    /// The secondary labels of an error that carries them: an inference or
    /// lowering error, and an error a pass after linking raises in a run's copy.
    fn related(&self) -> Option<&Vec<(Span, String)>> {
        match self {
            CompileError::Infer { related, .. }
            | CompileError::ChannelizeDefers { related, .. }
            | CompileError::Unsupported { related, .. } => Some(related),
            CompileError::Lower(e) => Some(e.related()),
            _ => None,
        }
    }

    /// [`Self::related`], to extend.
    fn related_mut(&mut self) -> Option<&mut Vec<(Span, String)>> {
        match self {
            CompileError::Infer { related, .. }
            | CompileError::ChannelizeDefers { related, .. }
            | CompileError::Unsupported { related, .. } => Some(related),
            CompileError::Lower(e) => Some(e.related_mut()),
            _ => None,
        }
    }

    /// The source span the error points at: every variant's but
    /// [`CompileError::Internal`]'s.
    pub fn span(&self) -> Option<Span> {
        match self {
            CompileError::Parse(e) => Some(e.span()),
            CompileError::Load(e) => Some(e.span()),
            CompileError::Lower(e) => Some(e.span()),
            CompileError::Infer { span, .. }
            | CompileError::ChannelizeDefers { span, .. }
            | CompileError::Unsupported { span, .. } => Some(*span),
            CompileError::Internal { .. } => None,
        }
    }

    /// Render this single error as a plain-ASCII string with source-code context,
    /// against `sources`, the map of the compilation that produced the error.
    /// Colour is off, so the output suits panic messages, log files, snapshots,
    /// and piping through grep.
    ///
    /// To render a whole [`Vec<CompileError>`] from `compile_program`, use
    /// [`render_errors`].
    pub fn render(&self, sources: &SourceMap) -> String {
        let Rendering { report, detail } = self.rendering(sources, false);
        let mut buf: Vec<u8> = Vec::new();
        report
            .write(sources, &mut buf)
            .expect("ariadne write should not fail on Vec<u8>");
        buf.extend_from_slice(detail.as_bytes());
        String::from_utf8_lossy(&buf).into_owned()
    }

    /// Print this single error to stderr, in colour, against `sources`.
    pub fn eprint(&self, sources: &SourceMap) {
        let Rendering { report, detail } = self.rendering(sources, true);
        report
            .eprint(sources)
            .expect("ariadne eprint should not fail on stderr");
        eprint!("{detail}");
    }

    fn rendering(&self, sources: &SourceMap, color: bool) -> Rendering {
        let (title, span) = match self {
            CompileError::Parse(e) => {
                return Rendering {
                    report: e.to_report(color),
                    detail: String::new(),
                };
            }
            CompileError::Internal { stage, message } => {
                return Rendering {
                    report: ariadne::Report::build(ariadne::ReportKind::Error, sources.root(), 0)
                        .with_config(report_config(color))
                        .with_message(format!("internal compiler error in {stage}: {message}"))
                        .finish(),
                    detail: String::new(),
                };
            }
            CompileError::Lower(e @ LoweringError::Internal { .. }) => {
                ("internal compiler error in lowering", e.span())
            }
            CompileError::Load(LoadError::Cycle { steps }) => {
                let labels: Vec<_> = steps.iter().map(|s| (s.span, s.to_string())).collect();
                return labels_rendering(
                    "loading error",
                    "the module graph has a cycle",
                    &labels,
                    color,
                );
            }
            CompileError::Load(e) => ("loading error", e.span()),
            CompileError::Lower(e) => ("lowering error", e.span()),
            CompileError::Infer { span, .. } => ("type inference error", *span),
            CompileError::ChannelizeDefers { span, .. } => ("feed error", *span),
            CompileError::Unsupported { span, .. } => ("unsupported program", *span),
        };
        let related = self.related().map_or(&[][..], Vec::as_slice);
        span_rendering(title, span, &self.message(), related, sources, color)
    }
}

/// How one [`CompileError`] renders: an ariadne report, then the lines of its
/// message after the first, which a label cannot hold.
struct Rendering {
    report: ariadne::Report<'static, Span>,
    /// Empty, or lines each ending in a newline.
    detail: String,
}

/// A report titled `title` that labels `span` with `message`, and each of `related`
/// with its text.
///
/// A label holds one line: ariadne draws a newline in a label's message as a
/// break in the report's frame. So the label carries the first line and the rest
/// follow the report. A file with no text has no character for a label to sit
/// on, and ariadne drops such a label with its message, so there the message
/// joins the title instead.
fn span_rendering(
    title: &str,
    span: Span,
    message: &str,
    related: &[(Span, String)],
    sources: &SourceMap,
    color: bool,
) -> Rendering {
    use ariadne::{Color, Label, Report, ReportKind};
    let report =
        Report::build(ReportKind::Error, span.file, span.start).with_config(report_config(color));
    if sources.text(span.file).is_empty() {
        return Rendering {
            report: report.with_message(format!("{title}: {message}")).finish(),
            detail: String::new(),
        };
    }
    let (first, rest) = message.split_once('\n').unwrap_or((message, ""));
    let mut detail = String::new();
    for line in rest.lines() {
        detail.push_str(line);
        detail.push('\n');
    }
    Rendering {
        report: report
            .with_message(title)
            .with_label(Label::new(span).with_message(first).with_color(Color::Red))
            .with_labels(
                related
                    .iter()
                    .map(|(at, text)| Label::new(*at).with_message(text).with_color(Color::Blue)),
            )
            .finish(),
        detail,
    }
}

/// A report titled `title: message` with one label per entry of `labels`, in
/// whichever files they lie in. The first label is the report's location.
fn labels_rendering(
    title: &str,
    message: &str,
    labels: &[(Span, String)],
    color: bool,
) -> Rendering {
    use ariadne::{Color, Label, Report, ReportKind};
    let (first, _) = labels.first().expect("an error labels a span");
    let report = Report::build(ReportKind::Error, first.file, first.start)
        .with_config(report_config(color))
        .with_message(format!("{title}: {message}"))
        .with_labels(
            labels
                .iter()
                .map(|(span, label)| Label::new(*span).with_message(label).with_color(Color::Red)),
        )
        .finish();
    Rendering {
        report,
        detail: String::new(),
    }
}

/// Render every error in `errs` against `sources` and concatenate the output.
pub fn render_errors(errs: &[CompileError], sources: &SourceMap) -> String {
    let mut s = String::new();
    for e in errs {
        s.push_str(&e.render(sources));
    }
    s
}

/// Print every error in `errs` to stderr, in colour.
pub fn eprint_errors(errs: &[CompileError], sources: &SourceMap) {
    for e in errs {
        e.eprint(sources);
    }
}

impl From<LoweringError> for CompileError {
    fn from(e: LoweringError) -> Self {
        Self::Lower(e)
    }
}

impl From<ConversionError> for CompileError {
    fn from(e: ConversionError) -> Self {
        let message = match e {
            ConversionError::Unsupported(message) => message,
            ConversionError::TypeError(message) => format!("type error: {message}"),
        };
        Self::Internal {
            stage: "conversion",
            message,
        }
    }
}

/// Resolve located errors through lowering and derivation projections, then
/// recorded ancestry and enclosing expressions. Missing spans panic in debug
/// builds and fall back to the whole root file otherwise.
/// See `src/ccl/design/provenance.md`, "Error attribution".
struct Blame<'a> {
    projection: &'a SourceProjection,
    /// The phase projections [`derive`](Self::derive) folded, disjoint from
    /// `projection`'s keys because a phase mints ids lowering never saw.
    derived: SourceProjection,
    /// The span of the whole root file.
    program: Span,
    /// Where each run of the linked program is brought in, which an error in a
    /// run's copy is labelled at. `None` for a module's check.
    runs: Option<&'a RunSites>,
}

impl<'a> Blame<'a> {
    fn new(projection: &'a SourceProjection, sources: &SourceMap) -> Self {
        let root = sources.root();
        Blame {
            projection,
            derived: SourceProjection::new(),
            program: Span::new(root, 0, sources.text(root).len()),
            runs: None,
        }
    }

    /// This blame, labelling each error in a run's copy at the statements in
    /// `runs` that bring that run in.
    fn with_runs(self, runs: &'a RunSites) -> Self {
        Blame {
            runs: Some(runs),
            ..self
        }
    }

    /// The labels of an error raised at `node`, spanning `span`, in a run's copy:
    /// at the statements that bring in the run `tree` places `node` in, or, where
    /// it places it in none, at those of every run of `span`'s module.
    fn run_labels(&self, node: NodeId, span: Span, tree: Option<&Expr>) -> Vec<(Span, String)> {
        let Some(runs) = self.runs else {
            return Vec::new();
        };
        let homes = match tree.and_then(|tree| home_of(tree, node, runs)) {
            Some(home) => vec![home],
            None => runs.by_file.get(&span.file).cloned().unwrap_or_default(),
        };
        homes
            .iter()
            // A carrier can hold its continuation's failing result type. Label only
            // errors sourced from the copy's own module.
            .filter(|home| {
                runs.by_file
                    .get(&span.file)
                    .is_some_and(|homes| homes.contains(home))
            })
            .filter_map(|home| runs.statements.get(home))
            .flatten()
            .cloned()
            .collect()
    }

    /// The outermost statement that instantiates `name`'s declaration in this program.
    fn declaration_run(&self, name: &Name) -> Option<Span> {
        let runs = self.runs?;
        let mut home = name.home()?;
        let mut found = None;
        loop {
            if let Some(sites) = runs.statements.get(home) {
                for (span, _) in sites {
                    found = Some(*span);
                    if span.file == self.program.file {
                        return found;
                    }
                }
            }
            let Some(parent) = runs.parents.get(home) else {
                return found;
            };
            home = parent;
        }
    }

    /// A blame over the same lowering projection, with no phase projections:
    /// one for another tree, which its own phases derive.
    fn fresh(&self) -> Blame<'a> {
        Blame {
            projection: self.projection,
            derived: SourceProjection::new(),
            program: self.program,
            runs: None,
        }
    }

    /// Fold the derivation log phase `via` wrote into this blame's phase
    /// projections.
    fn derive(&mut self, log: &DerivationLog, via: Phase) {
        let earlier = |id: &NodeId| {
            self.projection
                .get(id)
                .or_else(|| self.derived.get(id))
                .cloned()
        };
        let folded = fold_derivation(log, &earlier, via);
        self.derived.extend(folded);
    }

    /// The span `node` traces to, if any. `tree`, when given, is a tree containing
    /// `node`, whose enclosing nodes the lookup falls back to.
    fn traced(&self, node: NodeId, tree: Option<&Expr>) -> Option<Span> {
        let own = |id: &NodeId| {
            self.projection
                .get(id)
                .or_else(|| self.derived.get(id))
                .and_then(|attr| attr.spans.first().copied())
        };
        own(&node)
            .or_else(|| with_active_table(|table| derived_from(table, node, &own)).flatten())
            .or_else(|| {
                tree.and_then(|tree| enclosing(tree, node))
                    .and_then(|ancestors| ancestors.iter().rev().find_map(own))
            })
    }

    /// The span `node` traces to. `tree`, when given, is a tree containing
    /// `node`, whose enclosing nodes the lookup falls back to.
    fn span(&self, node: NodeId, tree: Option<&Expr>) -> Span {
        self.traced(node, tree).unwrap_or_else(|| {
            if cfg!(debug_assertions) {
                panic!(
                    "{node:?} traces to no source span: it is not in the lowering \
                         projection or a phase projection, no recorded provenance derives it \
                         from a node that is, and {}",
                    if tree.is_some() {
                        "no node enclosing it in the tree is either"
                    } else {
                        "no tree was given to search for an enclosing node"
                    }
                );
            }
            self.program
        })
    }

    /// The diagnostics `errors` render as. Two errors that underline one span with one
    /// message are one diagnostic, with the secondary labels of both: nothing a reader sees
    /// tells them apart. Inference reports a defect once per failing position of its graph,
    /// and two positions can fail alike at one span, where a value reaches a position
    /// through a trait instance's types rather than through the variable that failed first.
    fn infer(&self, errors: Vec<LocatedInferError>, tree: &Expr) -> Vec<CompileError> {
        let mut reported: Vec<CompileError> = Vec::new();
        for located in errors {
            let span = located
                .error
                .written_at()
                .unwrap_or_else(|| self.span(located.node_id, Some(tree)));
            // A related position is a secondary label only where it is not part of
            // what the primary one underlines.
            let within = |inner: Span| {
                inner.file == span.file && span.start <= inner.start && inner.end <= span.end
            };
            let mut related: Vec<(Span, String)> = Vec::new();
            for r in located.related.iter() {
                let at = match r.origin {
                    crate::ccl::infer_var::Origin::Node(id) => self.traced(id, Some(tree)),
                    crate::ccl::infer_var::Origin::Written(at) => Some(at),
                };
                if let Some(at) = at
                    && !within(at)
                    && !related.iter().any(|(seen, _)| *seen == at)
                {
                    related.push((at, r.role.label().to_string()));
                }
            }
            for contribution in located.related.contributions() {
                let at = match contribution.origin {
                    crate::ccl::infer_var::Origin::Node(id) => self.traced(id, Some(tree)),
                    crate::ccl::infer_var::Origin::Written(at) => Some(at),
                };
                if let Some(at) = at {
                    let label = (
                        at,
                        format!(
                            "contributes {}",
                            crate::ccl::chl_print::chl_type(&contribution.ty)
                        ),
                    );
                    if !related.contains(&label) {
                        related.push(label);
                    }
                }
            }
            // Each copy that raised the error is labelled at its run, those of the
            // errors inference merged into it included.
            for node in std::iter::once(located.node_id).chain(located.also) {
                for label in self.run_labels(node, span, Some(tree)) {
                    if !related.contains(&label) {
                        related.push(label);
                    }
                }
            }
            let error = self.as_pattern_mismatch(located.error, located.node_id);
            if let Some(CompileError::Infer { related: seen, .. }) =
                reported.iter_mut().find(|seen| {
                    matches!(seen, CompileError::Infer { span: at, error: earlier, .. }
                        if *at == span && earlier.same_defect(&error))
                })
            {
                for label in related {
                    if !seen.contains(&label) {
                        seen.push(label);
                    }
                }
                continue;
            }
            reported.push(CompileError::Infer {
                error,
                span,
                related,
            });
        }
        reported
    }

    /// `error`, reported as the pattern's where it is the width annotation lowering put on
    /// the read that takes `node`'s tuple pattern apart.
    fn as_pattern_mismatch(&self, error: InferError, node: NodeId) -> InferError {
        match error {
            InferError::AnnotationMismatch {
                annotation,
                inferred,
                cause: None,
            } if matches!(*annotation, Type::Tuple(_))
                && self.projection.get(&node).is_some_and(|attr| {
                    attr.rewritten.label == crate::ccl::lower::TUPLE_ASSIGNMENT_LABEL
                }) =>
            {
                let Type::Tuple(slots) = *annotation else {
                    unreachable!("matched a tuple annotation")
                };
                InferError::PatternWidthMismatch {
                    positions: slots.len(),
                    inferred,
                }
            }
            error => error,
        }
    }

    fn channelize(
        &self,
        Located { error, node_id, .. }: Located<channelize::DeferError>,
        lowering: &LoweringContext,
    ) -> Vec<CompileError> {
        let declared = self.span(node_id, None);
        let span = if matches!(error, channelize::DeferError::NoFeedOrDefine(_)) {
            self.declaration_run(error.defer()).unwrap_or(declared)
        } else {
            declared
        };
        let subject = lowering.deferred_subject(error.defer());
        let mut related = self.run_labels(node_id, declared, None);
        related.retain(|(at, _)| *at != span);
        if span != declared {
            related.push((declared, "the unfilled output is declared here".to_string()));
        }
        vec![CompileError::ChannelizeDefers {
            error,
            subject,
            span,
            related,
        }]
    }

    fn unsupported(&self, error: Located<String>, tree: Option<&Expr>) -> Vec<CompileError> {
        let span = self.span(error.node_id, tree);
        let mut related: Vec<(Span, String)> = error
            .related
            .iter()
            .map(|(node, label)| (self.span(*node, tree), label.to_string()))
            .collect();
        related.extend(self.run_labels(error.node_id, span, tree));
        vec![CompileError::Unsupported {
            span,
            message: error.error,
            related,
        }]
    }
}

/// The copy owning `node`, including its statement carriers and binder occurrences.
/// Copy ownership ends before the importer's continuation begins.
fn home_of(tree: &Expr, node: NodeId, runs: &RunSites) -> Option<Home> {
    fn find(
        expr: &Expr,
        node: NodeId,
        home: Option<&Home>,
        runs: &RunSites,
    ) -> Option<Option<Home>> {
        let own = runs
            .nodes
            .get(&expr.node_id())
            .or_else(|| match &expr.node {
                TypedExprNode::Let { binding, .. } | TypedExprNode::MutDecl { binding, .. } => {
                    binding.name.home()
                }
                _ => None,
            })
            .or(home);
        let mut holds_node = false;
        expr.for_each_own_id(|id| holds_node |= id == node);
        if holds_node {
            return Some(own.cloned());
        }
        let continuation = crate::ccl::lower::modules::spine_body(expr).map(Expr::node_id);
        let mut found = None;
        expr.walk_children(|child| {
            if found.is_none() {
                let within = if Some(child.node_id()) == continuation {
                    home
                } else {
                    own
                };
                found = find(child, node, within, runs);
            }
        });
        found
    }
    find(tree, node, None, runs).flatten()
}

/// The errors a pass after linking raised, with those raised alike in several
/// runs' copies merged into one, labelled at every run. Two inference errors are alike
/// by [`error_key`], and any other two by their span and message.
fn merged_copies(errors: Vec<CompileError>) -> Vec<CompileError> {
    #[derive(PartialEq)]
    enum Key {
        Infer((Span, InferError)),
        Other(Option<Span>, String),
    }
    fn key(error: &CompileError) -> Key {
        match error {
            CompileError::Infer { error, span, .. } => Key::Infer(error_key(*span, error)),
            other => Key::Other(other.span(), other.message()),
        }
    }
    let mut merged: Vec<(Key, CompileError)> = Vec::new();
    for error in errors {
        let key = key(&error);
        let same = merged
            .iter_mut()
            .find(|(earlier, _)| *earlier == key)
            .map(|(_, earlier)| earlier);
        let (Some(earlier), Some(labels)) = (same, error.related()) else {
            merged.push((key, error));
            continue;
        };
        if let Some(related) = earlier.related_mut() {
            for label in labels {
                if !related.contains(label) {
                    related.push(label.clone());
                }
            }
        }
    }
    merged.into_iter().map(|(_, error)| error).collect()
}

/// The first answer `own` gives for a node `node` was derived from, nearest first:
/// a breadth-first walk of `table`'s parents and blamed ids.
fn derived_from(
    table: &ProvenanceTable,
    node: NodeId,
    own: &dyn Fn(&NodeId) -> Option<Span>,
) -> Option<Span> {
    let mut seen: HashSet<NodeId> = HashSet::from([node]);
    let mut queue: std::collections::VecDeque<NodeId> = std::collections::VecDeque::from([node]);
    while let Some(id) = queue.pop_front() {
        for &next in table.parents(id).iter().chain(table.blame(id)) {
            if !seen.insert(next) {
                continue;
            }
            if let Some(span) = own(&next) {
                return Some(span);
            }
            queue.push_back(next);
        }
    }
    None
}

/// The nodes enclosing `node` in `tree`, outermost first, or `None` if `tree`
/// does not contain it.
///
/// A refinement predicate in a type slot (any slot `walk_type_slots` reaches: the
/// node's own type, its annotation, a binder's, a `Cast` target, a `Transact`'s
/// domain) counts as enclosed by the node carrying the slot: inference
/// raises errors inside annotations, and the node holding the annotation is the
/// one the source shows. Iterative, since a tree is as deep as its program is
/// long. Runs only on an error path.
fn enclosing(tree: &Expr, node: NodeId) -> Option<Vec<NodeId>> {
    fn predicates<'a>(ty: &'a Type, out: &mut Vec<&'a Expr>) {
        if let Type::Refinement(_, refinements) = ty {
            out.extend(refinements.iter().map(|r| r.predicate.term()));
        }
        ty.walk_children(|c| predicates(c, out));
    }
    let mut parents: HashMap<NodeId, NodeId> = HashMap::new();
    let mut stack: Vec<&Expr> = vec![tree];
    while let Some(e) = stack.pop() {
        // An occurrence is enclosed by the node that holds it.
        let mut holds = false;
        e.walk_occurrences(|occurrence, _| holds |= occurrence.id() == node);
        if e.node_id() == node || holds {
            let mut chain = Vec::new();
            let mut at = e.node_id();
            while let Some(&p) = parents.get(&at) {
                chain.push(p);
                at = p;
            }
            chain.reverse();
            if holds {
                chain.push(e.node_id());
            }
            return Some(chain);
        }
        let mut children: Vec<&Expr> = Vec::new();
        e.walk_children(|c| children.push(c));
        e.walk_type_slots(|t| predicates(t, &mut children));
        for c in children {
            // A predicate shared by `Rc` across slots is reached once.
            if c.node_id() != tree.node_id() && !parents.contains_key(&c.node_id()) {
                parents.insert(c.node_id(), e.node_id());
                stack.push(c);
            }
        }
    }
    None
}

/// Extension trait for `Result<T, Vec<CompileError>>`.
///
/// Lets test code (or any non-prod caller) collapse the
/// `compile_program` result to its `T` while still getting ariadne-rendered
/// error output on failure. Use sparingly outside tests — production code
/// should match on the error list and decide what to do.
///
/// ```ignore
/// use cambra::ccl::context::{compile_program, CompileResultExt};
/// let program = LoadedProgram::test(code);
/// let compiled = compile_program(&mut ctx, &program, consumer)
///     .unwrap_or_render(&program);
/// ```
pub trait CompileResultExt<T> {
    /// Return `Ok` payload, or render every error via [`render_errors`] and
    /// panic with the rendering bundled into the panic message (so the
    /// output is captured by cargo test alongside the failing test).
    fn unwrap_or_render(self, program: &LoadedProgram) -> T;
}

impl<T> CompileResultExt<T> for Result<T, Vec<CompileError>> {
    fn unwrap_or_render(self, program: &LoadedProgram) -> T {
        self.unwrap_or_else(|errs| {
            // Bundle the rendered output into the panic message rather than
            // writing to stderr directly: ariadne's `eprint` writes raw to
            // file-descriptor 2, which bypasses cargo test's per-test output
            // capture, so the errors would show up *outside* the failing
            // test's output block. Putting them in the panic message means
            // cargo test groups them with the test's `---- TEST stdout ----`
            // section as expected.
            panic!(
                "compilation failed:\n{}",
                render_errors(&errs, program.sources())
            )
        })
    }
}

/// The hot-reload surface a caller of [`GlobalContext::reuse`] and
/// [`GlobalContext::state_conflicts`] reads their answers as. Both are produced
/// by operator conversion and returned from here, so this is the path a consumer
/// of the compilation API imports them by.
pub use crate::interpreter::operator_conversion::{ReuseTally, StateConflict, UnreadableInput};

/// One open HTTP route: what lowering binds it by, plus the listener
/// needed to stop serving it.
struct HttpRoute {
    route: LoweredRoute,
    server: Arc<SharedHttpServer>,
}

/// The data sources and sinks a program holds open, and the HTTP listeners
/// behind them.
///
/// Program state rather than compilation state. A listener's socket, its
/// routing-table entry, and the requests buffered behind it outlive the version
/// of the program that opened them, so they are what a replacement version
/// inherits: every compilation seeds a fresh [`LoweringContext`] from here, and
/// a run serving a route already held binds it rather than opening a
/// second listener on the same address.
#[derive(Default)]
pub struct SourceSinkRegistry {
    /// Every open source, by the name `Source(name)` resolves against.
    sources: HashMap<String, crate::ccl::SourceDefinition>,
    /// The host-registered sources exposed as unqualified calls.
    named_sources: HashSet<String>,
    /// Every open HTTP route, by the route's source name. Keyed by route
    /// rather than by response-binding name, which a new version may spell
    /// differently.
    http_routes: HashMap<String, HttpRoute>,
    /// One listener per bound TCP port.
    shared_servers: HashMap<u16, Arc<SharedHttpServer>>,
    /// Test sinks a test holds a handle on, by binding name.
    ///
    /// Registry state rather than per-pass state because a sink outlives a version, as a
    /// route's reply sink does: a replacement version writes to the sink its predecessor
    /// wrote to, so what the sink holds accumulates across a reload.
    #[cfg(test)]
    test_sinks: HashMap<String, Arc<crate::interpreter::TestSink>>,
}

impl SourceSinkRegistry {
    /// Fold everything a completed lowering pass opened into the registry.
    ///
    /// The listeners are taken rather than copied, so that after this the
    /// registry is the only long-term owner of a port and
    /// [`release_unrouted_ports`](Self::release_unrouted_ports) dropping one
    /// really closes it.
    fn absorb(&mut self, lowering: &mut LoweringContext) {
        self.sources.extend(
            lowering
                .runtime_sources()
                .map(|(n, s)| (n.to_string(), s.clone())),
        );
        self.shared_servers.extend(lowering.take_servers());
        for (name, route) in lowering.registered_routes() {
            // A route is only ever registered alongside the listener it was
            // opened on, and `take_servers` above has just moved every listener
            // this pass holds into the registry, so the lookup finds one.
            let server = self
                .shared_servers
                .get(&route.port)
                .unwrap_or_else(|| {
                    panic!(
                        "route {name} is registered on port {} with no listener",
                        route.port
                    )
                })
                .clone();
            self.http_routes.insert(
                name.to_string(),
                HttpRoute {
                    route: route.clone(),
                    server,
                },
            );
        }
    }

    /// Stop serving every route `still_bound` does not name.
    ///
    /// A route is registry state, so a version that stops binding one leaves it
    /// dispatching into a source nobody reads: the request still matches, is
    /// still buffered, and the client waits on a reply that will never be
    /// computed. Retiring it makes the address answer 404 instead, which is what
    /// "this program no longer serves that" should look like from outside.
    ///
    /// A request that arrived before the retirement gets that same 404 rather
    /// than waiting, because the source holding it outlives the route: a retired
    /// version's operators reach it through the offer the next compilation
    /// receives ([`DataSourceDomainExtentImpl::answer_in_flight`](crate::interpreter::DataSourceDomainExtentImpl::answer_in_flight)).
    fn retire_routes_absent_from(
        &mut self,
        still_bound: &HashSet<String>,
        scheduler: &mut SourceRegistry,
    ) {
        let dropped: Vec<String> = self
            .http_routes
            .keys()
            .filter(|name| !still_bound.contains(*name))
            .cloned()
            .collect();
        for name in dropped {
            let HttpRoute { route, server } = self.http_routes.remove(&name).expect("just listed");
            debug!("retiring route {} {}", route.method, route.path);
            server.unregister(&route.method, &route.path);
            // Unregistered first, so nothing new routes here, and only then
            // answered: a request already in flight has no version left to
            // compute its reply.
            if let Some(source) = self.sources.remove(&name) {
                source
                    .write()
                    .unwrap_or_else(PoisonError::into_inner)
                    .answer_in_flight();
            }
            // The scheduler's handle is the last long-lived reference to the
            // source, and nothing else drops one, so it goes with the route.
            scheduler.forget_source(&name);
        }
        self.release_unrouted_ports();
    }

    /// Drop the listener on every port no route is registered on any more.
    ///
    /// A port is held for as long as some version binds a route there, and no
    /// longer. The listener is what makes an unrouted address answer 404, so
    /// while any route survives on the port its siblings' addresses keep
    /// answering; once the last one goes there is nothing left to answer for and
    /// the address stops existing instead. Dropping the handle ends the
    /// dispatcher thread and closes the socket
    /// ([`SharedHttpServer`](crate::interpreter::http_server::SharedHttpServer)),
    /// so a long-lived program that moves its endpoints between ports does not
    /// accumulate a listener per port it ever served.
    ///
    /// Nothing is mid-flight on a port with no routes: a request there matched no
    /// route, so it was answered 404 rather than buffered for a reader.
    ///
    /// Public for the caller of [`compile_to_opening`](Self::compile_to_opening)
    /// whose version is then refused: the ports that compile took are ones no
    /// route binds.
    pub fn release_unrouted_ports(&mut self) {
        let routed: HashSet<u16> = self.http_routes.values().map(|r| r.route.port).collect();
        self.shared_servers.retain(|port, _| {
            let keep = routed.contains(port);
            if !keep {
                debug!("releasing port {port}: no route is registered on it");
            }
            keep
        });
    }

    /// A [`LoweringContext`] holding everything this registry does.
    ///
    /// Every compilation starts from one of these, so a run serving a
    /// route already open binds it and one naming anything else opens it.
    fn seed_lowering_context(&self) -> LoweringContext {
        let mut lowering = LoweringContext::default();
        lowering.adopt_sources_and_sinks(
            self.sources.iter().map(|(n, s)| (n.clone(), s.clone())),
            self.named_sources.iter().cloned(),
            self.http_routes
                .iter()
                .map(|(n, r)| (n.clone(), r.route.clone())),
            self.shared_servers.iter().map(|(p, s)| (*p, s.clone())),
        );
        #[cfg(test)]
        lowering.adopt_test_sinks(self.test_sinks.iter().map(|(n, s)| (n.clone(), s.clone())));
        lowering
    }

    /// Compile `program` through `phase` against these sources and
    /// sinks, without touching the running program — see [`compile_to_in`] for
    /// why that is safe to do while it is serving.
    pub fn compile_to(
        &self,
        program: &LoadedProgram,
        phase: Phase,
    ) -> Result<Expr, Vec<CompileError>> {
        let mut lowering = self.seed_lowering_context();
        // Answering a question must not change what the program serves, so a route
        // this registry does not hold is named rather than opened.
        lowering.inherit_endpoints_only();
        compile_to_in(lowering, program, phase)
    }

    /// Compile `program` through `phase`, binding the port of every route this registry does not
    /// hold and keeping the listener.
    ///
    /// The listener and nothing else: the pass lowers each such route to an
    /// [`UnopenedRoute`](crate::interpreter::http_server::UnopenedRoute)
    /// ([`Endpoints::BindPort`](crate::ccl::lower::Endpoints::BindPort)). The compile that
    /// installs the version registers the routes, so a version refused after this compile leaves
    /// no entry in a listener's routing table.
    ///
    /// This is the compile that precedes installing a version. It binds because
    /// [`compile_to`](Self::compile_to) names an address it does not hold rather than taking it, so
    /// a port already in use, such as a typo, the control port, or a port another process holds,
    /// would otherwise surface only from the installing compile, after the running graph was torn
    /// down, where nothing is left to reject to. Binding here makes it an ordinary compile error,
    /// raised while the running program is whole.
    ///
    /// The listener is kept rather than probed and dropped, so nothing can take
    /// the port between this compile and the one that installs the version. A
    /// port whose routes never materialize is dropped by
    /// [`release_unrouted_ports`](Self::release_unrouted_ports).
    pub fn compile_to_opening(
        &mut self,
        program: &LoadedProgram,
        phase: Phase,
    ) -> Result<Expr, Vec<CompileError>> {
        let mut lowering = self.seed_lowering_context();
        lowering.bind_ports_only();
        let mut scratch = GlobalContext::scratch(lowering);
        let compiled = run_frontend(&mut scratch, program, phase, &[], false);
        // Taken from the scratch *registry*, because `run_frontend` has already
        // folded the pass's listeners into it. Taken whether or not the compile
        // succeeded, so a half-lowered pass leaves no listener owned by a context
        // about to be dropped — dropping one closes its socket asynchronously,
        // and the compile that installs the version would then race to rebind it.
        self.shared_servers.extend(std::mem::take(
            &mut scratch.sources_and_sinks.shared_servers,
        ));
        Ok(compiled?.expr)
    }
}

/// Bundles the per-phase registries needed to thread externally-managed data
/// sources through the full CCL pipeline (lowering → type inference → compilation).
pub struct GlobalContext {
    /// Lowering-phase registry: maps source names to their implementations.
    lowering: LoweringContext,
    /// Inference-phase registry: supplies the CCL function type for each source.
    inference: TypeInferenceContext,
    /// Operator Conversion context.
    conversion: OpConversionContext,
    /// Operator subscriptions and their registered sources.
    subscribe: SubscribeContext,
    /// The sources and sinks the program holds open, which outlive any one
    /// version of it.
    sources_and_sinks: SourceSinkRegistry,
}

impl GlobalContext {
    /// Create a context with no open sources or sinks.
    pub fn new() -> Self {
        Self {
            lowering: LoweringContext::default(),
            inference: TypeInferenceContext::for_program(),
            conversion: OpConversionContext::new(),
            subscribe: SubscribeContext::new(),
            sources_and_sinks: SourceSinkRegistry::default(),
        }
    }

    /// A context around an already-seeded lowering registry, with every other
    /// registry fresh.
    ///
    /// Everything but `lowering` is scratch and is dropped with the context, so a
    /// compile through this opens nothing, keeps no operator, and leaves no
    /// route registered — see [`compile_to_in`].
    fn scratch(lowering: LoweringContext) -> Self {
        Self {
            lowering,
            inference: TypeInferenceContext::for_program(),
            conversion: OpConversionContext::new(),
            subscribe: SubscribeContext::new(),
            sources_and_sinks: SourceSinkRegistry::default(),
        }
    }

    /// The sources and sinks the program holds open — what a replacement version
    /// binds against rather than reopening.
    pub fn sources_and_sinks(&self) -> &SourceSinkRegistry {
        &self.sources_and_sinks
    }

    /// The sources and sinks the program holds open, for the compile that
    /// installs a version and so opens what the version adds.
    pub fn sources_and_sinks_mut(&mut self) -> &mut SourceSinkRegistry {
        &mut self.sources_and_sinks
    }

    /// Record, for every source, where the producers named in `predecessor`
    /// stopped, as the start for producers registering from now on
    /// ([`DataSourceDomainExtentImpl::carry_release_to_new_producers`](crate::interpreter::DataSourceDomainExtentImpl::carry_release_to_new_producers)).
    ///
    /// `predecessor` is every producer the version being replaced holds: the
    /// reloaded branch's own, or the parent's for branch-and-reload. Called
    /// before the reloaded branch's graph is torn down, because tearing it down
    /// drops the producers of its outputs and their records with them. A kept
    /// operator keeps the registration it already has, and an element one of
    /// the predecessor's producers had not finished is still delivered.
    pub fn carry_release_from(&mut self, predecessor: &HashSet<String>) {
        for source in self.sources_and_sinks.sources.values() {
            source
                .write()
                .unwrap_or_else(PoisonError::into_inner)
                .carry_release_to_new_producers(predecessor);
        }
    }

    /// Offer `predecessor`'s operators to the next compilation, in a fresh
    /// conversion context.
    ///
    /// Call once the reloaded branch's graph has been torn down. Each operator
    /// the map holds is offered by the node it was built from
    /// ([`OperatorMap::handover`]). Every fan the map holds is reopened, which
    /// drops its dead slots and resets its `inspect` bookkeeping; its live slots
    /// and their guards stay. The map lists the same operators afterwards: for
    /// branch-and-reload it is the parent's, which stays the parent's, and for a
    /// reload it is the branch's own, which the branch replaces once the compile
    /// is done.
    ///
    /// Dropping an iteration producer retires its source release records. The source registry
    /// keeps strong source handles across versions for inspection and route retirement
    /// ([`SourceRegistry::add_source_handle`]); retiring a route removes its handle with
    /// [`SourceRegistry::forget_source`].
    pub fn offer_predecessor(&mut self, predecessor: &OperatorMap) {
        self.conversion = OpConversionContext::new();
        self.conversion.accept_offer(predecessor.handover());
    }

    /// The operator map of what the last compilation built and kept, for the
    /// branch that runs it to hold ([`OpConversionContext::take_operator_map`]).
    pub fn take_operator_map(&mut self) -> OperatorMap {
        self.conversion.take_operator_map()
    }

    /// Stop serving every route `still_bound` does not name, and release the
    /// ports left with none.
    ///
    /// For deleting a branch, which installs no version: `still_bound` is the
    /// union of the routes every remaining branch's version binds. A reload runs
    /// the same retirement from the compile that installs its version.
    pub fn retire_routes_absent_from(&mut self, still_bound: &HashSet<String>) {
        let GlobalContext {
            sources_and_sinks,
            subscribe,
            ..
        } = self;
        sources_and_sinks.retire_routes_absent_from(still_bound, subscribe.source_registry());
    }

    /// Install a fresh [`LoweringContext`] seeded from the source/sink registry,
    /// discarding the previous compilation's lowering state.
    ///
    /// A fresh context rather than a reused one because everything else
    /// `LoweringContext` accumulates (synthetic-name counter, root
    /// cells, mutable-parameter functions) is per-pass, and carrying it into
    /// a second pass would let one version's declarations leak into the next.
    fn seed_lowering(&mut self) {
        self.lowering = self.sources_and_sinks.seed_lowering_context();
    }

    /// Returns the context for lowering
    pub fn lowering_ctx(&mut self) -> &mut LoweringContext {
        &mut self.lowering
    }

    /// Returns the context for type inference
    pub fn inference_ctx(&mut self) -> &mut TypeInferenceContext {
        &mut self.inference
    }

    /// Every variable the running program holds that `planned` cannot take over:
    /// one it no longer declares, one it declares at a different type, and one
    /// whose value would move between two declarations the source tells apart
    /// only by where they appear. See [`StateConflict`].
    ///
    /// `predecessor` is the operator map the reload would offer: the branch's
    /// own, or the parent's for branch-and-reload.
    pub fn state_conflicts(&self, predecessor: &OperatorMap, planned: &Expr) -> Vec<StateConflict> {
        self.conversion.state_conflicts(predecessor, planned)
    }

    /// Every variable `planned` declares whose loop begins above the beginning of
    /// what it reads — see [`OpConversionContext::unreadable_inputs`].
    /// `previous` is the tree `predecessor`'s graph was built from
    /// ([`CompiledProgram::ast`]).
    pub fn unreadable_inputs(
        &self,
        predecessor: &OperatorMap,
        previous: &Expr,
        planned: &Expr,
    ) -> Vec<UnreadableInput> {
        self.conversion
            .unreadable_inputs(predecessor, previous, planned)
    }

    /// How much of the version it replaced the last compilation kept.
    pub fn reuse(&self) -> ReuseTally {
        self.conversion.reuse()
    }

    /// Returns the context for operator conversion
    pub fn conversion_ctx(&mut self) -> &mut OpConversionContext {
        &mut self.conversion
    }

    pub fn source_registry(&mut self) -> &mut SourceRegistry {
        self.subscribe.source_registry()
    }

    /// What every `subscribe` of this context's compilations records.
    pub fn subscribe_context(&mut self) -> &mut SubscribeContext {
        &mut self.subscribe
    }

    /// Pre-register a data source so that `name()` is a valid call during lowering.
    ///
    /// This adds the source to the lowering-phase registry only.  Inference and
    /// operator-conversion registration happen later in [`compile_program`] when
    /// [`LoweringContext::take_sources`] is called and every accumulated source
    /// (pre-registered and discovered) is registered in one uniform pass.
    pub fn register_source(&mut self, source: impl Into<crate::ccl::SourceDefinition>) {
        let source = source.into();
        let name = source
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .get_id()
            .to_string();
        self.lowering.register_source(name.clone(), source.clone());
        self.sources_and_sinks.named_sources.insert(name.clone());
        self.sources_and_sinks.sources.insert(name, source);
    }

    /// Supply the sink that `name = test_sink()` binds, and keep a handle on it.
    ///
    /// A test reads a sink after the program runs but needs the handle before the program
    /// is compiled, so the handle is minted here rather than during lowering. Lowering
    /// refuses a `test_sink()` whose name was never registered.
    ///
    /// Every compilation against this context binds the same sink. A reload's replacement
    /// resumes where its predecessor stopped, so the sink holds each version's writes over
    /// the positions that version handled. Two programs compiled here without a reload
    /// between them both write the whole of their output to it, and the keys they share
    /// collide.
    #[cfg(test)]
    pub fn register_test_sink(
        &mut self,
        name: impl Into<String>,
    ) -> Arc<crate::interpreter::TestSink> {
        let name = name.into();
        let sink = Arc::new(crate::interpreter::TestSink::default());
        // A second handle under one name would replace the first, which would then read
        // nothing however the program runs.
        assert!(
            self.sources_and_sinks
                .test_sinks
                .insert(name.clone(), sink.clone())
                .is_none(),
            "test sink `{name}` registered twice"
        );
        self.lowering.test_sinks.insert(name, sink.clone());
        sink
    }
}

impl Default for GlobalContext {
    fn default() -> Self {
        Self::new()
    }
}

/// The compiled output for one of the program's outputs.
///
/// A program has zero or one `main` outputs plus zero or more sink outputs.
/// The `main` output carries the program's primary output (the value of its
/// trailing expression for pure programs); sink outputs correspond to
/// externally-managed [`DataSink`](crate::interpreter::DataSink)s such as
/// an HTTP route's response Feed.
pub struct CompiledOutput {
    /// Output name.  `"main"` for the program's primary output; otherwise the
    /// name of a registered sink binding.
    pub name: String,
    /// The compiled tile operator producing this output's collection.
    pub op: Arc<dyn TileOperator>,
    /// `Some` for `main` outputs — the producer the caller drives via
    /// [`TileProducer::get`] to consume primary-output values.  `None` for
    /// sink outputs, whose producer is owned by the [`SinkConsumer`].
    pub producer: Option<Box<dyn TileProducer>>,
    /// `Some` for sink outputs — the [`SinkConsumer`] subscribed to the
    /// operator that dispatches to the registered [`crate::interpreter::DataSink`].
    /// This is the consumer's only strong owner: the operator holds it weakly.
    pub sink_consumer: Option<Arc<SinkConsumer>>,
    /// `Some` for `main` outputs: the placement of the
    /// [`Entry`](crate::interpreter::dispatcher::Entry) in front of the caller's consumer, which a
    /// dispatched run sets to the `main` output's pipeline, as it places a sink's consumer in the
    /// sink's.
    pub main_entry: Option<crate::interpreter::dispatcher::Placement>,
}

impl CompiledOutput {
    /// Returns `true` if this is the program's `main` (primary) output.
    pub fn is_main(&self) -> bool {
        self.name == "main"
    }
}

/// A compiled CHL program ready for the dispatcher to run.
///
/// Holds the join-planned AST, one [`CompiledOutput`] per program output, and a
/// `done` receiver that fires when every sink output has reached a terminal tile.
/// Programs without sinks get an immediately-dropped sender, so `done.try_recv()`
/// never returns `Ok`; pure programs are driven entirely by the `main` output's
/// producer.
///
/// Dropping the program stops its sinks. Its outputs are the only strong owners of its sink
/// consumers ([`CompiledOutput::sink_consumer`]), so the drop ends their dispatch and frees the
/// producer chain each one owns.
#[must_use = "dropping a `CompiledProgram` stops its sinks: hold it for as long as the program \
              should run"]
pub struct CompiledProgram {
    /// Join-planned CCL expression.  For sink programs this is `Let* Record{…}`;
    /// for pure programs it is the bare lowered expression at the tail of the
    /// `Let*` chain, with no trailing `Record` — there is nothing to name apart,
    /// and `compile_program` synthesises the `main` entry for it.
    ///
    /// Boxed because a [`NodeId`](crate::ccl::content_hash::NodeId) is a node's
    /// address. Conversion records the operator it built for a node under that
    /// address, and the version replacing this one looks its own nodes up against
    /// this tree — so the tree conversion walked and the tree kept here must be
    /// the same object. A bare `Expr` field is moved into place after conversion,
    /// which relocates the root and leaves the root's recorded operator
    /// unreachable.
    pub ast: Box<Expr>,
    /// One subscribed output per program output (`main` for pure programs;
    /// one entry per sink name for sink programs, in declaration order).
    pub outputs: Vec<CompiledOutput>,
    /// Fires once every sink consumer has received a terminal tile.  For pure
    /// programs the sender is dropped immediately, so `try_recv` never returns
    /// `Ok` — pure programs are driven entirely by the `main` producer.
    pub done: std::sync::mpsc::Receiver<()>,
    /// Always-computed attribution for the lowered tree, including predicate IDs.
    /// Produced by `fold_lowering` before later phases; diagnostics use it even
    /// when table capture is disabled. Missing-record assertions are debug/test
    /// checks, not release validation. See `src/ccl/design/provenance.md`,
    /// "Lowering attribution" and "The lowering fold".
    pub lowering_projection: SourceProjection,
    /// The names lowering resolved in types and module paths, which no tree holds
    /// (`src/ccl/design/lowering.md`, "Names lowering resolves").
    pub resolved_names: Vec<ResolvedName>,
    /// Snapshot after uniquification and before A-normalization and inference.
    /// IDs are preserved; types remain unresolved. See `src/ccl/design/provenance.md`,
    /// "Retained snapshots".
    pub pre_inference_ir: Expr,
    /// Typed snapshot after inference checks and before inlining, with lambdas intact.
    /// Distinct from the planned `ast`; see `src/ccl/design/provenance.md`,
    /// "Retained snapshots".
    pub post_inference_ir: Expr,
    /// Snapshot after Inline, Transact, Letrec, EraseRefinements and Channelize.
    /// Channelization has eliminated Defer/Feed/Define; surviving IDs remain shared
    /// with earlier snapshots. See `src/ccl/design/provenance.md`, "Retained snapshots".
    pub post_channelize_ir: Expr,
    /// Snapshot after lambda elimination. Re-minted pass-through nodes require
    /// recorded ancestry rather than identity self-edges.
    pub post_lambda_elim_ir: Expr,
    /// Compile-wide rows keyed by produced NodeId, with parents, blame and tag.
    /// `PANES` determines each fold's phase filter. Predicate products use the
    /// same representation. Empty when ordinary capture is disabled and no audit
    /// records rows; see `provenance_capture_enabled` and
    /// `src/ccl/design/provenance.md`, "Gate and audit coverage".
    pub(crate) provenance_table: ProvenanceTable,
    /// The static structure of the operator graph.
    ///
    /// Walked from the compiled outputs before they are subscribed, which is the
    /// last point at which every operator still holds its inputs: `subscribe`
    /// takes each `CycleSlot` and each store's keyed inputs. See
    /// [`operator_graph`](crate::interpreter::operator_graph).
    ///
    /// Retained unconditionally, unlike
    /// [`provenance_table`](Self::provenance_table): `CAMBRA_PROVENANCE`
    /// switches off attribution, and the graph is the `post-conversion` pane's
    /// content, held like the trees beside it.
    pub operator_graph: OperatorGraph,
    /// The files the program was compiled from, retained verbatim with their
    /// trees ([`Self::sources`]). A version replacing this one compiles them
    /// again to tell how the two differ.
    pub loaded: LoadedProgram,
    /// Every HTTP route this version binds, by the route's source name.
    ///
    /// What a route is retired against once more than one branch runs: the
    /// endpoint registry is the process's, so a route is retired only when no
    /// branch's version binds it (`src/ccl/design/program-evolution.md`,
    /// "Routes across branches").
    pub routes: HashSet<String>,
    /// The name of every producer this compilation registered with a data
    /// source. Every one is new, since a kept operator's chain was subscribed by
    /// the compilation that built it; the producers under a kept operator are
    /// read off its fan-out instead ([`OperatorMap::source_producers`]).
    pub source_producers: HashSet<String>,
}

impl CompiledProgram {
    /// Every file the program was compiled from.
    ///
    /// Inspector queries need the source text to produce snippets (`hover`'s
    /// `snippet` = the text under a span) and to serve the snapshot wire's
    /// `source.text`. Every span-keyed projection above (the
    /// [`lowering_projection`](Self::lowering_projection), the surface AST's
    /// spans) names a file of this map and a byte range of its text, so
    /// retaining it is what makes those spans resolvable to text.
    pub fn sources(&self) -> &SourceMap {
        self.loaded.sources()
    }

    /// Returns a reference to the `main` output, if any.
    pub fn main(&self) -> Option<&CompiledOutput> {
        self.outputs.iter().find(|o| o.is_main())
    }

    /// Returns a mutable reference to the `main` output, if any.
    pub fn main_mut(&mut self) -> Option<&mut CompiledOutput> {
        self.outputs.iter_mut().find(|o| o.is_main())
    }

    /// Iterates over the program's sink outputs (every output except `main`).
    pub fn sinks(&self) -> impl Iterator<Item = &CompiledOutput> {
        self.outputs.iter().filter(|o| !o.is_main())
    }
}

/// Compiler stages used for stopping, snapshot capture and rewrite tags.
///
/// Each tag's runs lie within one pane pair. A tag may run more than once inside that pair:
/// `MutRead` names reads before inference and resolves them after inference. Declaration order
/// therefore does not order every run. Phase-range queries such as `ProvenanceTable::deaths`
/// select exact pipeline intervals only at pane-pair granularity. A run across a pane boundary
/// needs a distinct tag.
/// Unlike `SyntheticKind`, which classifies binder roles, this enum identifies
/// compilation stages. Not every stage necessarily writes a provenance row.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, serde::Serialize)]
pub enum Phase {
    /// Lowering CHL source into CCL.
    Lower,
    /// Binder uniquification. Preserves remaining node IDs, removes LetType nodes
    /// and does not mint expression nodes, so normal compilation writes no rows.
    Uniquify,
    /// A-normalization, which names compound operands with fresh Let/Var nodes
    /// before inference. See `crate::ccl::anf`.
    Anf,
    /// Mutable-read naming and resolution. Read naming runs before inference;
    /// later read resolution also uses this tag. See `crate::ccl::mut_read`.
    MutRead,
    /// Encode surface comprehensions after A-normalization and read naming.
    /// This order keeps their refined-cast encoding from bypassing normalization.
    Comprehension,
    /// Bind lambda results under a barrier-variable annotation for opaque binders in the body.
    /// Runs after comprehension lowering to include its generated lambdas.
    /// See `crate::ccl::opaque_output`.
    OpaqueOutput,
    /// Type inference, including monomorphization, singleton predicates and other
    /// inference products. The scope covers the inference call.
    Infer,
    /// UDF inlining and beta reduction. Copies receive fresh IDs; unchanged
    /// material can preserve IDs. Runs before transaction lowering.
    Inline,
    /// Transaction lowering by `transact_phase::run`, before induction lowering.
    Transact,
    /// Induction-loop lowering by `mut_elim::run`, before channelization.
    Letrec,
    /// Refinement erasure by `erase_refinements::run`: drops every refinement but a data
    /// function domain's. Runs after `Letrec`, before `Channelize`.
    EraseRefinements,
    /// Eliminate Defer/Feed/Define through channel construction, recording new
    /// products while preserving IDs for unchanged material.
    Channelize,
    /// Lambda elimination: synthesizing point-free combinators (`Compose`,
    /// `Zip`, `Id`) from explicit lambdas.
    LambdaElim,
    /// Join/dataflow planning: hash-join and restrict scaffolding, clause
    /// fusion, refinement-predicate compilation.
    Planning,
    /// Convert the planned expression tree into operators. Products use NodeIds
    /// from the same domain; the output pane enumerates the operator graph.
    Convert,
}

/// Visit the terms a node holds in its types, its capabilities and its staged form.
fn visit_provenance_terms(expr: &Expr, mut visit: impl FnMut(&Expr)) {
    use crate::ccl::infer::solver::held::{Held, HeldVisitor, HoldsSolverState};

    struct Terms<F> {
        visit: F,
        orderings: HashSet<*const crate::ccl::capabilities::OrderableIfRequiredBy>,
    }

    impl<F: FnMut(&Expr)> HeldVisitor for Terms<F> {
        fn held(&mut self, _: Held) {}

        fn enter_term(&mut self, term: &Rc<crate::ccl::ty::HeldTerm>) -> bool {
            (self.visit)(term.term());
            false
        }

        fn enter_ordering(&mut self, requirement: &crate::ccl::capabilities::Requirement) -> bool {
            self.orderings.insert(Rc::as_ptr(
                requirement.ordering().expect("conditional ordering"),
            ))
        }
    }

    let mut terms = Terms {
        visit: &mut visit,
        orderings: HashSet::new(),
    };
    expr.walk_type_slots(|ty| ty.walk_held(&mut terms));
    expr.capabilities.walk_held(&mut terms);
    expr.own_capabilities.walk_held(&mut terms);
    if let TypedExprNode::Realized { staged, .. } = &expr.node {
        visit(staged);
    }
}

/// Find IDs shared by distinct predicate terms or by a predicate and the main tree.
///
/// One shared predicate `Rc` may occur in several type slots. The walk collects one
/// ID set per distinct pointer, then compares those sets with each other and the
/// main-tree set. It does not count repeated occurrences inside one predicate's set.
/// Results are sorted and deduplicated.
///
/// `walk_type_slots` includes user and binder annotations as well as node types;
/// predicate terms' own type slots are also visited. A predicate carried only by
/// `f: (Int => {Int where _ == 9}) = …` must therefore be included before inference.
/// See `src/ccl/design/provenance.md`, "Walking the ids".
pub(crate) fn predicate_id_collisions(expr: &Expr) -> Vec<(NodeId, &'static str)> {
    use std::collections::{HashMap, HashSet};

    // One entry per *distinct* predicate term, keyed by `Rc` pointer: a term
    // riding many type slots is one term and shares its ids with itself.
    fn ids_of(e: &Expr, out: &mut HashSet<NodeId>) {
        e.for_each_own_id(|id| {
            out.insert(id);
        });
        e.walk_children(|c| ids_of(c, out));
    }
    fn from_term(term: &Expr, acc: &mut HashMap<usize, HashSet<NodeId>>) {
        let key = std::ptr::from_ref(term) as usize;
        if let std::collections::hash_map::Entry::Vacant(slot) = acc.entry(key) {
            let mut s = HashSet::new();
            ids_of(term, &mut s);
            slot.insert(s);
            // A predicate is an expression, so its own type slots are an
            // expression walk's business rather than the type descent's. Once per
            // term, like its ids: a term shared across type slots holds the same
            // predicates in its own, and descending at every occurrence would walk
            // the sharing out into a tree.
            from_expr_ty(term, acc);
        }
    }
    fn from_expr_ty(e: &Expr, acc: &mut HashMap<usize, HashSet<NodeId>>) {
        visit_provenance_terms(e, |term| from_term(term, acc));
        e.walk_children(|c| from_expr_ty(c, acc));
    }
    let mut terms: HashMap<usize, HashSet<NodeId>> = HashMap::new();
    from_expr_ty(expr, &mut terms);

    let main = collect_main_tree_ids(expr);
    let mut seen: HashSet<NodeId> = HashSet::new();
    let mut dups = Vec::new();
    for local in terms.values() {
        for id in local {
            if main.contains(id) {
                dups.push((*id, "predicate-vs-main-tree"));
            } else if !seen.insert(*id) {
                dups.push((*id, "predicate-vs-predicate"));
            }
        }
    }
    dups.sort();
    dups.dedup();
    dups
}

/// Collect the main-tree IDs reachable through `walk_children`, excluding type predicates.
///
/// Audits use this narrower set to distinguish main-tree coverage from predicate coverage.
/// Expression-pane folds use [`collect_tree_ids`] instead.
pub(crate) fn collect_main_tree_ids(expr: &Expr) -> HashSet<NodeId> {
    fn go(e: &Expr, acc: &mut HashSet<NodeId>) {
        e.for_each_own_id(|id| {
            acc.insert(id);
        });
        e.walk_children(|c| go(c, acc));
    }
    let mut acc = HashSet::new();
    go(expr, &mut acc);
    acc
}

/// Collect main-tree IDs and refinement-predicate IDs reachable through type slots.
///
/// This is the explanation domain used by pane folds and source projections.
/// Uniqueness covers the same domains with different sharing rules; see
/// `src/ccl/design/provenance.md`, "Walking the ids".
pub(crate) fn collect_tree_ids(expr: &Expr) -> HashSet<NodeId> {
    fn from_expr(e: &Expr, acc: &mut HashSet<NodeId>, held: &mut HashSet<*const Expr>) {
        // The node's id and every occurrence it holds
        // (`src/ccl/design/provenance.md`, "Walking the ids with occurrences").
        e.for_each_own_id(|id| {
            acc.insert(id);
        });
        // Delegating to `walk_type_slots` is what keeps the two in step, and they
        // must be: the rewriting passes reach predicates through that walk, so a
        // slot it covers and this does not is a predicate a pass may rebuild while
        // the fold has never enumerated the original — which reads as
        // `DanglingParent` against an id the input pane demonstrably holds.
        // `f: (Int => {Int where _ == 9}) = …` is the shape: the predicate rides
        // the `let` binder's annotation and nothing else.
        // Every term the node holds (a refinement's predicate, a projection's sum, the
        // conditional a realization stages) carries ids the projections must explain. A term
        // shared by `Rc` across slots carries the same ids wherever it is reached, so it is
        // walked once: walked again from every slot, the walk is exponential in how deeply
        // shared predicates nest.
        visit_provenance_terms(e, |term| {
            if held.insert(std::ptr::from_ref(term)) {
                from_expr(term, acc, held);
            }
        });
        e.walk_children(|c| from_expr(c, acc, held));
    }

    let mut acc = HashSet::new();
    from_expr(expr, &mut acc, &mut HashSet::new());
    acc
}

/// Report each main-tree occurrence of an ID beyond its first occurrence.
///
/// This walk does not deduplicate shared pointers. Type predicates are excluded;
/// [`predicate_id_collisions`] checks their permitted `Rc` sharing separately.
fn duplicate_node_ids(expr: &Expr) -> Vec<(NodeId, &'static str)> {
    fn walk(e: &Expr, seen: &mut HashSet<NodeId>, dups: &mut Vec<(NodeId, &'static str)>) {
        if !seen.insert(e.node_id()) {
            dups.push((e.node_id(), e.node.kind_name()));
        }
        e.walk_occurrences(|occurrence, _| {
            if !seen.insert(occurrence.id()) {
                dups.push((occurrence.id(), "occurrence"));
            }
        });
        e.walk_children(|c| walk(c, seen, dups));
    }
    let mut seen = HashSet::new();
    let mut dups = Vec::new();
    walk(expr, &mut seen, &mut dups);
    dups
}

/// [`check_unique_node_ids`] at a pipeline boundary, under `cfg!(debug_assertions)` only.
///
/// The function remains compiled in every configuration so ungated callers compile in release
/// builds. It checks the tree at this boundary, independently of pipeline phase order.
pub(crate) fn assert_unique_node_ids(expr: &Expr, boundary: &str) {
    if cfg!(debug_assertions) {
        check_unique_node_ids(expr, boundary);
    }
}

/// Assert main-tree uniqueness, predicate-term ID separation and no main-tree placeholders, in
/// every build. A test whose check this is calls it directly, so the check holds in a build
/// without debug assertions too.
///
/// The main-tree walk counts occurrences; the predicate walk compares ID sets from
/// distinct predicate `Rc`s and checks them against the main tree. A collision would
/// make two nodes share one provenance row and one attribution.
/// The assertions name the checked `boundary`.
/// See `src/ccl/design/provenance.md`, "Walking the ids".
pub(crate) fn check_unique_node_ids(expr: &Expr, boundary: &str) {
    let dups = duplicate_node_ids(expr);
    assert!(
        dups.is_empty(),
        "node-id uniqueness invariant violated at `{boundary}`: {} duplicated id(s) \
         (id, kind): {:?}",
        dups.len(),
        dups
    );
    let pred_dups = predicate_id_collisions(expr);
    assert!(
        pred_dups.is_empty(),
        "predicate node-id uniqueness invariant violated at `{boundary}`: {} \
         collision(s) (id, domains): {:?}",
        pred_dups.len(),
        pred_dups
    );
    // The `Default`/`mem::take` sentinel (see `NodeId::PLACEHOLDER`) is a
    // transient throwaway that must always be overwritten before it reaches a
    // phase boundary; a persisted placeholder means a `mem::take` slot was left
    // unfilled, which would silently corrupt provenance.
    fn walk_placeholder(e: &Expr, found: &mut bool) {
        e.for_each_own_id(|id| {
            if id == NodeId::PLACEHOLDER {
                *found = true;
            }
        });
        e.walk_children(|c| walk_placeholder(c, found));
    }
    let mut placeholder = false;
    walk_placeholder(expr, &mut placeholder);
    assert!(
        !placeholder,
        "Default/mem::take placeholder node persisted into the tree at `{boundary}`"
    );
}

// ---------------------------------------------------------------------------
// Provenance measurement switches
//
// Four environment variables steer what the recorder does. Each is named once
// and read through exactly one accessor, because two of them interact: pane
// capture and an audit span are alternative modes over *one* recorder session
// (per-thread, non-reentrant), so the two switches have to agree on what "an
// audit is running" means. A second `std::env::var` call on the same name is
// how that agreement silently drifts.
// ---------------------------------------------------------------------------

/// Turns pane capture off (`=0`), so the cost of capture can be measured
/// against the same binary compiling the same programs.
const PROVENANCE_ENV: &str = "CAMBRA_PROVENANCE";

/// Names the [`ProvenanceAudit`] span to open, e.g. `full`.
const PROVENANCE_AUDIT_ENV: &str = "CAMBRA_PROVENANCE_AUDIT";

/// Gates [`MaterializedPanes::gated_pane_pairs`]'s leak classes on **every**
/// compile, making the gate's corpus whatever the caller compiles: on by default in a debug
/// test build, off there with `=0`, and on in any other build with `=1`.
const PROVENANCE_GATE_ENV: &str = "CAMBRA_PROVENANCE_GATE";

/// Narrows an audit's live set to the main tree, excluding refinement-predicate
/// interiors (`=0`). Predicate-inclusive otherwise — see
/// [`provenance_predicates_live`].
const PROVENANCE_PREDICATES_ENV: &str = "CAMBRA_PROVENANCE_PREDICATES";

/// Repetition count for the ignored perf drivers. Test-only — the driver is a
/// `#[test]`, so the name is dead in a lib build; it lives here rather than
/// beside its reader so that adding a fifth switch means editing one block.
/// `tests/programs/compile_timing.rs` reads the same variable and spells the
/// name itself, this constant not existing in the build it links against.
#[cfg(test)]
pub(crate) const PERF_REPS_ENV: &str = "CAMBRA_PERF_REPS";

/// The audit span named by [`PROVENANCE_AUDIT_ENV`], if any. **Sole reader** of
/// that variable — see the section note above.
fn provenance_audit_span() -> Option<String> {
    std::env::var(PROVENANCE_AUDIT_ENV).ok()
}

/// Include predicate interiors in audit ID sets unless the variable is exactly
/// `0`. Narrow enumeration can create dangling-parent reports for recorded
/// predicate inputs omitted from the set; it is not the normal pane domain.
fn provenance_predicates_live() -> bool {
    !std::env::var(PROVENANCE_PREDICATES_ENV).is_ok_and(|v| v == "0")
}

/// Enable ordinary per-phase table capture unless CAMBRA_PROVENANCE is `0`
/// or an audit variable is set. Recordings can still capture events without
/// phase scopes; lowering and derivation logs remain independent.
pub(crate) fn provenance_capture_enabled() -> bool {
    !std::env::var(PROVENANCE_ENV).is_ok_and(|v| v == "0") && provenance_audit_span().is_none()
}

/// Enable per-compile pane checking when ordinary capture is enabled and the gate variable
/// allows it. A debug test build checks unless the variable is `0`; any other build checks only
/// when the variable is set to a value other than `0`. Otherwise only explicit callers,
/// including corpus tests, materialize and check pairs.
///
/// A debug test build checks by default so that every test compile is in the gate's corpus.
/// `gate_leaks` asserts only in debug builds, so a build without debug assertions would
/// materialize pairs and check nothing.
fn provenance_gate_every_compile() -> bool {
    let default = cfg!(all(debug_assertions, test));
    let gated = match std::env::var(PROVENANCE_GATE_ENV) {
        Ok(v) => v != "0",
        Err(_) => default,
    };
    gated && provenance_capture_enabled()
}

/// Run `f` under the supplied phase when capture is enabled, otherwise call it
/// without installing a scope. Recording hooks can still feed other active sinks.
fn recorded<R>(capture: bool, phase: Phase, f: impl FnOnce() -> R) -> R {
    if !capture {
        return f();
    }
    let _scope = PhaseScope::enter(phase);
    f()
}

/// Optional measurement over a named pipeline span. Reports counts rather than
/// asserting leak freedom. One nominal phase tags the span's rows; normal
/// phase scopes are disabled. See `src/ccl/design/provenance.md`,
/// "Gate and audit coverage" and "What gating every pair does not retire".
struct ProvenanceAudit {
    span: &'static str,
    state: Option<(PhaseScope, HashSet<NodeId>)>,
}

impl ProvenanceAudit {
    /// Nominal grouping tag shared by the audit's scope and fold filter.
    /// It does not identify the actual phase of each recorded rewrite.
    const AUDIT_VIA: Phase = Phase::Planning;

    /// Select predicate-inclusive or main-tree-only audit IDs.
    fn live_ids(expr: &Expr) -> HashSet<NodeId> {
        if provenance_predicates_live() {
            collect_tree_ids(expr)
        } else {
            collect_main_tree_ids(expr)
        }
    }

    /// Open only for the selected name. Audit spans must not overlap on this
    /// thread because their phase scopes are non-reentrant.
    fn start(span: &str, name: &'static str, input: &Expr) -> Self {
        let on = provenance_audit_span().is_some_and(|w| w == span);
        ProvenanceAudit {
            span: name,
            state: on.then(|| (PhaseScope::enter(Self::AUDIT_VIA), Self::live_ids(input))),
        }
    }

    fn finish(self, output: &Expr) {
        let Some((scope, input_ids)) = self.state else {
            return;
        };
        // Close the scope before folding: the rows are in the compile's table,
        // which is still installed (it is drained at the end of the compile),
        // so the measurement reads them in place rather than draining anything.
        drop(scope);
        let output_ids = Self::live_ids(output);
        let Some((rows, projection, deaths, leaks)) = with_active_table(|table| {
            let (_map, projection, deaths, leaks) = fold(
                table,
                &[Self::AUDIT_VIA],
                &input_ids,
                &output_ids,
                &SourceProjection::new(),
            );
            (table.len(), projection, deaths, leaks)
        }) else {
            return;
        };
        let mut counts = BTreeMap::<&str, usize>::new();
        for l in &leaks {
            *counts
                .entry(match l {
                    Leak::Unrecorded { .. } => "Unrecorded(output not covered by any recording)",
                    Leak::DanglingParent { .. } => "DanglingParent",
                })
                .or_default() += 1;
        }
        eprintln!(
            "[provenance-audit {}] rows={rows} input={} output={} attributed={} deaths={} \
             leaks={counts:?}",
            self.span,
            input_ids.len(),
            output_ids.len(),
            projection.len(),
            deaths.len(),
        );
    }
}

/// `check_pre_channelize` as a wall between two phases. It is the relaxed
/// pre-channelize check, which permits the transient `Feed` /
/// `Infer`-channel-domain types only channelization erases.
///
/// A failure is a compiler bug, with two exceptions: undetermined types, which
/// inference deliberately leaves for a generalized definition the program never
/// exercises at a concrete type (see [`Type::Undetermined`]), and open tuples, whose
/// width nothing in the program
/// fixed (`docs/chl-spec.md`, "Tuple width"). That residue is an *ambiguous
/// program* — a user error — so it is rendered as a diagnostic; anything else
/// panics, naming `boundary`.
fn pre_channelize_wall(
    expr: &Expr,
    boundary: &str,
    blame: &Blame<'_>,
    instances: &Rc<InstanceTable>,
    mode: CheckMode,
) -> Result<(), Vec<CompileError>> {
    check_pre_channelize(expr, instances, mode).map_err(|errs| {
        if errs.iter().all(|e| {
            matches!(
                e.error,
                InferError::UnresolvedInfer { .. } | InferError::UnresolvedTupleWidth { .. }
            )
        }) {
            blame.infer(errs, expr)
        } else {
            let errs: Vec<&InferError> = errs.iter().map(|e| &e.error).collect();
            invalid_tree(expr, boundary, &errs)
        }
    })
}

/// Which consistency check a phase's output answers to.
///
/// The three differ in what they tolerate, not in how they run. The mutability
/// phases still carry `Defer`/`Feed` nodes and the transient `Feed` /
/// channel-domain types only channelization erases, so they answer to
/// `check_pre_channelize`; everything from channelization on answers to the
/// strict [`typecheck`].
enum Check<'a> {
    /// [`pre_channelize_wall`]: the relaxed check, with an undetermined type
    /// reported as an ambiguous program, at the span `Blame` resolves. The two
    /// boundaries that can still carry one are inference's own output and the
    /// inlining that copies it.
    PreChannelizeReportingAmbiguity(&'a Blame<'a>),
    /// `check_pre_channelize`. A failure is a compiler bug.
    PreChannelize,
    /// [`typecheck`]. A failure is a compiler bug.
    Typed,
    /// [`typecheck_planned`] against the registered source types, which verifies projected
    /// sources. A failure is a compiler bug.
    Planned(&'a HashMap<String, Type>),
}

/// A phase boundary's post-conditions: ids unique, no witness reference free, output
/// dumped, tree valid for the phase.
///
/// None of the four is type-enforced, and each fails silently in its own way. A
/// duplicated id collapses two nodes' provenance into one entry; a tree that
/// misses its check reaches the next phase to be mis-read there rather than
/// rejected here. `boundary` names the phase in whichever message fires, and is
/// the name the panes and the `assert_unique_node_ids` messages already use.
///
/// The free-witness check runs before the type check, because it is the sharper report
/// of the two. A pass rebuilds types from node types — a leg's domain, a consumer's
/// declared domain following its operand — and a rebuild that takes a `Σ`'s binder slot
/// from one type and its domain from another binds a name the domain does not say. The
/// reference is then free, which `typecheck` reports as two `σ`s that render identically
/// while this names the reference and the node it sits on.
fn settle(
    ir: &Expr,
    boundary: &str,
    check: Check<'_>,
    mode: CheckMode,
    instances: &Rc<InstanceTable>,
) -> Result<(), Vec<CompileError>> {
    assert_unique_node_ids(ir, boundary);
    #[cfg(debug_assertions)]
    crate::ccl::infer::debug_assert_no_free_witness(ir, boundary);
    #[cfg(debug_assertions)]
    crate::ccl::well_scoped::assert_well_scoped(ir, boundary);
    debug!("{boundary} CCL:\n{}", symbolic(ir));
    debug!("{boundary} CCL (typed):\n{}", symbolic_typed(ir));
    let outcome = match check {
        Check::PreChannelizeReportingAmbiguity(blame) => {
            return pre_channelize_wall(ir, boundary, blame, instances, mode);
        }
        Check::PreChannelize => check_pre_channelize(ir, instances, mode)
            .map_err(|errs| errs.into_iter().map(|e| e.error).collect()),
        Check::Typed => typecheck(ir, instances, mode),
        Check::Planned(sources) => typecheck_planned(ir, sources, instances, mode),
    };
    outcome.unwrap_or_else(|errs| invalid_tree(ir, boundary, &errs));
    Ok(())
}

/// Report a wall failure, naming the boundary and dumping the tree behind
/// `CAMBRA_DUMP_WALL`.
///
/// The errors name the two types that disagree but not where in the tree they sit, and a
/// wall failure is a pass bug rather than a user one — so the tree is what localizes it.
/// Behind an env var because it is one enormous line, and `settle`'s `debug!` of the same
/// tree only reaches a caller that has a subscriber installed, which the test binaries do
/// not.
fn invalid_tree(ir: &Expr, boundary: &str, errs: &impl std::fmt::Debug) -> ! {
    if std::env::var_os("CAMBRA_DUMP_WALL").is_some() {
        eprintln!("{boundary} tree:\n{}", symbolic_typed(ir));
    }
    panic!("{boundary} produced an invalid tree: {errs:?}")
}

/// The transact phase's four rejections, run on the inlined, typed tree before
/// [`transact_phase::run`] strips the sites they inspect. Inference refuses a nested
/// transaction, a commit reaching a `with begin():` body
/// (`src/ccl/design/type-inference.md`, "Checks that read a body's capabilities").
///
/// - `check_no_induction_only_transactions` — an induction accumulator written
///   inside a transaction that writes no transactional mutable variable gives that
///   transaction no atomicity.
/// - `check_no_guarded_induction_write_in_txn` — a *guarded* induction write
///   inside a committing transaction (`balance := …; if p: cnt += 1`) is not liftable
///   and would be silently dropped from the decision record. A debug-only assert
///   would miss it in release.
/// - `check_no_induction_write_reading_past_a_write` — an induction write whose
///   value reads a block binding made before a write the lift would cross. The
///   lifted write carries that binding's definiens, so the read would land past
///   the write and report the wrong value.
/// - `check_await_final_linearity` — `await_final` consumes its mutable variable:
///   no mention may follow its await. A statement-order rule lowering cannot see,
///   since it builds its chain right-to-left, and a callee's mention only becomes
///   a read, a write, or a `Begin` once inlined.
fn check_transact_rejections(
    expr: &Expr,
    root_cells: &HashSet<Name>,
    blame: &Blame<'_>,
) -> Result<(), Vec<CompileError>> {
    let reject = |error: Located<String>| blame.unsupported(error, Some(expr));
    transact_phase::check_no_induction_only_transactions(expr, root_cells).map_err(reject)?;
    transact_phase::check_no_guarded_induction_write_in_txn(expr, root_cells).map_err(reject)?;
    transact_phase::check_no_induction_write_reading_past_a_write(expr, root_cells)
        .map_err(reject)?;
    transact_phase::check_await_final_linearity(expr).map_err(reject)
}

/// What a frontend run hands back besides the tree it stopped at.
struct Frontend {
    /// The tree at the requested stop [`Phase`]'s output.
    expr: Expr,
    /// The tree at each requested phase output, keyed by the phase whose output
    /// it is. A **pane** is exactly this: a captured phase output that outlives
    /// the run.
    panes: BTreeMap<Phase, Expr>,
    /// Sink bindings discovered during lowering. Drained before the sources,
    /// which is the order [`LoweringContext`] requires.
    sink_bindings: HashMap<String, Arc<dyn DataSink>>,
    /// Every lowered node's `SourceAttribution`, the base every later fold
    /// bottoms out in and the source every post-lowering diagnostic resolves
    /// against (`Blame`).
    lowering_projection: SourceProjection,
    /// The names lowering resolved in types and module paths
    /// (`src/ccl/design/lowering.md`, "Names lowering resolves").
    resolved_names: Vec<ResolvedName>,
    /// Open when the run recorded. The caller drains it once nothing else will
    /// record, so the timing matches a compile that never split.
    table_session: Option<TableSession>,
}

/// Capture `phase`'s output if asked for, and say whether the run stops here.
///
/// Capture and stopping use the same output boundary. The stop test is `>=` over [`Phase`]'s
/// declaration order; repeated recording runs under a tag do not each create a boundary here.
fn at_phase_output(
    phase: Phase,
    expr: &Expr,
    stop: Phase,
    capture: &[Phase],
    panes: &mut BTreeMap<Phase, Expr>,
) -> bool {
    if capture.contains(&phase) {
        // A pane observes the live tree at a point in time, so it preserves ids.
        // A freshening clone would hand the pane a structurally identical
        // program sharing no identity with the one it is meant to snapshot.
        panes.insert(phase, expr.clone_preserving_ids());
    }
    phase >= stop
}

/// Whether recovery permits inference. `contained` also accounts for parse-hole errors
/// that lowering filtered from the diagnostics because the parser already reported them.
fn can_infer_after_lowering(errors: &[CompileError], contained: bool) -> bool {
    debug_assert!(
        errors.iter().all(|e| matches!(
            e,
            CompileError::Parse(_) | CompileError::Load(_) | CompileError::Lower(_)
        )),
        "only parse, load and lowering errors precede inference"
    );
    contained
}

/// The compiler frontend: source in, a CCL tree at `stop`'s output out.
///
/// Owns the phase sequence and its checks. [`compile_program`] runs through
/// [`Phase::Planning`] before operator conversion; [`compile_to`] stops at the requested
/// output. A stopped tree has passed only the checks reached before that stop; a later
/// phase can still reject it. See `src/ccl/design/diffing.md`, "Which phase to diff".
///
/// `capture` names the phase outputs to retain as panes; `record` selects
/// whether the run installs the provenance table and opens the per-phase
/// recorder scopes. Nothing else about the two callers differs.
fn run_frontend(
    ctx: &mut GlobalContext,
    program: &LoadedProgram,
    stop: Phase,
    capture: &[Phase],
    record: bool,
) -> Result<Frontend, Vec<CompileError>> {
    // The parse and lower phases accumulate errors before bailing: when the
    // parser recovers from a syntax error it still produces a partial AST, which
    // lowering can run on and report its own errors against, so the user sees
    // everything at once. The tree is inferred past parse, load and lowering errors too
    // when a placeholder stands for every lowering error; the compile stops after inference.
    let _order = crate::ccl::ty::ProgramOrder::enter(program.sources());
    let mut errors: Vec<CompileError> = Vec::new();

    // Keep the table across phase scopes and possible audits. Early returns drop
    // the session and clear its thread-local slot.
    let table_session = record.then(TableSession::install);

    // Loading's errors come first: every file's parse errors, then modules with
    // no file and cycles. Lowering then reports every module's errors together.
    let sources = program.sources();
    let root = sources.root();
    let code = sources.text(root);
    errors.extend(program.compile_errors());
    let Some(module) = program.root() else {
        return Err(errors);
    };

    // Empty program: surface a properly-spanned error before lowering, so the
    // user sees the whole file underlined rather than lowering's catch-all 0..0
    // fallback. (The catch-all stays in place for a caller that lowers without
    // this check.)
    if module.body.is_empty() {
        errors.push(CompileError::Lower(LoweringError::unsupported(
            Span::new(root, 0, code.len()),
            "empty program: file contains no top-level statements",
        )));
        return Err(errors);
    }

    // Lowering attribution is required even without table capture. Drain this log
    // before opening later phase scopes.
    let lowering_session = LoweringSession::install();
    let lower_result = lower_program(program, ctx.lowering_ctx());
    let checks = std::mem::take(&mut ctx.lowering_ctx().module_checks);
    let run_sites = std::mem::take(&mut ctx.lowering_ctx().run_sites);
    let resolved_names = ctx.lowering_ctx().take_resolved_names();
    let contained = lower_result.errors.iter().all(LoweringError::has_stand_in);
    errors.extend(
        lower_result
            .errors
            .into_iter()
            .filter(|e| !e.reported_elsewhere())
            .map(CompileError::Lower),
    );
    let Some(mut expr) = lower_result.value else {
        return Err(errors);
    };

    // A statement lowering failed in, or the parser could not read, is the
    // `TypedExprNode::Error` placeholder, binding the names it introduces
    // (`lower::stmts::stand_in_for_failed`), which the passes up to and including
    // inference read as a statement that failed; so is an expression the parser could not
    // read. A module that did not load is one with errors of its own, which a reference into
    // reaches nothing through (`lower::modules::Qualifier::reachable`). A lowering error no
    // placeholder stands for, such as a run missing a type argument, can leave the tree
    // inconsistent where it is read: past one, bail here.
    if !can_infer_after_lowering(&errors, contained) {
        return Err(errors);
    }
    let stood_in_for = errors;

    // Fold anything this pass opened into the source/sink registry before the
    // per-compilation registries are drained, so the next version inherits it.
    // A no-op for an `Inherited` pass, which opens nothing.
    ctx.sources_and_sinks.absorb(&mut ctx.lowering);

    // Drain sink bindings before taking sources.
    let sink_bindings = ctx.lowering_ctx().take_sink_bindings();
    // The instances the program declares are inference's to read.
    ctx.inference_ctx().instances = Rc::new(ctx.lowering_ctx().take_instances());

    // Check identity before keying attribution by NodeId: duplicate live IDs
    // would collapse separate nodes' entries. Both boundary assertions are
    // debug/test checks; the projection is computed in every build.
    // See `src/ccl/design/provenance.md`, "The lowering fold".
    assert_unique_node_ids(&expr, "post-lowering");
    for check in &checks {
        assert_unique_node_ids(&check.tree, "post-lowering module check");
    }

    let lowering_log = lowering_session.into_log();
    let lowering_projection = {
        let mut output_ids = collect_tree_ids(&expr);
        for check in &checks {
            output_ids.extend(collect_tree_ids(&check.tree));
        }
        let (projection, leaks) = fold_lowering(&lowering_log, &output_ids);
        gate_leaks(&leaks, "lowering");
        projection
    };
    // The expression statements the program writes are inference's to read.
    ctx.inference_ctx().marks = crate::ccl::lower::marked_nodes(&lowering_projection);

    debug!("Lowered (pre-channelize):\n{}", symbolic(&expr));

    let mut panes = BTreeMap::new();
    if at_phase_output(Phase::Lower, &expr, stop, capture, &mut panes) {
        if !stood_in_for.is_empty() {
            return Err(stood_in_for);
        }
        return Ok(Frontend {
            expr,
            panes,
            sink_bindings,
            lowering_projection,
            resolved_names,
            table_session,
        });
    }

    // α-uniquify all binders (Barendregt convention): every binding site gets
    // a globally fresh `Name` uid, so shadowing ceases to exist before any
    // phase that compares names. Must run before channelization — channelize's
    // rewrites splice and rename terms under the assumption that distinct
    // binders are distinct names. (Channelize now runs after inference; see below.)
    expr = uniquify::run(expr);

    let blame = Blame::new(&lowering_projection, sources).with_runs(&run_sites);
    // Parse, load and lowering errors cap the requested output at inference; earlier stops still apply.
    let lowering_failed = !stood_in_for.is_empty();
    let inferred = run_passes(
        ctx,
        expr,
        checks,
        if lowering_failed {
            stop.min(Phase::Infer)
        } else {
            stop
        },
        capture,
        record,
        blame,
        &mut panes,
        lowering_failed,
    );
    if lowering_failed {
        let mut errors = stood_in_for;
        errors.extend(inferred.err().unwrap_or_default());
        return Err(merged_copies(errors));
    }
    let expr = inferred.map_err(merged_copies)?;
    Ok(Frontend {
        expr,
        panes,
        sink_bindings,
        lowering_projection,
        resolved_names,
        table_session,
    })
}

struct CheckedModules {
    errors: Vec<CompileError>,
    recovered: HashMap<RecoverySite, crate::ccl::infer::StandIn>,
    rejected_runs: HashSet<Span>,
    /// What each checked module's public functions and constants call that a constant may not.
    constant_status: ConstantStatus,
}

#[derive(PartialEq, Eq, Hash)]
struct RecoverySite {
    span: Span,
    binding: Option<SmolStr>,
}

fn statement_expressions(tree: &Expr, visit: &mut impl FnMut(&Expr, Option<&Name>, &Expr)) {
    match &tree.node {
        TypedExprNode::Let {
            binding,
            bound_expr,
            ..
        } => visit(bound_expr, Some(&binding.name), tree),
        TypedExprNode::MutDecl { binding, init, .. } => visit(init, Some(&binding.name), tree),
        TypedExprNode::ExprStmt { expr, .. } => visit(expr, None, tree),
        TypedExprNode::DefGroup { bindings, .. } => {
            for (binding, definition) in bindings {
                visit(definition, Some(&binding.name), tree);
            }
        }
        _ => {}
    }
    tree.walk_children(|child| statement_expressions(child, visit));
}

fn recovery_site(
    statement: &Expr,
    expression: &Expr,
    binding: Option<&Name>,
    blame: &Blame<'_>,
    tree: &Expr,
) -> Option<RecoverySite> {
    Some(RecoverySite {
        span: blame
            .traced(statement.node_id(), Some(tree))
            .or_else(|| blame.traced(expression.node_id(), Some(tree)))?,
        binding: binding.map(|name| SmolStr::from(name.base())),
    })
}

/// Omit rejected statements in later copies, matching their source and declared binder.
/// Generated caller expressions can trace to the same source as the definition they use.
fn recover_checked_statements(
    tree: &mut Expr,
    recovered: &HashMap<RecoverySite, crate::ccl::infer::StandIn>,
    blame: &Blame<'_>,
) {
    if recovered.is_empty() {
        return;
    }
    let mut nodes = HashMap::new();
    statement_expressions(tree, &mut |expr, binding, statement| {
        if let Some(site) = recovery_site(statement, expr, binding, blame, tree)
            && let Some(how) = recovered.get(&site)
        {
            nodes.insert(expr.node_id(), *how);
        }
    });
    crate::ccl::infer::stand_in_for_recovered(tree, &nodes, true);
}

fn rejected_homes<'a>(runs: &'a RunSites, rejected: &HashSet<Span>) -> HashSet<&'a Home> {
    let mut homes: HashSet<&Home> = runs
        .statements
        .iter()
        .filter_map(|(home, sites)| {
            sites
                .iter()
                .any(|(span, _)| rejected.contains(span))
                .then_some(home)
        })
        .collect();
    loop {
        let before = homes.len();
        for (child, parent) in &runs.parents {
            if homes.contains(parent) {
                homes.insert(child);
            }
        }
        if homes.len() == before {
            return homes;
        }
    }
}

/// Omit every statement of a rejected copy before inferring its importer's uses.
fn recover_rejected_runs(tree: &mut Expr, runs: &RunSites, rejected: &HashSet<Span>) {
    let homes = rejected_homes(runs, rejected);
    fn walk(tree: &mut Expr, runs: &RunSites, homes: &HashSet<&Home>, enclosing: Option<&Home>) {
        let home = runs
            .nodes
            .get(&tree.node_id())
            .cloned()
            .or_else(|| match &tree.node {
                TypedExprNode::Let { binding, .. } | TypedExprNode::MutDecl { binding, .. } => {
                    binding.name.home().cloned()
                }
                _ => None,
            })
            .or_else(|| enclosing.cloned());
        let rejected = home.as_ref().is_some_and(|home| homes.contains(home));
        let next = crate::ccl::lower::modules::spine_body(tree).map(Expr::node_id);
        if rejected {
            let poison = |part: &mut Expr| {
                part.node = TypedExprNode::Error;
                part.ty = Type::Hole;
                part.user_annotation = None;
            };
            let failed = match &mut tree.node {
                TypedExprNode::Let {
                    binding,
                    bound_expr,
                    ..
                } => {
                    poison(bound_expr);
                    binding.user_annotation = None;
                    binding.ty = Type::Hole;
                    None
                }
                TypedExprNode::MutDecl {
                    binding,
                    init,
                    body,
                    ..
                } => {
                    let mut binding = binding.duplicate();
                    binding.ty = Type::Hole;
                    binding.user_annotation = None;
                    let mut failed = std::mem::take(init);
                    poison(&mut failed);
                    Some(TypedExprNode::Let {
                        binding,
                        bound_expr: failed,
                        body: std::mem::take(body),
                    })
                }
                TypedExprNode::ExprStmt { expr, .. } => {
                    poison(expr);
                    None
                }
                TypedExprNode::DefGroup { bindings, .. } => {
                    for (binding, definition) in bindings {
                        poison(definition);
                        binding.user_annotation = None;
                        binding.ty = Type::Hole;
                    }
                    None
                }
                _ => None,
            };
            if let Some(node) = failed {
                tree.node = node;
            }
        }
        tree.walk_children_mut(|child| {
            let within = if Some(child.node_id()) == next {
                enclosing
            } else {
                home.as_ref()
            };
            walk(child, runs, homes, within);
        });
    }
    walk(tree, runs, &homes, None);
}

/// Check each module on its own, in link order, against `checks`, its check
/// tree (`docs/modules.md`, "Checking a module on its own"): the passes before
/// inference, then inference. Return every error the checks raise, each once.
///
/// A check's error in another module's code is that module's own when its check
/// raised it too, and is reported there. Otherwise the checked module's use
/// raised it, and it carries a secondary label at the module's statement that
/// reaches that code. Two errors are one when they stand at one span and read
/// alike as their module writes them ([`error_key`]).
///
/// The module in `contracts_of`, if any, leaves its public members' contracts in
/// `contracts`, and in `run_because` what makes it a run, when something does.
fn check_modules(
    ctx: &mut GlobalContext,
    checks: Vec<ModuleCheck>,
    blame: &Blame<'_>,
    contracts_of: Option<FileId>,
    contracts: &mut HashMap<SmolStr, Contract>,
    run_because: &mut Option<String>,
) -> CheckedModules {
    let mut own: HashMap<FileId, Vec<(Span, InferError)>> = HashMap::new();
    let mut seen: Vec<(Span, InferError)> = Vec::new();
    let mut reported = Vec::new();
    let mut recovered = HashMap::new();
    let mut rejected_runs = HashSet::new();
    // The type each module's check infers for each of its unannotated value
    // parameters. The link order checks a module before every module that
    // passes it an argument.
    let mut inferred: HashMap<(ModulePath, SmolStr), Type> = HashMap::new();
    // What each module's top level requires and causes, by its file, for the rule that
    // decides whether it is imported or run, applied once every module is checked.
    let mut shareability: HashMap<FileId, Shareability> = HashMap::new();
    let mut statements: Vec<crate::ccl::lower::modules::ModuleStatement> =
        std::mem::take(&mut ctx.lowering_ctx().root_statements);
    // For each public function and constant of each module checked so far, a function its term
    // calls that requires or causes something, with what it does: a constant may not call it.
    let mut constant_status: ConstantStatus = HashMap::new();
    for check in checks {
        let mut blame = blame.fresh();
        let mut tree = uniquify::run(check.tree);
        annotate_arguments(&mut tree, &check.arguments, &inferred);
        // The root's statements are already here when its file has a check of its own.
        for statement in &check.statements {
            if !statements.iter().any(|s| s.span == statement.span) {
                statements.push(statement.clone());
            }
        }
        // The module's own public members head its check tree with no home,
        // below the shared imports it reaches. Their contracts are what `cambra check`
        // prints, and what names only public traits.
        let mut wanted = HashSet::new();
        let mut public = HashSet::new();
        // The module's own functions a constant calls, whose contracts say whether they require
        // and cause nothing.
        let const_called = own_const_calls(&check.interface);
        for binding in tree.chain_binders() {
            let base = binding.name.base();
            if binding.name.home().is_some() {
                continue;
            }
            if check.interface.is_public(base) || check.interface.is_public_function(base) {
                public.insert(binding.name.clone());
                wanted.insert(binding.name.clone());
            } else if const_called.contains(base) {
                wanted.insert(binding.name.clone());
            }
        }
        // Each pass's mints are derived from what they stand for, so an error at a binding
        // A-normalization moved is blamed on its definition rather than on the nearest
        // enclosing node, which may be a std declaration's.
        let derivation = DerivationSession::install();
        tree = anf::run(tree);
        blame.derive(&derivation.into_log(), Phase::Anf);
        let derivation = DerivationSession::install();
        tree = mut_read::run(tree);
        blame.derive(&derivation.into_log(), Phase::MutRead);
        let derivation = DerivationSession::install();
        tree = comprehension::run(tree, ctx.lowering_ctx().shared_holes());
        blame.derive(&derivation.into_log(), Phase::Comprehension);
        // As in `run_passes`: an error in a definition inference drops reads a binding the
        // tree it leaves no longer holds.
        let reads_named = mut_read::read_respelling(&tree, crate::ccl::Ids::Fresh);
        recover_checked_statements(&mut tree, &recovered, &blame);
        recover_rejected_runs(&mut tree, &check.instantiations, &rejected_runs);
        // Inference can raise an error at a node it minted, such as a copied predicate.
        // The snapshot returned as `before` predates inference, so this session traces the
        // new node to its source. A module check is not a phase of the linked program;
        // no phase scope records its tree in the program's panes.
        let derivation = DerivationSession::install();
        let checked = check_module(
            &mut tree,
            ctx.inference_ctx(),
            &check.params,
            &wanted,
            &public,
            contracts_of == Some(check.file),
        );
        blame.derive(&derivation.into_log(), Phase::Infer);
        let before = &checked.before;
        statement_expressions(before, &mut |expr, binding, statement| {
            if let Some(how) = checked.recovered.get(&expr.node_id()) {
                let site = recovery_site(statement, expr, binding, &blame, before)
                    .expect("a recovered statement has a source location");
                if site.span.file == check.file {
                    recovered.insert(site, *how);
                }
            }
        });
        if checked.has_typed_tree {
            note_parameter_types(
                &tree,
                &check.module,
                &check.inferred_parameters,
                &mut inferred,
            );
        }
        reported.extend(private_traits_in_contracts(
            &check.module,
            &check.interface,
            &checked.contracts,
        ));
        reported.extend(constant_capability_errors(
            &check.module,
            &check.interface,
            &checked.callable,
            &mut constant_status,
        ));
        // A module whose own check failed has its errors reported already.
        if let Some(top_level) = &checked.top_level
            && checked.errors.is_empty()
        {
            let obstacle = obstacle(&check.statements, top_level, |node| {
                blame.span(node, Some(&tree))
            });
            if contracts_of == Some(check.file) {
                *run_because = obstacle.as_ref().map(|o| o.phrase.clone());
            }
            shareability.insert(
                check.file,
                Shareability {
                    module: check.module.clone(),
                    obstacle,
                },
            );
        }
        if contracts_of == Some(check.file) {
            // A contract printed for a reader names no A-normalization temp: a public member
            // bound after one reads it in its type, and the temp is machinery no program
            // mentions.
            let temps = anf::temp_respelling(&tree, crate::ccl::Ids::Fresh);
            contracts.extend(checked.contracts.into_iter().map(|(name, Contract(ty))| {
                (SmolStr::from(name.base()), Contract(temps.apply_type(&ty)))
            }));
        }
        let own_spans: Vec<Span> = checked
            .errors
            .iter()
            .map(|error| blame.span(error.node_id, Some(before)))
            .filter(|span| span.file == check.file)
            .collect();
        for sites in check.instantiations.statements.values() {
            for (statement, _) in sites {
                if own_spans.iter().any(|at| {
                    at.file == statement.file
                        && statement.start <= at.start
                        && at.end <= statement.end
                }) {
                    rejected_runs.insert(*statement);
                }
            }
        }
        let rejected = rejected_homes(&check.instantiations, &rejected_runs);
        let errors = checked.errors.into_iter().filter(|error| {
            home_of(before, error.node_id, &check.instantiations)
                .is_none_or(|home| !rejected.contains(&home))
                || blame.span(error.node_id, Some(before)).file == check.file
        });
        let mut errors: Vec<_> = errors.collect();
        // The respelling is composed only for errors to respell: it holds a copy of the term
        // each temp and read names, and composing it walks every one of them.
        if !errors.is_empty() {
            // The run closed what its errors hold, so the respelling reads no variable of it.
            let solver = &mut Closed::default();
            // As in `run_passes`: an A-normalization temp reads as the term it names.
            let reads = crate::ccl::subst::Subst::then(
                solver,
                &mut_read::read_respelling(&tree, crate::ccl::Ids::Fresh),
                &reads_named,
            );
            let respelling = crate::ccl::subst::Subst::then(
                solver,
                &anf::temp_respelling(&tree, crate::ccl::Ids::Fresh),
                &reads,
            );
            for located in &mut errors {
                located.respell(solver, &respelling);
            }
        }
        let errors = blame.infer(errors, before);
        for mut error in errors {
            let CompileError::Infer {
                error: infer_error,
                span,
                related,
            } = &mut error
            else {
                unreachable!("`Blame::infer` makes inference errors");
            };
            let key = error_key(*span, infer_error);
            if span.file == check.file {
                own.entry(check.file).or_default().push(key.clone());
            } else if own
                .get(&span.file)
                .is_some_and(|errors| errors.contains(&key))
            {
                continue;
            } else if let Some(statement) = check.reached_by.get(&span.file) {
                related.push((*statement, "brought in here".to_string()));
            }
            if !seen.contains(&key) {
                seen.push(key);
                reported.push(error);
            }
        }
    }
    reported.extend(import_and_run_errors(&statements, &shareability));
    CheckedModules {
        errors: reported,
        recovered,
        rejected_runs,
        constant_status,
    }
}

/// For each public function and constant of a module, keyed by the module and the member, a
/// function its term calls that requires or causes something, named as a reader writes it,
/// with what it requires and causes.
type ConstantStatus = HashMap<(ModulePath, SmolStr), Option<(String, String)>>;

/// The module's own functions that a constant in `interface` calls.
fn own_const_calls(interface: &crate::ccl::lower::modules::Interface) -> HashSet<SmolStr> {
    use crate::ccl::lower::constants::ConstCall;
    interface
        .required_constants
        .iter()
        .flat_map(|required| &required.calls)
        .chain(interface.constant_calls.values().flatten())
        .filter_map(|call| match call {
            ConstCall::Own(name) => Some(name.clone()),
            ConstCall::Member(..) => None,
        })
        .collect()
}

/// One error per read in `module`, declaring `interface`, that requires a constant and calls a
/// function that requires or causes something, which inference has stated in `found`
/// (`docs/chl-spec.md`, "9.19 Constants"). Records in `status` what the module's public
/// functions and constants call, for the modules that read them.
fn constant_capability_errors<'a>(
    module: &ModulePath,
    interface: &crate::ccl::lower::modules::Interface,
    found: impl IntoIterator<Item = (&'a Name, &'a crate::ccl::capabilities::Capabilities)>,
    status: &mut ConstantStatus,
) -> Vec<CompileError> {
    use crate::ccl::infer::solver::Closed;
    use crate::ccl::lower::constants::ConstCall;
    let mut closed = Closed::default();
    let own: HashMap<SmolStr, String> = found
        .into_iter()
        .filter(|(name, _)| name.home().is_none())
        .filter_map(|(name, clause)| {
            if !clause.has_stated_items(&mut closed) {
                return None;
            }
            let stated = crate::ccl::capabilities::clauses(&mut closed, Vec::new(), clause);
            Some((SmolStr::from(name.base()), stated.trim().to_owned()))
        })
        .collect();
    let offending = |call: &ConstCall, status: &ConstantStatus| {
        match call {
        ConstCall::Own(name) => own.get(name).map(|stated| (name.to_string(), stated.clone())),
        ConstCall::Member(member_of, member) => status
            .get(&(member_of.clone(), member.clone()))
            .unwrap_or_else(|| {
                panic!(
                    "module `{member_of}`'s check precedes the check of `{module}`, which reads                      its member `{member}` in a constant"
                )
            })
            .clone(),
    }
    };
    for name in interface.computable_functions() {
        let stated = own
            .get(name)
            .map(|stated| (name.to_string(), stated.clone()));
        status.insert((module.clone(), name.clone()), stated);
    }
    for (name, calls) in &interface.constant_calls {
        let stated = calls.iter().find_map(|call| offending(call, status));
        status.insert((module.clone(), name.clone()), stated);
    }
    interface
        .required_constants
        .iter()
        .filter_map(|required| {
            let (function, stated) = required
                .calls
                .iter()
                .find_map(|call| offending(call, status))?;
            Some(CompileError::Lower(LoweringError::unsupported(
                required.at,
                format!(
                    "this must be a constant, and `{function}`, which it calls, {stated}: a \
                     function called in a constant requires and causes nothing"
                ),
            )))
        })
        .collect()
}

/// One error per public member of `module`, declaring `interface`, whose contract, among those its check
/// `found`, requires a trait the module keeps private: a public member's contract names only
/// public traits, whether its `requires` clause is stated or inferred (`docs/chl-spec.md`,
/// "Traits and instances across modules \[Decided\]").
fn private_traits_in_contracts(
    module: &ModulePath,
    interface: &crate::ccl::lower::modules::Interface,
    found: &HashMap<Name, Contract>,
) -> Vec<CompileError> {
    let mut errors = Vec::new();
    let mut found: Vec<(&Name, &Contract)> = found.iter().collect();
    found.sort_by_key(|(name, _)| name.base());
    for (name, contract) in found {
        let base = name.base();
        let declared = match interface.public_declaration(base) {
            Some(declared) if name.home().is_none() => declared,
            _ => continue,
        };
        let Contract(Type::Poly(scheme)) = contract else {
            continue;
        };
        for requirement in &scheme.requires {
            let trait_ = &requirement.trait_;
            if trait_.module == module.segments() && interface.is_private_trait(trait_.name()) {
                errors.push(CompileError::Lower(
                    LoweringError::unsupported(
                        declared,
                        format!(
                            "`{base}` is public, and its contract requires `{trait_}`, which is \
                             private to module `{module}`; a public member's contract names \
                             only public traits, so declare `pub trait {trait_}`"
                        ),
                    )
                    .with_related(interface.trait_declared(trait_.name()), "declared here"),
                ));
            }
        }
    }
    errors
}

/// What decides whether a checked module is imported or run (`docs/chl-spec.md`, "Shareable
/// modules").
struct Shareability {
    module: ModulePath,
    /// What makes its top level unshareable, or `None` when it is shareable.
    obstacle: Option<Obstacle>,
}

/// What makes a module's top level unshareable: a phrase, and the statement it comes from.
struct Obstacle {
    phrase: String,
    site: Span,
}

/// What makes a checked module's top level unshareable: a module one of its `statements`
/// runs, or a capability its top level holds (`top_level`), at the span its node traces to
/// (`span`). `None` when it is shareable.
fn obstacle(
    statements: &[crate::ccl::lower::modules::ModuleStatement],
    top_level: &[crate::ccl::capabilities::LocatedCapability],
    span: impl Fn(NodeId) -> Span,
) -> Option<Obstacle> {
    if let Some(run) = statements.iter().find(|s| s.runs) {
        return Some(Obstacle {
            phrase: "it runs another module".to_string(),
            site: run.span,
        });
    }
    // Requirements first, as a clause lists them.
    let capability = top_level
        .iter()
        .find(|l| matches!(l.item, crate::ccl::capabilities::Capability::Requires(_)))
        .or_else(|| top_level.iter().next())?;
    let phrase = match &capability.item {
        crate::ccl::capabilities::Capability::Requires(r) => {
            format!("its top level requires `{r}`")
        }
        crate::ccl::capabilities::Capability::Causes(e) => format!("its top level causes `{e}`"),
        crate::ccl::capabilities::Capability::Every(every) => format!(
            "its top level {} `{}`",
            if every.of_causes {
                "causes"
            } else {
                "requires"
            },
            capability.item
        ),
        crate::ccl::capabilities::Capability::Param(p) => {
            unreachable!("a top level declares no clause parameter, so it holds no `{p:?}`")
        }
    };
    let at = capability
        .at
        .unwrap_or_else(|| panic!("`{phrase}`: a top-level capability enters at a statement"));
    Some(Obstacle {
        phrase,
        site: span(at),
    })
}

/// An error at each `import` of a module that is not shareable, and at each `run` of one
/// that is (`docs/chl-spec.md`, "Shareable modules").
fn import_and_run_errors(
    statements: &[crate::ccl::lower::modules::ModuleStatement],
    shareability: &HashMap<FileId, Shareability>,
) -> Vec<CompileError> {
    statements
        .iter()
        .filter_map(|statement| {
            // A module whose own check failed has its errors reported already.
            let target = shareability.get(&statement.target)?;
            if !statement.importable_arguments {
                return None;
            }
            let module = &target.module;
            match (statement.runs, &target.obstacle) {
                (true, None) => Some(LoweringError::unsupported(
                    statement.span,
                    format!(
                        "module `{module}` is shareable, since its top level requires and causes \
                         nothing, so running it is an error: import it instead"
                    ),
                )),
                (false, Some(obstacle)) => Some(
                    LoweringError::unsupported(
                        statement.span,
                        format!(
                            "module `{module}` is run, since {}, so importing it is an error: \
                             run it instead",
                            obstacle.phrase
                        ),
                    )
                    .with_related(obstacle.site, "this makes it a run"),
                ),
                (true, Some(_)) | (false, None) => None,
            }
            .map(CompileError::Lower)
        })
        .collect()
}

/// What makes two errors one error: its span, and the error as every copy of the code
/// that raised it raises it ([`normalized`]). Two checks each hold their own copy of a
/// module, and two runs of one module each hold their own copy of its code, so one error
/// raised in each copy names the module's members through each copy's home (`lo` in the
/// module's own check, `b::lo` where a run `b` of it is checked), by each copy's uids, and
/// with each copy's inference variables (`?205`, `?212`).
fn error_key(span: Span, error: &InferError) -> (Span, InferError) {
    (span, normalized(error))
}

/// `error` with each inference variable in its types replaced by a [`Type::SharedHole`]
/// numbered by first appearance, and each name its refinement predicates read written as
/// its module spells it, without a home or a uid: the parts each copy of one module's code
/// gives its own. What is left compares structurally.
fn normalized(error: &InferError) -> InferError {
    use crate::ccl::ccl_utils::{PredMemo, walk_refined_predicates_mut};
    use crate::ccl::infer_var::InferVarId;
    use crate::ccl::scope::{ScopedItemMut, for_each_scoped_item_mut};
    use std::cell::RefCell;
    fn rename(expr: &mut Expr) {
        for_each_scoped_item_mut(expr, &mut |item| match item {
            ScopedItemMut::VarRef(name)
            | ScopedItemMut::PlaceRef(crate::ccl::place::Place { root: name, .. }) => {
                if let Name::Unique { base, .. } = name {
                    *name = Name::raw(base.clone());
                }
            }
            ScopedItemMut::Child(child) => rename(child),
            ScopedItemMut::KeyRef(_) | ScopedItemMut::Scope(_) => {}
        });
    }
    fn number(ty: &mut Type, vars: &RefCell<Vec<InferVarId>>) {
        if let Type::Undetermined(id) = *ty {
            let mut vars = vars.borrow_mut();
            let k = match vars.iter().position(|seen| *seen == id) {
                Some(k) => k,
                None => {
                    vars.push(id);
                    vars.len() - 1
                }
            };
            *ty = Type::SharedHole(u32::try_from(k).expect("fewer than 2^32 variables"));
            return;
        }
        ty.walk_children_mut(|child| number(child, vars));
    }
    let vars = RefCell::new(Vec::new());
    let mut error = error.clone();
    error.map_types(&mut |ty| {
        let mut ty = ty.clone();
        number(&mut ty, &vars);
        walk_refined_predicates_mut(&mut ty, &PredMemo::new(), &(), &mut |predicate, _| {
            rename(predicate);
            true
        });
        ty
    });
    error
}

/// Note the type `tree`, the inferred check tree of `module`, gives each of
/// `parameters`, the module's value parameters annotated with `_`, at the `let` of
/// `Abstract` that binds it. A type
/// its uses leave open, or that reads a refinement or a type parameter, is not
/// noted: an argument for such a parameter is checked through the module's
/// uses, as a use of a coupled member is (`docs/modules.md`, "Checking a module
/// on its own").
fn note_parameter_types(
    tree: &Expr,
    module: &ModulePath,
    parameters: &[SmolStr],
    inferred: &mut HashMap<(ModulePath, SmolStr), Type>,
) {
    fn walk(
        expr: &Expr,
        module: &ModulePath,
        parameters: &[SmolStr],
        inferred: &mut HashMap<(ModulePath, SmolStr), Type>,
    ) {
        if let TypedExprNode::Let {
            binding,
            bound_expr,
            ..
        } = &expr.node
            && matches!(bound_expr.node, TypedExprNode::Abstract)
            && binding.name.home().is_none()
            && let Some(parameter) = parameters
                .iter()
                .find(|p| p.as_str() == binding.name.base())
            && !binding.ty.holds_an_unresolved_position()
            && !binding.ty.holds_type(&|ty| matches!(ty, Type::Param(_)))
        {
            inferred.insert((module.clone(), parameter.clone()), binding.ty.clone());
        }
        expr.walk_children(|child| walk(child, module, parameters, inferred));
    }
    walk(tree, module, parameters, inferred);
}

/// Annotate the `let` of each of `arguments` in `tree` with the type its
/// parameter's own module's check inferred, from `inferred`, so a mismatch is
/// the argument's error.
fn annotate_arguments(
    tree: &mut Expr,
    arguments: &[InferredArgument],
    inferred: &HashMap<(ModulePath, SmolStr), Type>,
) {
    if arguments.is_empty() {
        return;
    }
    if let TypedExprNode::Let { binding, .. } = &mut tree.node
        && let Some(argument) = arguments.iter().find(|argument| {
            binding.name.base() == argument.binder && binding.name.home() == argument.home.as_ref()
        })
        && let Some(ty) = inferred.get(&(argument.module.clone(), argument.parameter.clone()))
    {
        binding.user_annotation = Some(Annotation::new(ty.clone(), Occurrence::mint()));
    }
    tree.walk_children_mut(|child| annotate_arguments(child, arguments, inferred));
}

/// A failed standalone check, including any export contracts it established.
#[derive(Debug)]
pub struct CheckErrors {
    pub interface: Option<String>,
    pub errors: Vec<CompileError>,
}

/// Check `program`'s root file on its own, as `cambra check` does
/// (`docs/chl-spec.md`, "9.14 Checking a module on its own"): as a module with
/// its parameters abstract, after each module it imports and runs. Return its
/// interface as [`Interface::written`](crate::ccl::lower::modules::Interface::written)
/// writes it, or its established contracts alongside every error found.
pub fn check_program(
    ctx: &mut GlobalContext,
    program: &LoadedProgram,
) -> Result<String, CheckErrors> {
    let mut errors: Vec<CompileError> = program.compile_errors();
    if program.root().is_none() {
        return Err(CheckErrors {
            interface: None,
            errors,
        });
    }
    let lowering_session = LoweringSession::install();
    let lowered = lower_for_check(program, ctx.lowering_ctx());
    let contained = lowered.iter().all(LoweringError::has_stand_in);
    // Parse holes and unavailable members are reported by their earlier errors.
    errors.extend(
        lowered
            .into_iter()
            .filter(|e| !e.reported_elsewhere())
            .map(CompileError::Lower),
    );
    let checks = std::mem::take(&mut ctx.lowering_ctx().module_checks);
    // As in `run_frontend`: each module is checked past parse, load and lowering errors when
    // a placeholder stands for every lowering error; what the checks report is added to theirs.
    if !can_infer_after_lowering(&errors, contained) {
        return Err(CheckErrors {
            interface: None,
            errors,
        });
    }
    let mut output_ids = HashSet::new();
    for check in &checks {
        assert_unique_node_ids(&check.tree, "post-lowering module check");
        output_ids.extend(collect_tree_ids(&check.tree));
    }
    let projection = {
        let (projection, leaks) = fold_lowering(&lowering_session.into_log(), &output_ids);
        gate_leaks(&leaks, "lowering");
        projection
    };
    ctx.inference_ctx().marks = crate::ccl::lower::marked_nodes(&projection);
    for (_name, source) in ctx.lowering_ctx().take_sources() {
        let name = source
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .get_id()
            .to_string();
        let output_type = source.output_type();
        ctx.inference_ctx().register_source_type(&name, output_type);
    }
    // The instances the program declares are each module's check's to read, as they are
    // the linked program's inference's.
    ctx.inference_ctx().instances = Rc::new(ctx.lowering_ctx().take_instances());
    let root = program.sources().root();
    let interface = checks
        .iter()
        .find(|check| check.file == root)
        .map(|check| Rc::clone(&check.interface));
    let blame = Blame::new(&projection, program.sources());
    let mut contracts = HashMap::new();
    let mut run_because = None;
    errors.extend(
        check_modules(
            ctx,
            checks,
            &blame,
            Some(root),
            &mut contracts,
            &mut run_because,
        )
        .errors,
    );
    let errors = merged_copies(errors);
    let interface = interface.expect("a program that checks has its root's file checked");
    if errors.is_empty() {
        Ok(interface.written(&contracts, run_because.as_deref()))
    } else {
        Err(CheckErrors {
            interface: Some(interface.written_established(&contracts)),
            errors,
        })
    }
}

/// The phase sequence, from the α-uniquified tree to `stop`'s output.
///
/// Split out of [`run_frontend`] only so each phase boundary can `return` the
/// tree; the two are one pipeline. Every phase ends with one
/// [`at_phase_output`] call, which is both where a pane is taken and where a
/// stop happens. With `holds_stand_ins`, the tree holds statements the parser or lowering
/// failed in, and the sequence stops once inference has run, before any check of its
/// result.
#[allow(clippy::too_many_arguments)]
fn run_passes(
    ctx: &mut GlobalContext,
    mut expr: Expr,
    checks: Vec<ModuleCheck>,
    stop: Phase,
    capture: &[Phase],
    record: bool,
    mut blame: Blame<'_>,
    panes: &mut BTreeMap<Phase, Expr>,
    holds_stand_ins: bool,
) -> Result<Expr, Vec<CompileError>> {
    // Phase recording for the rows the pane-pair folds read. One scope per
    // phase, opened and closed in place: a phase scope is per-thread and
    // non-reentrant, so the scopes are sequential, never nested.
    let capture_provenance = record && provenance_capture_enabled();
    // What the checks between phases read a nominal type's comparisons from.
    let instances = Rc::clone(&ctx.inference_ctx().instances);

    if at_phase_output(Phase::Uniquify, &expr, stop, capture, panes) {
        return Ok(expr);
    }

    // A-normalize before inference so every downstream pass, inference
    // included, sees only atomic terms in operand position — and so every
    // mutable-variable read is named where it is performed, which is what keeps
    // a hoist from overtaking it. `recorded` is needed here (unlike `Uniquify`,
    // which mints nothing) because this pass mints the `Let`/`Var` nodes it
    // introduces.
    //
    // Under a `DerivationSession` in every compile, as comprehension lowering below is: a temp's
    // read stands where its definition did and is minted under it, and an error inference raises
    // at a generator reading one resolves through it to the source the program wrote.
    let derivation = DerivationSession::install();
    expr = recorded(capture_provenance, Phase::Anf, || anf::run(expr));
    blame.derive(&derivation.into_log(), Phase::Anf);
    debug!("A-normalized:\n{}", symbolic(&expr));
    if at_phase_output(Phase::Anf, &expr, stop, capture, panes) {
        return Ok(expr);
    }

    // Name each block's mutable-variable reads, so no operand's refinement
    // mentions a mutable variable (`src/ccl/mut_read.rs`). Runs on the
    // A-normalized tree — where every read that pass could move already sits at
    // a binding this one seals — and before inference, which is what refines an
    // operand by the term that computed it. `recorded` because the pass mints
    // the `Let`/`Var` nodes it introduces for the one position left, a
    // value-position `match`'s scrutinee.
    expr = recorded(capture_provenance, Phase::MutRead, || mut_read::run(expr));
    debug!("Mutable reads named:\n{}", symbolic(&expr));
    if at_phase_output(Phase::MutRead, &expr, stop, capture, panes) {
        return Ok(expr);
    }

    // Lower each comprehension into the `cast`/`λ`/`▷` encoding, now that the
    // tree is A-normalized and every mutable-variable read is named — so the
    // generator source a loop-join copies into its predicate is the term both
    // of those passes left behind, and the two copies are equal by
    // construction (`crate::ccl::comprehension`). `recorded` because the pass
    // mints the whole encoding.
    //
    // Under a `DerivationSession` in every compile, capture or not: the
    // encoding's lambdas, casts and applications are what inference raises a
    // comprehension's errors at, and no lowering-projection node encloses them
    // more tightly than the whole comprehension.
    let derivation = DerivationSession::install();
    expr = recorded(capture_provenance, Phase::Comprehension, || {
        comprehension::run(expr, ctx.lowering_ctx().shared_holes())
    });
    blame.derive(&derivation.into_log(), Phase::Comprehension);
    debug!("Comprehensions lowered:\n{}", symbolic(&expr));
    if at_phase_output(Phase::Comprehension, &expr, stop, capture, panes) {
        return Ok(expr);
    }

    // Bind each lambda's result under a barrier-variable annotation where the body
    // binds an opaque variable (`crate::ccl::opaque_output`). After
    // comprehension lowering, so the encoding's lambdas are covered. `recorded`
    // because the pass mints the `Let`/`Var` pair per lambda it rewrites.
    expr = recorded(capture_provenance, Phase::OpaqueOutput, || {
        opaque_output::run(expr)
    });
    debug!("Opaque outputs bound:\n{}", symbolic(&expr));
    if at_phase_output(Phase::OpaqueOutput, &expr, stop, capture, panes) {
        return Ok(expr);
    }

    // Mutable variable every source (pre-registered + discovered during lowering) with
    // inference and operator-conversion now that the full source set is known.
    for (_name, source) in ctx.lowering_ctx().take_sources() {
        let name = source
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .get_id()
            .to_string();
        let output_type = source.output_type();
        // The source's data-function type is constructed inside
        // `register_source_type` from the element type — the `Data` kind is
        // intrinsic, not stamped here.
        ctx.inference_ctx().register_source_type(&name, output_type);
        ctx.conversion_ctx().register_source(name, source.runtime());
    }

    debug!("Lowered:\n{}", symbolic(&expr));

    // Module checks report intrinsic failures and omit their statements from subsequent
    // checks and linking's inference. Callers still meet surviving bodies and declared
    // signatures (`docs/modules.md`, "Checking a module on its own").
    let checked = check_modules(ctx, checks, &blame, None, &mut HashMap::new(), &mut None);
    recover_checked_statements(&mut expr, &checked.recovered, &blame);
    if let Some(runs) = blame.runs {
        recover_rejected_runs(&mut expr, runs, &checked.rejected_runs);
    }
    let check_errors = checked.errors;
    let mut constant_status = checked.constant_status;

    // Inference runs on the user-shaped tree — before channelize — so type
    // errors are reported against the program the user wrote, not the
    // channelized rewrite.
    // Monomorphization runs inside `infer` and is the only thing there that
    // mints or clones nodes, so this session *is* the pre-inference →
    // post-inference pane bridge.
    // Once inference has settled each `unbox`'s argument, one over a plain collection is that
    // collection, and `drop_plain_unboxes` drops it. Its predicate rebuilds are this session's
    // copies.
    // The reads named before inference, for an error inference raises in a definition it then
    // drops, whose bindings the tree it leaves no longer holds.
    let reads_named = mut_read::read_respelling(&expr, crate::ccl::Ids::Fresh);
    // The root's public members head the linked program's spine with no home.
    let root_public = match &ctx.lowering_ctx().root_interface {
        Some(interface) => expr
            .chain_binders()
            .into_iter()
            .filter(|b| {
                b.name.home().is_none()
                    && (interface.is_public(b.name.base())
                        || interface.is_public_function(b.name.base()))
            })
            .map(|b| b.name.clone())
            .collect(),
        None => HashSet::new(),
    };
    ctx.inference_ctx().root_public = root_public;
    // The root's own functions a constant calls, whose contracts say whether they require and
    // cause nothing.
    ctx.inference_ctx().root_reported = match &ctx.lowering_ctx().root_interface {
        Some(interface) => {
            let called = own_const_calls(interface);
            expr.chain_binders()
                .into_iter()
                .filter(|b| b.name.home().is_none() && called.contains(b.name.base()))
                .map(|b| b.name.clone())
                .collect()
        }
        None => HashSet::new(),
    };
    let infer_outcome = recorded(capture_provenance, Phase::Infer, || {
        let out = infer(&mut expr, ctx.inference_ctx());
        if out.is_ok() {
            drop_plain_unboxes(&mut expr);
        }
        out
    });
    // On failure, resolve each error's blame node to a source span here, against
    // the tree inference left: a node minted by monomorphization resolves through
    // the node it was cloned from, or failing that the nodes enclosing it.
    if let Err(errors) = infer_outcome {
        // A refinement in a message names the binder a mutable variable's read
        // was given rather than the variable, and an A-normalization temp rather
        // than the term it names: machinery no program mentions. Respell both
        // here, where the tree still carries the bindings (`mut_read::unbind`
        // erases them below) and nothing types the error's types again.
        // The run closed what its errors hold, so the respelling reads no variable of it.
        let solver = &mut Closed::default();
        let temps = anf::temp_respelling(&expr, crate::ccl::Ids::Fresh);
        let reads = crate::ccl::subst::Subst::then(
            solver,
            &mut_read::read_respelling(&expr, crate::ccl::Ids::Fresh),
            &reads_named,
        );
        let respelling = crate::ccl::subst::Subst::then(solver, &temps, &reads);
        let errors = errors
            .into_iter()
            .map(|mut located| {
                located.respell(solver, &respelling);
                located
            })
            .collect();
        let mut all = check_errors;
        all.extend(blame.infer(errors, &expr));
        return Err(all);
    }
    if !check_errors.is_empty() {
        return Err(check_errors);
    }
    // The root's reads that require a constant, checked as a module's are in its check, against
    // the settled clauses of the root's own functions they call.
    if let Some(interface) = ctx.lowering_ctx().root_interface.clone() {
        let reported = std::mem::take(&mut ctx.inference_ctx().root_reported);
        let mut found = std::mem::take(&mut ctx.inference_ctx().root_callable);
        for binding in expr.chain_binders() {
            if reported.contains(&binding.name) {
                found
                    .entry(binding.name.clone())
                    .or_insert_with(|| crate::ccl::infer::callable_capabilities(&binding.ty));
            }
        }
        let errors = constant_capability_errors(
            &interface.module,
            &interface,
            found
                .iter()
                .filter_map(|(name, clause)| Some((name, clause.as_ref()?))),
            &mut constant_status,
        );
        if !errors.is_empty() {
            return Err(errors);
        }
    }
    // The checks below read a tree that typed, which a statement the parser or lowering
    // failed in is not.
    if holds_stand_ins {
        return Ok(expr);
    }
    // Inference mints predicates (`lit_singleton`) and clones a definition per
    // instantiation (`specialize_use`), so its output is checked before the pane
    // below is taken off it.
    // The feeds a sink binds, whose contributions the checks after each phase expect to cause
    // `AffectWorld`.
    #[cfg(debug_assertions)]
    let sink_feeds = crate::ccl::lower::sink_feeds(&expr, &ctx.inference_ctx().marks);
    #[cfg(debug_assertions)]
    crate::ccl::capabilities::assert_monotone(&expr, &sink_feeds, "inference");
    settle(
        &expr,
        "post-inference",
        Check::PreChannelizeReportingAmbiguity(&blame),
        CheckMode::Full,
        &instances,
    )?;

    // An expression statement that causes nothing, reported once the checks that diagnose
    // a statement more precisely have run (`docs/chl-spec.md`, "4.9 Expression statement").
    let inert = std::mem::take(&mut ctx.inference_ctx().inert);
    if !inert.is_empty() {
        return Err(blame.infer(inert, &expr));
    }

    // Give each named read its position back, now that inference has run and no
    // refinement needs a binder to mention (`crate::ccl::mut_read::unbind`).
    // Before the pane below, so one phase sits on one side of it; before
    // `inline`, which moves uses and would make the substitution unsound; and
    // after the discipline checks, which read the tree the user wrote.
    expr = recorded(capture_provenance, Phase::MutRead, || {
        mut_read::unbind(expr)
    });

    // Inline UDFs *before* channelize: a defer-mediating UDF (`λ out → out << e`)
    // or a cross-function writer is beta-reduced to its call site before
    // channelize routes feeds and before the unified letrec phase folds writers,
    // both of which need their targets lexically present. Inlining runs on the
    // still-defer-bearing tree (Defer/Feed nodes and `Feed` types present) via
    // the defer-aware `Subst` engine (which renames a fed-to place on
    // beta-reduction) and preserves defer-returning generators, so the
    // post-inline wall is the relaxed `check_pre_channelize`, not
    // strict `typecheck`.
    // Retain the post-inference IR for the inspector before `inline` consumes
    // `expr`. This is the source-shaped, fully-typed anchor (lambdas intact, not
    // yet point-free; inline/transact/letrec/channelize/lambda_elim/planning have
    // not run). `ast` (`join_planned`) is the *wrong* tree for a source
    // view — `lambda_elim`/`planning` re-mint ids and produce execution shape.
    // See `CompiledProgram::post_inference_ir`.
    // A pane snapshot; see `pre_inference_ir`.
    if at_phase_output(Phase::Infer, &expr, stop, capture, panes) {
        return Ok(expr);
    }

    // The full named audit measures expression-tree provenance from inference through planning.
    // Operator conversion records operator identities but belongs to a separate gated pane pair,
    // not this expression-tree audit.
    let audit = ProvenanceAudit::start("full", "post-inference..join-planned", &expr);
    // The letrec audit covers inlining, transaction lowering, and induction lowering.
    let audit_letrec = ProvenanceAudit::start("letrec", "post-inference..post-letrec", &expr);

    // Exception elimination runs with inlining: after it, every `raise` stands in the tree
    // it escapes through (`crate::ccl::exceptions`).
    // A shape inlining and elimination do not compile yet is refused at the node a program
    // wrote.
    enum Refused {
        Internal(&'static str, String),
        Unsupported(Located<String>),
    }
    expr = recorded(capture_provenance, Phase::Inline, || {
        let expr = inline::inline_compute_lambdas(expr);
        inline::check_parameter_lists_eliminated(&expr).map_err(Refused::Unsupported)?;
        crate::ccl::observe_world::check_filters(&expr)
            .map_err(|m| Refused::Internal("observeWorld", m))?;
        crate::ccl::exceptions::eliminate(expr).map_err(Refused::Unsupported)
    })
    .map_err(|refused| match refused {
        Refused::Internal(stage, message) => vec![CompileError::Internal { stage, message }],
        Refused::Unsupported(at) => blame.unsupported(at, None),
    })?;
    settle(
        &expr,
        "post-inline",
        Check::PreChannelizeReportingAmbiguity(&blame),
        CheckMode::Full,
        &instances,
    )?;
    #[cfg(debug_assertions)]
    crate::ccl::capabilities::assert_monotone(&expr, &sink_feeds, "inline");
    if at_phase_output(Phase::Inline, &expr, stop, capture, panes) {
        return Ok(expr);
    }
    inline::check_calls_resolved(&expr).map_err(|e| blame.unsupported(e, Some(&expr)))?;
    channelize::check_definition_scopes(&expr)
        .map_err(|error| blame.channelize(error, ctx.lowering_ctx()))?;

    // Transactional slice of the unified phase: rewrite every `with begin():`
    // writer of a root cell into a `get_prev_txn`-guarded `LetRec`
    // (histories + commit records over the commit domain), which
    // `planning::plan_loops` destructures into the `Transact{…, Txn}` node
    // op-conversion compiles to the commit engine — unifying the transaction and
    // induction paths on one `LetRec` + recognition representation. Runs *before*
    // `mut_elim` so the induction phase never sees a transaction loop. See
    // src/ccl/design/mutability.md.
    //
    // A root cell is a declaration whose storage is `Cell`; its identity is its α-unique
    // binder `Name`. Both are read off the *inlined, typed* tree — so a
    // cross-function writer's mutable variables (its `transfer(a, b)` writes already
    // beta-reduced to name `a`/`b`) are seen, and an unrelated local merely spelled
    // like a mutable variable is not (its binder is a distinct `Name`). This replaces the
    // lowering-time base-name registry.
    let root_cells = crate::ccl::place::root_cells(&expr);
    // Before the user-facing checks: after exception elimination, a write following a
    // statement that may raise sits under the arm where it did not, which
    // `check_no_guarded_induction_write_in_txn` would report as a branch the user wrote.
    transact_phase::refuse_uncompiled_aborting_blocks(&expr, &root_cells)
        .and_then(|()| transact_phase::refuse_conditional_sites(&expr, &root_cells))
        .map_err(|e| blame.unsupported(e, Some(&expr)))?;
    // A transactional writer reaching a `with begin():` block via a function call
    // is a nested transaction — the callee's inlined `For` would otherwise be
    // silently absorbed into the outer transaction's read-your-writes env, dropping its
    // commit. Reject it before the phase strips the sites.
    check_transact_rejections(&expr, &root_cells, &blame)?;
    transact_phase::refuse_valued_blocks_under_lambdas(&expr)
        .map_err(|e| blame.unsupported(e, Some(&expr)))?;
    transact_phase::refuse_valued_blocks_reading_their_loop(&expr, &root_cells)
        .map_err(|e| blame.unsupported(e, Some(&expr)))?;
    mut_elim::check_iteration_channel_feeds(&expr)
        .map_err(|e| blame.unsupported(e, Some(&expr)))?;

    // The rewrites the transactional slice runs before its own (peeling an inlined helper's
    // output binding, binding sum loop sources, splitting product cells) mint expression nodes, so
    // all of them sit inside the phase's recording: outside it their nodes reach the audit span
    // opened above as `Leak::Unrecorded`, and the span's floor stops being reachable.
    expr = recorded(capture_provenance, Phase::Transact, || {
        let expr = mut_elim::peel_induction_outputs(expr);
        let expr = mut_elim::bind_sum_loop_sources(expr);
        let (mut expr, storage_keys) = transact_phase::split_product_cells(expr, &root_cells);
        // A mutable variable's seed and writes enter the value type its binder declares — a
        // concrete collection reaches an abstract one only through an introduction.
        mut_elim::prepare_mutable_writes(&mut expr, &storage_keys);
        transact_phase::run(expr, &storage_keys)
    })
    .map_err(|error| blame.unsupported(error, None))?;
    settle(
        &expr,
        "post-transact",
        Check::PreChannelize,
        CheckMode::Full,
        &instances,
    )?;
    #[cfg(debug_assertions)]
    crate::ccl::capabilities::assert_monotone(&expr, &sink_feeds, "transact");
    if at_phase_output(Phase::Transact, &expr, stop, capture, panes) {
        return Ok(expr);
    }

    // The unified letrec phase: direct-mirror mutation loops (`For` /
    // `MutWrite`) become causal `LetRec` groups — mutable histories over
    // the induction domain, per src/ccl/design/mutability.md. Runs after
    // inlining (so cross-function writers land at their call sites) and
    // *before* channelize, so a per-iteration feed inside a loop is
    // hoisted to an ordinary feed of the loop's history for channelize to route.
    // The tree still carries Defer/Feed here, so the check is the relaxed
    // pre-channelize one.
    // The mutelim audit isolates induction lowering between its input and output trees.
    let audit_mutelim = ProvenanceAudit::start("mutelim", "post-transact..post-letrec", &expr);
    let phase_out = recorded(capture_provenance, Phase::Letrec, || mut_elim::run(expr));
    audit_mutelim.finish(&phase_out);
    settle(
        &phase_out,
        "post-letrec",
        Check::PreChannelize,
        CheckMode::Full,
        &instances,
    )?;
    audit_letrec.finish(&phase_out);
    #[cfg(debug_assertions)]
    crate::ccl::capabilities::assert_monotone(&phase_out, &sink_feeds, "letrec");
    if at_phase_output(Phase::Letrec, &phase_out, stop, capture, panes) {
        return Ok(phase_out);
    }

    // No phase below reads a refinement other than a data function domain's.
    let phase_out = recorded(capture_provenance, Phase::EraseRefinements, || {
        erase_refinements::run(phase_out)
    });
    // Every check from here on, planning's checks of the terms it builds included, is
    // `CheckMode::RefinementBlind`: the phase erased every refinement outside a data function
    // domain, including the ones a node's typing rule derives.
    settle(
        &phase_out,
        "post-erase-refinements",
        Check::PreChannelize,
        CheckMode::RefinementBlind,
        &instances,
    )?;
    if at_phase_output(Phase::EraseRefinements, &phase_out, stop, capture, panes) {
        return Ok(phase_out);
    }

    // Feed channelization — the feed-routing step of the unified phase, run on
    // the phase-emitted `LetRec` tree (recognition happens *after*
    // `lambda_elim`, below). Every `let d = Defer in body` is rewritten to
    // `let d = <channel> in body`, where `<channel>` is the `++`-union of the
    // defer's `<<` / `<<=` contributions; a channel assembled from a group's
    // taps binds inside the letrec body, below the binders it captures.
    // After this, no Defer/Feed/Define nodes — and no `Feed`/`ChanDom` types —
    // remain: channelization is type-preserving by construction and closes
    // channel domains by substitution; the strict `typecheck` below is the
    // release-visible enforcement.
    let required = ctx.lowering_ctx().required_definitions().clone();
    let channelized = recorded(capture_provenance, Phase::Channelize, || {
        channelize::run_requiring(phase_out, &required)
    })
    .map_err(|error| blame.channelize(error, ctx.lowering_ctx()))?;
    ctx.lowering_ctx()
        .check_sink_domains(&channelized)
        .map_err(|error| blame.unsupported(error, Some(&channelized)))?;
    settle(
        &channelized,
        "post-channelize",
        Check::Typed,
        CheckMode::RefinementBlind,
        &instances,
    )?;

    // Retain the post-channelize tree for the inspector's downstream pane. On the
    // post-inference channelize order this snapshot is *downstream* of
    // `post_inference_ir` (post-inline/transact/letrec/channelize); see the doc
    // comment on `post_channelize_ir`.
    // A pane snapshot; see `pre_inference_ir`.
    #[cfg(debug_assertions)]
    crate::ccl::capabilities::assert_monotone(&channelized, &sink_feeds, "channelize");
    if at_phase_output(Phase::Channelize, &channelized, stop, capture, panes) {
        return Ok(channelized);
    }

    // The program is pure-functional from here: every effect has been discharged.
    #[cfg(debug_assertions)]
    crate::ccl::capabilities::assert_discharged(&mut Closed::default(), &channelized);
    let lambda_elim = recorded(capture_provenance, Phase::LambdaElim, || {
        // Every point-free morphism now serves every value of the parameters eliminated
        // around it, so a type stated under one is generalized over what it can no longer
        // name (`src/ccl/design/type-parameters.md`, "Generalized types"). Once, over the whole
        // program: `run` also eliminates the lambdas of a predicate planning compiles, where
        // the binders around the predicate are out of the tree it is handed.
        lambda_elim::run(channelized).and_then(|mut program| {
            crate::ccl::generalize::generalize_out_of_scope(&mut program)
                .map_err(|u| lambda_elim::LambdaElimError::Unsupported(u.0))?;
            Ok(program)
        })
    })
    .map_err(|error| match &error {
        lambda_elim::LambdaElimError::Unsupported(message) => vec![CompileError::Internal {
            stage: "lambdaElim",
            message: message.clone(),
        }],
        // A read a later phase built (a mutable variable's, or one substituted for a
        // local) has no lowering span, but the list around it keeps the literal's id.
        lambda_elim::LambdaElimError::VaryingListElement { read, list, .. } => {
            let span = blame
                .projection
                .get(read)
                .and_then(|attr| attr.spans.first().copied())
                .unwrap_or_else(|| blame.span(*list, None));
            vec![CompileError::Unsupported {
                message: error.to_string(),
                span,
                related: blame.run_labels(*list, span, None),
            }]
        }
    })?;
    // `typecheck` enforces hole-freeness as its first phase, so the check here
    // covers both.
    settle(
        &lambda_elim,
        "post-lambda-elim",
        Check::Typed,
        CheckMode::RefinementBlind,
        &instances,
    )?;
    if at_phase_output(Phase::LambdaElim, &lambda_elim, stop, capture, panes) {
        return Ok(lambda_elim);
    }

    // Recognition: lower each causal group — now in its point-free normal
    // form — onto the domain-parameterized `Transact` (a
    // `get_prev_txn` transaction group → `Transact{Txn}`; a `get_prev_seq`
    // induction group → `Transact{iteration extent}`) so planning stages the
    // writer sources and operator conversion picks the engine on the domain.
    // Running post-elim is what keeps ONE letrec representation through
    // channelize and lambda_elim; the point-free guard matcher re-checks
    // causality at this wall. See the `mut_elim` recognition docs.
    // One scope over both halves of planning: they tag identically, and the
    // typecheck between them mints nothing, so splitting would buy a window in
    // which a recording writes nothing and nothing says why.
    let join_planned = recorded(capture_provenance, Phase::Planning, || {
        // Loop recognition reads a generic history at its body, as planning reads any generic
        // type, and closes what it builds from the parts the same way.
        let mut recognized = planning::plan_loops(lambda_elim);
        crate::ccl::generalize::close_free_params(&mut recognized);
        crate::ccl::generalize::generalize_out_of_scope(&mut recognized).map_err(|u| u.0)?;
        debug!("Letrec recognized CCL:\n{}", symbolic(&recognized));
        if let Err(errs) = typecheck(&recognized, &instances, CheckMode::RefinementBlind) {
            invalid_tree(&recognized, "letrec recognition", &errs);
        }
        // Planning reads generic types by their bodies and builds types of its own, some
        // under binders the morphisms it builds then leave (`src/ccl/design/type-parameters.md`,
        // "Generalized types").
        planning::run(recognized, &instances, CheckMode::RefinementBlind).and_then(|mut planned| {
            crate::ccl::generalize::close_free_params(&mut planned);
            crate::ccl::generalize::generalize_out_of_scope(&mut planned).map_err(|u| u.0)?;
            Ok(planned)
        })
    })
    .map_err(|message| {
        vec![CompileError::Internal {
            stage: "planning",
            message,
        }]
    })?;
    // The full audit ends at planning; conversion has a separate gated pair.
    audit.finish(&join_planned);
    // Planning is the one phase that introduces `iterate` / `restrict` /
    // `Compose` staging, so re-checking its output catches a malformed tile
    // graph an adjacency that doesn't chain would otherwise hide. Planning
    // surfaces each iterated / join-satisfying extent on its producer
    // (`refine_extent` / `set_extent`) and the strict checker
    // matches the fresh refinements it mints by structural predicate
    // equality, so the staging shapes now validate without re-blinding the
    // check or peeling cast refinements.
    // Projection pruning has just minted the projected sources, so this check is given the
    // registered source types to verify them against.
    settle(
        &join_planned,
        "post-planning",
        Check::Planned(ctx.inference_ctx().source_types()),
        CheckMode::RefinementBlind,
        &instances,
    )?;

    // Invariant (debug): planning's `iterate`/`restrict` markers live in the
    // term tree, never inside a type's refinement predicates — the substitution
    // boundary strips the neutral `iterate` marker (`ccl_utils::strip_iterate_markers`),
    // and a `restrict` reaching a predicate (a filtered source used in a refined
    // domain) is unsupported and must surface loudly, not miscompile.
    #[cfg(debug_assertions)]
    crate::ccl::ccl_utils::debug_assert_no_iteration_markers(&join_planned);

    at_phase_output(Phase::Planning, &join_planned, stop, capture, panes);
    Ok(join_planned)
}

/// Compile `program` through `phase`, ready to pass to
/// [`crate::ccl::diff::diff`].
///
/// Runs [`run_frontend`] through the requested output, retaining no panes or provenance.
/// Only checks reached before the stop have run: `Lower` can return a tree that inference
/// rejects. Capture boundaries do not each run a consistency check. A stop beyond the
/// frontend returns its final planned tree, not an operator graph. See
/// `src/ccl/design/diffing.md`, "Which phase to diff" for the phase contracts.
pub fn compile_to(program: &LoadedProgram, phase: Phase) -> Result<Expr, Vec<CompileError>> {
    compile_to_in(GlobalContext::new().lowering, program, phase)
}

/// Compile `program` through `phase` against an already-open
/// source/sink set, without touching the running program.
///
/// Runs the same [`run_frontend`] every other entry point runs, over a
/// [`GlobalContext::scratch`] whose lowering registry is seeded and whose other
/// registries are thrown away on return. So nothing here binds a port, registers
/// a route, or mutates the live compilation contexts, which is what makes it safe
/// to answer a diff query about a *running* program: the naive alternative —
/// [`compile_to`]'s fresh [`GlobalContext`] — would try to bind a port the
/// running program already holds and fail.
fn compile_to_in(
    lowering: LoweringContext,
    program: &LoadedProgram,
    phase: Phase,
) -> Result<Expr, Vec<CompileError>> {
    let mut ctx = GlobalContext::scratch(lowering);
    Ok(run_frontend(&mut ctx, program, phase, &[], false)?.expr)
}

/// Compile `program` as a CHL program and return its operator graph
/// plus subscribed outputs.
///
/// Returns a [`CompiledProgram`] whose `outputs` vector contains one entry
/// per "output" of the program:
///
/// - **Pure programs** (no sinks): a single `("main", op)` entry whose
///   producer is subscribed to `main_consumer`, behind an unplaced
///   [`Entry`](crate::interpreter::dispatcher::Entry) that a dispatched run
///   places (`CompiledOutput::main_entry`).  The caller drives the main
///   loop by repeatedly calling [`TileProducer::get`] on that producer.
/// - **Sink programs** (e.g. an HTTP route): one entry per sink name of the
///   trailing `Record{…}`, each wired to a [`SinkConsumer`] that dispatches
///   to the registered [`DataSink`](crate::interpreter::DataSink).  For
///   sink-only programs the supplied `main_consumer` is dropped before
///   returning.
pub fn compile_program(
    ctx: &mut GlobalContext,
    program: &LoadedProgram,
    main_consumer: Box<dyn Consumer>,
) -> Result<CompiledProgram, Vec<CompileError>> {
    compile_version(ctx, program, main_consumer, None, &HashSet::new())
}

/// Compile `program` as the version replacing `previous`, keeping whichever of the
/// running graph's operators compute what this version's tree still asks for.
///
/// `previous` is the tree the offered graph was built from
/// ([`CompiledProgram::ast`]), and the correspondence between it and this
/// version's tree is what says where an operator can be kept — see
/// [`OpConversionContext::set_correspondence`]. The offered graph itself reaches
/// conversion separately, through
/// [`GlobalContext::offer_predecessor`](GlobalContext::offer_predecessor).
///
/// `bound_elsewhere` is every route another branch's version binds. A route
/// this version does not bind is retired only when no other branch binds it
/// either, because the endpoint registry is the process's.
pub fn compile_replacement(
    ctx: &mut GlobalContext,
    program: &LoadedProgram,
    main_consumer: Box<dyn Consumer>,
    previous: &Expr,
    bound_elsewhere: &HashSet<String>,
) -> Result<CompiledProgram, Vec<CompileError>> {
    compile_version(ctx, program, main_consumer, Some(previous), bound_elsewhere)
}

fn compile_version(
    ctx: &mut GlobalContext,
    program: &LoadedProgram,
    main_consumer: Box<dyn Consumer>,
    previous: Option<&Expr>,
    bound_elsewhere: &HashSet<String>,
) -> Result<CompiledProgram, Vec<CompileError>> {
    ctx.seed_lowering();
    // `run_frontend` runs parse through join planning, every check between, and
    // every pane but `post-conversion` — each of which is a captured phase
    // output. `compile_to` runs the same frontend, stopping earlier.
    //
    // Phase-internal consistency checks stay inside the frontend: firing one
    // means the compiler itself is wrong, not the user's input.
    const PANES: [Phase; 4] = [
        Phase::Uniquify,
        Phase::Infer,
        Phase::Channelize,
        Phase::LambdaElim,
    ];
    let Frontend {
        expr: join_planned,
        mut panes,
        sink_bindings: sink_bindings_registry,
        lowering_projection,
        resolved_names,
        table_session,
    } = run_frontend(ctx, program, Phase::Planning, &PANES, true)?;
    // A route the registry holds and this version did not bind is one the version
    // stopped serving. Retire it, or it keeps matching requests and buffering them
    // for a reader that no longer exists. A no-op for a first compilation, whose
    // pass bound every route the registry has.
    //
    // Here rather than in `run_frontend`, because retiring is part of *installing*
    // a version: a program's listeners are shared with every scratch compile taken
    // against them, so a compile that only answers a question — `compile_to` for a
    // diff — must not act on a route the running program still serves.
    // Boxed before anything records a node: a `NodeId` is an address, and the
    // tree conversion walks is the tree `CompiledProgram::ast` keeps.
    let join_planned = Box::new(join_planned);
    let routes = ctx.lowering.routes_bound_this_pass().clone();
    let still_bound: HashSet<String> = routes.union(bound_elsewhere).cloned().collect();
    ctx.retire_routes_absent_from(&still_bound);
    // The frontend ran to `Phase::Planning`, which is past every pane boundary.
    let mut pane = |phase: Phase| {
        panes
            .remove(&phase)
            .unwrap_or_else(|| unreachable!("a run to Planning passes {phase:?}'s output"))
    };
    let (pre_inference_ir, post_inference_ir, post_channelize_ir, post_lambda_elim_ir) = (
        pane(Phase::Uniquify),
        pane(Phase::Infer),
        pane(Phase::Channelize),
        pane(Phase::LambdaElim),
    );
    let table_session =
        table_session.unwrap_or_else(|| unreachable!("a recording run installs the table"));

    // Compile to one operator per program output.  Pure programs (no sinks) end
    // up at this point with a bare expression at the tail of the `Let*` chain
    // rather than a trailing `Record`, so a single `("main", op)` entry is
    // synthesised for them and the rest of the function operates uniformly on
    // `Vec<(name, op)>`.
    // Assign every mutable variable its identity before anything is built from the
    // tree, so a store is built under the identity `state_conflicts` checked this
    // version against. Both conversion entries below need it.
    ctx.conversion_ctx().set_var_paths(&join_planned);
    // Where each node of this tree stood in the version it replaces. Every
    // decision to keep an operator rather than rebuild it is read off this.
    if let Some(previous) = previous {
        ctx.conversion_ctx()
            .set_correspondence(&crate::ccl::diff::diff(previous, &join_planned));
    }
    // The one phase scope `compile_version` opens itself: every earlier phase
    // runs inside `run_frontend`, and conversion is past the frontend's last
    // pane. `table_session` is still installed here, which is what lets these
    // rows reach the same table.
    //
    // The session is unconditional while the rows it carries are gated: the
    // graph is a pane's content, and a pane's content is retained whatever
    // `CAMBRA_PROVENANCE` says. Gating it would ship an empty pane, which both
    // wire validators reject.
    let boundary_session = BoundarySession::install();
    // Every producer this compilation reports for a handover
    // (`SubscribeContext::note_source_producer`), so the branch running it can
    // say which producers it holds. Opened before conversion in
    // case an operator subscribes while being built, and closed once every
    // output has subscribed.
    ctx.subscribe_context().begin_source_producers();
    let per_field_ops = recorded(provenance_capture_enabled(), Phase::Convert, || {
        if sink_bindings_registry.is_empty() {
            convert_to_operators(&join_planned, ctx.conversion_ctx())
                .map(|op| vec![(SmolStr::new_inline("main"), op)])
        } else {
            convert_outputs_to_operators(&join_planned, ctx.conversion_ctx())
        }
    })
    .map_err(|e| vec![e.into()])
    .inspect_err(|_| {
        ctx.subscribe_context().end_source_producers();
    })?;
    // Conversion is over, so what the retired version offered and this one did
    // not take is released here. Holding it any longer keeps the producers under
    // a rebuilt operator alive, and a source goes on retaining data for a
    // producer nobody reads.
    ctx.conversion_ctx().release_offer();
    // Before the subscribe loop below: `subscribe` takes every `CycleSlot` and
    // every store's keyed inputs, so an operator asked for its inputs afterwards
    // would answer without them.
    let operator_graph = boundary_session.into_graph(&per_field_ops);
    assert_graph_invariants(&operator_graph);

    let sink_count = per_field_ops
        .iter()
        .filter(|(name, _)| name != "main")
        .count();
    let (mut notifiers, done_rx) = DoneNotifier::create(sink_count);

    let mut main_consumer = Some(main_consumer);
    let mut outputs = Vec::with_capacity(per_field_ops.len());
    for (name, op) in per_field_ops {
        let name = name.to_string();
        let universal = op.tiling().universal_guard();
        if name == "main" {
            // Subscribe the user-supplied consumer to drive the main output.
            let _main_consumer = main_consumer
                .take()
                .expect("multiple `main` outputs in the program's trailing record");
            let (entry, placement) =
                crate::interpreter::dispatcher::Entry::unplaced(op.tiling().clone());
            let producer =
                op.clone()
                    .subscribe(universal, Box::new(entry), ctx.subscribe_context());
            debug!(
                "Main producer:\n{}",
                pretty_tile_producer_with(
                    producer.as_ref(),
                    &VizOptions {
                        max_depth: Some(30),
                        ..Default::default()
                    }
                )
            );
            outputs.push(CompiledOutput {
                name,
                op,
                producer: Some(producer),
                sink_consumer: None,
                main_entry: Some(placement),
            });
        } else {
            let sink = sink_bindings_registry
                .get(&name)
                .unwrap_or_else(|| panic!("no sink registered for field '{name}'"))
                .clone();

            let notifier = notifiers.pop().unwrap();
            let (sink_consumer, producer_slot) = SinkConsumer::new(sink, notifier);
            let consumer_rc = Arc::new(sink_consumer);
            // The operator holds the consumer weakly, so the output this pushes is its only
            // strong owner, and dropping the program stops the sink
            // (`src/ccl/design/program-evolution.md`, "A subscription lasts as long as its
            // producer").
            let sink_producer = op.clone().subscribe(
                universal,
                Box::new(Arc::downgrade(&consumer_rc)),
                ctx.subscribe_context(),
            );
            debug!(
                "Sink producer for {name}:\n{}",
                pretty_tile_producer_with(
                    sink_producer.as_ref(),
                    &VizOptions {
                        max_depth: Some(30),
                        ..Default::default()
                    }
                )
            );
            *producer_slot
                .write()
                .unwrap_or_else(PoisonError::into_inner) = Some(sink_producer);
            outputs.push(CompiledOutput {
                name,
                op,
                producer: None,
                sink_consumer: Some(consumer_rc),
                main_entry: None,
            });
        }
    }

    let source_producers: HashSet<String> = ctx
        .subscribe_context()
        .end_source_producers()
        .into_iter()
        .collect();
    let provenance_table = table_session.into_table();

    let program = CompiledProgram {
        ast: join_planned,
        outputs,
        done: done_rx,
        lowering_projection,
        resolved_names,
        pre_inference_ir,
        post_inference_ir,
        post_channelize_ir,
        post_lambda_elim_ir,
        provenance_table,
        operator_graph,
        loaded: program.clone(),
        routes,
        source_producers,
    };

    // Optionally check the compiled program's selected pane pairs.
    if provenance_gate_every_compile() {
        for pair in program.materialize_panes().gated_pane_pairs() {
            gate_leaks(&pair.leaks, &pair.name);
        }
    }

    Ok(program)
}

/// Replace every `unbox(𝑐)` whose argument binds no witness by `𝑐`, in predicates and the
/// terms projections hold included: a plain collection is the sum over no binders, and
/// `unbox` of it is the collection (`src/ccl/design/collections.md`, "Typing"). A projection
/// compares by its term's normal form, which reads `unbox` as the identity, so dropping one
/// changes no projection's identity.
///
/// One memo for the whole pass, so a predicate shared across type slots is rebuilt once and
/// stays shared ([`crate::ccl::ccl_utils::PredMemo`]).
fn drop_plain_unboxes(expr: &mut Expr) {
    let memo = crate::ccl::ccl_utils::PredMemo::new();
    crate::ccl::ccl_utils::walk_nodes_mut(expr, &memo, &|_| true, &mut |e| {
        if let TypedExprNode::Apply { function, argument } = &mut e.node
            && matches!(
                function.node,
                TypedExprNode::Builtin(crate::ccl::Builtin::Unbox)
            )
            && argument.ty.former().sum().is_none()
        {
            *e = std::mem::take(&mut **argument);
            return true;
        }
        false
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use rstest::rstest;

    fn infer_module_contracts(
        text: &str,
    ) -> (LoadedProgram, CheckedModules, HashMap<SmolStr, Contract>) {
        let program = LoadedProgram::load(
            crate::ccl::load::RootFile {
                path: "main.cambra".to_owned(),
                module: None,
                text: text.to_owned(),
            },
            &mut crate::ccl::load::InMemory::default(),
        );
        let mut ctx = GlobalContext::default();
        let lowering = LoweringSession::install();
        assert!(lower_for_check(&program, ctx.lowering_ctx()).is_empty());
        ctx.inference_ctx().instances = Rc::new(ctx.lowering_ctx().take_instances());
        let checks = std::mem::take(&mut ctx.lowering_ctx().module_checks);
        let ids = checks
            .iter()
            .flat_map(|check| collect_tree_ids(&check.tree))
            .collect();
        let (projection, leaks) = fold_lowering(&lowering.into_log(), &ids);
        gate_leaks(&leaks, "lowering");
        ctx.inference_ctx().marks = crate::ccl::lower::marked_nodes(&projection);
        let blame = Blame::new(&projection, program.sources());
        let mut contracts = HashMap::new();
        let checked = check_modules(
            &mut ctx,
            checks,
            &blame,
            Some(program.sources().root()),
            &mut contracts,
            &mut None,
        );
        (program, checked, contracts)
    }

    fn infer_definition_scheme(text: &str, name: &str) -> crate::ccl::ty::PolyType {
        let (program, checked, mut contracts) = infer_module_contracts(text);
        assert!(
            checked.errors.is_empty(),
            "{}",
            render_errors(&checked.errors, program.sources())
        );
        let Some(Contract(Type::Poly(scheme))) = contracts.remove(name) else {
            panic!("expected a scheme for {name}");
        };
        Rc::unwrap_or_clone(scheme)
    }

    #[test]
    fn each_iterable_requirement_owns_its_associated_type_binders() {
        use crate::ccl::infer::solver::traits::StdTrait;
        use std::fmt::Write as _;

        const TOTAL: &str = "pub def total(xs):\n    sum([x for x in xs])\n";
        let size = |poly: &crate::ccl::ty::PolyType| {
            assert_eq!(
                poly.requires
                    .iter()
                    .filter(|r| r.trait_.is_std(StdTrait::Iterable))
                    .count(),
                1,
                "only the argument of total requires Iterable"
            );
            (
                poly.params.len(),
                poly.subtypes.len(),
                poly.function_kinds.parameters.len(),
                poly.function_kinds.bounds.len(),
            )
        };
        let isolated = size(&infer_definition_scheme(TOTAL, "total"));
        let mut source = String::new();
        for i in 0..4 {
            writeln!(source, "def count{i}(xs):\n    sum([1 for _ in xs])").unwrap();
        }
        source.push_str(TOTAL);
        assert_eq!(size(&infer_definition_scheme(&source, "total")), isolated);
    }

    #[test]
    fn an_inferred_trait_function_operand_has_no_forwarding_type() {
        use crate::ccl::infer::solver::traits::StdTrait;

        let poly =
            infer_definition_scheme("pub def total(xs):\n    sum([x for x in xs])\n", "total");
        let domain = poly.body.domain().expect("a function domain");
        let requirement = poly
            .requires
            .iter()
            .find(|r| r.trait_.is_std(StdTrait::Iterable))
            .expect("an Iterable requirement");
        let [operand] = requirement.args.as_slice() else {
            panic!("one Iterable operand");
        };
        assert!(
            *operand == domain
                || poly.subtypes.iter().any(|r| {
                    r.lower == domain
                        && &r.upper == operand
                        && !r.defines_family
                        && r.context
                            .as_ref()
                            .is_none_or(|c| c.guard.is_none() && c.lower.is_id() && c.upper.is_id())
                }),
            "the argument must flow directly into the trait's operand: {poly:?}"
        );
    }

    #[test]
    fn an_independent_trait_requirement_does_not_quantify_the_place_it_uses() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                pub type Pure = Int
                pub trait Take(T):
                    Writes <: Effect
                    def take(t: T, s: Mut(Int), n: Int) => Int causes Writes
                instance Take(Pure):
                    def take(t, s, n):
                        n
                pub def checked(a, s: Mut(Int), n: Int):
                    summon(Take(_))::take(a, &s, n)
            "},
            "checked",
        );
        let [requirement] = poly.requires.as_slice() else {
            panic!("one trait requirement: {poly:?}");
        };
        assert!(requirement.binders.is_empty(), "{requirement:?}");
        let [(_, member)] = requirement.effect_assoc.as_slice() else {
            panic!("the requirement supplies one associated effect: {requirement:?}");
        };
        assert!(member.of_causes);
        let Type::Fun { capabilities, .. } = &poly.body else {
            panic!("a function contract: {poly:?}");
        };
        let clause = capabilities
            .known_set()
            .expect("the effect is an ordinary clause");
        assert_eq!(
            clause.params,
            std::collections::BTreeSet::from([member.clone()])
        );
        assert!(poly.capability_scheme.is_empty());
    }

    #[test]
    fn ordinary_subtypes_preserve_a_traits_non_function_operand() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                def add(V, a: V, b: V) => V requires r: Addable(V, V), r::Output <: V:
                    a + b
                pub def outer(x):
                    def inner(U, y: U) => U requires r: Addable(U, U), r::Output <: U:
                        add(y, y)
                    inner(x) + x
            "},
            "outer",
        );
        let [first, second] = poly.requires.as_slice() else {
            panic!("each addition stays a trait requirement: {poly:?}");
        };
        let [(_, first_result_bound)] = first.assoc.as_slice() else {
            panic!("one associated result: {first:?}");
        };
        assert_eq!(first_result_bound, &first.args[0], "{poly:?}");
        assert_eq!(poly.subtypes.len(), 1, "{poly:?}");
        let [(_, Type::Param(result))] = second.assoc.as_slice() else {
            panic!("one named result: {second:?}");
        };
        assert_eq!(
            poly.body.codomain().as_ref(),
            Some(&Type::Param(Rc::clone(result))),
            "{poly:?}"
        );
        assert!(poly.is_member(result), "{poly:?}");
        assert!(poly.function_kinds.is_empty(), "{poly:?}");
        let operands = first.args.iter().chain(&second.args);
        let domain = poly.body.domain().expect("a function domain");
        for operand in operands.chain([&domain]) {
            let Type::Param(p) = operand else {
                panic!("an ordinary operand type: {operand:?}");
            };
            assert!(
                poly.function_kinds
                    .bindings
                    .iter()
                    .all(|b| b.parameter != p.id),
                "no callable operand is admitted: {poly:?}"
            );
        }
    }

    #[test]
    fn a_scoped_trait_operand_can_use_its_only_lower_bound() {
        use crate::ccl::infer::solver::traits::StdTrait;

        let poly = infer_definition_scheme("pub def inc_at(f, i: Int):\n    f(i) + 1\n", "inc_at");
        let [requirement] = poly.requires.as_slice() else {
            panic!("one addition requirement: {poly:?}");
        };
        assert!(requirement.trait_.is_std(StdTrait::Addable));
        assert!(requirement.binders.is_empty());
        assert!(requirement.reads_function_argument());
        let [_, right] = requirement.args.as_slice() else {
            panic!("two operands: {requirement:?}");
        };
        assert_eq!(right.former(), &Type::Base(crate::ccl::BaseType::Int));
        assert_eq!(right.refinements().len(), 1);
    }

    #[test]
    fn each_use_of_a_written_type_alias_owns_its_binders() {
        const ALIAS: &str = "Series = _ |=> _\n";
        const COUNT: &str = "def count(xs: Series):\n    sum([1 for _ in xs])\n";
        const TOTAL: &str = "pub def total(xs: Series):\n    sum([x for x in xs])\n";
        let isolated = infer_definition_scheme(&format!("{ALIAS}{TOTAL}"), "total");
        let preceded = infer_definition_scheme(&format!("{ALIAS}{COUNT}{TOTAL}"), "total");
        assert_eq!(preceded.params.len(), isolated.params.len());
        assert_eq!(preceded.subtypes.len(), isolated.subtypes.len());
        assert_eq!(
            preceded.function_kinds.parameters.len(),
            isolated.function_kinds.parameters.len()
        );
        assert_eq!(
            preceded.function_kinds.bounds.len(),
            isolated.function_kinds.bounds.len()
        );
    }

    #[rstest]
    #[case::literal(indoc::indoc! {"
        pub def f(p: Int) => _ |=> Int:
            box([1, 2, 3])
    "})]
    #[case::one_forwarder(indoc::indoc! {"
        pub def f(m: Int) => _ |=> Int:
            def g(p: Int) => _ |=> Int:
                box([1, 2, 3])
            g(m)
    "})]
    #[case::two_forwarders(indoc::indoc! {"
        pub def f(n: Int) => _ |=> Int:
            def g(m: Int) => _ |=> Int:
                def k(p: Int) => _ |=> Int:
                    box([1, 2, 3])
                k(m)
            g(n)
    "})]
    fn a_boxed_literal_result_has_one_concrete_witness(#[case] source: &str) {
        let poly = infer_definition_scheme(source, "f");
        let Type::Fun { codomain, .. } = &poly.body else {
            panic!("expected a function");
        };
        let witnesses = codomain.sum_binders();
        let [witness] = witnesses.as_slice() else {
            panic!("expected a boxed result, got {codomain:?}");
        };
        assert_eq!(witness.sole_candidate(), Some(Type::UIntRange(3)));
        let Type::Fun { domain, .. } = &**codomain else {
            panic!("expected a collection");
        };
        assert_eq!(**domain, Type::WitnessRef(*witness.id()));
        assert!(poly.subtypes.is_empty());
        assert!(poly.params.is_empty());
        assert!(poly.function_kinds.parameters.is_empty());
        assert!(poly.function_kinds.bounds.is_empty());
    }

    #[test]
    fn a_boxed_result_contract_prints_its_substitutions() {
        let (program, checked, mut contracts) = infer_module_contracts(indoc::indoc! {r#"
            c: Bool = True
            pub def f(n) => _ |=> Int:
                def g(m) => _ |=> Int:
                    def k(p) => _ |=> Int:
                        box([x for x in [1, 2, 3] if x > p]) if c else box([1, 2, 3])
                    k(m)
                g(n)
        "#});
        assert!(
            checked.errors.is_empty(),
            "{}",
            render_errors(&checked.errors, program.sources())
        );
        let written = contracts
            .remove("f")
            .expect("an exported contract")
            .written(&[]);
        assert!(
            written.contains(" under (["),
            "expected explicit substitutions"
        );
        assert!(
            written.len() < 512 * 1024,
            "contract uses {} bytes",
            written.len()
        );
    }

    #[rstest::rstest]
    #[case::direct("f(f(v))", false)]
    #[case::joined("f(f(v)) if c else 0", true)]
    fn a_composed_callback_connects_the_two_arrow_bounds(#[case] body: &str, #[case] joined: bool) {
        use crate::ccl::infer::solver::traits::StdTrait;
        let definition = indoc::formatdoc! {"
            pub def apply(f, v, c: Bool):
                {body}
        "};
        let poly = infer_definition_scheme(&definition, "apply");
        assert!(poly.capability_scheme.is_empty());
        assert!(poly.function_kinds.is_empty());
        let Type::Fun {
            domain, codomain, ..
        } = &poly.body
        else {
            panic!("expected a function");
        };
        let Type::DepTuple(args) = domain.as_ref() else {
            panic!("the effects name the arguments of apply");
        };
        let [(_, f), (_, v), _] = args.as_slice() else {
            panic!("expected f, v and c");
        };
        assert_eq!(poly.subtypes.len(), 2);
        let call = |input: &Type| {
            poly.subtypes
                .iter()
                .find_map(|bound| match &bound.upper {
                    Type::Fun {
                        domain, codomain, ..
                    } if &bound.lower == f && domain.as_ref() == input => Some(codomain.as_ref()),
                    _ => None,
                })
                .unwrap_or_else(|| panic!("missing arrow from {input} on {f}"))
        };
        let first = call(v);
        let second = call(first);
        assert_ne!(v, first);
        assert_ne!(first, second);
        assert!(!poly.body.holds_type(&|ty| matches!(ty, Type::FamilyApp(_))));
        if joined {
            let [join] = poly.requires.as_slice() else {
                panic!("only the join needs a trait");
            };
            assert!(join.trait_.is_std(StdTrait::Join));
            let [Type::Tuple(alternatives)] = join.args.as_slice() else {
                panic!("expected the two branches");
            };
            assert_eq!(alternatives.len(), 2);
            assert!(alternatives.contains(second));
            assert_eq!(&join.assoc[0].1, codomain.as_ref());
        } else {
            assert!(poly.requires.is_empty());
            assert_eq!(second, codomain.as_ref());
        }
    }

    #[test]
    fn a_callback_result_uses_only_the_callbacks_argument_as_an_index() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                pub def call(f, x):
                    f(x)
            "},
            "call",
        );
        let Type::Fun {
            domain,
            codomain,
            capabilities: call_capabilities,
            ..
        } = &poly.body
        else {
            panic!("expected a function");
        };
        let Type::FamilyApp(result) = codomain.former() else {
            panic!("expected the result of applying the callback, got {codomain:?}");
        };
        assert_eq!(result.args.len(), 1, "{poly:?}");
        let callback = domain
            .component_type(0, |_, _| {
                unreachable!("the first component has no earlier binders")
            })
            .expect("the first parameter of call");
        let Type::Fun {
            capabilities: callback_capabilities,
            ..
        } = callback
        else {
            panic!("expected a callback function in {poly:?}");
        };
        // Both clauses apply the same families at the value passed to f.
        // Within f this is its sole argument. Within call this is argument x.
        let TypedExprNode::Var(actual) = &result.args[0].term.node else {
            panic!("the callback result must be indexed by x");
        };
        assert_eq!(actual.pi_bound_index(), Some(0));
        assert_eq!(actual.pi_bound_component(), Some(1));
        let at_x = callback_capabilities.restate_keys(&|formal| {
            assert_eq!(formal.pi_bound_index(), Some(0));
            assert_eq!(formal.pi_bound_component(), None);
            Some(crate::ccl::place::EvaluatedKey::Value(actual.clone()))
        });
        let callback_clause = at_x
            .stated_set()
            .expect("the callback has a capability clause");
        let call_clause = call_capabilities
            .stated_set()
            .expect("the calling function has a capability clause");
        assert_eq!(callback_clause.params, call_clause.params);
        assert_eq!(call_clause.params.len(), 2);
        assert!(poly.capability_scheme.is_empty());
        assert!(poly.function_kinds.is_empty());
    }

    #[test]
    fn a_checked_unwrap_signature_keeps_only_its_written_refinements() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                pub def f(x: {Option({Int where _ == 1}) where not _.is_none()}) => Bool:
                    x1: {Int where _ == 1} = x!
                    x1 == 1
            "},
            "f",
        );
        assert!(poly.params.is_empty());
        assert!(poly.requires.is_empty());
        assert!(poly.subtypes.is_empty());
        assert!(poly.function_kinds.is_empty());
        assert!(
            poly.body
                .domain()
                .is_some_and(|ty| !ty.refinements().is_empty())
        );
    }

    #[test]
    fn a_module_check_infers_the_scheme_of_an_uncalled_collection_function() {
        use crate::ccl::BaseType;

        let program = indoc::indoc! {r#"
            pub def total(K, V: K => Type, g: FullMap(K, V)) => Int requires forall (k: K) V(k) <: _ |=> Int:
                def sum_groups(h: FullMap(K, V)) => Int:
                    sum([sum([x for x in grp]) for grp in h])
                sum_groups(g)
        "#};
        let (poly, helper_bounds) =
            crate::ccl::infer::test_helpers::count_definition_kind_bounds("sum_groups", || {
                infer_definition_scheme(program, "total")
            });
        assert_eq!(helper_bounds, 0, "sum_groups retains kind bounds");
        assert!(
            poly.requires.is_empty(),
            "the collection bound entails Iterable"
        );
        assert!(poly.subtypes.is_empty());
        assert!(poly.function_kinds.bounds.is_empty());
        assert!(poly.capability_scheme.is_empty());
        let [key, group, ..] = poly.params.as_slice() else {
            panic!("expected the key and group parameters");
        };
        let key = Type::Param(Rc::clone(&key.param));
        let int = Type::Base(BaseType::Int);
        let Type::Fun {
            domain, codomain, ..
        } = &poly.body
        else {
            panic!("expected a function");
        };
        assert_eq!(**codomain, int);
        assert_eq!(domain.domain().as_ref(), Some(&key));
        assert_eq!(
            group.kind.family_domains(),
            Some(std::slice::from_ref(&key))
        );
        assert!(matches!(
            domain.codomain(),
            Some(Type::FamilyApp(app)) if app.param.id == group.param.id
        ));
        let Some(Type::Family { body, .. }) = group.kind.family_bound() else {
            panic!("expected a pointwise bound on the group type");
        };
        assert_eq!(body.codomain(), Some(int));
    }

    #[test]
    fn a_copy_keeps_the_element_at_its_key_without_intermediate_families() {
        let poly = infer_definition_scheme("pub def copy(g):\n    [x for x in g]\n", "copy");
        let result = poly.body.codomain().unwrap();
        let Type::Fun {
            binder,
            domain,
            codomain,
            ..
        } = result.former()
        else {
            panic!("expected a collection");
        };
        let Type::CollectionProjection(keys) = domain.former() else {
            panic!("expected the input's keys");
        };
        assert_eq!(keys.part, crate::ccl::ty::CollectionPart::Keys);
        let element =
            crate::ccl::subst::open_at_binder(binder, domain, codomain, crate::ccl::Ids::Fresh);
        let Type::FamilyApp(app) = element.former() else {
            panic!("expected the element at the result key, got {element}");
        };
        let (input, index) = app.lookup_arguments().expect("an element lookup");
        assert_eq!(input, &keys.term);
        assert!(
            matches!(&index.node, TypedExprNode::Var(name) if binder.names().any(|n| n == name))
        );
        assert!(poly.function_kinds.is_empty());
        assert!(!poly.has_native_premises());
    }

    #[test]
    fn an_element_bound_for_every_key_also_holds_at_the_iterated_collection() {
        let poly =
            infer_definition_scheme("pub def increase(g):\n    [z + 1 for z in g]\n", "increase");
        let result = poly.body.codomain().unwrap();
        let element = result.codomain().unwrap();
        assert_eq!(
            element.former(),
            &Type::Base(crate::ccl::BaseType::Int),
            "{element}"
        );
    }

    #[test]
    fn a_grouped_sum_uses_one_family_for_the_inner_domains() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                pub def sum_groups(K, groups: (k: K) |=> (_ |=> Int)) => Int:
                    sum([sum([x for x in grp]) for grp in groups])
            "},
            "sum_groups",
        );
        assert_eq!(poly.subtypes.len(), 0, "equal domains need no comparisons");
        let families = poly
            .params
            .iter()
            .filter(|param| param.kind.family_domains().is_some())
            .count();
        assert!(families <= 1, "only the inner domains depend on the key");
    }

    #[test]
    fn counting_nested_collections_discards_private_key_comparisons() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                pub def count(groups: (k: _) |=> (_ |=> Int)):
                    sum([1 for grp in groups])
            "},
            "count",
        );
        assert!(poly.params.is_empty(), "both domains can use a hole");
        assert!(
            poly.subtypes.is_empty(),
            "the key projections are equal throughout their scopes"
        );
        assert!(poly.function_kinds.is_empty());
    }

    #[test]
    fn a_grouped_sum_with_inferred_domains_has_no_key_premises() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                pub def sum_groups(groups: (k: _) |=> (_ |=> Int)) => Int:
                    sum([sum([x for x in grp]) for grp in groups])
            "},
            "sum_groups",
        );
        assert!(poly.params.is_empty());
        assert!(poly.requires.is_empty());
        assert!(poly.subtypes.is_empty());
        assert!(poly.function_kinds.is_empty());
    }

    #[test]
    fn a_pure_grouped_sum_keeps_no_capability_premises() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                pub def sum_groups(groups):
                    sum([sum([x for x in grp]) for grp in groups])
            "},
            "sum_groups",
        );
        assert!(poly.capability_scheme.is_empty());
        let Type::Fun {
            domain,
            capabilities,
            ..
        } = &poly.body
        else {
            panic!("expected a function");
        };
        assert!(capabilities.known_set().is_some_and(|set| set.is_empty()));
        let outer = poly
            .requires
            .iter()
            .find(|r| matches!(r.args.as_slice(), [argument] if argument == &**domain))
            .expect("the outer Iterable requirement");
        assert!(outer.binders.is_empty());
        assert!(matches!(outer.assoc.as_slice(), [(_, Type::Param(p))] if poly.is_member(p)));
        assert!(poly.requires.iter().any(|requirement| {
            matches!(requirement.args.as_slice(), [Type::FamilyApp(app)] if app.lookup_arguments().is_some())
        }), "the inner Iterable proof reads the collection at its own key: {poly:?}");
        assert!(poly.subtypes.is_empty(), "{poly:?}");
    }

    #[test]
    fn forwarding_a_grouped_sum_keeps_the_exact_lookup() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                pub def sum_groups(groups):
                    sum([sum([x for x in grp]) for grp in groups])

                pub def forwarded(groups):
                    sum_groups(groups)
            "},
            "forwarded",
        );
        let annotation = crate::ccl::chl_print::chl_type(&Type::Poly(Rc::new(poly.clone())));
        assert_eq!(poly.requires.len(), 2, "{annotation}");
        assert!(poly.subtypes.is_empty(), "{annotation}");
        assert!(poly.function_kinds.is_empty(), "{annotation}");
        assert!(annotation.contains("Codomain("), "{annotation}");
    }

    #[rstest::rstest]
    #[case::implicit("xs")]
    #[case::explicit("r::elements(xs)")]
    fn iterating_with_a_written_elements_bound_reads_its_associated_type(#[case] source: &str) {
        let poly = infer_definition_scheme(
            &format!(
                indoc::indoc! {"
                    pub def total(C, xs: C) => Int requires r: Iterable(C), r::Elements <: _ |=> Int:
                        sum([x for x in {source}])
                "},
                source = source,
            ),
            "total",
        );
        assert_eq!(poly.requires.len(), 1, "{poly:?}");
        assert!(poly.requires[0].written_at().is_some());
        assert!(poly.subtypes.is_empty(), "{poly:?}");
    }

    #[test]
    fn iterating_over_a_family_reads_its_written_requirement_at_each_key() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                pub def total(K, V: K => Type, g: FullMap(K, V)) => Int requires forall (k: K) (s: Iterable(V(k)), s::Elements <: _ |=> Int):
                    sum([sum([x for x in grp]) for grp in g])
            "},
            "total",
        );
        assert_eq!(poly.requires.len(), 1, "{poly:?}");
        assert_eq!(poly.requires[0].binders.len(), 1);
        assert!(poly.requires[0].written_at().is_some());
        assert!(poly.subtypes.is_empty(), "{poly:?}");
        assert!(poly.function_kinds.is_empty(), "{poly:?}");
    }

    #[test]
    fn a_nominal_extractor_exports_its_declared_collection_type() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                type Bag = List(Int)
                pub def unpack(bag: Bag):
                    bag.extract()
            "},
            "unpack",
        );
        assert!(poly.is_trivial(), "{poly:?}");
        let result = poly.body.codomain().expect("a function result");
        assert_eq!(crate::ccl::chl_print::chl_type(&result), "List(Int)");
    }

    #[test]
    fn a_collection_with_proved_orderable_keys_needs_no_ordering_premise() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                pub def scaled(k: Int):
                    xs: Array(2, Int) = [1, 2]
                    [v * k for v in xs]
            "},
            "scaled",
        );
        assert!(poly.capability_scheme.orderings.is_empty(), "{poly:?}");
        let result = poly.body.codomain().expect("the type of scaled's result");
        assert_eq!(result.domain(), Some(Type::index_range(2)));
        assert_eq!(
            result.codomain(),
            Some(Type::Base(crate::ccl::BaseType::Int))
        );
        assert!(poly.params.is_empty(), "{poly:?}");
        assert!(poly.subtypes.is_empty(), "{poly:?}");
    }

    #[test]
    fn a_forwarded_list_result_does_not_keep_unread_substitutions() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                type Bag = List(Int)
                pub def shifted(k: Int):
                    xs: Array(2, Int) = [1, 2]
                    input = Bag::new(box([v * k for v in xs]))
                    output = Bag::new(box([x + 1 + sum(input.extract()) for x in input.extract()]))
                    output.extract()
            "},
            "shifted",
        );
        assert!(poly.is_trivial(), "{poly:?}");
        assert_eq!(
            crate::ccl::chl_print::chl_type(&poly.body),
            "Int => List(Int)"
        );
    }

    #[test]
    fn a_boxed_result_uses_its_closed_element_bound() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                pub def scaled(k: Int):
                    xs: Array(2, Int) = [1, 2]
                    box([v * k for v in xs])
            "},
            "scaled",
        );
        let result = poly.body.codomain().expect("a function result");
        assert!(matches!(result.former(),
            Type::Fun { fun_kind: crate::ccl::ty::FunKind::Data(Some(_)), codomain, .. }
            if **codomain == Type::Base(crate::ccl::BaseType::Int)));
        assert!(
            poly.params.is_empty(),
            "the element type is fully determined"
        );
        assert!(
            poly.subtypes.is_empty(),
            "the remaining bounds are already proved"
        );
    }

    #[test]
    fn counting_iterable_elements_discards_the_unused_element_comparison() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                pub def count(items):
                    sum([1 for item in items])
            "},
            "count",
        );
        assert!(
            poly.subtypes.iter().all(|premise| {
                premise.lower.applied_parameter().is_none()
                    || premise.upper.applied_parameter().is_none()
            }),
            "{poly:?}"
        );
    }

    #[test]
    fn a_collection_contract_shares_equivalent_witness_projections() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                pub def total(xs):
                    sum([x for x in xs])
            "},
            "total",
        );
        let projections = poly
            .subtypes
            .iter()
            .filter(|relation| {
                relation.defines_family
                    && relation
                        .context
                        .as_deref()
                        .is_some_and(|scope| scope.upper.top_elimination_term().is_some())
            })
            .count();
        assert!(
            projections <= 1,
            "{projections} definitions project the same collection"
        );
    }

    #[test]
    fn a_call_reuses_the_callees_result_outside_its_parameter_scope() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                pub def outer(x):
                    def inner(U, y: U) => U:
                        y
                    inner(x)
            "},
            "outer",
        );
        let Type::Fun {
            domain, codomain, ..
        } = &poly.body
        else {
            panic!("expected a function type");
        };
        let [param] = poly.params.as_slice() else {
            panic!("expected one type shared by the input and result");
        };
        assert_eq!(domain, codomain);
        assert_eq!(domain.as_ref(), &Type::Param(Rc::clone(&param.param)));
        assert!(poly.subtypes.is_empty());
        assert!(poly.function_kinds.is_empty());
    }

    #[rstest]
    #[case::written_collection("g: _ |=> Int")]
    #[case::inferred_collection("g")]
    fn a_module_check_discards_the_private_kind_demands_of_sum(#[case] parameters: &str) {
        let poly = infer_definition_scheme(
            &indoc::formatdoc! {"
                pub def total({parameters}) => Int:
                    sum(g)
            "},
            "total",
        );
        let Type::Fun { domain, .. } = &poly.body else {
            panic!("expected a function");
        };
        assert!(matches!(domain.as_ref(),
            Type::Fun { domain, fun_kind: crate::ccl::ty::FunKind::Var(k), .. }
                if k.is_hole() && **domain == Type::Hole));
        assert!(poly.params.is_empty());
        assert!(poly.subtypes.is_empty());
        assert!(poly.function_kinds.is_empty());
    }

    #[rstest]
    #[case::direct("sum(xs)")]
    #[case::through_a_comprehension("sum([x for x in xs])")]
    fn a_module_check_discards_the_private_key_of_a_bounded_collection_sum(#[case] body: &str) {
        let poly = infer_definition_scheme(
            &indoc::formatdoc! {"
                pub def total(T <: _ |=> Int, xs: T):
                    {body}
            "},
            "total",
        );
        let [collection] = poly.params.as_slice() else {
            panic!("only the written collection parameter should remain");
        };
        let crate::ccl::ty::TypeKind::SubtypesOf(bound) = &collection.kind else {
            panic!("the collection parameter must keep its bound");
        };
        assert!(matches!(bound.as_ref(),
            Type::Fun { domain, codomain, fun_kind: crate::ccl::ty::FunKind::Var(kind), .. }
                if kind.is_hole()
                    && **domain == Type::Hole
                    && **codomain == Type::Base(crate::ccl::BaseType::Int)
        ));
        assert!(poly.requires.is_empty());
        assert!(poly.subtypes.is_empty());
        assert!(poly.function_kinds.bounds.is_empty());
    }

    #[test]
    fn counting_a_declared_sum_projects_the_inputs_own_witness() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                pub def count(values: List(_)):
                    sum([1 for _ in values])
            "},
            "count",
        );
        assert!(poly.requires.is_empty(), "{poly:?}");
        assert!(poly.subtypes.len() <= 4, "{poly:?}");
        assert!(poly.function_kinds.parameters.len() <= 2, "{poly:?}");
    }

    #[rstest]
    #[case::structural(indoc::indoc! {"
        pub def copy(T <: _ |=> Int, xs: T):
            [x for x in xs]
    "})]
    #[case::named_iterable(indoc::indoc! {"
        pub def copy(C, xs: C) requires i: Iterable(C), i::Elements <: _ |=> Int:
            [x for x in xs]
    "})]
    fn a_returned_comprehension_uses_its_input_keys_directly(#[case] source: &str) {
        use crate::ccl::subst::open_at_binder;
        use crate::ccl::ty::{CollectionPart, TypeLet};

        let poly = infer_definition_scheme(source, "copy");
        // The scheme may still define a private view by projecting its collection.
        // The returned collection itself uses the input's keys directly.
        assert!(
            poly.subtypes
                .iter()
                .filter(|p| p.defined_parameter().is_some())
                .all(|p| p
                    .context
                    .as_ref()
                    .is_some_and(|context| { context.upper.top_elimination_term().is_some() }))
        );
        let Type::Fun {
            binder,
            domain,
            codomain,
            ..
        } = &poly.body
        else {
            panic!("expected a compute function");
        };
        let argument = binder;
        let result = open_at_binder(argument, domain, codomain, crate::ccl::Ids::Fresh);
        let (definitions, collection) = TypeLet::peel(&result);
        let Type::Fun {
            domain,
            codomain,
            fun_kind: crate::ccl::ty::FunKind::Data(None),
            ..
        } = collection
        else {
            panic!("expected a plain collection result");
        };
        assert!(matches!(domain.as_ref(),
            Type::CollectionProjection(p) if p.part == CollectionPart::Keys));
        let keys = TypeLet::rewrap(&definitions, domain.as_ref().clone());
        assert!(
            argument
                .names()
                .any(|n| crate::ccl::ccl_utils::is_free_in_type(n, &keys))
        );
        // The element has the whole of Int below it at every key.
        assert_eq!(**codomain, Type::Base(crate::ccl::BaseType::Int));
    }

    #[test]
    fn a_module_check_discards_the_private_constraints_of_structural_iteration() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                pub def total(g: _ |=> Int) => Int:
                    sum([x for x in g])
            "},
            "total",
        );
        let Type::Fun { domain, .. } = &poly.body else {
            panic!("expected a function");
        };
        assert!(matches!(domain.as_ref(),
            Type::Fun { domain, fun_kind: crate::ccl::ty::FunKind::Var(k), .. }
                if k.is_hole() && **domain == Type::Hole));
        assert!(poly.params.is_empty());
        assert!(poly.subtypes.is_empty());
        assert!(poly.function_kinds.is_empty());
    }

    #[rstest]
    #[case::direct("name")]
    #[case::nested("outer.name")]
    fn a_module_check_retains_the_fields_of_a_record_projection(#[case] path: &str) {
        let poly = infer_definition_scheme(
            &format!(
                indoc::indoc! {"
                    pub def select(r):
                        r.{}
                "},
                path
            ),
            "select",
        );
        assert!(poly.subtypes.is_empty(), "{poly:?}");
        assert!(poly.function_kinds.is_empty());
        assert!(poly.capability_scheme.is_empty());
        let Type::Fun {
            domain, codomain, ..
        } = &poly.body
        else {
            panic!("expected a function, got {poly:?}");
        };
        let mut selected = domain.as_ref();
        for field in path.split('.') {
            let Type::Record(fields) = selected.former() else {
                panic!("expected a record containing {field}, got {selected:?}");
            };
            let [(name, ty)] = fields.as_slice() else {
                panic!("expected only {field}, got {fields:?}");
            };
            assert_eq!(name.name(), field);
            selected = ty;
        }
        assert_eq!(selected, codomain.as_ref());
        assert!(
            matches!(selected, Type::Param(p) if poly.params.len() == 1 && p.id == poly.params[0].param.id)
        );
    }

    #[test]
    fn a_module_check_discards_empty_capability_flows_in_a_comprehension() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                pub def total(f: (Int => Int), xs: _ |=> Int) => Int:
                    sum([f(x) for x in xs])
            "},
            "total",
        );
        assert!(
            poly.capability_scheme.is_empty(),
            "total retains {} capability premises",
            poly.capability_scheme.premises.len()
        );
    }

    #[test]
    fn a_module_check_retains_ordering_for_an_effect_polymorphic_comprehension() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                pub def total(f: (Int => Int causes _), xs: _ |=> Int) => Int:
                    sum([f(x) for x in xs])
            "},
            "total",
        );
        assert_eq!(poly.ordering_declarations().len(), 1);
    }

    #[test]
    fn a_nested_callback_contract_retains_each_loops_condition() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                pub def nested(f, xss):
                    for xs in xss:
                        for x in xs:
                            f(x)
                    0
            "},
            "nested",
        );
        let orderings = poly.ordering_declarations();
        let [first, second] = orderings.as_slice() else {
            panic!("expected two ordering proofs in {poly:?}");
        };
        assert_ne!(first.ordering().unwrap().id, second.ordering().unwrap().id);
        let mut widths = [first, second].map(|r| {
            let order = r.ordering().unwrap();
            assert!(order.iter.is_none());
            let binders = order
                .quantified_key_binders()
                .expect("Keys of the last binder");
            let Type::Family { body, .. } = &order.positions else {
                unreachable!()
            };
            let (Some(name), collection) = binders.last().unwrap() else {
                panic!("the ordering proof must name its collection");
            };
            let opened = crate::ccl::subst::opened_family_body(
                &mut Closed::default(),
                binders,
                body,
                crate::ccl::Ids::Fresh,
            );
            let Some(Type::CollectionProjection(keys)) = opened else {
                panic!("the ordering proof must read the collection's domain");
            };
            assert_eq!(&keys.term.ty, collection);
            assert!(matches!(&keys.term.node, TypedExprNode::Var(read) if read == name));
            binders.len()
        });
        // The inner collection depends on the outer collection and its key.
        widths.sort();
        assert_eq!(widths, [1, 3]);
    }

    #[rstest::rstest]
    #[case::list("List(Int)")]
    #[case::map("Map(Int, Int)")]
    fn a_projected_key_with_a_known_order_needs_no_ordering_premise(#[case] storage: &str) {
        let source = format!(
            indoc::indoc! {"
                type Bag = {storage}
                pub def transform(f: (Int => Int causes _), source: Bag):
                    [f(x) for x in source.extract()]
            "},
            storage = storage,
        );
        let poly = infer_definition_scheme(&source, "transform");
        assert!(poly.capability_scheme.orderings.is_empty(), "{poly:?}");
        let Type::Fun { capabilities, .. } = &poly.body else {
            panic!("expected the enclosing function");
        };
        assert!(
            capabilities
                .stated_set()
                .is_some_and(|set| set.params.iter().any(|p| p.of_causes))
        );
    }

    #[test]
    fn a_plain_result_uses_the_actual_witness_of_a_boxed_source() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                type Bag = List(Int)
                pub def transform(bag: Bag):
                    [x + 1 for x in bag.extract()]
            "},
            "transform",
        );
        let result = poly.body.codomain().expect("a function result");
        let Type::Fun {
            fun_kind: crate::ccl::ty::FunKind::Data(None),
            domain,
            ..
        } = result.former()
        else {
            panic!("expected the plain collection result: {result}");
        };
        assert!(
            matches!(domain.former(), Type::CollectionProjection(p) if p.witness_position() == Some(0)),
            "expected the source's witness as the result domain: {domain}"
        );
        assert!(poly.params.is_empty(), "{poly:?}");
        assert!(poly.subtypes.is_empty(), "{poly:?}");
    }

    #[rstest]
    #[case::declared("ys: Array(2, {Int, Int})")]
    #[case::inferred("ys")]
    fn a_checked_projection_can_use_the_tuple_type_of_its_argument(#[case] binding: &str) {
        let poly = infer_definition_scheme(
            &indoc::formatdoc! {"
                {binding} = [(1, 2), (3, 4)]
                pub def keep(n):
                    [p for p in ys if p.0 > n]
            ", binding=binding},
            "keep",
        );
        assert_eq!(poly.params.len(), 1, "{poly:?}");
        assert_eq!(poly.requires.len(), 1);
        assert!(poly.requires[0].binders.is_empty());
        assert!(poly.function_kinds.is_empty());
        assert!(poly.subtypes.is_empty(), "{poly:?}");
    }

    #[test]
    fn a_plain_result_preserves_witnesses_through_nested_boxed_sources() {
        use crate::ccl::{
            BaseType,
            ty::{FunKind, TypeLet},
        };

        let poly = infer_definition_scheme(
            indoc::indoc! {"
                type Bag = List(Int)
                pub def transform(k: Int):
                    xs: Array(2, Int) = [1, 2]
                    first = Bag::new(box([v * k for v in xs]))
                    second = Bag::new(box([x + 1 + sum(first.extract()) for x in first.extract()]))
                    [x + 1 for x in second.extract()]
            "},
            "transform",
        );
        let result = poly.body.codomain().expect("a function result");
        let (definitions, collection) = TypeLet::peel(&result);
        let Type::Fun {
            fun_kind: FunKind::Data(None),
            domain,
            codomain,
            ..
        } = collection
        else {
            panic!("expected a plain collection result: {result}");
        };
        let (key_definitions, key) = TypeLet::peel(domain);
        let Type::CollectionProjection(key) = key else {
            panic!("expected the source's projected witness: {domain}");
        };
        assert_eq!(key.witness_position(), Some(0));
        let TypedExprNode::Var(source) = &key.term.node else {
            panic!("expected the witness of the last bound collection");
        };
        assert!(
            definitions
                .into_iter()
                .chain(key_definitions)
                .any(|definition| &definition.name == source)
        );
        assert_eq!(codomain.former(), &Type::Base(BaseType::Int));
        assert!(
            poly.requires
                .iter()
                .all(|proof| proof.binders.is_empty() && proof.assoc.is_empty()),
            "the concrete operators need no collection-local bounds: {poly:?}"
        );
        assert!(
            poly.params.len() <= 1,
            "only the array initializer still needs a type parameter: {poly:?}"
        );
        assert!(poly.capability_scheme.is_empty(), "{poly:?}");
    }

    #[test]
    fn a_module_check_exposes_a_returned_comprehensions_collection_type() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                pub def scale(k: Int):
                    [v * k for v in [1, 2]]
            "},
            "scale",
        );
        let result = poly.body.codomain().expect("the type of scale's result");
        assert!(matches!(
            result.fun_kind(),
            Some(crate::ccl::ty::FunKind::Data(None))
        ));
        assert_eq!(result.domain(), Some(Type::index_range(2)));
    }

    #[test]
    fn a_returned_comprehension_names_the_value_supplied_by_its_proof() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                def increment(n: Int) => Int:
                    n + 1
                pub def mapped(xs):
                    [increment(x) for x in xs]
            "},
            "mapped",
        );
        let shown = crate::ccl::chl_print::chl_type(&Type::Poly(Rc::new(poly.clone())));
        assert!(!poly.has_native_premises(), "{shown}");
        assert!(poly.capability_scheme.is_empty(), "{shown}");
        assert_eq!(poly.requires.len(), 1, "{shown}");
        assert_eq!(poly.params.len(), 2, "{shown}");
        assert!(shown.contains("Keys(r::elements(xs))"), "{shown}");
        assert!(
            shown.contains("r: Iterable(T1), r::Elements <: _ |=> Int"),
            "{shown}"
        );
    }

    #[test]
    fn a_module_check_uses_the_iterable_member_for_a_loops_ordering() {
        use crate::ccl::infer::solver::held::{Held, HoldsSolverState};
        use crate::ccl::ty::CollectionPart;

        let poly = infer_definition_scheme(
            indoc::indoc! {"
                pub def each(f, xs):
                    for x in xs:
                        f(0)
                    0
            "},
            "each",
        );
        let [iterable] = poly.requires.as_slice() else {
            panic!("expected one Iterable requirement: {poly:?}");
        };
        let [(_, elements @ Type::Param(parameter))] = iterable.assoc.as_slice() else {
            panic!("expected the associated collection type: {iterable:?}");
        };
        assert!(poly.is_member(parameter), "{poly:?}");
        assert!(poly.subtypes.is_empty(), "{poly:?}");

        let mut found = false;
        poly.walk_held(&mut |held| {
            let Held::Ordering(requirement) = held else {
                return;
            };
            let ordering = requirement.ordering().expect("an ordering requirement");
            let Type::Family { binders, body } = &ordering.positions else {
                panic!("expected a quantified ordering requirement: {ordering:?}");
            };
            assert!(matches!(binders.as_slice(), [(_, domain)] if domain == elements));
            assert!(matches!(&**body, Type::CollectionProjection(keys)
                if keys.part == CollectionPart::Keys && keys.term.ty == *elements));
            found = true;
        });
        assert!(
            found,
            "the callback may cause effects that require an order"
        );
    }

    #[test]
    fn a_module_check_shares_the_collection_and_callback_element_family() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                pub def each(f, xs):
                    for x in xs:
                        f(x)
                    0
            "},
            "each",
        );
        let families = poly
            .params
            .iter()
            .filter(|parameter| parameter.kind.family_domains().is_some())
            .filter(|parameter| {
                crate::ccl::infer::solver::scheme::ParameterValue::clause_direction(
                    parameter.kind.family_bound(),
                )
                .is_none()
            });
        assert!(families.count() <= 1, "{poly:?}");
        for parameter in &poly.params {
            if let Some(domains) = parameter.kind.family_domains() {
                assert!(
                    domains.iter().all(|domain| {
                        crate::ccl::free_names::names_in_type_with_capabilities(domain).is_empty()
                    }),
                    "{} has a private index domain in {poly:?}",
                    parameter.param.spelling,
                );
            }
        }
    }

    #[test]
    fn a_module_check_uses_the_family_bound_of_a_group_at_one_key() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                pub def total(K, V: K => Type, g: FullMap(K, V), key: K) => Int requires forall (k: K) V(k) <: _ |=> Int:
                    sum([x for x in g[key]!])
            "},
            "total",
        );
        assert!(poly.subtypes.is_empty());
        assert!(poly.function_kinds.bounds.is_empty());
    }

    #[test]
    fn a_module_check_uses_the_family_bound_in_nested_comprehensions() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                pub def total(K, V: K => Type, g: FullMap(K, V)) => Int requires forall (k: K) V(k) <: _ |=> Int:
                    sum([sum([x for x in grp]) for grp in g])
            "},
            "total",
        );
        assert!(poly.subtypes.is_empty());
        assert!(poly.function_kinds.bounds.is_empty());
    }

    #[test]
    fn a_module_check_keeps_the_result_family_of_a_known_helper() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                pub def lookup(K, V: K => Type, xs: FullMap(K, V), key: K):
                    def read(h: FullMap(K, V), k: K):
                        h[k]!
                    read(xs, key)
            "},
            "lookup",
        );
        let Type::Fun {
            binder, codomain, ..
        } = &poly.body
        else {
            panic!("expected a function");
        };
        let key = binder
            .names()
            .last()
            .expect("the key is the last parameter");
        let result = crate::ccl::subst::open_codomain_in(
            &mut crate::ccl::infer::solver::Solver::new(),
            &poly.body,
            codomain,
        );
        let Type::FamilyApp(result) = result else {
            panic!("expected the declared family at the key");
        };
        assert_eq!(result.param.id, poly.params[1].param.id);
        assert!(matches!(result.args.as_slice(), [argument]
            if matches!(&argument.term.node, TypedExprNode::Var(name) if name == key)));
        assert!(poly.subtypes.is_empty());
        assert!(poly.function_kinds.bounds.is_empty());
        assert!(poly.capability_scheme.is_empty());
    }

    #[test]
    fn a_codomain_requirement_keeps_the_collection_and_its_key() {
        let source = indoc::indoc! {"
            pub def total(C, groups: C) => Int requires r: Iterable(C), forall (G: Codomain(r::Elements)) (s: Iterable(G), s::Elements <: _ |=> Int):
                sum([sum([x for x in grp]) for grp in groups])
        "};
        let poly = infer_definition_scheme(source, "total");
        assert_eq!(
            poly.requires.len(),
            2,
            "one Iterable requirement per collection"
        );
        assert!(poly.subtypes.is_empty());
        assert!(!poly.has_native_premises());
        let (requirement, app, collection, key) = poly
            .requires
            .iter()
            .find_map(|row| {
                let [Type::FamilyApp(app)] = row.args.as_slice() else {
                    return None;
                };
                let (collection, key) = app.lookup_arguments()?;
                (row.binders.len() == 2).then_some((row, app, collection, key))
            })
            .expect("the requirement quantifies over the collection and its key");
        let [(c, source), (k, keys)] = requirement.binders.as_slice() else {
            unreachable!("the lookup quantifies over two terms");
        };
        assert_eq!(&collection.ty, source);
        assert_eq!(&key.ty, keys);
        assert!(matches!(&collection.node, TypedExprNode::Var(name) if name == c));
        assert!(matches!(&key.node, TypedExprNode::Var(name) if name == k));
        assert!(matches!(keys, Type::CollectionProjection(p)
            if p.part == crate::ccl::ty::CollectionPart::Keys && p.term.ty == *source
                && matches!(&p.term.node, TypedExprNode::Var(name) if name == c)));
        assert!(poly.params.iter().all(|p| p.param.id != app.param.id));
    }

    #[test]
    fn an_uncalled_definition_keeps_the_maps_key_type_in_its_result_scheme() {
        let poly = infer_definition_scheme(
            indoc::indoc! {r#"
                pub type Index(K):
                    index(FullMap(K, Int))
                pub def repack(K, entries: FullMap(K, Int)):
                    Index::index(entries)
            "#},
            "repack",
        );
        let [key] = poly.params.as_slice() else {
            panic!("expected only the key parameter");
        };
        let key = Type::Param(Rc::clone(&key.param));
        let Type::Fun {
            domain, codomain, ..
        } = &poly.body
        else {
            panic!("expected a function");
        };
        assert_eq!(domain.domain().as_ref(), Some(&key));
        let Type::Nominal(index, args) = codomain.former() else {
            panic!(
                "expected the nominal result Index, got {codomain:?} with {} subtype premises",
                poly.subtypes.len()
            );
        };
        assert_eq!(index.spelled(), "main::Index");
        assert_eq!(args.as_slice(), std::slice::from_ref(&key));
        assert!(poly.subtypes.is_empty());
    }

    #[test]
    fn a_collection_lookup_does_not_leave_a_capability_premise() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                pub def total(xs):
                    sum([x for x in xs])
            "},
            "total",
        );
        let Type::Fun { capabilities, .. } = &poly.body else {
            panic!("expected a function");
        };
        assert!(
            capabilities.stated_set().is_some_and(|s| s.is_empty()),
            "{poly:?}"
        );
        assert!(poly.capability_scheme.is_empty());
    }

    #[test]
    fn an_inferred_trait_requirement_uses_the_functions_operand_type() {
        let poly = infer_definition_scheme(
            indoc::indoc! {"
                pub type Token = Int
                pub trait Act(T):
                    Does <: Effect
                    def act(t: T) => Int causes Does
                instance Act(Token):
                    def act(t):
                        1
                pub def call(x):
                    summon(Act(_))::act(x)
            "},
            "call",
        );
        let [requirement] = poly.requires.as_slice() else {
            panic!("expected one trait requirement");
        };
        let Type::Fun {
            domain,
            capabilities,
            ..
        } = &poly.body
        else {
            panic!("expected a function");
        };
        assert_eq!(
            requirement.args.as_slice(),
            std::slice::from_ref(domain.as_ref())
        );
        assert!(poly.subtypes.is_empty());
        assert!(poly.function_kinds.is_empty());
        let [(_, effect)] = requirement.effect_assoc.as_slice() else {
            panic!("expected the trait member's effect");
        };
        assert!(capabilities.stated_set().unwrap().params.contains(effect));
    }

    #[test]
    fn an_uncalled_definition_keeps_independent_callback_effects_in_its_scheme() {
        use std::collections::BTreeSet;

        let poly = infer_definition_scheme(
            indoc::indoc! {r#"
                pub def both(f: (Int => Int causes _), g: (Int => Int causes _), x: Int):
                    g(f(x))
            "#},
            "both",
        );
        let Type::Fun { domain, .. } = &poly.body else {
            panic!("expected a function");
        };
        let Type::Tuple(arguments) = domain.as_ref() else {
            panic!("expected the two callbacks and an integer");
        };
        let [f, g, _] = arguments.as_slice() else {
            panic!("expected the two callbacks and an integer");
        };
        let effects = |ty: &Type| {
            let Type::Fun { capabilities, .. } = ty else {
                panic!("expected a function with a capability clause");
            };
            let clause = capabilities
                .stated_set()
                .unwrap_or_else(|| panic!("expected a capability clause, got {capabilities:?}"));
            assert!(clause.causes.is_empty());
            clause
                .params
                .iter()
                .filter(|p| p.of_causes)
                .map(|p| p.param.id)
                .collect::<BTreeSet<_>>()
        };
        let f_effects = effects(f);
        let g_effects = effects(g);
        assert_eq!(f_effects.len(), 1);
        assert_eq!(g_effects.len(), 1);
        assert!(f_effects.is_disjoint(&g_effects));
        assert_eq!(effects(&poly.body), &f_effects | &g_effects);
    }

    #[test]
    fn an_alias_keeps_the_checked_contract_of_its_definition() {
        let (program, checked, mut contracts) = infer_module_contracts(indoc::indoc! {"
            pub def apply_twice(f, value, call: Bool):
                f(f(value)) if call else 0
            pub alias = apply_twice
        "});
        assert!(
            checked.errors.is_empty(),
            "{}",
            render_errors(&checked.errors, program.sources())
        );
        let (Some(Contract(Type::Poly(definition))), Some(Contract(Type::Poly(alias)))) =
            (contracts.remove("apply_twice"), contracts.remove("alias"))
        else {
            panic!("expected the definition and its alias to have public contracts");
        };
        assert!(
            definition == alias,
            "the alias has {} type parameters and {} subtype premises, the definition has {} and {}",
            alias.params.len(),
            alias.subtypes.len(),
            definition.params.len(),
            definition.subtypes.len(),
        );
    }

    #[test]
    fn a_failed_module_retains_only_established_export_contracts() {
        let (program, checked, contracts) = infer_module_contracts(indoc::indoc! {r#"
            pub def healthy(x: Int) => Int:
                x
            pub def generic(x):
                x
            pub known: Int = 1
            pub bad = [1, "a"]
            pub def broken(x):
                (x + 1, x + "s")
            pub def declared(x: Int) => String:
                x
            pub def indirect(x):
                broken(x)
            pub alias = indirect
            pub def partial(x: Int, y):
                bad
            pub def dependent(x: Int) => String:
                ignored = indirect
                "s"
        "#});
        assert_eq!(
            checked.errors.len(),
            3,
            "{}",
            render_errors(&checked.errors, program.sources())
        );
        assert!(!checked.errors.iter().any(|error| {
            program.sources().text(program.sources().root())
                [error.span().unwrap().start..error.span().unwrap().end]
                .starts_with("pub def healthy")
        }));
        assert_eq!(contracts.len(), 5, "{contracts:?}");
        assert_eq!(contracts["dependent"].written(&[]), "Int => String");
        let Contract(Type::Poly(generic)) = &contracts["generic"] else {
            panic!("the identity function has a polymorphic contract");
        };
        let [parameter] = generic.params.as_slice() else {
            panic!("the identity function has one type parameter");
        };
        let name = &parameter.param.spelling;
        assert_eq!(
            contracts["generic"].written(&[]),
            format!("forall ({name}) {name} => {name}")
        );
        assert_eq!(contracts["healthy"].written(&[]), "Int => Int");
        assert_eq!(contracts["known"].written(&[]), "Int");
        assert_eq!(contracts["declared"].written(&[]), "Int => String");
    }

    #[test]
    fn default_context_has_no_open_sources() {
        assert!(GlobalContext::new().sources_and_sinks.sources.is_empty());
    }

    /// Driver that runs `compile_program` for an error-only test, returning
    /// the collected error list. Discards the program — these tests only
    /// care about which errors surface.
    fn compile_err(program: &LoadedProgram) -> Vec<CompileError> {
        let mut ctx = GlobalContext::default();
        let consumer: Box<dyn Consumer> = Box::new(|| {});
        match compile_program(&mut ctx, program, consumer) {
            Ok(_) => panic!("expected compile error, got success"),
            Err(errs) => errs,
        }
    }

    /// Driver for the canary below: compile and unwrap.
    fn compile_ok(code: &str) -> CompiledProgram {
        let mut ctx = GlobalContext::default();
        let consumer: Box<dyn Consumer> = Box::new(|| {});
        compile_program(&mut ctx, &LoadedProgram::test(code), consumer).expect("compiles")
    }

    /// Lowering's own recording overhead, measured rather than gated.
    ///
    /// The lowering session installs in every build, recording at leaf grain
    /// (an ordinary mint opens no frame, so `on_mint` stays a no-op) plus a copy
    /// frame per uncurry / compare-chain site, followed by one O(nodes) fold.
    /// This times a representative compile so a regression in that overhead is
    /// observable. Nothing is asserted.
    ///
    /// Run manually, in release, which is the meaningful configuration:
    /// `cargo test --release -- --ignored lowering_session_cost_canary --nocapture`.
    #[test]
    #[ignore = "measurement hook (not a gate); run manually with --release --nocapture"]
    fn lowering_session_cost_canary() {
        use std::time::Instant;
        // A program exercising leaf recording (arithmetic/loop plumbing) plus a
        // copy frame (the chained comparison's shared operand).
        let code = indoc::indoc! {r#"
            x := 0
            for i in [1, 2, 3]:
                x += i
            1 < x < 3
            x
            "#};
        let iters = 2_000u32;
        let start = Instant::now();
        for _ in 0..iters {
            let _ = compile_ok(code);
        }
        let elapsed = start.elapsed();
        eprintln!(
            "lowering-session canary: {iters} compiles in {elapsed:?} \
             ({:?}/compile)",
            elapsed / iters,
        );
    }

    #[test]
    fn rendered_errors_have_exact_format() {
        let code = indoc::indoc! {r#"
            x = 1 +
            y = {a: 1}
            y
            "#};
        let loaded = LoadedProgram::test(code);
        let errs = compile_err(&loaded);
        let out = render_errors(&errs, loaded.sources());
        let expected = "\
Error: parse error
   ╭─[<test>:1:8]
   │
 1 │ x = 1 +
   │ ───┬─┬─┬
   │    ╰────── while parsing statement
   │      │ │
   │      ╰──── while parsing expression
   │        │
   │        ╰── found 'newline', expected expression, '-', or '&'
───╯
Error: lowering error
   ╭─[<test>:2:5]
   │
 2 │ y = {a: 1}
   │     ───┬──
   │        ╰──── `{…}` is type syntax (a record type `{name: T}`); a record value is written `(name=value)`
───╯
";
        let normalize = |s: &str| -> String {
            s.lines()
                .map(|l| l.trim_end())
                .collect::<Vec<_>>()
                .join("\n")
                + "\n"
        };
        assert_eq!(
            normalize(&out),
            normalize(expected),
            "actual rendered output:\n{out}"
        );
    }

    /// Resolution: a deliberate type error carries a blame node
    /// whose provenance resolves to a source span. `1 and 2` constrains the
    /// integer literal against `and`'s `Bool` operand during pass-1 emission,
    /// so the blame node is that pass-1 emit site and its id round-trips
    /// through the lowering projection (`SourceProjection`, keyed by `NodeId`)
    /// to a span over the offending expression.
    ///
    /// (`1 + "a"` reaches the same outcome by the other route: its `Int`/`String`
    /// collision surfaces in pass-2 coalesce, which blames per error — see
    /// `coalesce_error_carries_resolved_span`.)
    #[test]
    fn infer_error_carries_resolved_span() {
        let code = "1 and 2\n";
        let loaded = LoadedProgram::test(code);
        let errs = compile_err(&loaded);
        let (error, span) = errs
            .iter()
            .find_map(|e| match e {
                CompileError::Infer { error, span, .. } => Some((error, *span)),
                _ => None,
            })
            .unwrap_or_else(|| panic!("expected an Infer error, got: {errs:?}"));
        assert!(
            matches!(error, InferError::TypeMismatch { .. }),
            "expected a pass-1 TypeMismatch, got {error:?}"
        );
        let pointed = &code[span.start..span.end];
        assert!(
            pointed.contains("and"),
            "span {span:?} should cover the offending expression, points at {pointed:?}"
        );
    }

    /// The pass-2 counterpart: a collision the emitter accepts and *coalesce*
    /// rejects still resolves to a span.
    ///
    /// `1 + "a"` constrains one variable against both `Int` and `String`, which
    /// only fails when the bounds are resolved — so this is the accumulating
    /// walk's blame path (`CoalesceCtx::current_node`, stamped by `coalesce_node`),
    /// not emission's. Coalesce blames per error, so each of several errors
    /// renders with its own source context.
    #[test]
    fn coalesce_error_carries_resolved_span() {
        let code = "1 + \"a\"\n";
        let loaded = LoadedProgram::test(code);
        let errs = compile_err(&loaded);
        let span = errs
            .iter()
            .find_map(|e| match e {
                CompileError::Infer { span, .. } => Some(*span),
                _ => None,
            })
            .unwrap_or_else(|| panic!("expected an Infer error, got: {errs:?}"));
        let pointed = &code[span.start..span.end];
        assert_eq!(
            pointed, "1 + \"a\"",
            "the blame is the node whose coalesce rule raised the error — here the \
             `+` application over both operands, not the whole program or nothing"
        );
    }

    /// An unbound variable (the canonical pass-1 emit error) also resolves to
    /// its single-token source span.
    #[test]
    fn unbound_variable_carries_resolved_span() {
        let code = "y\n";
        let loaded = LoadedProgram::test(code);
        let errs = compile_err(&loaded);
        let (error, span) = errs
            .iter()
            .find_map(|e| match e {
                CompileError::Infer { error, span, .. } => Some((error, *span)),
                _ => None,
            })
            .unwrap_or_else(|| panic!("expected an Infer error, got: {errs:?}"));
        assert!(matches!(error, InferError::UnboundVariable(_)));
        assert_eq!(
            span,
            Span::new(loaded.sources().root(), 0, 1),
            "the use of `y` spans byte offsets 0..1"
        );
    }

    /// The requirement sweep is a *third* blame path, beside emission's and
    /// coalesce's, and it resolves to a span like both of them.
    ///
    /// It needs its own because it raises before coalesce and about a **place**, which
    /// is not always some node's type: where a value's occurrences are split across
    /// variables, the conflict sits at an interior place that only a *bound* reaches.
    /// Blame is structural and does not follow bounds, so no node's type names a
    /// variable standing there — which is why the failure offers the variable the walk
    /// started from as well, and why both spellings below can name the lambda.
    ///
    /// Both are pinned because they are the same program: whether the parameters are
    /// curried decides whether the place is interior, and the diagnostic must not
    /// notice. Each case also puts a binding *before* the offending one, so the tree
    /// root's own span is not the expected answer — without that, a blame path that had
    /// silently collapsed to the root would still look correct here.
    #[rstest]
    #[case::curried(
        indoc::indoc! {r#"
            g = 2
            f = \a -> (a + 1, a + "s")
            g
            "#},
        "\\a -> (a + 1, a + \"s\")"
    )]
    #[case::uncurried(
        indoc::indoc! {r#"
            g = 2
            f = \a, b -> (a + 1, a + "s")
            g
            "#},
        "\\a, b -> (a + 1, a + \"s\")"
    )]
    fn unsatisfiable_operand_carries_resolved_span(#[case] code: &str, #[case] expected: &str) {
        let loaded = LoadedProgram::test(code);
        let errs = compile_err(&loaded);
        let (error, span) = errs
            .iter()
            .find_map(|e| match e {
                CompileError::Infer { error, span, .. } => Some((error, *span)),
                _ => None,
            })
            .unwrap_or_else(|| panic!("expected an Infer error, got: {errs:?}"));
        assert!(
            matches!(error, InferError::UnsatisfiableOperand { .. }),
            "expected the sweep's own error, got {error:?}"
        );
        assert_eq!(
            &code[span.start..span.end],
            expected,
            "blame must land on a node enclosing the conflict, never the whole program \
             and never nothing",
        );
    }

    /// An error inference raises inside a comprehension's encoding resolves to
    /// the same span whether or not the compile captures provenance:
    /// `compile_program` resolves the encoding's nodes through the table,
    /// [`compile_to`] through the comprehension phase's derivation log
    /// ([`Blame::derive`]). `element` is raised at the element, whose binder the
    /// generator typed before it; `guard` is raised at the cast, the encoding's
    /// root, which keeps the comprehension's id.
    #[rstest]
    #[case::element("[x + \"a\" for x in [1, 2]]\n", 1, 8)]
    #[case::guard("[x for x in [1, 2] if x]\n", 0, 24)]
    fn a_comprehension_error_resolves_alike_with_and_without_recording(
        #[case] code: &str,
        #[case] start: usize,
        #[case] end: usize,
    ) {
        let program = LoadedProgram::test(code);
        let expected = Span::new(program.sources().root(), start, end);
        let first_span = |errs: Vec<CompileError>| {
            errs.iter()
                .find_map(CompileError::span)
                .unwrap_or_else(|| panic!("expected a spanned error, got: {errs:?}"))
        };
        let recorded = first_span(compile_err(&program));
        let unrecorded = first_span(
            GlobalContext::default()
                .sources_and_sinks()
                .compile_to(&program, Phase::Planning)
                .expect_err("expected a compile error"),
        );
        assert_eq!(recorded, expected, "with recording");
        assert_eq!(unrecorded, expected, "without recording");
    }

    /// Without recording, an error inference raises at a node it minted
    /// resolves to the node enclosing it in the tree. `compile_program`
    /// resolves that node through the provenance table, to the element `x`.
    /// [`compile_to`] has no table and the node is in neither projection, so
    /// `enclosing` finds the comprehension, whose type slot holds the filter's
    /// predicate.
    ///
    /// Inference mints the failing node, not the comprehension phase.
    ///
    /// TODO: give inference's mints a projection that is always on,
    /// as the comprehension phase's have (`design/provenance.md`,
    /// "The derivation log"), and pin the element's span here
    /// instead.
    #[test]
    fn an_inference_minted_blame_node_falls_back_to_its_enclosing_node_without_recording() {
        let code = indoc::indoc! {r#"
            xs = [1, 2]
            [x for x in xs if x > "a"]
            "#};
        let program = LoadedProgram::test(code);
        let errs = GlobalContext::default()
            .sources_and_sinks()
            .compile_to(&program, Phase::Planning)
            .expect_err("expected a compile error");
        let span = errs
            .iter()
            .find_map(CompileError::span)
            .unwrap_or_else(|| panic!("expected a spanned error, got: {errs:?}"));
        let comprehension = "[x for x in xs if x > \"a\"]";
        let start = code.find(comprehension).unwrap();
        assert_eq!(
            span,
            Span::new(program.sources().root(), start, start + comprehension.len())
        );
    }

    /// Every rejection a pass after lowering raises points at the source of what
    /// it rejects. Each case is one phase's check, and one of its errors' spans
    /// covers exactly the `nth` occurrence of `expected` in `code`.
    #[rstest]
    #[case::write_to_an_immutable(indoc::indoc! {r#"
        x = 1
        x += 2
        x
        "#}, "x += 2", 0)]
    #[case::borrow_outside_a_call(indoc::indoc! {r#"
        def g(n):
            z := n
            &z
        g(5)
        "#}, "&z", 0)]
    // An undetermined type is reported at the innermost node holding it, the first read of `x`.
    #[case::ambiguous_program(indoc::indoc! {r#"
        f = \x -> [x, x]
        f
        "#}, "x", 1)]
    #[case::used_after_await_final(
        indoc::indoc! {"
            a: Cell(Int) := 0
            for x in [1, 2]:
                with begin():
                    a := a + x
            await_final(a) + await_final(a)
        "},
        "await_final(a)",
        1
    )]
    #[case::used_after_await_final_with_caret_operators(
        indoc::indoc! {"
            a: Cell(Int) := 0
            for x in [1, 2]:
                with begin():
                    a := a ^+ x
            await_final(a) ^+ await_final(a)
        "},
        "await_final(a)",
        1
    )]
    #[case::feed_defined_twice(
        indoc::indoc! {"
            x: Feed(_)
            x <<= [1]
            x <<= [2]
            x
        "},
        "x <<= [2]",
        0
    )]
    #[case::feed_defined_in_a_loop(
        indoc::indoc! {"
            x: Feed(_)
            for i in [1, 2]:
                x <<= [i]
            x
        "},
        "x <<= [i]",
        0
    )]
    #[case::feed_fed_and_defined(
        indoc::indoc! {"
            x: Feed(_)
            x << 1
            x <<= [2]
            x
        "},
        "x <<= [2]",
        0
    )]
    #[case::feed_never_fed(
        indoc::indoc! {"
            x: Feed(_)
            x
        "},
        "x: Feed(_)",
        0
    )]
    #[case::two_undetermined_parameters(
        indoc::indoc! {r"
            f = \x -> \y -> (x, y)
            f
        "},
        "y",
        1
    )]
    fn a_rejection_after_lowering_points_at_its_source(
        #[case] code: &str,
        #[case] expected: &str,
        #[case] nth: usize,
    ) {
        let (start, _) = code
            .match_indices(expected)
            .nth(nth)
            .unwrap_or_else(|| panic!("{expected:?} occurs fewer than {} times", nth + 1));
        let expected_span = Span::new(FileId::ROOT, start, start + expected.len());
        let loaded = LoadedProgram::test(code);
        let errs = compile_err(&loaded);
        let spans: Vec<Span> = errs
            .iter()
            .map(|e| {
                e.span()
                    .unwrap_or_else(|| panic!("a rejection is not an internal error: {e:?}"))
            })
            .collect();
        assert!(
            spans.contains(&expected_span),
            "no error spans bytes {start}..{} ({expected:?}):\n{}",
            start + expected.len(),
            render_errors(&errs, loaded.sources())
        );
    }

    /// Emission recovers at each statement: every failing statement reports, in
    /// source order, and a binding whose definition failed reports nothing more at
    /// its uses, even where a rule needs the value's shape as it emits (`m[1]`). An
    /// exact annotation binds its name at the declared type, so a use of it
    /// still reports. `expected` is the text each error's span covers.
    #[rstest]
    #[case::two_definitions(
        indoc::indoc! {"
            x = foo + 1
            y = bar + 2
            x + y
        "},
        &["foo", "bar"]
    )]
    #[case::two_mismatches(
        indoc::indoc! {r#"
            x = 1 + "a"
            y = 2 + "b"
            x
        "#},
        &["1 + \"a\"", "2 + \"b\""]
    )]
    #[case::uses_of_a_failed_definition(
        indoc::indoc! {"
            x = foo
            y = x + 1
            z = not x
            m = bar
            v = m[1]
            y
        "},
        &["foo", "bar"]
    )]
    #[case::uses_of_an_annotated_failed_definition(
        indoc::indoc! {r#"
            x: Int = foo
            y = x + "a"
            y
        "#},
        &["foo", "x + \"a\""]
    )]
    #[case::a_polymorphic_annotation_whose_bound_fails(
        indoc::indoc! {r#"
            g: forall (T <: {Int where _ > zz}) T => T = \x -> x
            y = g(1) + 1
            z = 2 + "t"
            y
        "#},
        &["zz", "2 + \"t\""]
    )]
    #[case::a_failed_annotation(
        indoc::indoc! {r#"
            x: Int = "s"
            y = x + 1
            z = 2 + "t"
            y
        "#},
        // The mismatch reports at the annotation the statement writes.
        &["Int", "2 + \"t\""]
    )]
    #[case::a_mutable_seed(
        indoc::indoc! {r#"
            a := foo
            for i in [1, 2]:
                a := a + i
            b = 1 + "s"
            a
        "#},
        &["foo", "1 + \"s\""]
    )]
    #[case::a_statement(
        indoc::indoc! {r#"
            acc := 0
            for i in nope:
                acc := acc + i
            b = 1 + "s"
            acc
        "#},
        &["nope", "1 + \"s\""]
    )]
    fn emission_reports_every_failing_statement(#[case] code: &str, #[case] expected: &[&str]) {
        let loaded = LoadedProgram::test(code);
        let errs = compile_err(&loaded);
        let pointed: Vec<&str> = errs
            .iter()
            .map(|e| {
                let span = e.span().expect("an inference error carries a span");
                &code[span.start..span.end]
            })
            .collect();
        assert_eq!(
            pointed,
            expected,
            "{}",
            render_errors(&errs, loaded.sources())
        );
    }

    /// Lowering reports its errors in source order, though it lowers a block's
    /// statements last to first.
    #[test]
    fn lowering_errors_report_in_source_order() {
        let code = indoc::indoc! {r#"
            a: Frob = 1
            b: Blarg = 2
            a + b
            "#};
        let loaded = LoadedProgram::test(code);
        let messages: Vec<String> = compile_err(&loaded)
            .iter()
            .map(CompileError::message)
            .collect();
        assert_eq!(
            messages,
            [
                "unknown type annotation: Frob",
                "unknown type annotation: Blarg"
            ]
        );
    }

    /// An empty file has no character for a label to sit on, so the message
    /// joins the title rather than being dropped with the label.
    #[test]
    fn an_empty_program_renders_its_message() {
        let loaded = LoadedProgram::test("");
        let out = render_errors(&compile_err(&loaded), loaded.sources());
        assert_eq!(
            out.trim_end(),
            "Error: lowering error: empty program: file contains no top-level statements"
        );
    }

    /// A label holds the message's first line; the rest follow the report, so a
    /// multi-line message leaves the report's frame whole.
    #[test]
    fn a_multi_line_message_follows_its_report() {
        let code = "x = 1\n";
        let loaded = LoadedProgram::test(code);
        let error = CompileError::Unsupported {
            message: "first line\n  second line".to_string(),
            span: Span::new(loaded.sources().root(), 0, 1),
            related: Vec::new(),
        };
        let out = error.render(loaded.sources());
        let (report, detail) = out.split_once("───╯\n").expect("a framed report");
        assert!(report.contains("first line"), "{out}");
        assert!(!report.contains("second line"), "{out}");
        assert_eq!(detail, "  second line\n");
    }

    /// An internal compiler error names the phase that failed and points at no
    /// source.
    #[test]
    fn an_internal_error_renders_without_a_label() {
        let loaded = LoadedProgram::test("x = 1\n");
        let error = CompileError::Internal {
            stage: "lambdaElim",
            message: "a `Case` with a guard".to_string(),
        };
        assert_eq!(error.span(), None);
        assert_eq!(
            error.render(loaded.sources()).trim_end(),
            "Error: internal compiler error in lambdaElim: a `Case` with a guard"
        );
    }

    /// A diagnostic after a multi-byte character names the column of its own
    /// text: `1 and 2` starts at byte 11 but is the 11th character, and ariadne
    /// reading the offset as a character index would report column 12.
    #[test]
    fn a_diagnostic_after_a_multibyte_character_names_its_column() {
        let code = indoc::indoc! {r#"
            s = ("é", 1 and 2)
            s
            "#};
        let loaded = LoadedProgram::test(code);
        let out = render_errors(&compile_err(&loaded), loaded.sources());
        assert!(out.contains("<test>:1:11"), "{out}");
    }

    /// Terminal rendering: an inference error renders as an ariadne report with
    /// the source line and an underline.
    #[test]
    fn infer_error_renders_with_source_context() {
        let code = "1 and 2\n";
        let loaded = LoadedProgram::test(code);
        let errs = compile_err(&loaded);
        let out = render_errors(&errs, loaded.sources());
        // ariadne report markers: the source line, the file:line:col header,
        // and box-drawing for the underline/gutter.
        assert!(
            out.contains("<test>:1") && out.contains("1 and 2") && out.contains('│'),
            "expected an ariadne report with source context; got:\n{out}"
        );
    }

    /// A parser-recoverable error in one statement does not stop us from
    /// running lowering and reporting lowering errors elsewhere. Both phases'
    /// errors come back in a single `Vec<CompileError>`.
    #[test]
    fn parse_error_does_not_suppress_later_lowering_errors() {
        // Statement 1 has a syntax error (parser recovers at the next
        // newline); statement 2 is a brace record in value position, which
        // parses but lowering rejects (braces are type syntax). We must see
        // both phases' errors in the result.
        let code = indoc::indoc! {r#"
            x = (1 +)
            y = {a: 1}
            y
            "#};
        let loaded = LoadedProgram::test(code);
        let errs = compile_err(&loaded);
        let has_parse = errs.iter().any(|e| matches!(e, CompileError::Parse(_)));
        let has_lower = errs.iter().any(|e| matches!(e, CompileError::Lower(_)));
        assert!(
            has_parse && has_lower,
            "expected at least one Parse and one Lower error, got: {errs:?}"
        );
    }

    /// Multiple parse errors in one file all flow through, one
    /// `CompileError::Parse` per `ParseError`.
    #[test]
    fn multiple_parse_errors_all_surface() {
        let code = indoc::indoc! {r#"
            x = 1 +
            y = 2 *
            1
            "#};
        let loaded = LoadedProgram::test(code);
        let errs = compile_err(&loaded);
        let parse_count = errs
            .iter()
            .filter(|e| matches!(e, CompileError::Parse(_)))
            .count();
        assert!(
            parse_count >= 2,
            "expected at least 2 parse errors, got {parse_count}: {errs:?}"
        );
    }

    /// A lexical error does not stop parsing: the unclosed bracket on the first
    /// line and the grammar error on the third both come back.
    #[test]
    fn lex_and_parse_errors_both_surface() {
        let code = indoc::indoc! {r#"
            x = f(1, 2
            y = 2
            z = 3 +
            y
            "#};
        let errs = compile_err(&LoadedProgram::test(code));
        let lex = errs
            .iter()
            .filter(|e| matches!(e, CompileError::Parse(ParseError::Lex(_))))
            .count();
        let grammar = errs
            .iter()
            .filter(|e| matches!(e, CompileError::Parse(ParseError::Parse(_))))
            .count();
        assert_eq!((lex, grammar), (1, 1), "{errs:?}");
    }

    /// Lowering also recovers per top-level statement: if two distinct
    /// statements each carry a lowering-rejected construct, both errors come
    /// back instead of just the first.
    #[test]
    fn multiple_lowering_errors_all_surface() {
        let code = indoc::indoc! {r#"
            x = {a: 1}
            y = {b: 2}
            y
            "#};
        let loaded = LoadedProgram::test(code);
        let errs = compile_err(&loaded);
        let lower_count = errs
            .iter()
            .filter(|e| matches!(e, CompileError::Lower(_)))
            .count();
        assert!(
            lower_count >= 2,
            "expected at least 2 lowering errors, got {lower_count}: {errs:?}"
        );
    }

    /// A pure parse-error file (no extra lowering issues) reports only its
    /// parse errors — no spurious lowering error from the `Expr::Error`
    /// recovery placeholder bubbling up.
    #[test]
    fn parse_recovery_placeholders_dont_produce_lowering_errors() {
        let code = indoc::indoc! {r#"
            x = (1 +)
            1
            "#};
        let loaded = LoadedProgram::test(code);
        let errs = compile_err(&loaded);
        let lower_count = errs
            .iter()
            .filter(|e| matches!(e, CompileError::Lower(_)))
            .count();
        assert_eq!(
            lower_count, 0,
            "lowering errors should be silent on parse-recovery placeholders, got: {errs:?}"
        );
        let parse_count = errs
            .iter()
            .filter(|e| matches!(e, CompileError::Parse(_)))
            .count();
        assert!(
            parse_count >= 1,
            "expected at least 1 parse error: {errs:?}"
        );
    }

    /// `enclosing` finds the node carrying a type slot for an id inside that slot's
    /// predicate, for every slot `walk_type_slots` reaches: here a `Cast` target and
    /// a `Transact`'s domain, neither of which is a node's own type or annotation.
    #[test]
    fn enclosing_reaches_predicates_in_every_type_slot() {
        use crate::ccl::{BaseType, Lit, Refinement};
        fn refined() -> (Type, NodeId) {
            let predicate = Expr::lit(Lit::Bool(true));
            let id = predicate.node_id();
            let ty = Type::refined_one(
                Type::Base(BaseType::Int),
                Refinement::born(crate::ccl::ty::HeldTerm::new(predicate)),
            );
            (ty, id)
        }

        let (target, in_target) = refined();
        let cast = Expr::cast(Expr::lit(Lit::int(5)), target);
        let root = Expr::let_bind("x", Occurrence::mint(), Expr::lit(Lit::int(1)), cast);
        let TypedExprNode::Let { body, .. } = &root.node else {
            unreachable!()
        };
        assert_eq!(
            enclosing(&root, in_target),
            Some(vec![root.node_id(), body.node_id()]),
            "a predicate in a `Cast` target is enclosed by the `Cast`"
        );

        let (domain, in_domain) = refined();
        let txn = Expr::new(TypedExprNode::Transact {
            keys: Vec::new(),
            writers: Vec::new(),
            domain,
            parameter: None,
        });
        assert_eq!(
            enclosing(&txn, in_domain),
            Some(vec![txn.node_id()]),
            "a predicate in a `Transact`'s domain is enclosed by the `Transact`"
        );
    }
}
