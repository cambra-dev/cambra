//! CHL AST → CCL lowering.
//!
//! Translates [`crate::chl_parser::ast`] nodes into [`crate::ccl::Expr`] trees.
//! This is a structural lowering only — no type inference, no operator-graph
//! construction, and no subscription. The resulting CCL tree can be inspected
//! and tested independently before being type-checked and compiled.
//!
//! # Supported constructs
//!
//! | CHL syntax | CCL output |
//! |--------------|-----------|
//! | Integer / string / bool literals, and `()` | [`TypedExprNode::Lit`] |
//! | Variable references | [`TypedExprNode::Var`] |
//! | Binary arithmetic (`+`, `-`, `*`, `//`) | [`TypedExprNode::BinOp`] |
//! | Comparison operators (`==`, `!=`, `<`, `<=`, `>`, `>=`) | [`TypedExprNode::BinOp`] |
//! | Chained comparisons (`a < b < c`) | nested [`TypedExprNode::BinOp`] with `and` |
//! | Boolean operators (`and`, `or`) | left-folded [`TypedExprNode::BinOp`] chain |
//! | List literals `[e0, e1, ...]` | [`TypedExprNode::List`] |
//! | List comprehensions and generator expressions | [`TypedExprNode::Comprehension`] |
//! | Assignment + expression blocks | nested [`TypedExprNode::Let`] |
//! | Augmented assignment `x op= e` | [`TypedExprNode::MutWrite`] of `x op e` |
//! | Calls to builtins ([`chl_parser::builtins::SURFACE_BUILTINS`]) | per builtin, in `lower_call` (`exprs.rs`), the `with` block, and the sink declarations |
//! | Lambda expressions `\x -> body`, `\x, y -> body` | single [`TypedExprNode::Lambda`] (tupled param when multi-arg) |
//! | Unary negation (`-x`) | [`TypedExprNode::UnaryOp`] with [`crate::ccl::UnaryOpKind::Neg`] |
//! | Boolean negation (`not x`) | [`TypedExprNode::UnaryOp`] with [`crate::ccl::UnaryOpKind::Not`] |
//! | Single-arg call `f(a)` | [`TypedExprNode::Apply`] |
//! | Multi-arg call `f(a, b, ...)` | [`TypedExprNode::Apply`] with a tupled argument |
//! | Annotated assignment `x: T = expr` | [`TypedExprNode::Let`] with [`crate::ccl::TypedBinding::user_annotation`] set |
//! | Regular functions `def f(x, y, ...): expr` | [`TypedExprNode::Let`] + single [`TypedExprNode::Lambda`] (tupled param when multi-arg) |
//! | Record values `(field=expr, ...)` | [`TypedExprNode::Record`] |
//! | Field access `r.field` | [`TypedExprNode::Apply`] with [`TypedExprNode::Proj`]`(`[`crate::ccl::ProjKey::Field`]`)` |
//! | Positional access `t.0` | [`TypedExprNode::Apply`] with [`TypedExprNode::Proj`]`(`[`crate::ccl::ProjKey::Index`]`)` |
//! | Proven collection lookup `c[k]!` | [`TypedExprNode::Apply`] — the same node as the call `c(k)` |
//! | The outputs of a program that binds a sink | a [`TypedExprNode::Record`] at the tail of the root `Let*` chain |
//!
//! `src/ccl/design/lowering.md`, "Lowering — CHL to CCL" specifies functions,
//! builtins, `if`/`match`, variants, annotations and the deferred operators in
//! detail. Generator functions lower as
//! `src/ccl/design/lowering.md`, "Generator functions and feed-only loops"
//! specifies. A construct with no lowering returns [`LoweringError::Unsupported`].
//!
//! # Name uniqueness
//!
//! This pass does not guarantee unique binding names. Reassignment of the
//! same variable (`x = 1; x = 2`) produces nested [`TypedExprNode::Let`] nodes that shadow
//! each other (`let x = 1 in let x = 2 in ...`). The semantics are correct for
//! sequential code — the inner `let` evaluates its value expression in the outer
//! scope before the shadowing takes effect — but the same name may appear at
//! multiple binding sites in the resulting tree.
//!
//! Lowering itself does not α-rename — unlike SSA or ANF conversion it keeps
//! the tree shape un-normalized, preserving structure for optimization passes.
//! Binder *identity* is handled immediately afterwards by
//! [`crate::ccl::uniquify`], which mints a fresh [`crate::ccl::Name`] uid per
//! binding site without touching the tree shape.
//!
//! # Module layout
//!
//! This module defines the pass's public surface and its shared
//! [`LoweringContext`]; the submodules implement the lowering rules:
//!
//! - [`stmts`] — statement-block lowering (`Let` chains, `if`/`else`, sink-declaration
//!   dispatch, mutation-loop dispatch).
//! - [`exprs`] — per-[`ChlExpr`] expression lowering (binops, comparisons,
//!   boolean ops, calls, unary ops, feeds, defines, constants).
//! - [`functions`] — lambda / `def` / parameter lowering (uncurrying).
//! - [`loops`] — `for`-loop, generator, and mutation-accumulation-loop lowering.
//! - [`comprehension`] — list-comprehension and generator-expression lowering.
//! - [`sinks`] — recognizing a sink-declaring statement, and refusing one outside the
//!   top-level block.
//! - [`http`] — HTTP `@Builtin` declarations and route registration.
//! - [`nominal`] — lowering `type` declarations and binding their constructors.
//! - [`modules`] — lowering a program of several modules, each lowered once and each
//!   run of it created from that lowering.
//! - [`module_syntax`] — refusing module syntax that parses and does not lower yet, and
//!   the placement rules of module statements.
//! - [`transactions`] — `with begin():` transaction-block lowering, standalone and as a
//!   loop body.
//! - `test_sink` — `out = test_sink()` recognition and lowering, built only under
//!   `cfg(test)`.

use crate::ccl::Label;
use crate::ccl::Occurrence;
use crate::ccl::RecordEntry;
use std::{
    cell::RefCell,
    collections::{HashMap, HashSet},
    rc::Rc,
    sync::Arc,
};

use crate::{
    ccl::{
        Branch, Expr, Lit, Name, RunPath, SharedHoleMint, Type, TypedExprNode,
        module_type::AliasType,
        nominal::NominalDecl,
        provenance::{Nature, RewriteLabel},
    },
    chl_parser::ast::{
        Expr as ChlExpr, Lit as ChlLit, Module as ChlModule, RecordField, Span, Spanned,
        Stmt as ChlStmt, VariantPayload as ChlVariantPayload,
    },
    interpreter::{
        DataSink,
        http_server::{EventServer, SharedHttpServer, UnopenedRoute, UnopenedRouteSink},
    },
};
use smol_str::SmolStr;

mod clauses;
mod comprehension;
pub(in crate::ccl) mod constants;
mod deferred;
mod exprs;
mod functions;
mod http;
mod loops;
mod module_syntax;
pub mod modules;
mod nominal;
mod sinks;
mod stdio;
mod stmts;
#[cfg(test)]
mod test_sink;
mod traits;
mod transactions;

pub(crate) use functions::OUTPUT_BINDER;
pub(crate) use stmts::TUPLE_ASSIGNMENT_LABEL;
/// The names a type alias may not rebind, re-exported so the test that pins the
/// refusal iterates the same source [`is_builtin_type_name`] reads.
pub use stmts::{RESERVED_TYPE_NAMES, is_builtin_type_name};
#[cfg(test)]
pub use traits::std_instances;

// Pull every submodule's `pub(super)` helpers into the `lower` namespace so
// that sibling submodules can reach them via `use super::*`. The external
// `crate::ccl::lower::…` surface (`LoweringContext`, `LoweringError`,
// `LoweringResult`, `lower_expr`, `http_requests_source_name`)
// is defined directly in this module as `pub`, so these imports stay private
// — there is nothing public left to re-export onward.
use comprehension::*;
use exprs::*;
use functions::*;
use http::*;
use loops::*;
use sinks::*;
use stdio::*;
use stmts::*;
#[cfg(test)]
use test_sink::*;
use transactions::*;

// ---------------------------------------------------------------------------
// Error type
// ---------------------------------------------------------------------------

/// Errors that can occur during CHL → CCL lowering.
///
/// Carries the source span of the offending construct, which
/// [`crate::ccl::context::CompileError::render`] labels with the message.
#[derive(Debug, Clone, PartialEq)]
pub enum LoweringError {
    /// The AST node or construct is not yet supported by this lowering pass.
    Unsupported {
        /// Span of the offending construct (the [`Spanned<ChlExpr>`] /
        /// [`Spanned<ChlStmt>`] / sub-node that triggered the rejection).
        span: Span,
        /// Human-readable description of why the construct is unsupported.
        message: String,
        /// Other positions the message names, each with its label: the first declaration
        /// of a name declared twice.
        related: Vec<(Span, String)>,
        /// Whether a recovery placeholder contains this failure.
        stood_in: bool,
    },
    /// A program the language accepts and the compiler cannot compile yet, refused here
    /// rather than left to fail in a later phase: a compiler gap to fix, not a mistake in
    /// the program.
    Internal {
        /// Span of the construct the compiler cannot compile.
        span: Span,
        /// What the compiler does not handle.
        message: String,
        /// Other positions the message names, each with its label, as for `Unsupported`.
        related: Vec<(Span, String)>,
        /// Whether a recovery placeholder contains this failure.
        stood_in: bool,
    },
    /// A construct holding a part the parser could not read, which lowering cannot give a
    /// meaning: a type, where a declaration states one in full, or a statement in a block
    /// that takes only some kinds of statement, a loop's or a transaction's. It fails the
    /// construct as any lowering error does, and the parse error is what reports it, so the
    /// compile does not report it again ([`LoweringError::is_parse_hole`]).
    ParseHole {
        /// Span of the part the parser could not read.
        span: Span,
        /// Labels a caller adds, as for `Unsupported`; never shown.
        related: Vec<(Span, String)>,
        /// Whether a recovery placeholder contains this failure.
        stood_in: bool,
    },
    /// A member whose module has no usable declaration because of an earlier error.
    /// The containing statement recovers, and the module's error reports the cause.
    UnavailableMember {
        span: Span,
        related: Vec<(Span, String)>,
        stood_in: bool,
    },
}

impl std::fmt::Display for LoweringError {
    /// The error's own message, with no span or variant name — a single line, for
    /// a caller that renders the span itself (an ariadne report, a JSON
    /// diagnostic).
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            LoweringError::Unsupported { message, .. }
            | LoweringError::Internal { message, .. } => f.write_str(message),
            LoweringError::ParseHole { .. } => f.write_str("a part the parser could not read"),
            LoweringError::UnavailableMember { .. } => {
                f.write_str("a member unavailable because its module has errors")
            }
        }
    }
}

impl LoweringError {
    /// Construct an `Unsupported` lowering error at the given span.
    ///
    /// Convenience over the struct-init form so call sites read
    /// `LoweringError::unsupported(span, "...")` rather than the verbose
    /// `LoweringError::Unsupported { span, message: "...".into() }`.
    pub fn unsupported(span: Span, message: impl Into<String>) -> Self {
        LoweringError::Unsupported {
            span,
            message: message.into(),
            related: Vec::new(),
            stood_in: false,
        }
    }

    /// This error with `span` labelled `label` beside its primary span.
    pub fn with_related(mut self, span: Span, label: impl Into<String>) -> Self {
        self.related_mut().push((span, label.into()));
        self
    }

    /// Construct an `Internal` lowering error at the given span.
    pub fn internal(span: Span, message: impl Into<String>) -> Self {
        LoweringError::Internal {
            span,
            message: message.into(),
            related: Vec::new(),
            stood_in: false,
        }
    }

    /// This error contained by the recovery placeholder of its failed statement.
    fn with_stand_in(mut self) -> Self {
        *self.stand_in_mut() = true;
        self
    }

    /// Whether a recovery placeholder contains this failure.
    pub(crate) fn has_stand_in(&self) -> bool {
        match self {
            Self::Unsupported { stood_in, .. }
            | Self::Internal { stood_in, .. }
            | Self::ParseHole { stood_in, .. }
            | Self::UnavailableMember { stood_in, .. } => *stood_in,
        }
    }

    fn stand_in_mut(&mut self) -> &mut bool {
        match self {
            Self::Unsupported { stood_in, .. }
            | Self::Internal { stood_in, .. }
            | Self::ParseHole { stood_in, .. }
            | Self::UnavailableMember { stood_in, .. } => stood_in,
        }
    }

    /// A [`LoweringError::ParseHole`] at `span`.
    pub fn parse_hole(span: Span) -> Self {
        LoweringError::ParseHole {
            span,
            related: Vec::new(),
            stood_in: false,
        }
    }

    /// Whether this error is a [`LoweringError::ParseHole`], which its parse error reports.
    pub fn is_parse_hole(&self) -> bool {
        matches!(self, LoweringError::ParseHole { .. })
    }

    fn unavailable_member(span: Span) -> Self {
        Self::UnavailableMember {
            span,
            related: Vec::new(),
            stood_in: false,
        }
    }

    fn is_unavailable_member(&self) -> bool {
        matches!(self, Self::UnavailableMember { .. })
    }

    /// Whether an earlier parse or module error reports the cause of this failure.
    pub(crate) fn reported_elsewhere(&self) -> bool {
        self.is_parse_hole() || self.is_unavailable_member()
    }

    /// Primary source span of this error.
    pub fn span(&self) -> Span {
        match self {
            LoweringError::Unsupported { span, .. }
            | LoweringError::Internal { span, .. }
            | LoweringError::ParseHole { span, .. }
            | LoweringError::UnavailableMember { span, .. } => *span,
        }
    }

    /// The other positions the error names, each with its label.
    pub fn related(&self) -> &Vec<(Span, String)> {
        match self {
            LoweringError::Unsupported { related, .. }
            | LoweringError::Internal { related, .. }
            | LoweringError::ParseHole { related, .. }
            | LoweringError::UnavailableMember { related, .. } => related,
        }
    }

    /// [`Self::related`], to extend.
    pub fn related_mut(&mut self) -> &mut Vec<(Span, String)> {
        match self {
            LoweringError::Unsupported { related, .. }
            | LoweringError::Internal { related, .. }
            | LoweringError::ParseHole { related, .. }
            | LoweringError::UnavailableMember { related, .. } => related,
        }
    }

    /// Whether `other` is this error, at its span and with its message, whatever its labels.
    pub fn differs_only_in_labels(&self, other: &LoweringError) -> bool {
        match (self, other) {
            (
                LoweringError::Unsupported { span, message, .. },
                LoweringError::Unsupported {
                    span: other_span,
                    message: other_message,
                    ..
                },
            )
            | (
                LoweringError::Internal { span, message, .. },
                LoweringError::Internal {
                    span: other_span,
                    message: other_message,
                    ..
                },
            ) => span == other_span && message == other_message,
            _ => false,
        }
    }
}

/// Output of lowering ([`modules::lower_program`]): a partial tree beside its errors. Inference can
/// read it when every error has a recovery placeholder ([`LoweringError::has_stand_in`]); other
/// errors can leave the tree inconsistent outside a placeholder. No later pass reads a tree with
/// lowering errors.
#[derive(Debug, PartialEq)]
pub struct LoweringResult {
    /// The lowered expression. `Some` even on error if recovery produced
    /// anything usable; `None` only when there is nothing structural to
    /// return at all (e.g. an empty top-level statement list).
    pub value: Option<Expr>,
    /// Failures collected during lowering, each marked when a recovery placeholder
    /// contains it ([`LoweringError::has_stand_in`]).
    pub errors: Vec<LoweringError>,
}

impl LoweringResult {
    /// `true` iff lowering succeeded with no errors at all.
    pub fn is_ok(&self) -> bool {
        self.errors.is_empty() && self.value.is_some()
    }

    /// Collapse into a `Result`, treating any errors as failure. Convenient
    /// for call sites that don't care about partial output (e.g. tests).
    ///
    /// Panics if the invariant `value.is_some() || !errors.is_empty()` is
    /// violated. Lowering guarantees that invariant — either it
    /// produces an `Expr` (possibly with `Error` placeholders) or it records
    /// at least one error. The panic only fires on manually-constructed
    /// `LoweringResult { value: None, errors: vec![] }`.
    pub fn into_result(self) -> Result<Expr, Vec<LoweringError>> {
        if !self.errors.is_empty() {
            Err(self.errors)
        } else {
            Ok(self
                .value
                .expect("LoweringResult: empty errors but no value (invariant violation)"))
        }
    }
}

// ---------------------------------------------------------------------------
// Lowering context
// ---------------------------------------------------------------------------

/// What a pass may do with an HTTP route the source/sink registry does not
/// already hold.
#[derive(Clone, Copy, Debug, Default)]
pub enum Endpoints {
    /// Open it. The pass is compiling the version that will serve it, and serving
    /// an address the previous version did not is what adding an endpoint means.
    #[default]
    Open,
    /// Bind its port and keep the listener, and lower the route to an
    /// [`UnopenedRoute`](crate::interpreter::http_server::UnopenedRoute).
    ///
    /// For the compile that precedes installing a version
    /// ([`compile_to_opening`](crate::ccl::context::SourceSinkRegistry::compile_to_opening)),
    /// which rejects a port already in use while the running program is whole. The compile that
    /// installs the version registers the route. A routing-table entry this pass made would outlive
    /// a refusal, with its channel's receiver dropped along with this pass's context.
    BindPort,
    /// Leave it unopened, and lower it to an
    /// [`UnopenedRoute`](crate::interpreter::http_server::UnopenedRoute).
    ///
    /// For a compile that answers a question rather than installing a version
    /// ([`compile_to`](crate::ccl::context::SourceSinkRegistry::compile_to)): rendering a
    /// difference, which `/diff` and the first step of a reload do, and the planned tree `/diff`
    /// reports off. Its context is thrown away, but a socket and a routing-table entry are not, so
    /// opening one would make asking a question change what the program serves.
    Inherited,
}

/// Each port is dedicated to one transport. Both support multiple paths.
pub enum HttpListener {
    Responses(SharedHttpServer),
    Events(EventServer),
}

impl HttpListener {
    pub(super) fn unregister(&self, method: &str, path: &str) {
        match self {
            Self::Responses(server) => server.unregister(method, path),
            Self::Events(server) => server.unregister(path),
        }
    }
}

/// One HTTP route as lowering knows it: its reply sink and the address
/// it serves.
#[derive(Clone)]
pub struct LoweredRoute {
    kind: RouteKind,
    pub(super) sink: Arc<dyn DataSink>,
    pub(super) port: u16,
    pub(super) method: String,
    pub(super) path: String,
}

/// Where the type being lowered may be an open tuple `{A, ..}`, which is written only as an
/// upper bound (`docs/chl-spec.md`, "Tuple width").
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum OpenTuples {
    /// Nowhere: every type outside a bound, and a contravariant position inside one.
    #[default]
    Refused,
    /// A value parameter's or a binding's bound: the type, and the tuple and record
    /// components and function results below it.
    Bound,
    /// A type parameter's bound: the type itself only.
    TypeParameterBound,
    /// A tuple or record component or a function's result below a type parameter's bound.
    /// What a definition reads through the parameter has the bound's types, and no value
    /// has an open tuple's, so one here is refused with a hint to name it.
    UnderTypeParameterBound,
}

/// How many type parameters and family parameters were in scope at a point
/// ([`LoweringContext::type_param_scope`]).
#[derive(Clone, Copy)]
pub(super) struct TypeParamScope {
    params: usize,
    families: usize,
}

/// The compiler-supplied `Ref` declaration, one per compilation ([`NominalDecl::reference`]).
pub(super) struct RefDecl(pub(super) Rc<NominalDecl>);

impl Default for RefDecl {
    fn default() -> Self {
        Self(NominalDecl::reference())
    }
}

/// Context for CHL → CCL lowering that carries registered data sources and sinks.
///
/// Zero-argument function calls whose name appears in `sources` are lowered to
/// [`TypedExprNode::Source`] nodes instead of failing with an
/// [`LoweringError::Unsupported`] error.  After `lower_program` returns, the
/// caller should call [`take_sources`](Self::take_sources) and
/// [`take_sink_bindings`](Self::take_sink_bindings) to drain both maps and
/// register each entry with the appropriate downstream contexts.
#[derive(Default)]
pub struct LoweringContext {
    /// What the program being lowered outputs: its sinks, or, in a test, its value.
    pub(crate) program_output: ProgramOutput,
    /// The names the prelude binds that some module of the program declares itself
    /// ([`crate::ccl::load::LoadedProgram::prelude_names_declared`]): `std`'s declaration of
    /// one is written by its path in diagnostics ([`NominalDecl::prelude_shadowed`],
    /// [`TraitDecl::prelude_shadowed`](crate::ccl::infer::solver::traits::TraitDecl::prelude_shadowed)).
    pub(crate) prelude_names_declared: std::collections::BTreeSet<SmolStr>,
    /// Names each feed's and each call's place ([`crate::ccl::site`]).
    pub(crate) places: crate::ccl::site::Naming,
    /// All sources for this compilation: host-registered sources plus those
    /// discovered during lowering (standard input and HTTP routes).  Drained by
    /// [`take_sources`](Self::take_sources) after `lower_program` returns so every
    /// source is registered with inference and operator-conversion in one pass.
    ///
    /// `pub(super)` so the statement (HTTP route wiring) and expression
    /// (registered-source recognition) submodules can read and mutate the map
    /// directly; external callers go through the `register_source` /
    /// `take_sources` methods.
    pub(super) sources: HashMap<String, crate::ccl::SourceDefinition>,
    /// Sources explicitly registered by the host as unqualified calls.
    pub(super) named_sources: HashSet<String>,
    /// Route templates supply types while checking modules but have no runtime source.
    pub(super) module_route_sources: HashSet<String>,

    /// Sink bindings discovered during lowering, keyed by the CCL `Let`-binding name
    /// that holds the deferred responses computation (e.g. `"responses"`).  Each entry
    /// pairs the binding name with the [`DataSink`] that should receive the computed
    /// tiles (e.g. [`HttpServerSharedState`](crate::interpreter::http_server::HttpServerSharedState)).  Drained by
    /// [`take_sink_bindings`](Self::take_sink_bindings) after `lower_program` returns.
    ///
    /// `pub(super)` so the statement submodule can inspect it when deciding
    /// whether to wrap the program tail in the sink-binding `Record`.
    pub(super) sink_bindings: HashMap<String, Arc<dyn DataSink>>,
    /// Each HTTP sink's required input domain, by its output label, with the route as a
    /// diagnostic names it. Checked, and drained, after channelization resolves deferred Feed
    /// domains ([`Self::check_sink_domains`]).
    sink_domains: HashMap<Label, (Type, String)>,

    /// Test sinks registered before compiling, by binding name.
    ///
    /// A test reads a sink back through a handle it holds before the program that writes
    /// to it exists, so `test_sink()` binds the sink registered under its binding name and
    /// refuses a name nothing registered.
    #[cfg(test)]
    pub(super) test_sinks: HashMap<String, Arc<crate::interpreter::TestSink>>,

    /// One [`HttpListener`] per TCP port, shared across all HTTP routes
    /// that use the same port.  Created lazily on the first route on a port
    /// and reused for all subsequent ones, so only a single HTTP listener
    /// binds each port.
    ///
    /// `pub(super)` so the statement submodule's HTTP route wiring can create
    /// and reuse the per-port server.
    pub(super) shared_servers: HashMap<u16, Arc<HttpListener>>,

    /// Every HTTP route this context knows: those seeded from the
    /// registry and those this pass opened, by the route's source name.
    ///
    /// Keyed by *route* rather than by binding name, unlike
    /// [`sink_bindings`](Self::sink_bindings): the response binding is a name the
    /// program chooses and a new version may spell differently, whereas the route
    /// is the address's identity. Carries the address as well as the sink,
    /// because `sink()` is inherent on `HttpServerDataSource` and cannot be read
    /// back off the erased `dyn DataSourceDomainExtentImpl` in
    /// [`sources`](Self::sources), and because retiring a route needs the method
    /// and path to unregister.
    pub(super) http_routes: HashMap<String, LoweredRoute>,

    /// Every HTTP route lowered *in this pass*, by source name.
    ///
    /// Separate from [`sources`](Self::sources) because that map is seeded with
    /// the endpoints a previous version of the program opened
    /// ([`SourceSinkRegistry`](crate::ccl::context::SourceSinkRegistry)), so a name
    /// being present there means "already open", not "already lowered". Two
    /// declarations of one route within a single program remain an error;
    /// re-lowering the same route in a later version is the reuse path.
    pub(super) http_routes_this_pass: HashSet<String>,
    /// The fixed routes declared unopened for a module checked on its own, whose requests'
    /// type the check reads off the source; a run serving the address replaces the source.
    pub(super) checked_routes: HashSet<String>,

    /// Where each route in [`http_routes_this_pass`](Self::http_routes_this_pass)
    /// was lowered: its declaration, and the run whose module served
    /// it, if a run's did. A route two runs serve is an error at the second run's
    /// statement (`docs/chl-spec.md`, "9.9 Running").
    pub(super) http_route_sites: HashMap<String, (Span, Option<(RunPath, Span)>)>,

    /// How a diagnostic names each deferred collection lowering binds under a name it
    /// mints, by that name: `the feed `out` declared by `test_sink()``.
    pub(super) minted_channels: HashMap<String, String>,

    /// What this pass may do with a route the registry does
    /// not already hold.
    pub(super) endpoints: Endpoints,

    /// Monotonic counter for minting unique synthetic names during lowering.
    /// Globally unique across nested scopes so inner binders cannot capture
    /// a reference inserted by an outer substitution.
    next_synthetic_id: usize,

    /// Root cell names before alpha-renaming. Nested bindings shadow these names.
    pub(super) root_cells: HashSet<String>,
    /// A source's initializer is evaluated once, shared with its deferred mirrors.
    deferred_seeds: HashSet<String>,
    deferred_views: HashSet<SmolStr>,
    /// The names a statement the parser could not read binds ([`ChlStmt::Error`]), values and
    /// modules alike, whose declarations lowering cannot see: a check that asks what one was
    /// declared as fails as a [`LoweringError::ParseHole`] rather than refusing it.
    pub(super) unreadable: HashSet<String>,
    /// Whether a statement the parser could not read binds a module name no one can read, an
    /// `import` or `run` cut off after its `as`: a qualifier that names no module may be it.
    pub(super) unreadable_module: bool,

    /// Whether lowering is currently inside a `with begin():` transaction block, where
    /// `await_final` and a nested block are refused.
    pub(super) in_tx_body: bool,

    /// Type aliases declared in the blocks being lowered, by the capitalized name
    /// each one binds, innermost declaration last.
    ///
    /// An alias names an existing type rather than making a new one, so the
    /// entry holds the already-lowered [`Type`], or Module type, and a use site
    /// substitutes it
    /// (`docs/chl-spec.md`, "6.7 Type-alias statements"). The declaration
    /// lowers to a [`TypedExprNode::LetType`] holding that type, which is where
    /// its predicates' names resolve; uniquify then removes it, so no later
    /// phase knows the name.
    ///
    /// **Block-scoped**, snapshotted and restored around each block the way
    /// [`root_cells`](Self::root_cells) is, and keyed by surface
    /// spelling because lowering precedes uniquify. A block declares its aliases
    /// before it lowers, so each entry records its statement, and a use sees the
    /// innermost declaration whose statement ends before it.
    pub(super) type_aliases: HashMap<String, Vec<DeclaredAlias>>,

    /// The type parameters of the definitions being lowered, by spelling. A type
    /// parameter is scoped like an alias declared in its definition's block, and a
    /// same-named alias in the body is an error rather than a shadow
    /// (`docs/chl-spec.md`, "Type parameters"), which is what this answers.
    pub(super) type_params_in_scope: Vec<String>,

    /// Whether the type [`lower_type_expr`](stmts::lower_type_expr) lowers next may be an
    /// open tuple `{A, ..}`: set by [`lower_type_bound`](stmts::lower_type_bound) and
    /// [`lower_type_parameter_bound`](stmts::lower_type_parameter_bound), passed down to the
    /// positions that stay on the right of the bound's check, and cleared on entry, so
    /// every other position refuses one (`docs/chl-spec.md`, "Tuple width").
    pub(super) open_tuples: OpenTuples,

    /// How many written types [`lower_type_expr`](stmts::lower_type_expr) is inside: `0` at a
    /// written type's root, where the whole lowered type is checked for a place type standing
    /// inside another ([`crate::ccl::place::misplaced`]).
    pub(super) type_depth: u32,

    /// The family parameters in scope, of a type declaration or of a `def` or polymorphic type,
    /// each with its index types: a family parameter is written applied, `V(k)`
    /// (`docs/chl-spec.md`, "Family parameters").
    pub(super) family_params: Vec<(SmolStr, Rc<crate::ccl::ty::TypeParam>, Vec<Type>)>,

    /// The value binders a type written here is inside, innermost last, each with the type it
    /// ranges over: `k` in `(k: K) |=> V(k)` and in `\k: K -> T`. A refinement and an
    /// application of a family parameter read them.
    pub(super) type_binders: Vec<(SmolStr, Type)>,

    /// The declared type parameters bounded by `Effect` (`true`) or `Context` (`false`),
    /// which stand for a clause rather than a type (`docs/chl-spec.md`, "Kinds and bounds").
    /// Keyed by identity, so it needs no scoping: a clause reaches a parameter through the
    /// alias its definition declares.
    pub(super) clause_params: HashMap<crate::ccl::ty::TypeParamId, bool>,
    /// The nominal types the module declares, by name (`docs/chl-spec.md`, "Declaring a
    /// nominal type"). Unlike an alias, a nominal type survives lowering as a
    /// [`Type::Nominal`] naming its declaration. Declared only at the top level, so never
    /// snapshotted.
    pub(super) nominal_types: Vec<Rc<NominalDecl>>,
    /// Applications may omit trailing arguments while nominal declarations are
    /// elaborated. Their anonymous parameters are not settled until their
    /// constructor dependency graph is known.
    pub(super) declaring_nominal_types: bool,
    /// The name of each public method of each public type of the modules lowered so far.
    /// Linking lowers a module after every module it reaches, so a method call naming none
    /// of these, and none the module declares or its qualifiers reach, names no method a
    /// value it holds can have (`nominal::lower_method_call`). Kept across modules.
    pub(super) reached_methods: HashSet<SmolStr>,
    /// The nominal types other modules declare that the module's `use` names name, by
    /// `use` name: the instance reached, and how the module spells the qualifier its
    /// members' bindings are reached through.
    pub(super) used_nominal:
        HashMap<SmolStr, (modules::NominalMember, crate::ccl::names::QualifiedName)>,

    /// The associated functions the module declares, recorded before anything lowers so a
    /// method call anywhere names every type declaring its method.
    pub(super) associated_functions: Vec<nominal::AssociatedFunction>,

    /// The traits the module declares (`docs/chl-spec.md`, "Declaring a trait"), declared
    /// before anything lowers so a call anywhere names them. Declared only at the top level,
    /// so never snapshotted.
    pub(super) traits: Vec<crate::ccl::infer::solver::traits::Trait>,

    /// The instances the module declares, of its traits and of the compiler's, which
    /// inference reads every obligation's candidates from ([`take_instances`]).
    ///
    /// [`take_instances`]: Self::take_instances
    pub(super) instances: crate::ccl::infer::solver::traits::InstanceTable,

    /// Whether the module's instances are declared, which a requirement is checked against.
    pub(super) instances_declared: bool,

    /// The requirements lowered before the module's instances are declared, on its traits,
    /// their signatures and its instances' heads, which are checked against those instances
    /// once they are ([`stmts::check_pending_requirements`]).
    pub(super) pending_requirements: Vec<PendingRequirement>,

    /// Nominal applications written before declarations' requirements and the module's
    /// instances are available. They are checked once both tables are complete.
    pub(super) pending_nominal_applications: Vec<(Span, Rc<NominalDecl>, Vec<Type>)>,

    /// What each `instance` block needs to lower its `def`s where it stands.
    pub(super) instance_blocks: Vec<traits::InstanceBlock>,

    /// The requirements the `requires` clauses around the expression being lowered name,
    /// innermost last, which `a::f` reads (`docs/chl-spec.md`, "Summoning an instance").
    pub(super) named_requirements: Vec<NamedRequirement>,

    /// The trait function whose signature is being lowered, `App::app`. Its clauses, and those
    /// of every function type in it, are exact, so a `_` in one is refused
    /// (`docs/chl-spec.md`, "Effects in traits").
    pub(super) in_signature: Option<String>,

    /// `std`'s `Option`, once that module has lowered: the type a checked lookup
    /// `c[k]` answers, which [`exprs::lower_subscript`] stamps on the lookup it builds
    /// (`docs/chl-spec.md`, "9.16 The std root").
    pub(in crate::ccl) std_option: Option<Rc<NominalDecl>>,
    /// The compiler-supplied `Ref`, which `Ref(V)` and `ref(x)` name.
    pub(super) ref_decl: RefDecl,

    /// Shadow-depth counter keyed by surface spelling: how many enclosing local
    /// binders — loop targets, comprehension generators, lambda/`def` params —
    /// currently bind each name. A name with positive shadow depth denotes a local binding where
    /// it would otherwise name a root cell. The depth changes on entry to and exit from
    /// each binder's body (see [`LoweringContext::with_shadowed`]).
    pub(super) shadow_depth: HashMap<String, usize>,

    /// Unannotated function parameters at the shadow depth of their own binder. A write may
    /// infer that such a parameter borrows; an inner local with its spelling remains a value.
    pub(super) unannotated_parameters: HashMap<String, usize>,

    /// Whether lowering is currently inside a refinement predicate `{T where p}`
    /// (§6.4). The predicate's anonymous subject is written `_`, and while this
    /// flag is set a bare `_` in *term* position lowers to the reserved
    /// refinement binder [`crate::ccl::REFINEMENT_BINDER`] (`Name::elem()`)
    /// rather than an ordinary variable named `_`. Set only around the predicate
    /// (save/restore, so a nested annotation cannot leak it), it is what makes
    /// "`_` is the value being refined" a local rule of the predicate rather than
    /// a global meaning of `_`.
    pub(super) in_refinement_predicate: bool,
    /// How many terms being lowered around this point a later pass copies into a type: a
    /// group-by's key function and a comprehension's guard. A group-by lowered inside one, or
    /// inside a refinement predicate, keeps its collection inline (`exprs::bind_grouped`).
    pub(super) in_copied_term: u32,
    /// How many `Module{…}` literals the type being lowered stands in, where `Module::*` names
    /// the state of the module the innermost describes (save/restore, as above).
    pub(super) in_module_type: u32,

    /// The [`Type::SharedHole`] id mint, shared with the comprehension phase
    /// (`crate::ccl::comprehension`), which states the same domain equations on
    /// the same tree and so must not reuse an id lowering already spent.
    pub(crate) shared_holes: SharedHoleMint,

    /// The module being lowered: whose labels its unqualified ones are, and
    /// what its import names reach. Set per module by
    /// [`begin_module`](Self::begin_module).
    pub(super) module: modules::ModuleScope,
    /// The root's last statement, where the root is checked as a module and the program is
    /// compiled for its value ([`ProgramOutput`]): the program's value, as it is where the
    /// program runs, so not an expression statement ([`EXPRESSION_STATEMENT`]). A program whose
    /// outputs are its sinks has no value, so its last statement is a statement like any other,
    /// refused if it causes nothing, as running the program refuses it.
    pub(super) root_value: Option<Span>,
    /// Each reference to a name a run's `use` clause binds, by its node, with
    /// where it is written ([`Self::reference`]).
    pub(super) run_use_reads: HashMap<crate::ccl::provenance::NodeId, Span>,
    /// The compiler reference and output label of each registered sink, by its key, with where
    /// its declaration writes its name.
    pub(super) sink_reads: HashMap<String, (Name, Label, Span)>,
    /// User-facing subjects for compiler-owned deferred outputs, by declaration identity.
    pub(super) sink_subjects: HashMap<Name, String>,
    /// The compiler-owned deferred outputs the program must define, by declaration identity:
    /// each HTTP route's response collection, whose connection is defined exactly once per run
    /// (`docs/chl-spec.md`, "7.3 Sources"). Any other feed with no contribution is the empty
    /// collection ([`crate::ccl::channelize::run_requiring`]).
    pub(super) required_definitions: HashSet<Name>,

    /// The sinks the module being lowered declares, in the order lowered, which
    /// each run of it registers ([`Self::register_sinks`]).
    declared_sinks: Vec<DeclaredSink>,
    /// Each parameter of the module being lowered, recorded as its `param`
    /// statement lowers.
    pub(super) parameters: Vec<modules::Parameter>,
    /// The top-level bindings and `const` parameters of the module being lowered, for
    /// reading its constants ([`Self::const_term`]).
    pub(super) constants: constants::ModuleConstants,
    /// The type arguments of each `run` statement of the module being lowered,
    /// by run name: each one's parameter, its span, and the type, lowered where
    /// the statement stands ([`Self::declare_run_types`]).
    pub(super) run_type_arguments:
        HashMap<SmolStr, Vec<(crate::ccl::names::QualifiedName, Span, Type)>>,
    /// The term each `const` parameter takes from each `run` statement of the module being
    /// lowered, by run name ([`Self::declare_run_types`]).
    pub(super) run_const_arguments: HashMap<
        SmolStr,
        Vec<(
            crate::ccl::constant::ConstParam,
            crate::ccl::constant::ConstTerm,
        )>,
    >,
    /// The checks of each `run` statement's type arguments, by run name
    /// ([`Self::declare_run_types`]).
    pub(super) run_type_checks: HashMap<SmolStr, Vec<modules::TypeCheck>>,
    /// The check tree of each module other than the root, which the compile
    /// infers before the linked program ([`modules::ModuleCheck`]).
    pub(crate) module_checks: Vec<modules::ModuleCheck>,
    /// The root's `import` and `run` statements. Its check is usually the linked program's
    /// inference rather than a module check, so they are kept here for the rule that decides
    /// whether a module is imported or run (`docs/chl-spec.md`, "Shareable modules").
    pub(crate) root_statements: Vec<modules::ModuleStatement>,
    /// The materialized views the module being lowered declares, in source order, which
    /// [`crate::ccl::materialize::derive`] rewrites once the module's chain is lowered.
    pub(crate) materialized_views: Vec<crate::ccl::materialize::ViewDecl>,
    /// Private transition bindings read by the continuation being lowered.
    requested_changes: HashSet<SmolStr>,
    /// The views of every module lowered so far, which the derivation rewrites after the first
    /// inlining ([`crate::ccl::materialize::derive`]).
    pub(crate) lowered_views: Vec<crate::ccl::materialize::ViewDecl>,
    /// What the root declares, which tells the linked program's inference the root's public
    /// members, as a module check is told its module's.
    pub(crate) root_interface: Option<Rc<modules::Interface>>,
    /// Where each run of the linked program is brought in
    /// ([`modules::RunSites`]).
    pub(crate) run_sites: modules::RunSites,
    /// Each name resolved in a type or a module path, in resolution order
    /// ([`ResolvedName`]). Behind a cell because the lookups that resolve them borrow
    /// the context immutably.
    resolved_names: RefCell<Vec<ResolvedName>>,
    /// Every binder the module being lowered writes, with its span, for the rule
    /// that none takes a name that denotes a module ([`module_name_binders`]).
    pub(super) module_binders: Vec<(SmolStr, Span)>,
    /// Each name a binder of the module being lowered takes against that rule,
    /// whose error the binder reports: a reference spelled like it reports
    /// nothing more.
    pub(super) refused_module_binders: HashSet<SmolStr>,
}

/// What a compiled program outputs, which decides how lowering treats the root's last statement.
///
/// The default is [`Self::Sinks`] in every build, so a context built with `Default` lowers the
/// root as the `cambra` executable does. A test that reads the program's value names `Value`
/// (`GlobalContext::new`, `LoweringContext::for_value`), which only test builds have.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(crate) enum ProgramOutput {
    /// The program outputs only through its sinks, as the `cambra` executable runs it. The root
    /// lowers as a module, a chain of its statements ending in the unit, so its last statement is
    /// a statement like any other, refused if it causes nothing (`docs/chl-spec.md`, "9.17 No
    /// trailing expressions").
    #[default]
    Sinks,
    /// The program is compiled for its value, which a test reads as its `main` output: the root's
    /// last statement is that value. A program that binds a sink has no `main` output, and its
    /// last statement runs as the body of an `ExprStmt` (`src/ccl/design/ir.md`, "The program's
    /// outputs are a trailing `Record`"). Test builds only.
    #[cfg(any(test, feature = "test-helpers", feature = "compiler-scaling"))]
    Value,
}

/// A sink a module declares: lowering binds its name, and each run of the
/// module, or its shared import, registers it ([`LoweringContext::register_sinks`]).
#[derive(Debug, Clone)]
enum DeclaredSink {
    /// An HTTP `@Builtin` Feed declared at `span`, with its name at `name_span`.
    /// The binding carries responses or text events according to the route kind.
    Http {
        route: Box<HttpRoute>,
        responses: String,
        span: Span,
        name_span: Span,
    },
    /// `std::io::stdout`'s `@Builtin` Feed `feed`, declared at `span`, its name written at
    /// `name_span`, whose rows the process writes to standard output.
    Stdout {
        feed: String,
        span: Span,
        name_span: Span,
    },
    /// `name = test_sink()` at `span`, `name` written at `name_span`.
    #[cfg(test)]
    Test {
        name: String,
        channel: String,
        span: Span,
        name_span: Span,
    },
}

/// What registers a module's sinks ([`LoweringContext::register_sinks`]): the root, a run at its
/// path, declared by its `run` statement, or a shared import.
#[derive(Clone, Copy)]
enum SinkOwner<'a> {
    Root,
    Run(&'a (RunPath, Span)),
    Import(&'a crate::ccl::SharedImport),
}

impl<'a> SinkOwner<'a> {
    /// The key the sink `name` registers under: one per run, and one per shared import.
    fn key(self, name: &str) -> String {
        match self {
            SinkOwner::Root => name.to_string(),
            SinkOwner::Run((path, _)) => format!("{path}::{name}"),
            SinkOwner::Import(shared) => format!("{shared}::{name}"),
        }
    }

    /// The label of the sink `name`'s field in the program's sink record.
    fn label(self, name: &str) -> Label {
        match self {
            SinkOwner::Root => Label::new(name),
            SinkOwner::Run((path, _)) => Label::in_run(path.clone(), name),
            SinkOwner::Import(shared) => Label::in_import(shared.clone(), name),
        }
    }

    /// The run the owner is, `None` for the root and a shared import, which serve a route
    /// once.
    fn run(self) -> Option<&'a (RunPath, Span)> {
        match self {
            SinkOwner::Run(run) => Some(run),
            SinkOwner::Root | SinkOwner::Import(_) => None,
        }
    }
}

struct SinkOutput {
    subject: Option<String>,
    /// Whether the program must define the output ([`LoweringContext::required_definitions`]).
    required: bool,
    key: String,
    binding: String,
    label: Label,
    /// Where the declaration writes the sink's name, which the sink's label in the program's
    /// sink record resolves to.
    name_span: Span,
}

impl DeclaredSink {
    /// The name reserved by the declaration: an HTTP response channel or a test sink's
    /// source binding. A later source declaration cannot shadow this name.
    fn binding(&self) -> &str {
        match self {
            DeclaredSink::Http { responses, .. } => responses,
            DeclaredSink::Stdout { feed, .. } => feed,
            #[cfg(test)]
            DeclaredSink::Test { name, .. } => name,
        }
    }

    /// Where the declaration writes the sink's name.
    fn name_span(&self) -> Span {
        match self {
            DeclaredSink::Http { name_span, .. } | DeclaredSink::Stdout { name_span, .. } => {
                *name_span
            }
            #[cfg(test)]
            DeclaredSink::Test { name_span, .. } => *name_span,
        }
    }
}

/// `sinks`, a module's, as the run whose `const` parameters take `consts` declares them:
/// each route at the address the run gives it ([`http::HttpRoute::at`]), its requests'
/// source renamed in `chain`, the copy of the module the run `run` makes, or the root's
/// with `None`. A route whose address has no value here is an error at `statement`, the run's.
fn sinks_at(
    sinks: &[DeclaredSink],
    consts: &HashMap<crate::ccl::TypeParamId, crate::ccl::constant::ConstTerm>,
    chain: &mut Expr,
    run: Option<&str>,
    statement: Span,
    errors: &mut Vec<LoweringError>,
) -> Vec<DeclaredSink> {
    let mut out = Vec::new();
    for sink in sinks {
        match sink {
            DeclaredSink::Http {
                route,
                responses,
                span,
                name_span,
            } => match route.at(consts) {
                None => out.push(sink.clone()),
                Some(Ok((at, from))) => {
                    rename_source_expr(
                        chain,
                        &SourceRenames {
                            names: HashMap::from([(
                                from,
                                crate::ccl::SourceName::from(at.source_name()),
                            )]),
                            run,
                        },
                    );
                    out.push(DeclaredSink::Http {
                        route: Box::new(at),
                        responses: responses.clone(),
                        span: *span,
                        name_span: *name_span,
                    });
                }
                // Missing or refused constant arguments already have a diagnostic at the run.
                Some(Err(_)) if route.missing_arguments(consts) => {}
                Some(Err(why)) => errors.push(LoweringError::unsupported(
                    statement,
                    format!("the route declared here has no address in this run: {why}"),
                )),
            },
            DeclaredSink::Stdout { .. } => out.push(sink.clone()),
            #[cfg(test)]
            DeclaredSink::Test { .. } => out.push(sink.clone()),
        }
    }
    out
}

/// A type name a block or a definition declares, and the type it names.
#[derive(Debug, Clone)]
pub(super) struct DeclaredAlias {
    /// The alias statement, below which the alias is in scope, or `None` for a
    /// name in scope throughout: a type parameter in its definition, or a `use`
    /// type name in its module.
    statement: Option<Span>,
    /// Where the declaration writes the name, which a use resolves to; `None` for
    /// a name the compiler declares.
    name_span: Option<Span>,
    ty: AliasType,
}

/// One name lowering resolved in a type or a module path: where the use writes it,
/// the name, and where the name is declared (`src/ccl/design/lowering.md`, "Names
/// lowering resolves"). Lowering erases the name, so no tree holds it; the inspector
/// reads these rows beside the tree's binders.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedName {
    pub use_span: Span,
    pub name: SmolStr,
    /// The declared name's span, or the empty span at the start of a module's file.
    pub target: Span,
}

/// What a capitalized name means as a type at a use
/// ([`LoweringContext::type_alias`]).
pub(super) enum AliasAt<'a> {
    /// The alias in scope there names this type or Module type.
    InScope(&'a AliasType),
    /// An alias of the name is declared in an enclosing block, below the use.
    Below,
    /// No enclosing block declares an alias of the name.
    Undeclared,
}

impl LoweringContext {
    /// A context for a test that reads the program's value ([`ProgramOutput::Value`]), with no
    /// registered sources or sinks. `Default` gives one whose program outputs through its sinks.
    #[cfg(any(test, feature = "test-helpers", feature = "compiler-scaling"))]
    pub fn for_value() -> Self {
        Self {
            program_output: ProgramOutput::Value,
            ..Self::default()
        }
    }

    /// A fresh [`Type::SharedHole`] id — see [`SharedHoleMint::fresh`].
    pub(super) fn fresh_shared_hole(&mut self) -> Type {
        self.shared_holes.fresh()
    }

    /// The id mint lowering spent its [`Type::SharedHole`]s from, for the phase
    /// after it that states domain equations on the same tree
    /// ([`crate::ccl::comprehension`]).
    pub fn shared_holes(&mut self) -> &mut SharedHoleMint {
        &mut self.shared_holes
    }
    /// Register a data source so that `name()` lowers to `Source(name)`.
    pub fn register_source(
        &mut self,
        name: impl Into<String>,
        source: impl Into<crate::ccl::SourceDefinition>,
    ) {
        let source = source.into();
        let name = name.into();
        self.named_sources.insert(name.clone());
        self.sources.insert(name, source);
    }

    /// Lower with `f` a term a later pass copies into a type ([`Self::in_copied_term`]).
    pub(super) fn with_copied_term<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        self.in_copied_term += 1;
        let out = f(self);
        self.in_copied_term -= 1;
        out
    }

    /// Perfom some action on the context with
    /// `in_refinement_predicate` set to true, then return that field
    /// to its previous value.
    pub fn with_in_refinement_predicate<F, T>(&mut self, f: F) -> T
    where
        F: FnOnce(&mut Self) -> T,
    {
        let old = self.in_refinement_predicate;
        self.in_refinement_predicate = true;
        let out = f(self);
        self.in_refinement_predicate = old;
        out
    }

    /// Every source registered in this context, for folding into the
    /// [`SourceSinkRegistry`](crate::ccl::context::SourceSinkRegistry) that outlives
    /// the compilation. Unlike [`take_sources`](Self::take_sources) this leaves
    /// the map in place, so it may be called before the drain.
    pub fn registered_sources(
        &self,
    ) -> impl Iterator<Item = (&str, &crate::ccl::SourceDefinition)> {
        self.sources.iter().map(|(n, s)| (n.as_str(), s))
    }

    pub(crate) fn runtime_sources(
        &self,
    ) -> impl Iterator<Item = (&str, &crate::ccl::SourceDefinition)> {
        self.registered_sources()
            .filter(|(name, _)| !self.module_route_sources.contains(*name))
    }

    /// Every HTTP route this context knows, by source name.
    pub fn registered_routes(&self) -> impl Iterator<Item = (&str, &LoweredRoute)> {
        self.http_routes.iter().map(|(n, r)| (n.as_str(), r))
    }

    /// The routes this pass bound — every address the version being lowered
    /// serves. A route the registry holds and this set omits is one the version
    /// stopped serving.
    pub fn routes_bound_this_pass(&self) -> &HashSet<String> {
        &self.http_routes_this_pass
    }

    /// Hand over every bound TCP port's listener, leaving this context with none.
    ///
    /// Drained rather than cloned so that the registry it is folded into becomes
    /// the sole owner. A copy left here would keep a retired port's listener alive
    /// until the next pass replaced this context, which is a compilation later
    /// than the pass that stopped serving it. Lowering is finished by the time
    /// this is called, so nothing looks a port up afterwards.
    pub fn take_servers(&mut self) -> impl Iterator<Item = (u16, Arc<HttpListener>)> + use<> {
        std::mem::take(&mut self.shared_servers).into_iter()
    }

    /// Answer against the endpoints this context already holds, opening none.
    pub fn inherit_endpoints_only(&mut self) {
        self.endpoints = Endpoints::Inherited;
    }

    /// Bind the port of each route this context does not hold, registering no route.
    pub fn bind_ports_only(&mut self) {
        self.endpoints = Endpoints::BindPort;
    }

    /// Seed this context with the sources and sinks a program already holds.
    ///
    /// A call naming one of these binds it; a call naming anything else opens
    /// it. Both are allowed in every version — a replacement inherits what the
    /// running program has and may add to it.
    pub fn adopt_sources_and_sinks(
        &mut self,
        sources: impl IntoIterator<Item = (String, crate::ccl::SourceDefinition)>,
        named_sources: impl IntoIterator<Item = String>,
        routes: impl IntoIterator<Item = (String, LoweredRoute)>,
        servers: impl IntoIterator<Item = (u16, Arc<HttpListener>)>,
    ) {
        self.sources.extend(sources);
        self.named_sources.extend(named_sources);
        self.http_routes.extend(routes);
        self.shared_servers.extend(servers);
    }

    /// Seed this context with the test sinks a registry holds.
    #[cfg(test)]
    pub fn adopt_test_sinks(
        &mut self,
        test_sinks: impl IntoIterator<Item = (String, Arc<crate::interpreter::TestSink>)>,
    ) {
        self.test_sinks.extend(test_sinks);
    }

    /// Drain all sources accumulated for this compilation.
    ///
    /// Returns every source that was either pre-registered (e.g. test
    /// stubs) or discovered during lowering (e.g. an HTTP route's).  Call
    /// after `lower_program` returns and pass each entry to
    /// [`GlobalContext`](crate::ccl::context::GlobalContext) for uniform
    /// registration with inference and operator-conversion.
    pub fn take_sources(&mut self) -> HashMap<String, crate::ccl::SourceDefinition> {
        std::mem::take(&mut self.sources)
    }

    /// Register a sink for the CCL binding named `name`.
    ///
    /// Called during HTTP route and `test_sink` lowering: the binding is assigned a
    /// plain `Defer` in the CCL tree, and its [`DataSink`] is recorded here by
    /// binding name so that the scheduler can subscribe a consumer to it after
    /// operator conversion.
    ///
    /// A name holds at most one sink. A second declaration would replace the first's
    /// entry, and the first's writes would reach no sink, so it is refused at `span`.
    pub fn register_sink_binding(
        &mut self,
        name: impl Into<String>,
        sink: Arc<dyn DataSink>,
        span: Span,
    ) -> Result<(), LoweringError> {
        match self.sink_bindings.entry(name.into()) {
            std::collections::hash_map::Entry::Occupied(e) => Err(LoweringError::unsupported(
                span,
                format!("`{}` is already declared as a sink", e.key()),
            )),
            std::collections::hash_map::Entry::Vacant(e) => {
                e.insert(sink);
                Ok(())
            }
        }
    }

    /// Register each sink in `sinks` for `owner`, and return each one's key with the spelling
    /// of the binding it is read through.
    ///
    /// A test sink is keyed by its source binder, an HTTP sink by its response channel, and
    /// standard output by its Feed. A run prefixes the key with its path, so two runs bind two
    /// sinks (`docs/modules.md`, "Registries keyed by spelling"), and a shared import with its
    /// spelling. A test sink binds the sink registered under its key, and a sink nothing
    /// registered is an error: writing to it would drop the program's output without a trace.
    fn register_sinks(
        &mut self,
        sinks: &[DeclaredSink],
        owner: SinkOwner<'_>,
    ) -> (Vec<SinkOutput>, Vec<LoweringError>) {
        let key = |name: &str| owner.key(name);
        let mut registered = Vec::new();
        let mut errors = Vec::new();
        for sink in sinks {
            let (name, binding, span, bound) = match sink {
                DeclaredSink::Http {
                    route,
                    responses,
                    span,
                    ..
                } => (
                    responses,
                    responses,
                    *span,
                    self.register_route(route, *span, owner.run()),
                ),
                DeclaredSink::Stdout { feed, span, .. } => (
                    feed,
                    feed,
                    *span,
                    Ok(Arc::new(crate::interpreter::StdoutSink) as Arc<dyn DataSink>),
                ),
                #[cfg(test)]
                DeclaredSink::Test {
                    name,
                    channel,
                    span,
                    ..
                } => {
                    let found = self.test_sinks.get(&key(name)).cloned().ok_or_else(|| {
                        LoweringError::unsupported(
                            *span,
                            format!("no test sink is registered under `{}`", key(name)),
                        )
                    });
                    (
                        name,
                        channel,
                        *span,
                        found.map(|sink| sink as Arc<dyn DataSink>),
                    )
                }
            };
            match bound.and_then(|sink| self.register_sink_binding(key(name), sink, span)) {
                Ok(()) => {
                    let response_route = match sink {
                        DeclaredSink::Http { route, .. } if route.kind == RouteKind::Responses => {
                            Some(route)
                        }
                        _ => None,
                    };
                    let output = SinkOutput {
                        subject: response_route.map(|route| {
                            format!(
                                "the response collection for HTTP route `{}` (call `respond`)",
                                route.describe()
                            )
                        }),
                        required: response_route.is_some(),
                        key: key(name),
                        binding: binding.clone(),
                        label: owner.label(name),
                        name_span: sink.name_span(),
                    };
                    if let Some(route) = response_route {
                        self.sink_domains.insert(
                            output.label.clone(),
                            (
                                Type::DataSource(route.source_name().into()),
                                route.describe(),
                            ),
                        );
                    }
                    registered.push(output);
                }
                Err(error) => errors.push(error),
            }
        }
        (registered, errors)
    }

    /// Drain all sink bindings accumulated for this compilation.
    ///
    /// Returns every `(binding_name, DataSink)` pair discovered during lowering
    /// (e.g. an HTTP route's).  Call after `lower_program` returns and pass
    /// each entry to [`GlobalContext`](crate::ccl::context::GlobalContext) so
    /// it can extract the corresponding expressions and subscribe them.
    pub fn take_sink_bindings(&mut self) -> HashMap<String, Arc<dyn DataSink>> {
        self.sink_reads.clear();
        std::mem::take(&mut self.sink_bindings)
    }

    /// Tag the returned root of a lowered source expression as Source.
    /// Called by `lower_expr` after its arm; the later leaf replaces any interim
    /// root tag when folded. Interior and statement-level images do not qualify.
    ///
    /// No effect without a lowering session. See `src/ccl/design/provenance.md`,
    /// "Lowering attribution".
    pub(super) fn tag_source(&mut self, expr: Expr, span: Span) -> Expr {
        crate::ccl::provenance::lowering_leaf(expr.node_id(), span, Nature::Source, "lower.image");
        tag_held_occurrences(&expr, span, "lower.image");
        expr
    }

    /// Tag a site's image of source text as Machinery with label `"lower.image"`.
    /// The wrapper re-tags expression roots as Source. This site's label does not
    /// establish a cross-site one-to-one source correspondence.
    /// See `src/ccl/design/provenance.md`, "Lowering attribution".
    pub(super) fn tag_image(&mut self, expr: Expr, span: Span) -> Expr {
        crate::ccl::provenance::lowering_leaf(
            expr.node_id(),
            span,
            Nature::Machinery,
            "lower.image",
        );
        tag_held_occurrences(&expr, span, "lower.image");
        expr
    }

    /// Tag a generated node as Machinery with the supplied rule label and return it.
    /// Use the nearest real source span, not a fabricated empty anchor. Machinery
    /// also covers interior source images; nature alone does not distinguish them.
    pub(super) fn tag_machinery(&mut self, expr: Expr, span: Span, label: RewriteLabel) -> Expr {
        crate::ccl::provenance::lowering_leaf(expr.node_id(), span, Nature::Machinery, label);
        tag_held_occurrences(&expr, span, label);
        expr
    }

    /// [`Self::tag_machinery`] for every node of a generated term.
    pub(super) fn tag_machinery_tree(
        &mut self,
        expr: Expr,
        span: Span,
        label: RewriteLabel,
    ) -> Expr {
        fn go(e: &Expr, span: Span, label: RewriteLabel) {
            crate::ccl::provenance::lowering_leaf(e.node_id(), span, Nature::Machinery, label);
            tag_held_occurrences(e, span, label);
            e.walk_children(|c| go(c, span, label));
        }
        go(&expr, span, label);
        expr
    }

    /// A fresh occurrence of a name the source writes at `span`, recorded there. Every
    /// binder, use, label, head and annotation the source writes is minted through this,
    /// so it resolves to the name rather than to the node that holds it.
    pub(super) fn occurrence_at(&mut self, span: Span) -> Occurrence {
        let occurrence = Occurrence::mint();
        crate::ccl::provenance::lowering_leaf(
            occurrence.id(),
            span,
            Nature::Machinery,
            "lower.image",
        );
        occurrence
    }

    /// Supply fallback leaf attribution throughout a finished predicate's term tree.
    /// Call before sealing it through `ccl_utils::refined_data_fun` or `Refinement::born`.
    /// Already-recorded subexpressions retain their attribution;
    /// missing IDs use this span and label.
    ///
    /// This walk follows expression children, not nested predicate-bearing type slots.
    /// See `crate::ccl::provenance::lowering_predicate_leaf`.
    pub(super) fn tag_predicate(&mut self, pred: &Expr, span: Span, label: RewriteLabel) {
        fn go(e: &Expr, span: Span, label: RewriteLabel) {
            crate::ccl::provenance::lowering_predicate_leaf(
                e.node_id(),
                span,
                Nature::Machinery,
                label,
            );
            tag_held_occurrences(e, span, label);
            e.walk_children(|c| go(c, span, label));
        }
        go(pred, span, label);
    }

    /// Mint a fresh `{prefix}_{id}` name from the monotonic synthetic-id
    /// counter, bumping it so every minted name is distinct within a lowering.
    /// The `fresh_*` methods below wrap this, each fixing its own `prefix`.
    fn mint_synthetic_id(&mut self, prefix: &str) -> String {
        let id = self.next_synthetic_id;
        self.next_synthetic_id += 1;
        format!("{prefix}_{id}")
    }

    pub(super) fn snapshot_cells(&self) -> HashSet<String> {
        self.root_cells.clone()
    }

    pub(super) fn restore_cells(&mut self, snapshot: HashSet<String>) {
        self.root_cells = snapshot;
    }

    pub(super) fn register_cell(&mut self, name: impl Into<String>) {
        self.root_cells.insert(name.into());
    }

    pub(super) fn is_root_cell(&self, name: &str) -> bool {
        self.root_cells.contains(name) && !self.is_shadowed(name)
    }

    /// `scope` with every root cell a name here refers to. A function body captures the cells
    /// declared around it without binding them, so a loop in it that writes one carries the
    /// cell as an accumulator as a loop beside the declaration does.
    pub(super) fn with_root_cells(&self, scope: &HashSet<String>) -> HashSet<String> {
        let mut scope = scope.clone();
        scope.extend(
            self.root_cells
                .iter()
                .filter(|name| !self.is_shadowed(name))
                .cloned(),
        );
        scope
    }

    /// Snapshot the type-alias table so a block's declarations can be undone on
    /// exit. Paired with [`restore_type_aliases`](Self::restore_type_aliases).
    pub(super) fn snapshot_type_aliases(&self) -> HashMap<String, Vec<DeclaredAlias>> {
        self.type_aliases.clone()
    }

    /// Restore the type-alias table to a
    /// [`snapshot_type_aliases`](Self::snapshot_type_aliases) checkpoint,
    /// discarding the aliases the block declared.
    pub(super) fn restore_type_aliases(&mut self, snapshot: HashMap<String, Vec<DeclaredAlias>>) {
        self.type_aliases = snapshot;
    }

    /// Bind `name` to `ty` from the end of `statement`, the alias's declaration,
    /// to the end of the enclosing block. An alias in an inner block shadows a
    /// same-named outer one below its statement, until the block's snapshot is
    /// restored.
    pub(super) fn declare_type_alias(
        &mut self,
        name: impl Into<String>,
        statement: Span,
        name_span: Option<Span>,
        ty: AliasType,
    ) {
        self.type_aliases
            .entry(name.into())
            .or_default()
            .push(DeclaredAlias {
                statement: Some(statement),
                name_span,
                ty,
            });
    }

    /// Bind `name` to `ty` throughout the scope being lowered: a type parameter
    /// throughout its definition (`docs/chl-spec.md`, "Type parameters"), or a
    /// `use` type name throughout its module.
    pub(super) fn declare_type_throughout(
        &mut self,
        name: impl Into<String>,
        name_span: Option<Span>,
        ty: AliasType,
    ) {
        self.type_aliases
            .entry(name.into())
            .or_default()
            .push(DeclaredAlias {
                statement: None,
                name_span,
                ty,
            });
    }

    /// Record that the use of `name` at `use_span` resolves to `target`.
    pub(super) fn resolved(&self, use_span: Span, name: &str, target: Span) {
        self.resolved_names.borrow_mut().push(ResolvedName {
            use_span,
            name: name.into(),
            target,
        });
    }

    /// Record that `name`, a nominal type's name or a `use` name for it, written at
    /// `use_span`, resolves to the type's declaration. A compiler-provided type is
    /// declared in no source and has no row.
    pub(super) fn resolved_nominal(&self, use_span: Span, name: &str, decl: &NominalDecl) {
        if decl.span.start != decl.span.end {
            self.resolved(use_span, name, decl.span);
        }
    }

    /// Every name resolved so far, leaving none.
    ///
    /// A name lowering resolves twice, as an annotation does when it is checked for a
    /// Module type before it lowers as a type, is one row.
    pub(crate) fn take_resolved_names(&mut self) -> Vec<ResolvedName> {
        let mut names = self.resolved_names.take();
        let mut seen = HashSet::new();
        names.retain(|row| seen.insert((row.use_span, row.target)));
        names
    }

    /// The type parameter standing for a clause that `name` names at `at`, if it names one.
    pub(super) fn clause_param(
        &self,
        name: &str,
        at: Span,
    ) -> Option<crate::ccl::capabilities::ClauseParam> {
        let AliasAt::InScope(AliasType::Type(Type::Param(param))) = self.type_alias(name, at)
        else {
            return None;
        };
        let of_causes = *self.clause_params.get(&param.id)?;
        Some(crate::ccl::capabilities::ClauseParam::whole(
            Rc::clone(param),
            of_causes,
        ))
    }
    /// What `name` means as a type at `at`, the span of a use.
    pub(super) fn type_alias(&self, name: &str, at: Span) -> AliasAt<'_> {
        let Some(declared) = self.type_aliases.get(name) else {
            return AliasAt::Undeclared;
        };
        match declared
            .iter()
            .rev()
            .find(|alias| alias.statement.is_none_or(|s| s.end <= at.start))
        {
            Some(alias) => {
                if let Some(target) = alias.name_span {
                    self.resolved(at, name, target);
                }
                AliasAt::InScope(&alias.ty)
            }
            None => AliasAt::Below,
        }
    }

    /// The type of the alias `name` that `statement` declares, or `None` when its
    /// declaration was refused.
    pub(super) fn declared_type_alias(&self, name: &str, statement: Span) -> Option<&AliasType> {
        self.type_aliases
            .get(name)?
            .iter()
            .find(|alias| alias.statement == Some(statement))
            .map(|alias| &alias.ty)
    }

    /// The nominal type `name` names: one the module declares, or one a `use` name reaches.
    pub(super) fn nominal_type(&self, name: &str) -> Option<Rc<NominalDecl>> {
        self.nominal_types
            .iter()
            .find(|d| d.name == name)
            .cloned()
            .or_else(|| {
                self.used_nominal
                    .get(name)
                    .map(|(found, _)| Rc::clone(&found.decl))
            })
    }

    /// The type parameters and family parameters in scope now, for [`Self::end_type_params`].
    pub(super) fn type_param_scope(&self) -> TypeParamScope {
        TypeParamScope {
            params: self.type_params_in_scope.len(),
            families: self.family_params.len(),
        }
    }

    /// Leave the scope of the type parameters declared since `scope`, family parameters among
    /// them.
    pub(super) fn end_type_params(&mut self, scope: TypeParamScope) {
        self.type_params_in_scope.truncate(scope.params);
        self.family_params.truncate(scope.families);
    }

    /// Whether `name` is a type parameter of a definition being lowered.
    pub(super) fn is_type_param(&self, name: &str) -> bool {
        self.type_params_in_scope.iter().any(|n| n == name)
    }

    /// Run `f` with each name in `binders` pushed onto the shadow-depth stack
    /// for the duration — the scope of a binder's body. Balanced: every pushed
    /// name is popped before returning, including when `f` short-circuits with an
    /// error, so the map stays scope-accurate. Used at every binder-introduction
    /// site (loop targets, comprehension generators, lambda/`def` params) so a
    /// local spelled like a root cell shadows it inside its body.
    pub(super) fn with_shadowed<T>(
        &mut self,
        binders: impl IntoIterator<Item = String>,
        f: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let pushed: Vec<String> = binders.into_iter().collect();
        for name in &pushed {
            *self.shadow_depth.entry(name.clone()).or_insert(0) += 1;
        }
        let out = f(self);
        for name in &pushed {
            if let Some(depth) = self.shadow_depth.get_mut(name) {
                *depth -= 1;
                if *depth == 0 {
                    self.shadow_depth.remove(name);
                }
            }
        }
        out
    }

    /// Whether `name` is currently shadowed by an enclosing local binder — so a
    /// reference to it denotes that local, not a like-named root cell.
    pub(super) fn is_shadowed(&self, name: &str) -> bool {
        self.shadow_depth.get(name).is_some_and(|&depth| depth > 0)
    }

    pub(super) fn is_unannotated_parameter(&self, name: &str) -> bool {
        self.unannotated_parameters
            .get(name)
            .is_some_and(|depth| self.shadow_depth.get(name) == Some(depth))
    }

    /// Mint a unique `__result_N` name for the feed place a generator function's `Defer`
    /// declares.
    ///
    /// Counter-minted to avoid collisions when user code contains a binding
    /// named `__result` inside the same generator body.
    pub(super) fn fresh_result_name(&mut self) -> String {
        self.mint_synthetic_id("__result")
    }

    /// Mint a unique `__match_payload_N` name for a binder-less `case tag:` arm.
    ///
    /// A [`crate::ccl::expr::Pattern`] always names the payload it narrows, so an
    /// arm that declines to bind still needs *a* name; minting one the user
    /// cannot spell is what makes "does not bind" and "binds something
    /// unreadable" the same thing downstream, so variant elimination needs no
    /// separate no-binder case.
    pub(super) fn fresh_ignored_payload(&mut self) -> String {
        self.mint_synthetic_id("__match_payload")
    }

    /// A fresh name for a value a tuple pattern takes apart, or for one of its components.
    pub(super) fn fresh_tuple_payload(&mut self) -> String {
        self.mint_synthetic_id("__tuple_payload")
    }

    /// Mint a unique `__callee_N` name for a lambda written in call position,
    /// which lowering binds before calling (`lower::exprs::lower_expression_call`).
    pub(super) fn fresh_callee_name(&mut self) -> String {
        self.mint_synthetic_id("__callee")
    }
}

/// The rewrite label of the `ExprStmt` an expression statement lowers to, which inference refuses
/// when it causes nothing (`docs/chl-spec.md`, "4.9 Expression statement"). An expression
/// statement is one whose value nothing reads: one before its block's last statement, or one at a
/// module's top level. An `if`, a `match`, a `try` or a `raise` written as a statement is one too,
/// and a statement lowering builds for a loop is not. Every copy of the statement keeps its label,
/// so the statements of each run and shared import of a module are found by it
/// ([`marked_nodes`]).
pub(crate) const EXPRESSION_STATEMENT: RewriteLabel = "lower.expression_statement";

/// The rewrite label of the `Defer` a sink binding lowers to: `out = test_sink()`, an HTTP
/// response or event Feed, or standard output's Feed in `std::io::stdout`. A
/// contribution to the feed causes `AffectWorld` (`docs/chl-spec.md`, "Output outside the
/// program"). Lowering registers the sink by name beside the tree, and every copy of the binding
/// keeps its label, so inference finds each run's sinks by it ([`marked_nodes`]).
pub(crate) const SINK_BINDING: RewriteLabel = "lower.sink_binding";

/// What lowering marks a node as, for inference, which reads the node by the mark.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Mark {
    /// An expression statement's `ExprStmt` ([`EXPRESSION_STATEMENT`]).
    ExpressionStatement,
    /// A sink binding's `Defer` ([`SINK_BINDING`]).
    Sink,
}

/// The mark of each marked node in the trees `projection` attributes.
pub(crate) fn marked_nodes(
    projection: &crate::ccl::provenance::SourceProjection,
) -> HashMap<crate::ccl::provenance::NodeId, Mark> {
    projection
        .iter()
        .filter_map(|(&id, attribution)| match attribution.rewritten.label {
            EXPRESSION_STATEMENT => Some((id, Mark::ExpressionStatement)),
            SINK_BINDING => Some((id, Mark::Sink)),
            _ => None,
        })
        .collect()
}

/// The feeds a sink binds in `expr`: each name a `let` binds to a `Defer` that `marks` marks a
/// sink binding ([`SINK_BINDING`]), for the check that a contribution to one causes
/// `AffectWorld` ([`crate::ccl::capabilities::assert_monotone`]).
#[cfg(debug_assertions)]
pub(crate) fn sink_feeds(
    expr: &Expr,
    marks: &HashMap<crate::ccl::provenance::NodeId, Mark>,
) -> HashSet<Name> {
    fn go(
        e: &Expr,
        marks: &HashMap<crate::ccl::provenance::NodeId, Mark>,
        out: &mut HashSet<Name>,
    ) {
        if let TypedExprNode::Let {
            binding,
            bound_expr,
            ..
        } = &e.node
            && matches!(bound_expr.node, TypedExprNode::Defer)
            && marks.get(&bound_expr.node_id()) == Some(&Mark::Sink)
        {
            out.insert(binding.name.clone());
        }
        e.walk_children(|child| go(child, marks, out));
    }
    let mut out = HashSet::new();
    go(expr, marks, &mut out);
    out
}

impl LoweringContext {
    /// The compiler-owned deferred outputs the program must define: each HTTP route's response
    /// collection.
    pub(crate) fn required_definitions(&self) -> &HashSet<Name> {
        &self.required_definitions
    }

    /// How a diagnostic names the deferred binding `name`: the call a minted channel stands
    /// for, or the binding the program wrote, `deferred binding 'out'`.
    pub fn deferred_subject(&self, name: &Name) -> String {
        if let Some(subject) = self.sink_subjects.get(name) {
            return subject.clone();
        }
        match self.minted_channels.get(name.base()) {
            Some(spelled) => spelled.clone(),
            None => format!("deferred binding '{}'", name.base()),
        }
    }
}

/// Return the canonical data-source name for the requests side of
/// the route at `port`, `method` and `path`. A route is keyed by this name, and the listener by the port
/// as a number, so the name takes the number: `"8080"` and `"08080"` name one route.
pub fn http_requests_source_name(port: u16, method: &str, path: &str) -> String {
    format!(
        "__http_requests_{}",
        http_route_id(&port.to_string(), method, path)
    )
}

/// The part of a name minted for the route at `port`, `method` and `path` from its address as
/// strings, one identifier for each triple of strings and a different one for every other: each
/// argument keeps its ASCII letters and digits and writes every other character as its code
/// point in hex between two `_`, `_` included, and `_s_`, which no code point spells,
/// separates them.
fn http_route_id(port: &str, method: &str, path: &str) -> String {
    let id = |part: &str| -> String {
        part.chars()
            .map(|c| match c {
                'a'..='z' | 'A'..='Z' | '0'..='9' => c.to_string(),
                _ => format!("_{:x}_", u32::from(c)),
            })
            .collect()
    };
    [id(port), id(method), id(path)].join("_s_")
}

// ---------------------------------------------------------------------------
// Public API
// ---------------------------------------------------------------------------

/// Lower one CHL expression and tag its returned root with the source span.
///
/// The final leaf overrides any interim root attribution during folding.
/// Individual arms tag their interior products; this wrapper alone calls
/// `tag_source` for the expression root. See `src/ccl/design/provenance.md`,
/// "Lowering attribution".
pub fn lower_expr(
    expr: &Spanned<ChlExpr>,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    // Nested CHL operands call lower_expr directly.
    let lowered = crate::util::ensure_sufficient_stack(|| lower_expr_inner(expr, ctx))?;
    Ok(ctx.tag_source(lowered, expr.span))
}

fn lower_expr_inner(
    expr: &Spanned<ChlExpr>,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    match &expr.node {
        ChlExpr::Borrow(_) => Err(LoweringError::unsupported(
            expr.span,
            "a borrow is only allowed as an argument to a borrowing parameter",
        )),
        ChlExpr::Lit(lit) => lower_constant(lit),
        ChlExpr::Name(id) => {
            let name = id.as_str();
            if let Some(view) = name.strip_prefix(crate::ccl::materialize::CHANGES_PREFIX) {
                ctx.requested_changes.insert(view.into());
            }
            // Inside a refinement predicate (`{T where p}`), `_` is the anonymous
            // subject — the value being refined — which is the reserved binder
            // `__elem` (`docs/chl-spec.md`, "6.4 Refinement syntax").
            if ctx.in_refinement_predicate && name == "_" {
                return Ok(Expr::var(Name::elem()));
            }
            // Anywhere else `_` is the pattern that binds nothing (`docs/chl-spec.md`, "4.3.1
            // Destructuring patterns"), so no value is bound under it to read.
            if name == WILDCARD {
                return Err(LoweringError::unsupported(
                    expr.span,
                    "`_` binds nothing, so it reads no value: bind the value to a name to read it",
                ));
            }
            // The reference most likely means the refused binder spelled like it.
            if ctx.refused_module_binders.contains(name) {
                return Ok(Expr::error());
            }
            if ctx.names_a_module(name) {
                return Err(LoweringError::unsupported(
                    expr.span,
                    format!(
                        "`{name}` names a module, which is a value only as a run argument or a \
                         binding"
                    ),
                ));
            }
            Ok(ctx.reference(Name::raw(name), expr.span))
        }
        ChlExpr::Qualified(q) if nominal::names_a_type_member(q) => {
            if let Some(trait_) = ctx.trait_of_member(q)? {
                Err(traits::refuse_trait_member(&trait_, q, expr.span))
            } else {
                nominal::lower_member(q, expr.span, ctx)
            }
        }
        // `a::f` reads the instance a requirement names, which shadows a module of that name.
        ChlExpr::Qualified(q) if traits::reads_named_requirement(q, ctx) => {
            let instance = traits::named_requirement(q, ctx)?;
            traits::lower_instance_member(&instance, &q.name, ctx)
        }
        ChlExpr::Summon {
            trait_type,
            function,
        } => {
            // The instance `summon(T)` names is the requirement it places, at the types `T`
            // writes, a hole where it writes `_`.
            let instance = lower_trait_type(&trait_type.node, trait_type.span, ctx)?;
            traits::lower_instance_member(&instance, function, ctx)
        }
        // A member of another module lowers to the binder its module's chain
        // minted for it (`modules`).
        ChlExpr::Qualified(q) => Ok(match ctx.member(q, expr.span)? {
            Some(member) => Expr::var(member.name.raw()),
            None => Expr::error(),
        }),
        ChlExpr::MethodCall {
            receiver,
            method,
            args,
        } => nominal::lower_method_call(receiver, method, args, expr.span, ctx),
        ChlExpr::BinOp { left, op, right } => lower_binop(left, *op, right, ctx),
        ChlExpr::Compare {
            left,
            ops,
            comparators,
        } => lower_compare(left, ops, comparators, ctx),
        ChlExpr::BoolOp { op, operands } => lower_boolop(expr.span, *op, operands, ctx),
        ChlExpr::List(elts) => {
            let items: Result<Vec<_>, _> = elts.iter().map(|e| lower_expr(e, ctx)).collect();
            Ok(Expr::list(items?))
        }
        ChlExpr::ListComp(comp) => lower_list_comp(comp, ctx),
        ChlExpr::GenExp(comp) => lower_list_comp(comp, ctx),
        ChlExpr::Call { func, args } => lower_call(func, args, ctx),
        // `()` is the **unit value**, and CHL's only spelling for it
        // (`docs/chl-spec.md`, "6.6 The empty product is unit"). It lowers to
        // the CCL unit literal rather than a zero-element `Tuple` node, so the
        // one unit value has one term representation, just as it has one type. Collapsed here, at the surface boundary, rather
        // than in `Expr::tuple`: internal passes build tuples from
        // variable-length collections and a silent arity-0 reinterpretation
        // there would reach code this decision is not about.
        ChlExpr::Tuple(elts) if elts.is_empty() => Ok(Expr::lit(Lit::Unit)),
        ChlExpr::Tuple(elts) => {
            let items: Result<Vec<_>, _> = elts.iter().map(|e| lower_expr(e, ctx)).collect();
            Ok(Expr::tuple(items?))
        }
        ChlExpr::Subscript { target, index } => lower_subscript(target, index, expr.span, ctx),
        ChlExpr::Unwrap(target) => nominal::lower_unwrap(target, expr.span, ctx),
        // `lower_match_over` takes an arm whose whole body is `unreachable` before lowering
        // it, so this is any other position.
        ChlExpr::Unreachable => Err(LoweringError::unsupported(
            expr.span,
            "`unreachable` is accepted only as the whole body of a `match` arm",
        )),
        // Record value `(name=expr, ...)`. Lowered to a `Record` constructor:
        // `(x=1, y="foo")` becomes `Record([("x", Lit(1)), ("y", Lit("foo"))])`.
        ChlExpr::Record(fields) => {
            let mut out = Vec::with_capacity(fields.len());
            for RecordField {
                name,
                name_span,
                qualifier,
                value,
            } in fields
            {
                let field_name = ctx.label(qualifier, name, *name_span)?;
                if out
                    .iter()
                    .any(|entry: &RecordEntry| entry.label == field_name)
                {
                    return Err(LoweringError::unsupported(
                        *name_span,
                        format!("duplicate key `{field_name}` in record literal"),
                    ));
                }
                let label_occurrence = ctx.occurrence_at(*name_span);
                out.push(RecordEntry::new(
                    field_name,
                    label_occurrence,
                    lower_expr(value, ctx)?,
                ));
            }
            Ok(Expr::new(TypedExprNode::Record(out)))
        }
        // A colon-free brace group `{T, U}` is structural *type* syntax; it
        // has no term-level value. (It is accepted in annotation position as a
        // tuple type — see `lower_type_annotation`.)
        ChlExpr::BraceGroup(_) => Err(LoweringError::unsupported(
            expr.span,
            "`{…}` is type syntax (a tuple type `{T, U}`); \
             use `[…]` for a collection or `(…)` for a tuple value",
        )),
        ChlExpr::Rest => unreachable!("the parser builds `..` only last in a brace group"),
        // A brace record `{name: T}` is structural *type* syntax (a record
        // type); a record *value* is written with parentheses. (Accepted in
        // annotation position — see `lower_type_annotation`.)
        ChlExpr::BraceRecord(_) => Err(LoweringError::unsupported(
            expr.span,
            "`{…}` is type syntax (a record type `{name: T}`); \
             a record value is written `(name=value)`",
        )),
        // A Module type names the type of a module, not a value.
        ChlExpr::ModuleType(_) => Err(LoweringError::unsupported(
            expr.span,
            "`Module{…}` is a Module type, the type of a module; it is written as a \
             parameter's type or an alias, not as a value",
        )),
        // A refinement `{T where p}` is structural *type* syntax; it names a
        // type, not a value. (Accepted in annotation position — see
        // `lower_type_annotation`.)
        ChlExpr::BraceRefinement { .. } => Err(LoweringError::unsupported(
            expr.span,
            "`{T where p}` is a refinement *type*; it is written in annotation \
             position, not as a value",
        )),
        // A function type `T => U` or `T |=> U` is structural *type* syntax; it names a
        // type, not a value. (Accepted in annotation position — see `lower_type_expr`.)
        ChlExpr::FunctionType { arrow, .. } => Err(LoweringError::unsupported(
            expr.span,
            match arrow {
                chl_parser::ast::Arrow::Compute => {
                    "`T => U` is a function *type*; it is written in annotation \
                     position, not as a value"
                }
                chl_parser::ast::Arrow::Data => {
                    "`T |=> U` is a data-function *type*; it is written in annotation \
                     position, not as a value"
                }
            },
        )),
        ChlExpr::Forall { .. } => Err(LoweringError::unsupported(
            expr.span,
            "`forall (T) V` is a polymorphic *type*; it is written in annotation \
             position, not as a value",
        )),
        ChlExpr::TypeBinder { name, .. } => Err(LoweringError::unsupported(
            expr.span,
            format!(
                "`{0}: T` binds a value in a type, as a function type's domain `({0}: K) |=> \
                 V`, not as a value",
                name.node
            ),
        )),
        // Attribute access `target.attr` → `Apply(target, Proj(k))`. The `Proj` images
        // the `.attr` access the user wrote.
        ChlExpr::Attribute {
            target,
            attr,
            attr_span,
            attr_qualifier,
        } => {
            let key = Expr::new(TypedExprNode::Proj(ctx.projection_key(
                attr_qualifier,
                attr,
                *attr_span,
            )?));
            let target_expr = lower_expr(target, ctx)?;
            // The projection is tagged at the field's name, `x` in `p.x`, and the
            // `Apply` `lower_expr` returns at the whole access, so a position on the name
            // finds the projection and its type.
            let proj = ctx.tag_image(key, *attr_span);
            Ok(Expr::apply(target_expr, proj))
        }
        // Variant constructor `` `tag(payload) `` → `VariantCtor`. The bare form
        // `` `tag `` carries a `Unit` payload: a tag that names no payload still
        // injects *something*, and `Unit` is the value that carries no
        // information. So there is one constructor shape, not a nullary/unary
        // pair. The `VariantCtor` itself is this expression's root, so
        // `lower_expr` re-tags it `Source`; only the synthesized payload is
        // manufactured and tagged here.
        ChlExpr::VariantCtor {
            tag,
            tag_span,
            tag_qualifier,
            payload,
        } => {
            let label = ctx.label(tag_qualifier, tag, *tag_span)?;
            let payload = match payload {
                Some(ChlVariantPayload::Term(p)) => lower_expr(p, ctx)?,
                // Braces are a *type*'s field list; in a term the payload is
                // the value itself, in parens.
                Some(ChlVariantPayload::Fields(_)) => {
                    return Err(LoweringError::unsupported(
                        expr.span,
                        format!(
                            "`{{…}}` after a tag is a type's field list; a constructor's \
                             payload is a value in parens: `` `{tag}(𝑒) ``"
                        ),
                    ));
                }
                None => {
                    ctx.tag_machinery(Expr::lit(Lit::Unit), expr.span, "lower.variant_ctor_unit")
                }
            };
            let tag_occurrence = ctx.occurrence_at(*tag_span);
            Ok(Expr::variant_ctor(label, tag_occurrence, payload))
        }
        ChlExpr::Lambda { params, body } => {
            refuse_capitalized_lambda_binder(params)?;
            refuse_kind_on_value_params(params)?;
            lower_lambda(expr.span, params, body, ctx)
        }
        ChlExpr::UnaryOp { op, operand } => lower_unaryop(*op, operand, ctx),
        // Ternary `then_expr if cond else else_expr` → Case { [guard → value, true → orelse] }
        ChlExpr::IfExp {
            cond,
            then_expr,
            else_expr,
        } => {
            let guard = lower_expr(cond, ctx)?;
            let true_arm = lower_expr(then_expr, ctx)?;
            let false_arm = lower_expr(else_expr, ctx)?;
            // The ternary has no written else-guard; its always-true guard is
            // manufactured encoding.
            let else_guard =
                ctx.tag_machinery(Expr::lit(Lit::Bool(true)), expr.span, "lower.ternary_else");
            Ok(Expr::new(TypedExprNode::Case {
                scrutinee: None,
                branches: vec![
                    Branch {
                        pattern: None,
                        guard,
                        body: true_arm,
                    },
                    Branch {
                        pattern: None,
                        guard: else_guard,
                        body: false_arm,
                    },
                ],
                refuted: Default::default(),
            }))
        }
        // `target << value` — feed into a deferred output.
        ChlExpr::Feed { target, value } => lower_feed(target, value, ctx),
        // The one-line `match` (`match v { case `a: … }`), the only block value
        // that reaches an expression position. Every block *statement* value is
        // an assignment's right-hand side and routes through
        // `lower_assigned_value`, which carries the scope its position binds.
        //
        // The empty scope passed here is the one-line form's own: its arms are
        // expressions (`docs/chl-spec.md`, "The one-line form"), so no
        // statement — and so no name — can be bound inside it for the scope to
        // disambiguate.
        ChlExpr::Block(stmt) => lower_block_value(stmt, &[], &HashSet::new(), ctx),
        // `yield e` is only valid in a generator-for body; reject elsewhere.
        ChlExpr::Yield(_) => Err(LoweringError::unsupported(
            expr.span,
            "yield outside a generator for-loop context",
        )),
        // An unreadable sub-expression fails its enclosing statement. Its parse error
        // reports the failure, and statement recovery preserves usable declarations.
        ChlExpr::Error => Err(LoweringError::parse_hole(expr.span)),
    }
}

/// Lower the root module `module`, leaving its sinks declared
/// ([`LoweringContext::declared_sinks`]) and its tail unread. A program compiled for its value
/// ([`ProgramOutput`]) has the root's last statement as that value.
/// [`modules::lower_program`] attaches the sink output record once its runs are in place.
pub(super) fn lower_root(module: &ChlModule, ctx: &mut LoweringContext) -> LoweringResult {
    ctx.places.add_module(&[], &module.body);
    lower_module(module, ctx, Lowered::Root)
}

/// Lower `module`, a module other than the root, to the chain of its top-level
/// statements around [`modules::MODULE_BODY`], the placeholder for the code below
/// it wherever a run of it stands (`modules`). It has no value of its own
/// (`docs/chl-spec.md`, "9.17 No trailing expressions"). A run or a shared import
/// performs its whole top level, and whether the module is imported or run is decided
/// once every module is checked (`docs/chl-spec.md`, "Shareable modules").
pub fn lower_module_body(module: &ChlModule, ctx: &mut LoweringContext) -> LoweringResult {
    lower_module(module, ctx, Lowered::Module)
}

/// What a module lowers as.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Lowered {
    /// The root that supplies the program's output record or a test value.
    Root,
    /// Any other module, which is run or imported.
    Module,
}

/// The first statement at `module`'s top level that declares or writes mutable
/// state: a mutable variable, a write to one, a loaded declaration, a feed
/// declaration, or a feed's definition. A shared import of such a module keys its state
/// by its spelling (`ProgramLowering::shared_import`).
pub fn state_site(module: &ChlModule) -> Option<Span> {
    module.body.iter().find_map(|stmt| {
        let inner = match &stmt.node {
            ChlStmt::Pub { stmt, .. } => &stmt.node,
            other => other,
        };
        let state = matches!(
            inner,
            ChlStmt::MutAssign { .. }
                | ChlStmt::AugAssign { .. }
                | ChlStmt::LoadFrom { .. }
                | ChlStmt::Declare { .. }
                | ChlStmt::Define { .. }
        );
        state.then_some(stmt.span)
    })
}

fn lower_module(module: &ChlModule, ctx: &mut LoweringContext, lowered: Lowered) -> LoweringResult {
    // Module syntax that does not lower yet makes the module lower nothing, so no
    // lowering site has to account for it.
    let syntax = module_syntax::refuse_module_syntax(module);
    let mut errors = syntax.errors;
    errors.extend(
        module_name_binders(&syntax.binders, ctx, |kind| {
            !matches!(
                kind,
                modules::QualifierKind::Parameter | modules::QualifierKind::Binding
            )
        })
        .into_iter()
        .map(|(_, error)| error),
    );
    ctx.module_binders = syntax.binders;
    let members = modules::top_level_bindings(&module.body);
    errors.extend(modules::public_names_bound_twice(&members));
    errors.extend(use_name_members(&members, ctx));
    errors.extend(parameter_names_bound_twice(&module.body, &members, ctx));
    errors.extend(use_name_members(
        &modules::top_level_aliases(&module.body),
        ctx,
    ));
    errors.extend(use_name_members(
        &modules::top_level_nominal_types(&module.body),
        ctx,
    ));
    errors.extend(use_name_members(
        &modules::top_level_traits(&module.body),
        ctx,
    ));
    ctx.run_use_reads.clear();
    ctx.materialized_views.clear();
    ctx.requested_changes.clear();
    let mut value = if errors.is_empty() {
        // `pub` decides what an importer reaches, which the interface records,
        // and an `import` binds a name lowering resolves through the module's
        // scope. Neither leaves anything in the lowered tree.
        let unmarked = ChlModule {
            file: module.file,
            body: module
                .body
                .iter()
                .filter(|stmt| !matches!(stmt.node, ChlStmt::Import { .. }))
                .map(|stmt| match &stmt.node {
                    ChlStmt::Pub { stmt, .. } => (**stmt).clone(),
                    _ => stmt.clone(),
                })
                .collect(),
        };
        match lowered {
            Lowered::Root if ctx.program_output != ProgramOutput::Sinks => {
                lower_stmts_recovering(&unmarked, ctx, &mut errors)
            }
            Lowered::Root => lower_chain_recovering(&unmarked, ctx, &mut errors).map(|chain| {
                let span = module
                    .body
                    .last()
                    .map_or(Span::new(module.file, 0, 0), |stmt| stmt.span);
                let tail = ctx.tag_machinery(Expr::lit(Lit::Unit), span, "lower.sink_outputs");
                modules::fill_module_body(chain, tail)
            }),
            Lowered::Module => lower_chain_recovering(&unmarked, ctx, &mut errors),
        }
    } else {
        None
    };
    let views = std::mem::take(&mut ctx.materialized_views);
    ctx.lowered_views.extend(views);
    ctx.deferred_seeds.clear();
    ctx.deferred_views.clear();
    if let Some(chain) = &mut value {
        errors.extend(ctx.uses_above_their_runs(chain));
        errors.extend(traits::private_names_in_public_traits(&module.body, ctx));
    }
    // A block lowers its statements last to first, so they report in that order.
    // The reader reads first to last.
    errors.sort_by_key(|e| {
        let span = e.span();
        (span.file, span.start, span.end)
    });
    LoweringResult { value, errors }
}

/// One error per binder spelled like a name that denotes a module, other than
/// a member bound to a module itself: `m::f` names a module's member, so a binder
/// spelled `m` would give one spelling two meanings in one scope
/// (`docs/chl-spec.md`, "9.6 Qualified references").
///
/// `kinds` selects the names checked: an import's, a run's, and a `use` name's
/// are in scope before the module lowers, and a parameter's and a binding's once
/// they are declared ([`LoweringContext::declare_module_parameter`]). Each
/// error comes with the name its binder takes.
pub(super) fn module_name_binders(
    binders: &[(SmolStr, Span)],
    ctx: &LoweringContext,
    kinds: impl Fn(modules::QualifierKind) -> bool,
) -> Vec<(SmolStr, LoweringError)> {
    binders
        .iter()
        .filter_map(|(name, span)| {
            let qualifier = ctx
                .module
                .qualifiers
                .get(name.as_str())
                .filter(|q| kinds(q.kind))?;
            let own =
                qualifier.statement.start <= span.start && span.end <= qualifier.statement.end;
            // A member bound to a module, and a parameter of Module type, bind the name
            // their own statement gives the qualifier.
            if matches!(
                qualifier.kind,
                modules::QualifierKind::Binding | modules::QualifierKind::Parameter
            ) && own
            {
                return None;
            }
            let what = qualifier.kind.describe();
            let note = match qualifier.kind {
                modules::QualifierKind::Import => "imported here",
                modules::QualifierKind::Run => "run here",
                modules::QualifierKind::Parameter => "the parameter",
                modules::QualifierKind::Binding => "bound here",
                modules::QualifierKind::Use { .. } => "bound by `use` here",
            };
            Some((
                name.clone(),
                LoweringError::unsupported(
                    *span,
                    format!("`{name}` is {what}, so no binder in its module takes it"),
                )
                .with_related(qualifier.statement, note),
            ))
        })
        .collect()
}

/// One error per parameter whose name an earlier parameter, a `use` name or a
/// member of the module also takes: a parameter is in scope throughout its
/// module, and so is a `use` name, so any of them would give one spelling two
/// meanings at the top level (`docs/chl-spec.md`, "9.4 Parameters").
fn parameter_names_bound_twice(
    stmts: &[Spanned<ChlStmt>],
    members: &[modules::TopLevelBinding],
    ctx: &LoweringContext,
) -> Vec<LoweringError> {
    let mut errors = Vec::new();
    let mut parameters: HashMap<&str, Span> = HashMap::new();
    for stmt in stmts {
        let ChlStmt::Param { name, .. } = &stmt.node else {
            continue;
        };
        if let Some(used) = ctx.module.uses.get(&name.node) {
            errors.push(
                LoweringError::unsupported(
                    stmt.span,
                    format!(
                        "`{}` is a `use` name, so no parameter of its module takes it",
                        name.node
                    ),
                )
                .with_related(used.item, "bound by `use` here"),
            );
        }
        if let Some(earlier) = parameters.insert(name.node.as_str(), stmt.span) {
            errors.push(
                LoweringError::unsupported(
                    stmt.span,
                    format!("`{}` is already a parameter", name.node),
                )
                .with_related(earlier, "declared here first"),
            );
        }
    }
    for member in members {
        if let Some(parameter) = parameters.get(member.name.as_str()) {
            errors.push(
                LoweringError::unsupported(
                    member.span,
                    format!(
                        "`{}` is a parameter, so no member of its module takes it",
                        member.name
                    ),
                )
                .with_related(*parameter, "the parameter"),
            );
        }
    }
    errors
}

/// One error per member spelled like a `use` name: a `use` name is in scope
/// throughout its module, so a member of that spelling would give one spelling
/// two meanings at the top level (`docs/chl-spec.md`, "9.6 Qualified
/// references").
fn use_name_members(
    members: &[modules::TopLevelBinding],
    ctx: &LoweringContext,
) -> Vec<LoweringError> {
    members
        .iter()
        .filter_map(|member| {
            let used = ctx.module.uses.get(&member.name)?;
            Some(
                LoweringError::unsupported(
                    member.span,
                    format!(
                        "`{}` is a `use` name, so no member of its module takes it",
                        member.name
                    ),
                )
                .with_related(used.item, "bound by `use` here"),
            )
        })
        .collect()
}

#[cfg(test)]
pub(crate) mod test_helpers {
    //! Shared test fixtures for the `lower` submodules' inline `mod tests`.

    use crate::{
        ccl::{
            Type,
            lower::{LoweringContext, LoweringError},
        },
        chl_parser::{
            FileId,
            ast::{Expr as ChlExpr, Module as ChlModule, Spanned},
        },
    };

    /// Parse a CHL expression, the root of its own one-file map, and return the
    /// AST node.
    pub(crate) fn parse_expr(code: &str) -> Spanned<ChlExpr> {
        chl_parser::parse_expression(FileId::ROOT, code)
            .into_result()
            .expect("Failed to parse expression")
    }

    /// Create a minimal registered source for tests that only care about name recognition.
    pub(crate) fn stub_source(name: &str) -> crate::ccl::SourceDefinition {
        use crate::interpreter::{BaseType, Extent, TestDataSource};
        TestDataSource::new(
            name,
            Type::Base(BaseType::String),
            Extent::Base(BaseType::String),
        )
        .into()
    }

    /// Lower `module` alone, as the root of a program of one module, under `ctx`, which holds
    /// `std`'s instances ([`std_context`]). A test of lowering reads the tree this gives: the
    /// names lowering mints count from the context's start, which lowering `std` into the same
    /// context, as [`crate::ccl::lower::modules::lower_program`] does, would advance.
    pub(crate) fn lower_stmts(
        module: &ChlModule,
        ctx: &mut LoweringContext,
    ) -> crate::ccl::lower::LoweringResult {
        assert!(
            ctx.instances.has_std(),
            "a module lowered alone reads `std`'s instances from its context (`std_context`)"
        );
        let lowered = super::lower_root(module, ctx);
        let sinks = std::mem::take(&mut ctx.declared_sinks);
        let mut errors = lowered.errors;
        let value = lowered.value.map(|body| {
            let (body, refused) = super::stmts::finish_program(&module.body, body, &sinks, ctx);
            errors.extend(refused);
            body
        });
        errors.sort_by_key(|e| {
            let span = e.span();
            (span.file, span.start, span.end)
        });
        crate::ccl::lower::LoweringResult { value, errors }
    }

    /// A context outside any program, holding `std`'s traits and instances as a module the
    /// prelude reaches does ([`crate::ccl::lower::std_instances`]), so a comprehension's `for`
    /// clause lowers.
    pub(crate) fn std_context() -> LoweringContext {
        LoweringContext {
            instances: crate::ccl::lower::std_instances(),
            ..LoweringContext::for_value()
        }
    }

    /// Lower the CHL type expression `code`, a polymorphic type included, where a module the
    /// prelude reaches names it, so `Option(Int)` lowers.
    pub(crate) fn lower_type(code: &str) -> Type {
        let mut ctx = LoweringContext::for_value();
        let program = crate::ccl::load::LoadedProgram::test("1");
        super::modules::lower_program(&program, &mut ctx)
            .into_result()
            .expect("a program of one literal lowers");
        let expr = parse_expr(code);
        ctx.places.add_module(
            &[],
            &[Spanned::new(
                expr.span,
                chl_parser::ast::Stmt::Expr(expr.clone()),
            )],
        );
        super::stmts::lower_type_expr_or_poly(&expr, &mut ctx)
            .unwrap_or_else(|e| panic!("`{code}` lowers as a type: {e:?}"))
    }

    /// Parse a CHL module, the root of its own one-file map, keeping its errors.
    pub(crate) fn parse_module_result(code: &str) -> chl_parser::parser::ParseResult<ChlModule> {
        chl_parser::parse_module(FileId::ROOT, code)
    }

    /// Parse a CHL module, the root of its own one-file map.
    pub(crate) fn parse_module(code: &str) -> ChlModule {
        chl_parser::parse_module(FileId::ROOT, code)
            .into_result()
            .expect("Failed to parse module")
    }

    /// Lower `code` as a program, expect exactly one lowering error, and return it.
    ///
    /// Test-only convenience: most negative-path tests want to check the
    /// single error they expect against a pattern, so we unpack the `Vec`
    /// here once instead of at every call site.
    pub(crate) fn expect_one_lowering_error(code: &str) -> LoweringError {
        let errs = lower_stmts(&parse_module(code), &mut std_context())
            .into_result()
            .expect_err("expected lowering error");
        assert_eq!(
            errs.len(),
            1,
            "expected exactly one lowering error, got {}: {errs:?}",
            errs.len()
        );
        errs.into_iter().next().unwrap()
    }
}

/// Record each occurrence `expr` holds that nothing recorded yet at `span`, the span its
/// node is tagged with: a binder or label lowering makes for itself rather than one the
/// source writes, which [`LoweringContext::occurrence_at`] records at its own span.
fn tag_held_occurrences(expr: &Expr, span: Span, label: RewriteLabel) {
    expr.walk_occurrences(|occurrence, _| {
        crate::ccl::provenance::lowering_occurrence_fallback(occurrence.id(), span, label)
    });
}

#[cfg(test)]
mod tests {
    #[test]
    fn a_deep_sum_lowers() {
        let source = vec!["1"; 1_600].join(" + ");
        let parsed = super::test_helpers::parse_expr(&source);
        let mut ctx = super::test_helpers::std_context();
        let lowered = super::lower_expr(&parsed, &mut ctx).expect("the sum lowers");
        let mut pending = vec![&lowered];
        let mut nodes = 0;
        while let Some(node) = pending.pop() {
            nodes += 1;
            node.walk_children(|child| pending.push(child));
        }
        assert!(nodes >= 3_199, "1,600 literals and 1,599 additions");
    }

    /// Constructs that CHL deliberately doesn't support, rejected at parse time
    /// Bare `yield`, decorators and `for/else` are not in the grammar.
    #[test]
    fn parser_rejects_constructs_outside_chl_grammar() {
        let cases: &[&str] = &[
            // Bare `yield` (no value).
            indoc::indoc! {r#"
                def bad(xs):
                    for x in xs:
                        yield
                bad"#},
            // Function decorators.
            indoc::indoc! {r#"
                @some_decorator
                def f(x):
                    x + 1
                f"#},
            // `for/else`.
            indoc::indoc! {r#"
                def bad(xs):
                    for x in xs:
                        yield x
                    else:
                        pass
                bad"#},
        ];
        for code in cases {
            let result = super::test_helpers::parse_module_result(code);
            assert!(
                !result.errors.is_empty(),
                "expected parse error for:\n{code}"
            );
        }
    }

    /// Projected targets write places and do not bind values.
    #[test]
    fn a_projected_target_is_not_a_binding() {
        for code in [
            indoc::indoc! {r#"
            x = (a=0)
            x.a = 1
            x"#},
            indoc::indoc! {r#"
            x = [1]
            x[0] = 1
            x"#},
        ] {
            let errs = super::test_helpers::lower_stmts(
                &super::test_helpers::parse_module(code),
                &mut super::test_helpers::std_context(),
            )
            .into_result()
            .expect_err("expected a lowering error");
            assert!(
                format!("{errs:?}").contains("a projected target writes a place"),
                "expected the projected-target diagnostic for:\n{code}\ngot {errs:?}"
            );
        }
    }

    /// A program holds only the members of `std` it reads
    /// (`src/ccl/design/nominal-types.md`, "`Option` in `std`"), so one that names
    /// none lowers as it would without the prelude. The functions of one `impl` block bind
    /// together, so reading `is_none` holds `value` too.
    #[test]
    fn a_program_links_only_the_option_members_it_reads() {
        fn imported_bindings(e: &crate::ccl::Expr, out: &mut Vec<String>) {
            let binders: Vec<&crate::ccl::Name> = match &e.node {
                super::TypedExprNode::Let { binding, .. } => vec![&binding.name],
                super::TypedExprNode::DefGroup { bindings, .. } => {
                    bindings.iter().map(|(binding, _)| &binding.name).collect()
                }
                _ => Vec::new(),
            };
            for name in binders {
                if matches!(name.home(), Some(crate::ccl::Home::Import(_))) {
                    out.push(name.base().to_string());
                }
            }
            e.fold_children((), |(), c| imported_bindings(c, out));
        }
        for (code, bound) in [
            (
                indoc::indoc! {r#"
                m = map([(1, 10)])
                m[1]"#},
                &[][..],
            ),
            ("Option::some(1)", &["Option::some"][..]),
            (
                indoc::indoc! {r#"
                    m = map([(1, 10)])
                    m[1].is_none()"#},
                &["Option::is_none", "Option::value"][..],
            ),
        ] {
            let program = crate::ccl::load::LoadedProgram::test(code);
            let lowered =
                super::modules::lower_program(&program, &mut super::LoweringContext::for_value())
                    .into_result()
                    .unwrap_or_else(|e| panic!("`{code}` lowers: {e:?}"));
            let mut found = Vec::new();
            imported_bindings(&lowered, &mut found);
            assert_eq!(found, bound, "the `std` members `{code}` links");
        }
    }
}
