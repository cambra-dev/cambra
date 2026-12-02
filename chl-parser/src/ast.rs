//! Span-bearing CHL syntax consumed by CCL lowering and `chl-interp`.
//!
//! AST shape choices are specified in `chl-parser/design-chl-parser.md`,
//! "Stage 3 — AST (`ast.rs`)". Type-expression nodes retain syntax for lowering to interpret.

use smol_str::SmolStr;

pub use super::source_map::FileId;

/// A byte range in one source file.
///
/// Half-open: `start..end` covers bytes `start, start+1, …, end-1` of the file
/// `file` names. Offsets count from the start of that file, so editing one file
/// moves no span in another.
///
/// # Why byte offsets, not line/col
///
/// - **Composition is integer arithmetic.** Span joins, ordering, and
///   containment checks are `min` / `max` / `<=`. Line/col representations
///   need a same-line vs. different-line special case at every site.
/// - **AST stays cheap.** A [`FileId`] and two `usize`s, no allocations,
///   `Copy`.
/// - **Single source of truth.** Line/col is derivable from offset + the
///   source text via a one-time newline-index scan and an `O(log n)`
///   binary search. Storing line/col alongside risks drift; offsets only
///   ever degrade to "points at the wrong character", which is detectable.
///
/// The render-time tradeoff — needing the source text + a newline index to
/// turn `42` into "line 5, column 12" — is paid only when emitting
/// diagnostics, through the [`SourceMap`](super::source_map::SourceMap) the
/// `file` indexes.
// Wire shape (inspector): `{ "file": N, "start": N, "end": N }` — the file's
// index and byte offsets, exactly what the `/api/snapshot` schema specifies.
// The field names are already lowercase single words, so no `rename_all` is
// needed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize)]
pub struct Span {
    pub file: FileId,
    pub start: usize,
    pub end: usize,
}

impl Span {
    pub fn new(file: FileId, start: usize, end: usize) -> Self {
        Self { file, start, end }
    }

    /// Span covering both `self` and `other` (and any text between them).
    ///
    /// Both spans lie in one file: no text lies between two files, so a join
    /// across them has no meaning.
    pub fn join(self, other: Span) -> Span {
        debug_assert_eq!(
            self.file, other.file,
            "Span::join of spans in two files: {self:?} and {other:?}"
        );
        Span {
            file: self.file,
            start: self.start.min(other.start),
            end: self.end.max(other.end),
        }
    }

    pub fn as_range(self) -> std::ops::Range<usize> {
        self.start..self.end
    }
}

impl From<Span> for std::ops::Range<usize> {
    fn from(s: Span) -> Self {
        s.as_range()
    }
}

/// Compact user-facing rendering: `start..end`. Used by chumsky's `Rich`
/// error formatter via its `S: Display` bound, and by [`ParseError`]'s
/// one-line `Display`, which describes an error in a file the reader already
/// knows.
///
/// [`ParseError`]: super::parser::ParseError
impl std::fmt::Display for Span {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}..{}", self.start, self.end)
    }
}

/// Implement `chumsky::span::Span` so our AST's `Span` can be used as the
/// span type in the chumsky parser without copying spans through a separate
/// representation. The context is the file: chumsky builds every span it
/// derives from the end-of-input span's context, so the file the parser was
/// handed reaches every node.
impl chumsky::span::Span for Span {
    type Context = FileId;
    type Offset = usize;

    fn new(file: FileId, range: std::ops::Range<usize>) -> Self {
        Span::new(file, range.start, range.end)
    }

    fn context(&self) -> FileId {
        self.file
    }

    fn start(&self) -> usize {
        self.start
    }

    fn end(&self) -> usize {
        self.end
    }
}

/// Implement `ariadne::Span` so a diagnostic labels a [`Span`] directly, and a
/// report's labels may lie in several files: ariadne fetches each label's file
/// from the [`SourceMap`](super::source_map::SourceMap) by its [`FileId`].
impl ariadne::Span for Span {
    type SourceId = FileId;

    fn source(&self) -> &FileId {
        &self.file
    }

    fn start(&self) -> usize {
        self.start
    }

    fn end(&self) -> usize {
        self.end
    }
}

/// A value of `T` together with the source span it came from.
#[derive(Debug, Clone, PartialEq)]
pub struct Spanned<T> {
    pub span: Span,
    pub node: T,
}

impl<T> Spanned<T> {
    pub fn new(span: Span, node: T) -> Self {
        Self { span, node }
    }
}

// ---------------------------------------------------------------------------
// Module
// ---------------------------------------------------------------------------

/// A complete CHL source file: a sequence of top-level statements.
#[derive(Debug, Clone, PartialEq)]
pub struct Module {
    /// The file the module was parsed from. Every span in `body` lies in it.
    pub file: FileId,
    pub body: Vec<Spanned<Stmt>>,
}

// ---------------------------------------------------------------------------
// Statements
// ---------------------------------------------------------------------------

/// A CHL statement.
///
/// CHL statements correspond to lines (or block-introducing constructs) at
/// the top level of a function or module body. Expression-only lines are
/// wrapped in [`Stmt::Expr`].
#[derive(Debug, Clone, PartialEq)]
pub enum Stmt {
    /// A bare expression evaluated for effect (or as a module's final value).
    Expr(Spanned<Expr>),

    /// Assignment: `target = value`, or `target ^= value` for an opaque binder
    /// ([`BindingTransparency`]).
    Assign {
        target: Spanned<AssignTarget>,
        value: Spanned<Expr>,
        transparency: BindingTransparency,
    },

    /// Annotated assignment: `target: ty = value` or `target <: ty = value`.
    ///
    /// The annotation type is itself an [`Expr`] (type expressions are arbitrary
    /// expressions); interpretation lives in lowering. An annotation with no value is a
    /// [`Stmt::Declare`].
    AnnAssign {
        target: Spanned<AssignTarget>,
        annotation: TypeAnnotation,
        value: Spanned<Expr>,
    },

    /// A declaration with an annotation and no value: `out: Feed(Int)`.
    ///
    /// A feed is the one binding introduced before anything gives it a value: the
    /// statements that feed it give it one (`docs/chl-spec.md`, "3.7 Feed operator `<<`").
    /// Under `@Builtin` the compiler gives it its value. Which annotations may be declared this
    /// way is lowering's to decide.
    Declare {
        target: Spanned<AssignTarget>,
        annotation: TypeAnnotation,
        /// The `@Builtin` decorator on the line above: the compiler supplies the value
        /// (`docs/chl-spec.md`, "9.16 The std root").
        builtin: Option<Span>,
    },

    /// Augmented assignment: `target op= value`, e.g. `x += 1`.
    AugAssign {
        target: Spanned<AssignTarget>,
        op: AugOp,
        value: Spanned<Expr>,
    },

    /// Mutable assignment: `target := value`, or `target: ty := value` with an
    /// optional type annotation. `:=` is the *mutability* signal — it marks the
    /// assignment as a store introduction (first `:=` to a name) or a store write
    /// (subsequent), so lowering never has to guess `MutWrite`-vs-`Let` from a
    /// name registry. The annotation is optional: bare `x := 0` is an induction
    /// accumulator, and `x: Cell(V) := 0` a cell in the default realm.
    MutAssign {
        target: Spanned<AssignTarget>,
        annotation: Option<TypeAnnotation>,
        value: Spanned<Expr>,
    },

    /// A declaration seeded from the version this source replaces:
    ///
    /// ```text
    /// @LoadFrom(qty)
    /// qty_units: Map(String, Int)
    /// ```
    ///
    /// The decorator is where the value comes from. Without it, `y: T` is a
    /// [`Stmt::Declare`].
    ///
    /// `source` names a mutable variable of the **previous** version, which this
    /// one need not declare; lowering resolves it against nothing in this scope.
    LoadFrom {
        target: Spanned<AssignTarget>,
        annotation: TypeAnnotation,
        source: Spanned<SmolStr>,
    },

    /// Defer-define statement: `target <<= value`.
    ///
    /// Distinct from [`Stmt::AugAssign`] because it has no corresponding plain
    /// binary operator — it always defines a previously-deferred output.
    Define {
        target: Spanned<AssignTarget>,
        value: Spanned<Expr>,
    },

    /// `if cond: ... elif cond2: ... else: ...`.
    ///
    /// `branches` is non-empty and contains the `if` plus any `elif`s in
    /// source order. `else_body` is `Some` iff an `else:` block was written.
    If {
        branches: Vec<IfBranch>,
        else_body: Option<Vec<Spanned<Stmt>>>,
    },

    /// `raise e`: raise the exception `e` (`docs/chl-spec.md`, "Exceptions").
    Raise(Spanned<Expr>),

    /// `try: … except T as e: …`: run the body, and where it raises an exception a clause
    /// catches, run the first such clause instead (`docs/chl-spec.md`, "Exceptions").
    ///
    /// A block statement mirroring [`Stmt::If`], value-yielding by the same rule. `handlers`
    /// is non-empty and in source order.
    Try {
        body: Vec<Spanned<Stmt>>,
        handlers: Vec<ExceptClause>,
    },

    /// ``match scrutinee: case `tag(binder): … case `tag2: …`` — tag dispatch over
    /// a `cambra::ccl::Type::Variant`.
    ///
    /// A block statement mirroring [`Stmt::If`], and value-yielding by the same
    /// rule: in a position that requires a value, every arm's block must end in
    /// a value-yielding statement (`docs/chl-spec.md`, "4.5 `if` / `elif` / `else`").
    /// `arms` is non-empty and in source order; first match wins, though the
    /// arms are tag-disjoint so order is not observable.
    Match {
        scrutinee: Spanned<Expr>,
        arms: Vec<MatchArm>,
    },

    /// `for target in iter: body`.
    For {
        target: Spanned<AssignTarget>,
        iter: Spanned<Expr>,
        body: Vec<Spanned<Stmt>>,
    },

    /// `def name(type_params, params) => output requires … causes …: body`.
    ///
    /// The type parameters are the capitalized leading parameters, kept apart from
    /// `params` because they are not arguments: `params` alone is the arity.
    /// `name` spans the identifier alone, not the `def` keyword.
    FunctionDef {
        /// The nominal type an associated function belongs to, `Price` in
        /// `def Price::discounted(…)` (`docs/chl-spec.md`, "Associated functions and
        /// methods"). `None` for a module function.
        owner: Option<Spanned<SmolStr>>,
        name: Spanned<SmolStr>,
        type_params: Vec<TypeParam>,
        params: Vec<Param>,
        output: Option<Spanned<Expr>>,
        requires: Box<Clause<Requirement>>,
        causes: Box<Clause<TraitType>>,
        body: Vec<Spanned<Stmt>>,
        /// The `@Builtin` decorator on the line above: the compiler supplies the body, which is
        /// empty (`docs/chl-spec.md`, "9.16 The std root").
        builtin: Option<Span>,
    },

    /// `@Builtin type N`: a type the compiler supplies, declared by a std module
    /// (`docs/chl-spec.md`, "9.16 The std root").
    BuiltinType {
        name: Spanned<SmolStr>,
        /// The `@Builtin` decorator on the line above.
        builtin: Span,
    },

    /// `type N(P…):` over constructor lines, or `type N(P…) = R` (`docs/chl-spec.md`,
    /// "Declaring a nominal type").
    TypeDecl(TypeDecl),

    /// `impl N(P…):` over `def`s, each an associated function of `N`
    /// (`docs/chl-spec.md`, "Associated functions and methods").
    Impl(ImplBlock),
    /// `instance Area(Circle):` — an instance of a trait (`docs/chl-spec.md`, "Declaring an
    /// instance").
    Instance(ImplBlock),

    /// `trait T(P…):` over associated types and function signatures
    /// (`docs/chl-spec.md`, "Declaring a trait").
    TraitDecl(TraitDecl),

    /// `with <binding> = <context>: body` — a transaction block. The context
    /// is `begin()` (the transaction marker); `binding`, when present, names
    /// the transaction's commit time (`with t = begin(): …`) — parsed but not
    /// yet consumed by lowering (reserved for transaction-handle operations).
    /// See src/ccl/design/mutability.md.
    With {
        binding: Option<SmolStr>,
        context: Spanned<Expr>,
        body: Vec<Spanned<Stmt>>,
    },

    /// `return value` (only valid inside a function body; not enforced here).
    Return(Option<Spanned<Expr>>),

    /// `import a::b(arg=e, …) as c use f, T as U` — bind the shared import of a
    /// module at its arguments (`docs/chl-spec.md`, "9.2 Imports"). `args` is
    /// empty for both `import m` and `import m()`.
    Import {
        path: WrittenPath,
        args: Vec<KeywordArg>,
        alias: Option<Spanned<SmolStr>>,
        uses: Vec<UseItem>,
    },

    /// `run m(arg=e, …) as n use f` — declare a run of a module
    /// (`docs/chl-spec.md`, "9.3 Runs"). `args` is empty for both `run m` and
    /// `run m()`.
    Run {
        path: WrittenPath,
        args: Vec<KeywordArg>,
        alias: Option<Spanned<SmolStr>>,
        uses: Vec<UseItem>,
        /// The predecessor's run this one was, from `@RenamedFrom(eu)` on the
        /// line above (`docs/chl-spec.md`, "9.18 Reloading a program of
        /// modules"). The statement's span then begins at the decorator.
        renamed_from: Option<Spanned<SmolStr>>,
    },

    /// `param x: T = e`, or `param T <: B = U` for a type parameter
    /// (`docs/chl-spec.md`, "9.4 Parameters").
    ///
    /// A capitalized name is a type parameter. The parser accepts only the
    /// exact annotation on a value parameter and only the bounded one on a type
    /// parameter, so the annotation's mode always agrees with the name's case.
    Param {
        name: Spanned<SmolStr>,
        annotation: Option<TypeAnnotation>,
        default: Option<Spanned<Expr>>,
        /// The `const` keyword, on `const param x: T` (`docs/chl-spec.md`, "9.4
        /// Parameters").
        constant: Option<Span>,
    },

    /// `@Discard` on the line above a declaration head: what the version this
    /// source replaces held there is intentionally gone (`docs/chl-spec.md`,
    /// "8.9 `@Discard` \[Decided\]").
    Discard(DiscardHead),

    /// `pub` before the statement that introduces a member (`docs/chl-spec.md`,
    /// "9.5 Visibility").
    ///
    /// `keyword` is the span of `pub` itself. It is where the statement starts,
    /// except on a loaded declaration, whose `pub` stands on the line below the
    /// decorator: `@LoadFrom(qty)` above `pub held: Int`.
    ///
    /// **Invariant:** in a parse with no errors, the inner statement is a
    /// [`Stmt::Assign`], [`Stmt::AnnAssign`], [`Stmt::Declare`], [`Stmt::MutAssign`],
    /// [`Stmt::LoadFrom`], [`Stmt::FunctionDef`], [`Stmt::TypeDecl`] or [`Stmt::TraitDecl`]. The
    /// parser reports `pub` on any other statement as a parse error. Whether a `:=`
    /// introduces a mutable variable, and whether the statement stands at a
    /// module's top level, are left to lowering.
    Pub {
        keyword: Span,
        stmt: Box<Spanned<Stmt>>,
    },

    /// `pass` — no-op statement that holds a place where a block is required.
    Pass,

    /// Recovery placeholder inserted when the parser's statement-level
    /// `recover_with` fired. The placeholder's [`Span`] covers the source
    /// range that was skipped during recovery.
    ///
    /// **Contract.** This variant exists *only* when [`super::parser::ParseResult::errors`]
    /// is non-empty. Callers must inspect `errors` before consuming the AST;
    /// downstream passes given an error-free parse may treat this variant as
    /// unreachable. Mixing recovered ASTs into the compilation pipeline
    /// without first surfacing the parse errors is a caller bug.
    Error {
        /// The names the skipped statement's head binds, where the head reads as one:
        /// `x = …`, `a, b = …`, `x: …`, `x ^= …`, `x := …`, `def f…` or `param x…`,
        /// after an optional `pub`. Empty when it does not.
        binds: Vec<SmolStr>,
        /// Whether the head is a `:=`, which writes a name already in scope rather than
        /// introducing it.
        mut_assign: bool,
        /// The module names an `import` or `run` head binds: its `as` name, or its path's
        /// last segment when it has no `as`.
        modules: Vec<SmolStr>,
        /// Whether the head is an `import` or `run` cut off after its `as`, so binding a module
        /// name no one can read.
        unknown_module: bool,
    },
}

impl Stmt {
    /// The blocks this statement runs in its own place, in written order: an `if`'s branches
    /// and its `else`, a `match`'s arms, a `try`'s block and its `except` clauses. A `for`
    /// body and a `with` block are not among them: one runs once per element, the other as
    /// a transaction.
    pub fn branch_blocks(&self) -> Vec<&[Spanned<Stmt>]> {
        match self {
            Stmt::If {
                branches,
                else_body,
            } => branches
                .iter()
                .map(|b| b.body.as_slice())
                .chain(else_body.as_deref())
                .collect(),
            Stmt::Match { arms, .. } => arms.iter().map(|a| a.body.as_slice()).collect(),
            Stmt::Try { body, handlers } => std::iter::once(body.as_slice())
                .chain(handlers.iter().map(|h| h.body.as_slice()))
                .collect(),
            _ => Vec::new(),
        }
    }
}

/// A module path as a statement writes it, `shop::cart`, each segment with its
/// span (`docs/chl-spec.md`, "9.1 Vocabulary"). [`Self::to_path`] gives the
/// module it names.
///
/// **Invariant:** at least one segment, each beginning with a lowercase letter
/// and none with `__` (`docs/chl-spec.md`, "9.15 Module files"). The parser
/// refuses any other path.
#[derive(Debug, Clone, PartialEq)]
pub struct WrittenPath {
    pub segments: Vec<Spanned<SmolStr>>,
}

impl WrittenPath {
    /// The span from the first segment to the last.
    pub fn span(&self) -> Span {
        let first = self.segments.first().expect("a module path has a segment");
        let last = self.segments.last().expect("a module path has a segment");
        first.span.join(last.span)
    }

    /// The module this path names, or `None` when a segment breaks the rule
    /// of [`crate::module_path::segment_error`], which the parser reported.
    pub fn to_path(&self) -> Option<crate::module_path::ModulePath> {
        self.segments
            .iter()
            .all(|s| crate::module_path::segment_error(&s.node).is_none())
            .then(|| {
                crate::module_path::ModulePath::new(self.segments.iter().map(|s| s.node.clone()))
            })
    }
}

/// One name a `use` clause binds: `f`, or `T as U` (`docs/chl-spec.md`, "9.2
/// Imports").
///
/// **Invariant:** `alias`, when present, has the case of `name`: a type member
/// is bound to a capitalized name and a value member to a lowercase one.
#[derive(Debug, Clone, PartialEq)]
pub struct UseItem {
    pub name: Spanned<SmolStr>,
    pub alias: Option<Spanned<SmolStr>>,
}

/// One keyword argument of a [`Stmt::Run`] or a [`Stmt::Import`]: `port="8080"`.
#[derive(Debug, Clone, PartialEq)]
pub struct KeywordArg {
    pub name: Spanned<SmolStr>,
    pub value: Spanned<Expr>,
}

/// The declaration head a [`Stmt::Discard`] marks gone.
#[derive(Debug, Clone, PartialEq)]
pub enum DiscardHead {
    /// `stock` — a variable.
    Name(Spanned<SmolStr>),
    /// `run m as n` — a run, and every variable it held.
    Run {
        path: WrittenPath,
        alias: Option<Spanned<SmolStr>>,
    },
}

/// One branch of an [`Stmt::If`]: a guard and the body to run when it holds.
#[derive(Debug, Clone, PartialEq)]
pub struct IfBranch {
    pub cond: Spanned<Expr>,
    pub body: Vec<Spanned<Stmt>>,
}

/// One clause of a [`Stmt::Try`]: `except T as e: body`, catching each exception the body
/// raises whose type is a subtype of `ty`, bound to `binding` where one is written.
#[derive(Debug, Clone, PartialEq)]
pub struct ExceptClause {
    pub ty: Spanned<Expr>,
    pub binding: Option<Spanned<SmolStr>>,
    pub body: Vec<Spanned<Stmt>>,
}

/// One arm of a [`Stmt::Match`]: ``case `tag(binder): body``.
///
/// The pattern spells its tag exactly as [`Expr::VariantCtor`] does — the
/// backtick and the parenthesised payload — so destructuring reads as the
/// inverse of the construction it matches.
#[derive(Debug, Clone, PartialEq)]
pub struct MatchArm {
    /// The tag this arm matches, or `None` for the **default arm** `case _:`,
    /// which matches whatever the tagged arms did not.
    ///
    /// Mirrors `cambra::ccl::Branch`'s `pattern: Option<Pattern>`, which is
    /// the shape this lowers to: a tag-less branch in a scrutinee-`Case`.
    pub pattern: Option<ArmPattern>,
    pub body: Vec<Spanned<Stmt>>,
}

/// What a tagged [`MatchArm`] matches: a variant's tag, or a nominal type's constructor.
#[derive(Debug, Clone, PartialEq)]
pub enum ArmPattern {
    /// `` case `tag(v): ``.
    Tag(MatchPattern),
    /// `case Shape::rect(w, h):` (`docs/chl-spec.md`, "4.10 `match` — tag dispatch").
    Constructor(ConstructorPattern),
}

impl ArmPattern {
    /// The tag a variant arm matches, or `None` for a constructor arm.
    pub fn as_tag(&self) -> Option<&MatchPattern> {
        match self {
            ArmPattern::Tag(p) => Some(p),
            ArmPattern::Constructor(_) => None,
        }
    }
}

/// A nominal type's constructor applied to one binder per declared parameter:
/// `Shape::rect(w, h)`, or `Option::none` for a constructor that declares none
/// (`docs/chl-spec.md`, "4.3.1 Destructuring patterns").
///
/// The binders are names or `_`. A pattern in a binder's place is not supported.
#[derive(Debug, Clone, PartialEq)]
pub struct ConstructorPattern {
    /// The type's path: its module qualifier, then the type's name.
    pub type_path: Vec<Spanned<SmolStr>>,
    pub ctor: Spanned<SmolStr>,
    /// One per parenthesised position, `None` for `_`. `None` for the whole when the
    /// pattern has no parentheses.
    pub binders: Option<Vec<Spanned<Option<SmolStr>>>>,
}

/// The tag a [`MatchArm`] matches, and what it says about that tag's payload.
#[derive(Debug, Clone, PartialEq)]
pub struct MatchPattern {
    pub tag: SmolStr,
    pub tag_span: Span,
    /// The module the tag belongs to, as in [`Expr::VariantCtor`]'s
    /// `tag_qualifier`.
    pub tag_qualifier: Vec<Spanned<SmolStr>>,
    pub payload: PayloadPattern,
}

/// What an arm's pattern says about the tag's payload.
///
/// The three spellings make **two** statements, and the split is the point:
/// declining to *read* a payload is not the same claim as there being none. ``
/// `some{Int} `` and `` `some `` are different types, so a pattern that names no
/// payload matches only the second — there is no silent conversion between them.
#[derive(Debug, Clone, PartialEq)]
pub enum PayloadPattern {
    /// `` case `tag(v): `` — the tag carries a payload, bound to `v` for the arm's
    /// body. The span is the name's.
    Named(Spanned<SmolStr>),
    /// `` case `tag(_): `` — the tag carries a payload the arm does not read. `_` is
    /// the unused-binder spelling, in the same sense `case _:` uses it for an arm
    /// whose tag is not named; it is not a name, so the body cannot refer to it.
    Ignored,
    /// `` case `tag: `` — the tag carries **no** payload. A type statement, not an
    /// elision: this arm does not match a `` `tag `` that carries one.
    Absent,
}

/// A nominal type declaration ([`Stmt::TypeDecl`]).
#[derive(Debug, Clone, PartialEq)]
pub struct TypeDecl {
    /// `abstract` after `pub`: another module holds the type's values but neither builds nor
    /// matches them, and reaches neither `new` nor `extract` (`docs/chl-spec.md`, "9.5
    /// Visibility").
    pub abstract_kw: Option<Span>,
    /// The capitalized type name.
    pub name: Spanned<SmolStr>,
    /// The type parameters, `T` in `type Option(T):`, each with its kind where it states one:
    /// a family parameter's is a kind arrow, `V: K => Type`.
    pub params: Vec<TypeParam>,
    /// What every application of the type requires of its arguments, `requires forall (k: K)
    /// V(k) <: U` (`docs/chl-spec.md`, "Declaring a nominal type"); empty without a clause.
    pub requires: Vec<Spanned<Requirement>>,
    pub body: TypeDeclBody,
}

/// A block over a head: a nominal type's associated functions under `impl` ([`Stmt::Impl`]),
/// or an instance of a trait under `instance` ([`Stmt::Instance`]).
#[derive(Debug, Clone, PartialEq)]
pub struct ImplBlock {
    /// An instance's type variables, `T` in `instance forall (T) Area(Two(T)):`; empty for a
    /// type's own block, whose head names its parameters.
    pub vars: Vec<Spanned<SmolStr>>,
    /// The modules an instance's trait is reached through, `shapes` in
    /// `instance shapes::Area(Circle):`; empty for a trait in scope by its name, and for a type's
    /// own block.
    pub qualifier: Vec<Spanned<SmolStr>>,
    /// The type whose associated functions the block declares, or the trait the block is an
    /// instance of.
    pub ty: Spanned<SmolStr>,
    /// The head's arguments: the type's parameters, `T` in `impl Option(T):`, bound once for
    /// every `def` in the block; or the types an instance is for, `Bag(T)` in
    /// `instance Container(Bag(T)):`.
    pub args: Vec<Spanned<Expr>>,
    /// The associated types an instance's block defines, `Elem = T`.
    pub assoc: Vec<AssocArg>,
    /// What an instance requires of its head's type variables.
    pub requires: Vec<Spanned<Requirement>>,
    /// The block's `def`s, each a [`Stmt::FunctionDef`], or one under [`Stmt::Pub`]. Empty
    /// for a head written with no block, an instance of a trait that declares no function.
    pub defs: Vec<Spanned<Stmt>>,
    /// The `@Builtin` decorator on the line above an instance: the compiler supplies the
    /// instance's functions (`docs/chl-spec.md`, "9.16 The std root").
    pub builtin: Option<Span>,
}

/// A trait declaration ([`Stmt::TraitDecl`]).
#[derive(Debug, Clone, PartialEq)]
pub struct TraitDecl {
    /// The capitalized trait name.
    pub name: Spanned<SmolStr>,
    /// The operand types, `C` in `trait Container(C):`.
    pub params: Vec<Spanned<SmolStr>>,
    /// What every instance of the trait requires of its operands, `Equatable(A, B)` in
    /// `trait Ordered(A, B) requires Equatable(A, B):`.
    pub requires: Vec<Spanned<Requirement>>,
    /// The body's lines, in source order. Empty for a trait written with no body, which
    /// associates no type and declares no function.
    pub items: Vec<TraitItem>,
    /// The `@Builtin` decorator on the line above: the compiler answers the trait for types
    /// beyond its instances (`docs/chl-spec.md`, "9.16 The std root").
    pub builtin: Option<Span>,
}

/// One line of a [`TraitDecl`].
#[derive(Debug, Clone, PartialEq)]
pub enum TraitItem {
    /// `Elem`, or `Elem <: B`: an associated type, with the bound every instance's choice of it
    /// is below (`docs/chl-spec.md`, "Declaring a trait"). A bound of `Effect` or `Context`
    /// makes it stand for a clause, which each instance's functions decide (`docs/chl-spec.md`,
    /// "Effects in traits").
    AssocType {
        name: Spanned<SmolStr>,
        bound: Option<Spanned<Expr>>,
        /// What `except` takes out of a bound of `Effect` or `Context`, `Writes <: Effect except
        /// RunTransaction`. Empty without `except`.
        except: Vec<Spanned<TraitType>>,
    },
    /// `def f(…) => T requires …`: a function the trait declares, with no body.
    Function(Box<Spanned<FunctionSignature>>),
}

/// A `def` line with no body: the signature a trait declares a function by.
#[derive(Debug, Clone, PartialEq)]
pub struct FunctionSignature {
    pub name: Spanned<SmolStr>,
    pub type_params: Vec<TypeParam>,
    pub params: Vec<Param>,
    pub output: Option<Spanned<Expr>>,
    /// The clauses, which a signature states exactly, as a written function type does
    /// (`docs/chl-spec.md`, "Effects in traits"). Its trait requirements are its own.
    pub requires: Clause<Requirement>,
    pub causes: Clause<TraitType>,
}

/// What a [`TypeDecl`] declares after its head.
#[derive(Debug, Clone, PartialEq)]
pub enum TypeDeclBody {
    /// One constructor per indented line, in source order.
    Constructors(Vec<Constructor>),
    /// `= R`: the single-constructor form, whose one constructor is `new(R)`.
    Single(Spanned<Expr>),
}

/// One constructor line of a [`TypeDecl`], `rect(w: Int, h: Int)`.
#[derive(Debug, Clone, PartialEq)]
pub struct Constructor {
    /// The lowercase constructor name.
    pub name: Spanned<SmolStr>,
    /// The declared parameters. Empty for a line with no parentheses, which declares a
    /// constructor that is a value.
    pub params: Vec<ConstructorParam>,
}

/// One parameter of a [`Constructor`]: a type, and the name it is documented by.
///
/// The name is not a record label: a constructor call is positional
/// (`docs/chl-spec.md`, "Declaring a nominal type").
#[derive(Debug, Clone, PartialEq)]
pub struct ConstructorParam {
    pub name: Option<Spanned<SmolStr>>,
    pub ty: Spanned<Expr>,
}

/// Whether `name` is written in the type world rather than the term world.
///
/// `Caps` means type, without exception (`docs/chl-spec.md`, "6.1 Direction:
/// term/type syntax split \[Decided\]"), so the first character decides it and no
/// other signal is consulted. Identifiers are ASCII (the lexer's `Token::Ident`
/// regex is `[A-Za-z_][A-Za-z0-9_]*`), so Unicode and ASCII uppercase agree on
/// every name, and a leading `_` makes a term name.
pub fn is_type_name(name: &str) -> bool {
    name.starts_with(char::is_uppercase)
}

/// A function parameter: a name with an optional type annotation.
#[derive(Debug, Clone, PartialEq)]
pub struct Param {
    pub name: SmolStr,
    pub name_span: Span,
    pub annotation: Option<TypeAnnotation>,
    /// What `except` takes out of a bound, `E <: Effect except RunTransaction`, which only a
    /// type parameter's takes. Empty without `except`.
    pub except: Vec<Spanned<TraitType>>,
}

/// A type parameter: a capitalized name, optionally with its kind, `T: K`, or its upper
/// bound, `T <: U`.
///
/// Spec: `docs/chl-spec.md`, "Type parameters".
#[derive(Debug, Clone, PartialEq)]
pub struct TypeParam {
    pub name: SmolStr,
    pub name_span: Span,
    pub annotation: Option<KindAnnotation>,
    /// What `except` takes out of the bound: `E <: Effect except RunTransaction`
    /// (`docs/chl-spec.md`, "Kinds and bounds").
    pub except: Vec<Spanned<TraitType>>,
}

/// What a type parameter's annotation states (`docs/chl-spec.md`, "Kinds and bounds").
#[derive(Debug, Clone, PartialEq)]
pub enum KindAnnotation {
    /// `T: K` — the kind `K` itself.
    Kind(Spanned<Expr>),
    /// `T <: U` — the upper bound `U`, which is the kind `SubtypesOf(U)`.
    Bound(Spanned<Expr>),
}

/// A `requires` or `causes` clause after a `def` signature or a function type's codomain, over
/// `T`, its item: [`Requirement`] or [`TraitType`]. An effect is written as a trait is, and `_`
/// is a trait type named `_`, as a type hole is a name.
///
/// Spec: `docs/chl-spec.md`, "Writing requirements and effects".
#[derive(Debug, Clone, PartialEq)]
pub struct Clause<T> {
    /// The keyword's span through the last item's, `None` when no clause is written.
    pub span: Option<Span>,
    /// The span of `only` or `nothing`, which makes the clause an upper bound.
    pub only: Option<Span>,
    /// Empty when no clause is written and under `nothing`.
    pub items: Vec<Spanned<T>>,
    /// What `except` takes out of the clause's variables and its tops: one item, or a
    /// parenthesized list of them. Empty without `except`.
    pub except: Vec<Spanned<T>>,
    /// Each top written in parentheses with an `except` of its own, `(Write(*) except
    /// Write(x))`, which takes from that top alone; in written order, after `items`.
    pub scoped: Vec<(Spanned<T>, Vec<Spanned<T>>)>,
}

impl<T> Clause<T> {
    pub fn all_items(&self) -> impl Iterator<Item = &Spanned<T>> {
        self.items.iter().chain(&self.except).chain(
            self.scoped
                .iter()
                .flat_map(|(item, except)| std::iter::once(item).chain(except)),
        )
    }
}

impl<T> Default for Clause<T> {
    fn default() -> Self {
        Clause {
            span: None,
            only: None,
            items: Vec::new(),
            except: Vec::new(),
            scoped: Vec::new(),
        }
    }
}

/// One item of a `requires` clause.
///
/// Spec: `docs/chl-spec.md`, "Trait requirements".
#[derive(Debug, Clone, PartialEq)]
pub enum Requirement {
    OrderableIfRequiredBy {
        positions: Spanned<Expr>,
        effects: Clause<TraitType>,
    },
    /// A trait at its operands, and the name it binds the instance each call passes, if it
    /// names one: `a: Area(S)`.
    Trait {
        binder: Option<Spanned<SmolStr>>,
        ty: TraitType,
    },
    /// A bound on an associated type of the instance a requirement before it names:
    /// `a::Output <: T`.
    Bound {
        instance: Spanned<SmolStr>,
        member: Spanned<SmolStr>,
        bound: Spanned<Expr>,
    },
    /// A type below another, `V(k) <: U`: a bound on a family's values, under a
    /// [`Requirement::Forall`] that binds its index (`docs/chl-spec.md`, "Family parameters").
    Subtype {
        sub: Spanned<Expr>,
        sup: Spanned<Expr>,
    },
    /// Requirements at every value of the types its binders range over:
    /// `forall (k: K) V(k) <: U`, or a parenthesised group, `forall (k: K) (V(k) <: U, …)`.
    /// Each binder, `k: K`, binds a value of its type (`docs/chl-spec.md`, "Family
    /// parameters").
    Forall {
        binders: Vec<(Spanned<SmolStr>, Spanned<Expr>)>,
        requirements: Vec<Spanned<Requirement>>,
    },
}

/// A trait applied to its operand types, `Addable(A, B)`, or a bare name such as
/// `Transaction`. An associated type is no operand: an instance defines it in its block, and
/// a requirement reaches it through the instance it names.
///
/// Spec: `docs/chl-spec.md`, "Trait requirements".
#[derive(Debug, Clone, PartialEq)]
pub struct TraitType {
    /// The modules the trait is reached through, `shapes` in `shapes::Area(S)`; empty for a
    /// trait in scope by its name.
    pub qualifier: Vec<Spanned<SmolStr>>,
    pub name: SmolStr,
    pub name_span: Span,
    /// The operand types, positionally.
    pub args: Vec<Spanned<Expr>>,
    /// In a clause, the requirement whose associated effect type the item names: `s` in
    /// `causes s::Writes` (`docs/chl-spec.md`, "Effects in traits").
    pub instance: Option<Spanned<SmolStr>>,
}

/// An associated type an instance's block defines, `Output = Money`.
#[derive(Debug, Clone, PartialEq)]
pub struct AssocArg {
    pub name: SmolStr,
    pub name_span: Span,
    pub value: Spanned<Expr>,
}

/// A user-written type annotation at a binder, and which of the two readings it
/// asks for.
///
/// The two spellings differ only in the mode; the type expression is parsed
/// identically. Lowering turns [`AnnotationMode::Bounded`] into a
/// `cambra::ccl::Type::BoundedHole` wrapper and leaves `Exact` bare.
#[derive(Debug, Clone, PartialEq)]
pub struct TypeAnnotation {
    pub mode: AnnotationMode,
    pub ty: Spanned<Expr>,
}

/// Which reading a binder annotation asks for.
///
/// Spec: `docs/chl-spec.md`, "Two annotation forms: exact and bounded".
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AnnotationMode {
    /// `x: T` — the binder's type **is** `T`. The initializer (or argument) must
    /// be a subtype of `T`, and nothing downstream of the binder sees more than
    /// `T`.
    Exact,
    /// `x <: T` — the binder's type is *inferred*, with `T` as an upper bound.
    /// The value's own type flows through.
    Bounded,
}

/// Whether a binder's references may be discharged to its initializer.
///
/// Experimental, and so absent from `docs/chl-spec.md`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BindingTransparency {
    /// `x = e` — the binder carries `e` as its definiens, so a type that
    /// mentions `x` outside the binder's scope reads `e` in its place.
    Transparent,
    /// `x ^= e` — the binder carries no definiens. `x` is bound at `e`'s type,
    /// refinements and all, and that type is everything a later type learns
    /// about it.
    Opaque,
}

/// The left-hand side of an assignment, augmented assignment, defer-define,
/// for-loop, or comprehension `for` clause — i.e. anywhere CHL binds names.
///
/// A target either binds a pattern or writes an existing place.
#[derive(Debug, Clone, PartialEq)]
pub enum AssignTarget {
    /// A bare identifier: `x = ...`.
    Name(SmolStr),

    /// A tuple destructuring pattern: `(a, b), c = ...`. May nest.
    Tuple(Vec<Spanned<AssignTarget>>),
    /// A field or indexed path from an existing place. It binds no name.
    Projected(Box<Spanned<Expr>>),
    /// A variable of another module or run, `c::count := v`
    /// (`docs/chl-spec.md`, "9.6 Qualified references").
    Qualified(QualifiedName),
    /// A nominal value taken apart by its constructor, `Price::new(r) = p`
    /// (`docs/chl-spec.md`, "4.3.1 Destructuring patterns").
    Constructor(ConstructorPattern),
}

impl AssignTarget {
    /// The names the target binds, in the order written: a name, each name a tuple
    /// pattern's components bind, and each binder of a constructor pattern. The wildcard
    /// `_`, a projected write and another module's variable bind none.
    pub fn bound_names(&self) -> Vec<&SmolStr> {
        let mut names = Vec::new();
        self.collect_bound_names(&mut names);
        names
    }

    fn collect_bound_names<'a>(&'a self, names: &mut Vec<&'a SmolStr>) {
        match self {
            AssignTarget::Name(name) if name != "_" => names.push(name),
            AssignTarget::Name(_) => {}
            AssignTarget::Tuple(components) => components
                .iter()
                .for_each(|c| c.node.collect_bound_names(names)),
            AssignTarget::Constructor(pattern) => names.extend(
                pattern
                    .binders
                    .iter()
                    .flatten()
                    .filter_map(|binder| binder.node.as_ref()),
            ),
            AssignTarget::Projected(_) | AssignTarget::Qualified(_) => {}
        }
    }
}

// ---------------------------------------------------------------------------
// Expressions
// ---------------------------------------------------------------------------

/// What a [`Expr::VariantCtor`] carries, and which bracket wrote it.
///
/// A tag's payload is a term in term position and a field list in type
/// position, and the bracket says which: `` `some(1) `` against
/// `` `some{Int} ``. Keeping the bracket rather than normalising both to "the
/// payload" is what lets lowering name the *right* form when an author writes
/// the other one — the two are never interchangeable, so a plain "unsupported
/// payload" would leave the fix to be guessed.
#[derive(Debug, Clone, PartialEq)]
pub enum VariantPayload {
    /// `` `tag(𝑒) `` — a term payload, in a constructor or a pattern.
    Term(Box<Spanned<Expr>>),
    /// `` `tag{…} `` — the tag's payload **type**, in a type position.
    ///
    /// A tag's braces are the payload type's own braces, elided, so this holds
    /// the payload type as the parser resolved it: the braced type itself for
    /// `` `pair{Int, Bool} `` (an [`Expr::BraceGroup`]) or `` `pair{a: Int} ``
    /// (an [`Expr::BraceRecord`]), and the bare inner type for `` `some{Int} ``,
    /// whose braces belong to the tag because a lone comma-free `{T}` is not a
    /// product (§2.4).
    Fields(Box<Spanned<Expr>>),
}

/// A CHL expression.
#[derive(Debug, Clone, PartialEq)]
pub enum Expr {
    /// A literal value: integer, string, or bool.
    Lit(Lit),

    /// A bare identifier — variable or function name.
    Name(SmolStr),

    /// A place lent to a parameter or a method receiver: `&x`.
    Borrow(Box<Spanned<Expr>>),

    /// A qualified reference, `cart::total` or `shop::eu::stock`: a member
    /// reached through an import name, a run name, or a Module-typed parameter
    /// (`docs/chl-spec.md`, "9.6 Qualified references").
    Qualified(QualifiedName),

    /// A function of the instance `summon(T)` names: `summon(Area(_))::area`
    /// (`docs/chl-spec.md`, "Summoning an instance").
    Summon {
        trait_type: Box<Spanned<TraitType>>,
        function: Spanned<SmolStr>,
    },

    /// A binary operation: `lhs op rhs`.
    BinOp {
        left: Box<Spanned<Expr>>,
        op: BinOp,
        right: Box<Spanned<Expr>>,
    },

    /// A unary operation: `op operand`.
    UnaryOp {
        op: UnaryOp,
        operand: Box<Spanned<Expr>>,
    },

    /// A short-circuiting boolean operation: `a and b and c`, `a or b or c`.
    ///
    /// Operands are stored flat (not as nested `BinOp`) to match Python's
    /// associativity-free n-ary form, which makes lowering to short-circuit
    /// evaluation cleaner.
    BoolOp {
        op: BoolOp,
        operands: Vec<Spanned<Expr>>,
    },

    /// A comparison chain: `a < b < c == d`.
    ///
    /// `comparators.len() == ops.len()`; the chain is `left ops[0] comparators[0]
    /// ops[1] comparators[1] …`. Semantically equivalent to a conjunction of
    /// adjacent pairwise comparisons.
    Compare {
        left: Box<Spanned<Expr>>,
        ops: Vec<CmpOp>,
        comparators: Vec<Spanned<Expr>>,
    },

    /// Function call: `func(args)`. CHL does not support keyword arguments.
    Call {
        func: Box<Spanned<Expr>>,
        args: Vec<Spanned<Expr>>,
    },

    /// Method call: `receiver.method(args)`, the method of the receiver's nominal type
    /// with the receiver as `self` (`docs/chl-spec.md`, "Associated functions and
    /// methods"). Apart from [`Expr::Call`] of an [`Expr::Attribute`], which is a call of
    /// the function a field holds.
    MethodCall {
        receiver: Box<Spanned<Expr>>,
        method: Spanned<SmolStr>,
        args: Vec<Spanned<Expr>>,
    },

    /// List literal: `[e0, e1, …]`.
    List(Vec<Spanned<Expr>>),

    /// Tuple literal: `(e0, e1, …)` or `e0, e1, …` in target position.
    ///
    /// A single-element tuple is written `(e0,)`; without the trailing comma
    /// `(e0)` parses as parenthesised `e0`, not as a tuple.
    Tuple(Vec<Spanned<Expr>>),

    /// Record **value** with named fields: `(x=1, y=2)`.
    ///
    /// The product constructor is the parentheses (see `docs/chl-spec.md`);
    /// a record is a product with named fields, a tuple one with anonymous
    /// fields, both delimited by `( … )`.
    Record(Vec<RecordField>),

    /// A brace record: `{x: T, y: U}` (bare-identifier keys with `:` values).
    ///
    /// Term-level braces are reserved for structural **type** syntax (see
    /// `docs/chl-spec.md`), so this is a record *type*: lowering reads it as a
    /// `cambra::ccl::Type::Record` in annotation position and rejects it in
    /// value position (a record *value* is `(x=1, y=2)`, [`Expr::Record`]).
    BraceRecord(Vec<RecordField>),

    /// A Module type: `Module{name: T, Name = T, …}`, the type of a module's
    /// public members (`docs/chl-spec.md`, "9.8 Module types"). `Module` is not
    /// a keyword: followed by braces, it writes this form.
    ModuleType(Vec<ModuleTypeEntry>),

    /// A colon-free brace group: `{T, U}` (no `key: value` entries).
    ///
    /// Term-level braces are reserved for structural **type** syntax (see
    /// `docs/chl-spec.md`): a tuple type `{T, U}`. Lowering interprets it as a
    /// `cambra::ccl::Type::Tuple` in annotation position and rejects it in
    /// value position.
    ///
    /// Braces in type position are always a *product*, never grouping, which
    /// fixes both ends of the arity range (`docs/chl-spec.md`, "2.4 Atoms"):
    ///
    /// - **One element** carries the trailing comma, `{T,}`, matching the
    ///   term-level `(e,)`/`(e)` split. A comma-free `{T}` is rejected by the
    ///   parser, so it never reaches this variant.
    /// - **Zero elements** — `{}` — is the **unit type**, not a zero-field
    ///   product (`docs/chl-spec.md`, "6.6 The empty product is unit"). Lowering
    ///   maps the empty group there; it does *not* build an empty
    ///   `cambra::ccl::Type::Tuple`, which is not a valid type.
    /// - **A last [`Expr::Rest`]** makes it an open tuple type `{T, ..}`, listing at
    ///   least one position before the `..` (`docs/chl-spec.md`, "Tuple width").
    BraceGroup(Vec<Spanned<Expr>>),

    /// `..`, the rest of a tuple's positions. The parser builds it only as the last item
    /// of a [`Expr::BraceGroup`], where it makes the group an open tuple type.
    Rest,

    /// A refinement type `{ T where p }`: the base type `T`, the keyword
    /// `where`, and a predicate `p` over the anonymous subject `_`
    /// (`docs/chl-spec.md`, "6.4 Refinement syntax").
    ///
    /// Term-level braces are reserved for structural **type** syntax like
    /// [`Expr::BraceRecord`] / [`Expr::BraceGroup`], so this too is only
    /// meaningful in annotation position: lowering reads it as a
    /// `cambra::ccl::Type::Refinement` and rejects it in value position.
    ///
    /// `base` is a single colon-free type expression (the parser rejects a
    /// multi-item or `field: T` base before this variant is built). `predicate`
    /// is an ordinary CHL `Bool` expression in which `_` denotes the value being
    /// refined; lowering maps that `_` to the reserved refinement binder
    /// (`cambra::ccl::REFINEMENT_BINDER`).
    BraceRefinement {
        base: Box<Spanned<Expr>>,
        predicate: Box<Spanned<Expr>>,
    },

    /// A function type `T => U`, or a data-function type `T |=> U`: a domain type, the
    /// arrow, and a codomain type (`docs/chl-spec.md`, "4.1 `def` — function definition"
    /// and "6.3 Direction: collection types \[Decided\]").
    ///
    /// Like [`Expr::BraceRefinement`], this is structural **type** syntax,
    /// meaningful only in annotation position: lowering reads it as a
    /// `cambra::ccl::Type::Fun` of the funkind its [`Arrow`] names and rejects it in
    /// value position. It is right-associative — `A => B |=> C` parses as
    /// `A => (B |=> C)` — because the parser takes the whole expression to the
    /// right of the arrow as the codomain.
    FunctionType {
        domain: Box<Spanned<Expr>>,
        arrow: Arrow,
        codomain: Box<Spanned<Expr>>,
        /// The clauses after the codomain, which a written type states exactly
        /// (`docs/chl-spec.md`, "Writing requirements and effects"). Boxed, as the clauses
        /// of a `def` are, so that every expression does not carry their size.
        requires: Box<Clause<Requirement>>,
        causes: Box<Clause<TraitType>>,
    },

    /// Subscript: the **checked** form `target[index]`, or the proven form
    /// `target[index]!` — **collection lookup only**. Projecting a product is a
    /// different operation and has its own spelling, [`Expr::Attribute`].
    ///
    /// The two subscript forms are one syntactic form because they are one operation —
    /// evaluate a finite function at a point — differing only in what happens when the
    /// point may be absent. `checked` yields `Option(V)` and always type-checks; the
    /// proven form yields `V` and requires the index's presence to be *provable*
    /// (`docs/chl-spec.md`, "3.9 Subscript and attribute access").
    Subscript {
        target: Box<Spanned<Expr>>,
        index: Box<Spanned<Expr>>,
        checked: bool,
    },

    /// Unwrap: `target!` — the payload of an `Option` proven to be `Option::some`
    /// (`docs/chl-spec.md`, "Subscript and unwrap syntax \[Decided\]"). `c[k]!` directly
    /// after a subscript is the proven lookup [`Expr::Subscript`] instead.
    Unwrap(Box<Spanned<Expr>>),

    /// Attribute access: `target.attr` — a record field by **name** (`r.age`) or a
    /// tuple position by **index** (`t.0`, whose digits are held here verbatim).
    ///
    /// One node for both because they are one operation, projecting a field; what
    /// differs is only how the field is keyed, which
    /// `cambra::ccl::ProjKey` already models. Lowering resolves the key once,
    /// so the distinction is stated where projection is built rather than a third time
    /// here. An identifier cannot begin with a digit, so the forms never collide.
    Attribute {
        target: Box<Spanned<Expr>>,
        attr: SmolStr,
        attr_span: Span,
        /// The module the label belongs to, `mod2` in `r.mod2::f1`, as in
        /// [`RecordField::qualifier`]. Empty for the current module's label, and
        /// always empty for a positional key.
        attr_qualifier: Vec<Spanned<SmolStr>>,
    },

    /// A backtick-introduced variant arm: `` `tag(payload) `` in a term,
    /// `` `tag{fields} `` in a type, and bare `` `tag `` for a tag that carries
    /// nothing.
    ///
    /// The backtick is what distinguishes a tag from a name, in every position:
    /// without it `some(1)` would be a [`Expr::Call`] to a function named
    /// `some`, and `` {some{Int}} `` a type application. Tags need no
    /// declaration — `cambra::ccl::Type::Variant` is structural, so
    /// `` `tag(𝑒) `` synthesises the singleton variant `` {`tag{𝑇}} `` and width
    /// subtyping flows it into any consumer whose tag set contains it. See
    /// `docs/chl-spec.md`, "3.15 Variant constructors".
    ///
    /// One node covers the term and the type because the two differ only in
    /// their payload bracket; [`VariantPayload`] records which was written, and
    /// lowering rejects the bracket that does not belong in its position.
    VariantCtor {
        /// The tag name.
        tag: SmolStr,
        tag_span: Span,
        /// The module the tag belongs to, `mod2` in `` mod2::`tag ``. Empty for
        /// the current module's tag (`docs/chl-spec.md`, "9.12 Field labels and
        /// tags belong to a module").
        tag_qualifier: Vec<Spanned<SmolStr>>,
        /// The payload, or `None` for the bare form `` `tag ``. A term's bare
        /// form lowers to a `Unit` payload — a nullary constructor is not a
        /// *distinct* kind of tag, just one whose payload carries no
        /// information.
        payload: Option<VariantPayload>,
    },

    /// Lambda: `\params -> body`.
    Lambda {
        params: Vec<Param>,
        body: Box<Spanned<Expr>>,
    },

    /// Polymorphic type: `forall (T, U <: B) V requires …`
    /// (`docs/chl-spec.md`, "Polymorphic type annotations").
    Forall {
        type_params: Vec<TypeParam>,
        body: Box<Spanned<Expr>>,
        requires: Vec<Spanned<Requirement>>,
    },

    /// A binder in a type, `k: K`: the value of type `K` the type after it may read by the
    /// name `k`. Written as a function type's parenthesised domain, `(k: K) |=> V(k)`.
    /// Annotation-only, like [`Expr::FunctionType`].
    TypeBinder {
        name: Spanned<SmolStr>,
        ty: Box<Spanned<Expr>>,
    },

    /// Ternary conditional: `then_expr if cond else else_expr`.
    IfExp {
        cond: Box<Spanned<Expr>>,
        then_expr: Box<Spanned<Expr>>,
        else_expr: Box<Spanned<Expr>>,
    },

    /// List comprehension: `[element for ... if ... for ... if ...]`.
    ListComp(Comprehension),

    /// Generator expression: `(element for ... if ...)`.
    GenExp(Comprehension),

    /// `yield value` inside a generator function body.
    Yield(Box<Spanned<Expr>>),

    /// Feed operator: `target << value`. Pushes `value` into a deferred
    /// output. Distinct from `BinOp` to prevent accidental optimisation as
    /// a pure operator.
    Feed {
        target: Box<Spanned<Expr>>,
        value: Box<Spanned<Expr>>,
    },

    /// A block statement in value position: an `if`, `match`, `try` or `with` on the right of an
    /// assignment, or a one-line `match` inside a bracket.
    ///
    /// The block's value is its last statement's, by the same rule that gives a
    /// function body its value (`docs/chl-spec.md`, "4.5 `if` / `elif` /
    /// `else`"). The indented and one-line arm layouts differ in how an arm
    /// body is parsed, so both build the same statement here and lowering
    /// routes both through `lower_final_stmt`.
    ///
    /// **Invariant:** the statement is a [`Stmt::If`], a [`Stmt::Match`], a [`Stmt::Try`] or a
    /// [`Stmt::With`]. Lowering asserts it.
    Block(Box<Spanned<Stmt>>),

    /// Recovery placeholder inserted when chumsky's bracket-level
    /// `recover_with` matched. The placeholder's [`Span`] covers the
    /// bracketed region whose contents failed to parse.
    ///
    /// **Contract.** This variant exists *only* when [`super::parser::ParseResult::errors`]
    /// is non-empty. Callers must inspect `errors` before consuming the AST;
    /// downstream passes given an error-free parse may treat this variant as
    /// unreachable. See [`Stmt::Error`] for the matching statement-level
    /// placeholder.
    Error,
}

impl Expr {
    /// The expression at the root of a field or index path.
    fn path_root(&self) -> &Self {
        match self {
            Expr::Attribute { target, .. } | Expr::Subscript { target, .. } => {
                target.node.path_root()
            }
            other => other,
        }
    }

    /// The name of a place's root when its path identifies one syntactically.
    pub fn place_root_name(&self) -> Option<&str> {
        match self.path_root() {
            Expr::Name(name) => Some(name.as_str()),
            Expr::UnaryOp {
                op: UnaryOp::Deref,
                operand,
            } => operand.node.direct_cell_reference().map(|(name, _)| name),
            _ => None,
        }
    }

    /// The cell name and its span in a direct `ref(name)` call.
    pub fn direct_cell_reference(&self) -> Option<(&str, Span)> {
        let Expr::Call { func, args } = self else {
            return None;
        };
        match (&func.node, args.as_slice()) {
            (
                Expr::Name(func),
                [
                    Spanned {
                        node: Expr::Name(name),
                        span,
                    },
                ],
            ) if crate::SurfaceBuiltin::from_name(func) == Some(crate::SurfaceBuiltin::Ref) => {
                Some((name.as_str(), *span))
            }
            _ => None,
        }
    }

    /// Whether the source marks the root of this path with `&`.
    pub fn is_borrowed_path(&self) -> bool {
        matches!(self.path_root(), Expr::Borrow(_))
    }

    /// The expression the `&` at the root of this path marks, where the source marks one.
    pub fn borrowed_root(&self) -> Option<&Spanned<Expr>> {
        match self.path_root() {
            Expr::Borrow(place) => Some(place),
            _ => None,
        }
    }

    /// Whether this expression in type position reads as variant **arms**: a
    /// backticked tag, or a `|`-chain whose every leaf is one.
    ///
    /// `|` lexes as the logical-or operator, so a chain arrives as nested
    /// [`Expr::BinOp`] nodes. This is what tells a variant type from the tuple
    /// type it shares a bracket with, and the backtick is the whole test: the
    /// two readings never collide, because in *type* position there is no
    /// boolean to disjoin. So the arm count carries no syntactic weight —
    /// `` {`a} `` is a one-arm variant with no comma, while the one-element
    /// tuple type needs the `{T,}` that says so.
    ///
    /// Requiring *every* leaf to be a tag (rather than any) keeps a mixed
    /// `` {`a | Int} `` out of the variant path, so it fails as the tuple-type
    /// element it looks like rather than as a malformed arm.
    pub fn is_variant_arms(&self) -> bool {
        match self {
            Expr::VariantCtor { .. } => true,
            Expr::BinOp {
                left,
                op: BinOp::LogicalOr,
                right,
            } => left.node.is_variant_arms() && right.node.is_variant_arms(),
            _ => false,
        }
    }
}

/// A literal value.
#[derive(Debug, Clone, PartialEq)]
pub enum Lit {
    Int(i64),
    /// String literal with escapes already processed.
    String(SmolStr),
    Bool(bool),
}

/// A named field: `name=value` in an [`Expr::Record`] value, or `name: T` in
/// an [`Expr::BraceRecord`] record type.
#[derive(Debug, Clone, PartialEq)]
pub struct RecordField {
    pub name: SmolStr,
    pub name_span: Span,
    /// The module the label belongs to, `catalog` in `catalog::price=25`. Empty
    /// for the current module's label.
    pub qualifier: Vec<Spanned<SmolStr>>,
    pub value: Spanned<Expr>,
}

/// One entry of a Module type: a member's name, how the entry states it, and
/// the type or kind it states (`docs/chl-spec.md`, "9.8 Module types").
#[derive(Debug, Clone, PartialEq)]
pub struct ModuleTypeEntry {
    pub name: SmolStr,
    pub name_span: Span,
    /// The module the name is qualified by. Empty for a well-formed entry,
    /// which names a member of the module the Module type describes.
    pub qualifier: Vec<Spanned<SmolStr>>,
    pub form: EntryForm,
    pub value: Spanned<Expr>,
}

/// How a Module type entry states its member.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EntryForm {
    /// `name: T`, a value member of type `T`, or `Name: K`, a type member of
    /// the kind `K`.
    Annotated,
    /// `Name = T`, a type member that is `T`.
    Exact,
    /// `Name <: T`, a type member below `T`.
    Bounded,
}

/// A name with a non-empty `::` qualifier, `cart::total` (an [`Expr::Qualified`]).
///
/// The qualifier's first segment may be `this`, which names the current module
/// (`docs/chl-spec.md`, "9.12 Field labels and tags belong to a module"). `this`
/// is a keyword, so no binder can take that spelling. The parser accepts it
/// wherever a qualifier stands; what each qualifier may name is a question for
/// name resolution.
#[derive(Debug, Clone, PartialEq)]
pub struct QualifiedName {
    pub qualifier: Vec<Spanned<SmolStr>>,
    pub name: Spanned<SmolStr>,
}

/// A comprehension body, shared by [`Expr::ListComp`] and [`Expr::GenExp`].
#[derive(Debug, Clone, PartialEq)]
pub struct Comprehension {
    /// The element expression evaluated for each iteration.
    pub element: Box<Spanned<Expr>>,
    /// The sequence of `for ... in ...` and `if ...` clauses, in source order.
    pub clauses: Vec<CompClause>,
}

/// One clause of a comprehension.
#[derive(Debug, Clone, PartialEq)]
pub enum CompClause {
    /// `for target in iter`.
    For {
        target: Spanned<AssignTarget>,
        iter: Spanned<Expr>,
    },
    /// `if guard`.
    If(Spanned<Expr>),
}

// ---------------------------------------------------------------------------
// Operators
// ---------------------------------------------------------------------------

/// Binary operators accepted by CHL.
///
/// Notably absent vs. Python: `/` (true division), `%` (modulo), `>>` (right
/// shift). CHL's lowering does not implement these and the parser rejects them
/// at the syntactic level.
///
/// CHL reuses several Python tokens with different semantics: `&`, `|`, `^`
/// denote logical (not bitwise) and/or/xor. `++` denotes collection union
/// (CHL has no string-concatenation operator — `+` on strings handles that).
/// The variant names below reflect CHL's semantics rather than the source
/// token spellings.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    Add,
    /// `^+` — addition whose result type records the sum. Same arithmetic as
    /// [`Add`](Self::Add), a different trait (`src/ccl/ops.rs`, `ArithmeticKind`).
    AddRefined,
    Sub,
    /// `^-` — subtraction whose result type records the difference.
    SubRefined,
    Mul,
    /// `^*` — multiplication whose result type records the product.
    MulRefined,
    FloorDiv,
    /// `**` — exponentiation. Right-associative, and tighter than the unary minus
    /// on its left, so `-2 ** 2` is `-(2 ** 2)` (`docs/chl-spec.md`,
    /// "2.3 Expression precedence").
    Pow,
    /// `&` — logical and (CHL reuses Python's bitwise-and token).
    LogicalAnd,
    /// `|` — logical or (CHL reuses Python's bitwise-or token).
    LogicalOr,
    /// `^` — logical xor (CHL reuses Python's bitwise-xor token).
    LogicalXor,
    /// `++` — collection union.
    CollectionUnion,
}

/// Unary operators accepted by CHL.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnaryOp {
    Neg,
    Not,
    /// `^not` — negation whose result type records the operation.
    NotRefined,
    /// `*r` — the cell place named by a reference.
    Deref,
}

impl UnaryOp {
    /// The operator computing what this one computes: `Not` for `NotRefined`, itself
    /// otherwise. A `^` sibling differs from its operator only in its result type.
    pub fn unrefined(self) -> Self {
        match self {
            UnaryOp::NotRefined => UnaryOp::Not,
            op => op,
        }
    }
}

/// Short-circuiting boolean operators.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BoolOp {
    And,
    /// `^and` — conjunction whose result type records the operation.
    AndRefined,
    Or,
    /// `^or` — disjunction whose result type records the operation.
    OrRefined,
}

impl BoolOp {
    /// The operator computing what this one computes, as [`UnaryOp::unrefined`].
    pub fn unrefined(self) -> Self {
        match self {
            BoolOp::AndRefined => BoolOp::And,
            BoolOp::OrRefined => BoolOp::Or,
            op => op,
        }
    }
}

/// Comparison operators.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
///
/// Each `…Refined` variant is the `^` sibling of the comparison it names (`^==`, `^<`, …),
/// whose result type records the comparison.
pub enum CmpOp {
    Eq,
    EqRefined,
    NotEq,
    Lt,
    LtRefined,
    LtE,
    LtERefined,
    Gt,
    GtRefined,
    GtE,
    GtERefined,
}

impl CmpOp {
    /// The operator computing what this one computes, as [`UnaryOp::unrefined`].
    pub fn unrefined(self) -> Self {
        match self {
            CmpOp::EqRefined => CmpOp::Eq,
            CmpOp::LtRefined => CmpOp::Lt,
            CmpOp::LtERefined => CmpOp::LtE,
            CmpOp::GtRefined => CmpOp::Gt,
            CmpOp::GtERefined => CmpOp::GtE,
            op => op,
        }
    }
}

/// Augmented-assignment operators.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AugOp {
    Add,
    Sub,
    Mul,
    FloorDiv,
}

/// The arrow of an [`Expr::FunctionType`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Arrow {
    /// `=>`: a compute function.
    Compute,
    /// `|=>`: a data function, a collection over its domain.
    Data,
}

#[cfg(test)]
mod tests {
    use super::is_type_name;

    #[test]
    fn only_a_leading_uppercase_letter_makes_a_type_name() {
        assert!(is_type_name("T"));
        assert!(!is_type_name("t"));
        assert!(!is_type_name("_T"));
        assert!(!is_type_name(""));
    }
}

/// How a projected write uses the last index of its path, which decides whether the index takes
/// `!` (`docs/chl-spec.md`, "Projected writes").
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WriteForm {
    /// `path := v`: a write at a key makes the key present, so it reads no entry.
    Assign,
    /// `path op= v`: the write reads the entry it replaces.
    Compound,
}

/// The spelling a projected write's path must have, or the span and message of the first index
/// spelled otherwise. An index returns an `Option`, so an index the path continues past, and the
/// last index of a compound write, read an entry and take `!`; the last index of `:=` does not.
pub fn check_write_spelling(
    path: &Spanned<Expr>,
    form: WriteForm,
) -> Result<(), (Span, &'static str)> {
    const PAST: &str = "an index is an `Option`, so a write through its entry is written with `!` after the index, as in `r[i]!.x := v`";
    const COMPOUND: &str = "a compound write reads the entry it replaces, so its last index is written with `!`, as in `counts[k]! += 1`";
    const ASSIGN: &str = "an assignment makes the key present rather than reading the entry, so its last index takes no `!`, as in `m[k] := v`";
    let mut node = path;
    let mut last = true;
    loop {
        match &node.node {
            Expr::Attribute { target, .. } => {
                node = target;
                last = false;
            }
            Expr::Subscript {
                target, checked, ..
            } => {
                let proven = !*checked;
                match (last, form, proven) {
                    (false, _, false) => return Err((node.span, PAST)),
                    (true, WriteForm::Compound, false) => return Err((node.span, COMPOUND)),
                    (true, WriteForm::Assign, true) => return Err((node.span, ASSIGN)),
                    _ => {}
                }
                node = target;
                last = false;
            }
            _ => return Ok(()),
        }
    }
}
