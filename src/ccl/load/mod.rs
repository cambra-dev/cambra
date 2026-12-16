//! Loading: the program's files, parsed, and the module graph over them.
//!
//! Loading runs before compilation and produces a [`LoadedProgram`], which every
//! compile entry point takes. It parses the root, follows each top-level
//! `import` and `run` to the module it names, and parses each module's file once
//! with its own [`FileId`]. Then it refuses cycles in the module graph and
//! computes the link order (`docs/modules.md`, "Loading").
//!
//! Files come from a [`ModuleFiles`]: [`DiskFiles`] reads them under the root
//! file's directory, and [`InMemory`] holds them as text. A std path resolves
//! against the std root, which is part of the compiler, never against a
//! `ModuleFiles`.
//!
//! An error in one file stops nothing: every file the program reaches is parsed,
//! and [`LoadedProgram::compile_errors`] reports every file's errors together.

mod disk;
mod graph;
#[cfg(test)]
mod tests;

pub(crate) use disk::DiskFiles;

use crate::ccl::context::CompileError;
use crate::chl_parser::ast::{self, Module, Span, Stmt};
#[cfg(test)]
use crate::chl_parser::module_path::segment_error;
use crate::chl_parser::{FileId, ModulePath, ParseError, SourceMap, parse_module};
use smol_str::SmolStr;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::path::Path;

/// The std root's modules, by path and source text (`docs/chl-spec.md`, "9.16
/// The std root"): each module under `stdlib/src/` that compiles (`stdlib/README.md`).
const STD_MODULES: &[(&str, &str)] = &[
    ("std", include_str!("../../../stdlib/src/std.cambra")),
    (
        "std::io::stdin",
        include_str!("../../../stdlib/src/std/io/stdin.cambra"),
    ),
    (
        "std::io::stdout",
        include_str!("../../../stdlib/src/std/io/stdout.cambra"),
    ),
    (
        "std::http::serve",
        include_str!("../../../stdlib/src/std/http/serve.cambra"),
    ),
    (
        "std::http",
        include_str!("../../../stdlib/src/std/http.cambra"),
    ),
    (
        "std::string",
        include_str!("../../../stdlib/src/std/string.cambra"),
    ),
    (
        "std::encoding",
        include_str!("../../../stdlib/src/std/encoding.cambra"),
    ),
    (
        "std::hash",
        include_str!("../../../stdlib/src/std/hash.cambra"),
    ),
    (
        "std::math",
        include_str!("../../../stdlib/src/std/math.cambra"),
    ),
    (
        "std::random",
        include_str!("../../../stdlib/src/std/random.cambra"),
    ),
    (
        "std::time",
        include_str!("../../../stdlib/src/std/time.cambra"),
    ),
    (
        "std::txn",
        include_str!("../../../stdlib/src/std/txn.cambra"),
    ),
];

/// The prelude's source: the `import` statements whose `use` items every module outside
/// the std root reaches without writing them (`docs/chl-spec.md`, "9.16 The std root").
const PRELUDE: &str = include_str!("../../../stdlib/prelude.cambra");

/// The name diagnostics show for the prelude's file.
const PRELUDE_PATH: &str = "<std>/prelude.cambra";

/// Whether `file` is part of the std root: a std module's file, or the prelude's.
pub(crate) fn is_std_file(sources: &SourceMap, file: FileId) -> bool {
    sources.module(file).is_some_and(ModulePath::is_std)
        || (sources.module(file).is_none() && sources.path(file) == PRELUDE_PATH)
}

/// A std root: its modules, by path and source text, and the prelude's source.
#[derive(Debug, Clone, Copy)]
struct StdRoot<'a> {
    modules: &'a [(&'a str, &'a str)],
    prelude: &'a str,
}

/// The compiler's std root.
const STD: StdRoot<'static> = StdRoot {
    modules: STD_MODULES,
    prelude: PRELUDE,
};

thread_local! {
    /// The prelude's `use` items, parsed once per thread: each member's module path and
    /// name, with the name it binds.
    static PRELUDE_NAMES: Vec<(ModulePath, SmolStr, SmolStr)> = prelude_names();
}

/// Each `use` item of [`PRELUDE`]: the module path and name of the member, and the name it
/// binds.
fn prelude_names() -> Vec<(ModulePath, SmolStr, SmolStr)> {
    let parsed = parse_module(FileId::ROOT, PRELUDE);
    assert!(
        parsed.errors.is_empty(),
        "the prelude parses: {:?}",
        parsed.errors
    );
    let module = parsed.value.expect("the prelude lexes");
    module
        .body
        .iter()
        .filter_map(|stmt| match &stmt.node {
            Stmt::Import { path, uses, .. } => Some((path.to_path()?, uses)),
            _ => None,
        })
        .flat_map(|(path, uses)| {
            uses.iter().map(move |item| {
                let bound = item.alias.as_ref().unwrap_or(&item.name);
                (path.clone(), item.name.node.clone(), bound.node.clone())
            })
        })
        .collect()
}

/// The name the prelude binds the member `name` of the module `module` under, if the prelude
/// names it (`docs/chl-spec.md`, "9.16 The std root").
pub(crate) fn prelude_name(module: &[SmolStr], name: &str) -> Option<SmolStr> {
    PRELUDE_NAMES.with(|names| {
        names
            .iter()
            .find(|(path, member, _)| path.segments() == module && member == name)
            .map(|(_, _, bound)| bound.clone())
    })
}

/// Every file a program reaches from its root, parsed, with the module graph
/// over them.
#[derive(Debug, Clone)]
pub struct LoadedProgram {
    sources: SourceMap,
    /// One per module file of `sources`, in the order added. The root is first.
    modules: Vec<LoadedModule>,
    /// The prelude's file, which is no module: its edges are every module's outside the std
    /// root as well as its own.
    prelude: LoadedModule,
    /// Every module, each after every module it has an edge to, or `None` when
    /// the module graph has a cycle.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "only the tests read the link order")
    )]
    link_order: Option<Vec<FileId>>,
    /// Every module in an acyclic graph; otherwise the std modules whose dependencies can
    /// be ordered, which supply the operators needed to check the root past a cycle.
    lowering_order: Vec<FileId>,
    /// The errors of loading itself: modules that have no file, and cycles.
    errors: Vec<LoadError>,
}

/// One file of a [`LoadedProgram`].
#[derive(Debug, Clone)]
struct LoadedModule {
    file: FileId,
    /// The parser's tree: partial when `parse_errors` is non-empty, and `None`
    /// when `parse_module` returned none for the file.
    ast: Option<Module>,
    parse_errors: Vec<ParseError>,
    /// The module's edges in the module graph, in statement order.
    edges: Vec<Edge>,
}

/// One edge of the module graph: a top-level statement that names a module.
#[derive(Debug, Clone, Copy)]
struct Edge {
    kind: EdgeKind,
    /// The module path as the statement writes it.
    span: Span,
    target: FileId,
}

/// The statement an [`Edge`] comes from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum EdgeKind {
    Import,
    Run,
}

impl EdgeKind {
    fn verb(self) -> &'static str {
        match self {
            EdgeKind::Import => "imports",
            EdgeKind::Run => "runs",
        }
    }
}

/// The root file of a program.
#[derive(Debug, Clone)]
pub(crate) struct RootFile {
    /// The name diagnostics show for the file.
    pub path: String,
    /// The root's module path, or `None` for an in-memory root that no module
    /// can name.
    pub module: Option<ModulePath>,
    pub text: String,
}

/// Where loading finds the file of a module that is not under the std root.
pub(crate) trait ModuleFiles {
    /// The file of `module`, or why it has none. `module` is not a std path,
    /// and loading asks for each module path at most once.
    fn fetch(&mut self, module: &ModulePath) -> Result<ModuleFile, MissingModule>;
}

/// A module's file, as a [`ModuleFiles`] finds it.
#[derive(Debug, Clone)]
pub(crate) struct ModuleFile {
    /// The name diagnostics show for the file.
    pub path: String,
    pub text: String,
}

/// Why a [`ModuleFiles`] has no file for a module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum MissingModule {
    /// No file exists where the module path names one.
    NoFile { file: String },
    /// No file has the name exactly, and `found` differs from it only in case.
    /// The match is case-sensitive on every file system (`docs/chl-spec.md`,
    /// "9.15 Module files").
    CaseMismatch { file: String, found: String },
    /// The file is the one `module` already names, through a symlink or another
    /// spelling of the path. A file is one module.
    SameFile { file: String, module: ModulePath },
    /// The file exists and reading it failed.
    Unreadable { file: String, error: String },
}

/// Module files held as text, keyed by module path.
///
/// A module's file is named by its path relative to the module root,
/// `a/b.cambra`.
#[derive(Debug, Clone, Default)]
pub(crate) struct InMemory(BTreeMap<ModulePath, String>);

impl InMemory {
    /// Add the module spelled `module`, `a::b`, with `text`. Panics when a
    /// segment is not a module name.
    #[cfg(test)]
    pub(crate) fn with(mut self, module: &str, text: impl Into<String>) -> Self {
        let segments = module.split("::").map(|segment| {
            if let Some(why) = segment_error(segment) {
                panic!("`{module}` is not a module path: {why}");
            }
            SmolStr::from(segment)
        });
        self.0.insert(ModulePath::new(segments), text.into());
        self
    }
}

impl ModuleFiles for InMemory {
    fn fetch(&mut self, module: &ModulePath) -> Result<ModuleFile, MissingModule> {
        let file = module.relative_file();
        match self.0.get(module) {
            Some(text) => Ok(ModuleFile {
                path: file,
                text: text.clone(),
            }),
            None => Err(MissingModule::NoFile { file }),
        }
    }
}

/// An error of loading: a statement names a module that has no file, or the
/// module graph has a cycle.
#[derive(Debug, Clone)]
pub(crate) enum LoadError {
    /// A statement names a module that is not under the std root and has no
    /// file. `span` is the module path as written.
    Missing {
        span: Span,
        module: ModulePath,
        why: MissingModule,
    },
    /// A statement names a std path the std root has no module for.
    NoStdModule { span: Span, module: ModulePath },
    /// The module graph has a cycle. One step per statement in it, in cycle
    /// order (`docs/chl-spec.md`, "9.11 The module graph").
    Cycle { steps: Vec<CycleStep> },
}

/// One statement of a module-graph cycle.
#[derive(Debug, Clone)]
pub(crate) struct CycleStep {
    /// The module path the statement writes.
    pub span: Span,
    pub kind: EdgeKind,
    /// The module the statement stands in, and the one it names, as
    /// [`module_name`] spells them.
    pub from: String,
    pub to: String,
}

impl fmt::Display for CycleStep {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "`{}` {} `{}`", self.from, self.kind.verb(), self.to)
    }
}

impl LoadError {
    /// The span the error points at. A cycle points at its first statement.
    pub(crate) fn span(&self) -> Span {
        match self {
            LoadError::Missing { span, .. } | LoadError::NoStdModule { span, .. } => *span,
            LoadError::Cycle { steps } => steps[0].span,
        }
    }
}

impl fmt::Display for LoadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LoadError::Missing { module, why, .. } => match why {
                MissingModule::NoFile { file } => {
                    write!(f, "no module `{module}`: there is no file `{file}`")
                }
                MissingModule::CaseMismatch { file, found } => write!(
                    f,
                    "no module `{module}`: there is no file `{file}`, and `{found}` differs \
                     from it in case"
                ),
                MissingModule::SameFile {
                    file,
                    module: other,
                } => write!(
                    f,
                    "module `{module}` is the file `{file}`, which is already module `{other}`; \
                     a file is one module"
                ),
                MissingModule::Unreadable { file, error } => {
                    write!(
                        f,
                        "cannot read `{file}`, the file of module `{module}`: {error}"
                    )
                }
            },
            LoadError::NoStdModule { module, .. } => match module.segments() {
                [_] => write!(f, "no module `std`: the std root has no core module"),
                [_, rest @ ..] => write!(
                    f,
                    "no module `{module}`: the std root has no module `{}`",
                    rest.join("::")
                ),
                [] => unreachable!("a module path has a segment"),
            },
            LoadError::Cycle { steps } => {
                write!(f, "the module graph has a cycle: ")?;
                for (i, step) in steps.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{step}")?;
                }
                Ok(())
            }
        }
    }
}

impl LoadedProgram {
    /// Load the program rooted at `root`, reading every other module's file
    /// from `files`.
    pub(crate) fn load(root: RootFile, files: &mut dyn ModuleFiles) -> Self {
        load_with(root, files, STD)
    }

    /// [`Self::load`] against the std modules `std`, each module's path and source
    /// text, in place of the compiler's own, with the compiler's prelude. It loads the
    /// sources under the repository's `stdlib/src/`, of which the compiler embeds only the
    /// modules that compile (`stdlib/README.md`).
    #[cfg(test)]
    pub(crate) fn load_with_std(
        root: RootFile,
        files: &mut dyn ModuleFiles,
        std: &[(&str, &str)],
    ) -> Self {
        let std = StdRoot {
            modules: std,
            prelude: PRELUDE,
        };
        load_with(root, files, std)
    }

    /// Load the program rooted at the file `path`, reading every other module
    /// under its directory.
    ///
    /// Fails when the root file cannot be read or its name is not a module
    /// path segment: the root's module path is its file name without
    /// `.cambra` (`docs/chl-spec.md`, "9.15 Module files").
    pub(crate) fn read(path: &Path) -> Result<Self, String> {
        let (root, mut files) = DiskFiles::open(path)?;
        Ok(Self::load(root, &mut files))
    }

    /// The program whose only file is the in-memory root `text`, which diagnostics
    /// name `path`. A module it names has no file.
    pub(crate) fn from_text(path: impl Into<String>, text: impl Into<String>) -> Self {
        let root = RootFile {
            path: path.into(),
            module: None,
            text: text.into(),
        };
        Self::load(root, &mut InMemory::default())
    }

    /// [`Self::from_text`] with the root named `<test>`.
    #[cfg(any(test, feature = "compiler-scaling"))]
    pub fn test(text: impl Into<String>) -> Self {
        Self::from_text("<test>", text)
    }

    /// Every file the program reaches.
    pub(crate) fn sources(&self) -> &SourceMap {
        &self.sources
    }

    /// The root's tree, or `None` when `parse_module` returned none for the root.
    pub(crate) fn root(&self) -> Option<&Module> {
        self.modules[0].ast.as_ref()
    }

    /// The tree of `file`, or `None` when the lexer rejected it.
    pub(crate) fn ast(&self, file: FileId) -> Option<&Module> {
        self.module(file).ast.as_ref()
    }

    /// Whether `file` parsed without errors.
    pub(crate) fn parsed_cleanly(&self, file: FileId) -> bool {
        self.module(file).parse_errors.is_empty()
    }

    /// The file of the module `path` names, if loading found one.
    pub(crate) fn file_of(&self, path: &ModulePath) -> Option<FileId> {
        self.modules
            .iter()
            .map(|m| m.file)
            .find(|&file| self.sources.module(file) == Some(path))
    }

    /// Every module, each after every module it has an edge to, or `None` when
    /// the module graph has a cycle (`docs/modules.md`, "Linking").
    #[cfg(test)]
    pub(crate) fn link_order(&self) -> Option<&[FileId]> {
        self.link_order.as_deref()
    }

    /// The modules lowered before the root: every module in an acyclic graph, and only the
    /// independently ordered std modules when a cycle prevents linking user modules.
    pub(crate) fn lowering_order(&self) -> &[FileId] {
        &self.lowering_order
    }

    /// The modules `file` has an edge to, in statement order, with the
    /// statement's kind.
    #[cfg(test)]
    pub(crate) fn edges(&self, file: FileId) -> impl Iterator<Item = (EdgeKind, FileId)> + '_ {
        self.module(file).edges.iter().map(|e| (e.kind, e.target))
    }

    /// The prelude's tree: the `import` statements whose `use` items reach every module
    /// outside the std root ([`Self::reaches_prelude`]). `None` only when the lexer rejects
    /// it, which `prelude_parses` in this module's tests refuses.
    pub(crate) fn prelude(&self) -> Option<&Module> {
        self.prelude.ast.as_ref()
    }

    /// The prelude's statements, if its `use` items reach `file` ([`Self::reaches_prelude`]),
    /// and none otherwise.
    pub(crate) fn prelude_for(&self, file: FileId) -> &[ast::Spanned<Stmt>] {
        match self.prelude() {
            Some(prelude) if self.reaches_prelude(file) => &prelude.body,
            _ => &[],
        }
    }

    /// Whether `span` stands in the prelude's file.
    pub(crate) fn in_prelude(&self, span: Span) -> bool {
        span.file == self.prelude.file
    }

    /// Whether the prelude's `use` items reach `file`: every module outside the std root
    /// (`docs/chl-spec.md`, "9.16 The std root").
    pub(crate) fn reaches_prelude(&self, file: FileId) -> bool {
        !self.sources.module(file).is_some_and(ModulePath::is_std)
    }

    /// The names the prelude binds that some module outside the std root declares itself, as
    /// a type or a trait. A diagnostic writes `std`'s declaration of such a name by its path, so it reads
    /// apart from the module's own (`NominalDecl::spelled`).
    pub(crate) fn prelude_names_declared(&self) -> BTreeSet<SmolStr> {
        let bound: BTreeSet<SmolStr> =
            PRELUDE_NAMES.with(|names| names.iter().map(|(_, _, bound)| bound.clone()).collect());
        self.modules
            .iter()
            .filter(|m| self.reaches_prelude(m.file))
            .filter_map(|m| m.ast.as_ref())
            .flat_map(|ast| &ast.body)
            .filter_map(|stmt| match &stmt.node {
                Stmt::TypeDecl(decl) => Some(&decl.name.node),
                Stmt::TraitDecl(decl) => Some(&decl.name.node),
                _ => None,
            })
            .filter(|name| bound.contains(*name))
            .cloned()
            .collect()
    }

    /// Every error loading found, each file's parse errors in file order, then
    /// loading's own.
    pub(crate) fn compile_errors(&self) -> Vec<CompileError> {
        let parse = self
            .modules
            .iter()
            .chain([&self.prelude])
            .flat_map(|m| m.parse_errors.iter().cloned().map(CompileError::Parse));
        let load = self.errors.iter().cloned().map(CompileError::Load);
        parse.chain(load).collect()
    }

    fn module(&self, file: FileId) -> &LoadedModule {
        self.modules
            .iter()
            .find(|m| m.file == file)
            .unwrap_or_else(|| panic!("{file:?} is a file of this program"))
    }
}

/// [`LoadedProgram::load`] against the std root `std`.
fn load_with(root: RootFile, files: &mut dyn ModuleFiles, std: StdRoot<'_>) -> LoadedProgram {
    let mut loading = Loading {
        sources: SourceMap::default(),
        resolved: BTreeMap::new(),
        pending: VecDeque::new(),
        errors: Vec::new(),
        files,
        std: std.modules,
    };
    let root_file = match root.module {
        Some(module) => {
            let file = loading
                .sources
                .add_module(module.clone(), root.path, &root.text);
            loading.resolved.insert(module, Ok(file));
            file
        }
        None => loading.sources.add(root.path, &root.text),
    };
    loading.pending.push_back(root_file);
    let mut modules = loading.drain();
    // The prelude is parsed after the files the root reaches, so their ids do not depend
    // on it, and each module it names is loaded as an import's is.
    let prelude_file = loading.sources.add(PRELUDE_PATH, std.prelude);
    let prelude = loading.parse(prelude_file);
    modules.extend(loading.drain());
    for module in &mut modules {
        if !loading
            .sources
            .module(module.file)
            .is_some_and(ModulePath::is_std)
        {
            module.edges.extend(prelude.edges.iter().copied());
        }
    }

    let Loading {
        sources,
        mut errors,
        ..
    } = loading;
    let cycles = graph::cycles(&modules, &sources);
    let mut lowering_order = graph::link_order(&modules, &sources);
    let link_order = if cycles.is_empty() {
        assert_eq!(
            lowering_order.len(),
            modules.len(),
            "an acyclic module graph orders every module"
        );
        Some(lowering_order.clone())
    } else {
        // The std modules still lower, so their operators check the root past the cycle.
        lowering_order.retain(|&file| is_std_file(&sources, file));
        None
    };
    errors.extend(cycles);
    LoadedProgram {
        sources,
        modules,
        prelude,
        link_order,
        lowering_order,
        errors,
    }
}

/// The state of [`load_with`]: the files added so far, and the ones still to parse.
struct Loading<'a> {
    sources: SourceMap,
    /// What each module path a statement names resolves to: its file, or `None`
    /// for a std path the std root has no module for. A path is resolved once, so
    /// a file is added once and a missing file is looked for once.
    resolved: BTreeMap<ModulePath, Result<FileId, Option<MissingModule>>>,
    /// The files added and not yet parsed.
    pending: VecDeque<FileId>,
    errors: Vec<LoadError>,
    files: &'a mut dyn ModuleFiles,
    std: &'a [(&'a str, &'a str)],
}

impl Loading<'_> {
    /// Parse every pending file, and every file one of them reaches.
    fn drain(&mut self) -> Vec<LoadedModule> {
        let mut modules = Vec::new();
        while let Some(file) = self.pending.pop_front() {
            modules.push(self.parse(file));
        }
        modules
    }

    /// Parse `file`, resolving each module its statements name and adding the file of each
    /// one not yet added.
    fn parse(&mut self, file: FileId) -> LoadedModule {
        let parse = parse_module(file, self.sources.text(file));
        let mut edges = Vec::new();
        for (kind, written) in parse.value.iter().flat_map(statement_edges) {
            // A segment the parser refused names no module.
            let Some(module) = written.to_path() else {
                continue;
            };
            let span = written.span();
            let target = self.resolved.entry(module.clone()).or_insert_with(|| {
                let found = if module.is_std() {
                    std_file(&module, self.std).ok_or(None)
                } else {
                    self.files.fetch(&module).map_err(Some)
                };
                found.map(|ModuleFile { path, text }| {
                    let added = self.sources.add_module(module.clone(), path, text);
                    self.pending.push_back(added);
                    added
                })
            });
            match target {
                Ok(target) => edges.push(Edge {
                    kind,
                    span,
                    target: *target,
                }),
                // Every statement naming the module is reported, each at its
                // own path.
                Err(Some(why)) => self.errors.push(LoadError::Missing {
                    span,
                    module,
                    why: why.clone(),
                }),
                Err(None) => self.errors.push(LoadError::NoStdModule { span, module }),
            }
        }
        LoadedModule {
            file,
            ast: parse.value,
            parse_errors: parse.errors,
            edges,
        }
    }
}

/// The std module `module` names in `std`.
fn std_file(module: &ModulePath, std: &[(&str, &str)]) -> Option<ModuleFile> {
    let spelled = module.to_string();
    std.iter()
        .find(|(path, _)| *path == spelled)
        .map(|(_, text)| ModuleFile {
            path: format!("<std>/{}", module.relative_file()),
            text: (*text).to_owned(),
        })
}

/// The module paths `module`'s top-level statements name: each `import` and
/// `run`, and each under `pub`. An `import` or `run` elsewhere is not a module
/// statement, and lowering refuses it (`docs/chl-spec.md`, "9.2 Imports").
fn statement_edges(module: &Module) -> impl Iterator<Item = (EdgeKind, &ast::WrittenPath)> {
    fn edge(stmt: &Stmt) -> Option<(EdgeKind, &ast::WrittenPath)> {
        match stmt {
            Stmt::Import { path, .. } => Some((EdgeKind::Import, path)),
            Stmt::Run { path, .. } => Some((EdgeKind::Run, path)),
            Stmt::Pub { stmt, .. } => edge(&stmt.node),
            _ => None,
        }
    }
    module.body.iter().filter_map(|stmt| edge(&stmt.node))
}

/// How diagnostics name the module of `file`: its module path, or the file's
/// name for a root no module path names.
fn module_name(sources: &SourceMap, file: FileId) -> String {
    match sources.module(file) {
        Some(module) => module.to_string(),
        None => sources.path(file).to_owned(),
    }
}
