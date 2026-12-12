//! Running a program inside a host that owns its input and output.
//!
//! The command line reads files, binds sockets and prints to the terminal. A host that embeds
//! the compiler does none of that: it holds the program's files as text, hands the program each
//! `stdin()` line and each HTTP request, and reads back what the program printed and replied.
//! Two hosts use this module: the WebAssembly build that the language guide's pages run
//! (`src/wasm_api.rs`), and the test that runs the guide's programs natively
//! (`tests/it/guide.rs`). Both render a value with [`render_value`], so a guide page and its
//! test print the same text.
//!
//! [`run`] runs a program to its end. [`Session`] holds one that serves routes or reads
//! `stdin()`: each call hands it input and returns once the program has nothing left to do with
//! what it holds. Nothing here starts a thread or reads a clock.

use std::{
    collections::BTreeMap,
    ops::ControlFlow,
    sync::{Arc, Mutex, mpsc::Sender},
};

use smol_str::SmolStr;

use crate::{
    ccl::{
        context::{CompileError, GlobalContext, check_program, render_errors},
        load::{InMemory, LoadedProgram, RootFile},
    },
    chl_parser::{ModulePath, SourceMap, module_path::segment_error},
    interpreter::{
        Consumer, DataSink, FuncBinding, StdinMessage, Value,
        dispatcher::{Ended, RunObserver},
        http_server::Reply,
        read_rows,
        tile_operators::Tile,
    },
    live_program::{BranchError, LiveProgram, MAIN_BRANCH},
};

/// The rows a cut of a work package targets, as the command line's default.
const MORSEL_ROWS: usize = 1 << 16;

/// The runs [`Session::request`] gives a program to answer one request before it reports that
/// the program has not replied.
const REPLY_RUNS: usize = 64;

/// A program's files: each file's path under the module root, `shop.cambra` or
/// `billing/ledger.cambra`, and its text.
pub type Files = [(String, String)];

/// Where a diagnostic points: a file of the program and a range of its text in UTF-16 code
/// units, which is how an editor in a browser counts.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct Diagnostic {
    pub file: String,
    pub from: usize,
    pub to: usize,
    pub message: String,
}

/// Why a program did not start, reload or check.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct Failure {
    /// The report as the command line prints it, without colour.
    pub rendered: String,
    /// One entry per error that names a range of a file.
    pub diagnostics: Vec<Diagnostic>,
}

impl Failure {
    fn message(message: impl Into<String>) -> Self {
        Failure {
            rendered: message.into(),
            diagnostics: Vec::new(),
        }
    }

    fn compile(errors: &[CompileError], sources: &SourceMap) -> Self {
        let diagnostics = errors
            .iter()
            .filter_map(|error| {
                let span = error.span()?;
                let text = sources.text(span.file);
                let utf16 = |byte: usize| {
                    text.get(..byte.min(text.len()))
                        .map_or(0, |prefix| prefix.encode_utf16().count())
                };
                Some(Diagnostic {
                    file: sources.path(span.file).to_string(),
                    from: utf16(span.start),
                    to: utf16(span.end),
                    message: error.message(),
                })
            })
            .collect();
        Failure {
            rendered: strip_ansi(&render_errors(errors, sources)),
            diagnostics,
        }
    }
}

/// `text` without the terminal colour sequences a rendered report carries.
fn strip_ansi(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        if c == '\u{1b}' {
            // `ESC [ … letter`: the only sequence the renderer writes.
            for c in chars.by_ref() {
                if c.is_ascii_alphabetic() {
                    break;
                }
            }
        } else {
            out.push(c);
        }
    }
    out
}

/// The module path a file's name spells, or why it spells none.
fn module_of(file: &str) -> Result<ModulePath, String> {
    let stem = file
        .strip_suffix(".cambra")
        .ok_or_else(|| format!("`{file}` is not a `.cambra` file"))?;
    let segments: Vec<SmolStr> = stem.split('/').map(SmolStr::from).collect();
    for segment in &segments {
        if let Some(why) = segment_error(segment) {
            return Err(format!("`{file}` does not name a module: {why}"));
        }
    }
    Ok(ModulePath::new(segments))
}

/// Load the program whose root is `root`, one of `files`.
fn load(files: &Files, root: &str) -> Result<LoadedProgram, Failure> {
    let mut others = InMemory::default();
    let mut root_file = None;
    for (name, text) in files {
        let module = module_of(name).map_err(Failure::message)?;
        if name == root {
            root_file = Some(RootFile {
                path: name.clone(),
                module: Some(module),
                text: text.clone(),
            });
        } else {
            let spelled: Vec<&str> = module.segments().iter().map(SmolStr::as_str).collect();
            others = others.with(&spelled.join("::"), text.clone());
        }
    }
    let root_file =
        root_file.ok_or_else(|| Failure::message(format!("no file is named `{root}`")))?;
    Ok(LoadedProgram::load(root_file, &mut others))
}

/// Check `root` on its own, as `cambra check` does, and answer its interface.
pub fn check(files: &Files, root: &str) -> Result<String, Failure> {
    let loaded = load(files, root)?;
    check_program(&mut GlobalContext::default(), &loaded)
        .map_err(|failed| Failure::compile(&failed.errors, loaded.sources()))
}

/// Run the program to its end and answer what it printed, a line per entry. `stdin` is the
/// whole of what `stdin()` reads.
pub fn run(files: &Files, root: &str, stdin: &str) -> Result<Vec<String>, Failure> {
    let mut session = Session::start(files, root)?;
    for line in stdin.lines() {
        session.send_line(line);
    }
    session.close_stdin();
    session.advance();
    Ok(session.take_printed())
}

/// One HTTP response.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct Response {
    pub status: u16,
    pub headers: Vec<(String, String)>,
    pub body: String,
}

/// Where a request's response lands: [`Session::request`] reads it after running the program.
struct Slot(Arc<Mutex<Option<Response>>>);

impl Reply for Slot {
    fn respond(
        self: Box<Self>,
        status: u16,
        headers: Vec<(String, String)>,
        body: String,
    ) -> std::io::Result<()> {
        *self.0.lock().unwrap() = Some(Response {
            status,
            headers,
            body,
        });
        Ok(())
    }
}

/// What the program has printed and the host has not read.
///
/// The `main` output arrives as one answer from a program with no live source, and in parts
/// from one that reads `stdin()` or serves a route. The parts are disjoint and add up to the
/// whole value, as a test sink's do (`src/interpreter/test_sink.rs`). A part that is a
/// collection's new elements prints each element as it arrives. Any other value prints once,
/// when its last part has arrived.
#[derive(Default)]
struct Printed {
    lines: Mutex<Vec<String>>,
    progress: Mutex<Progress>,
}

#[derive(Default)]
struct Progress {
    /// The parts so far, merged.
    whole: Option<Tile>,
    /// Whether a part printed its elements, so the whole value is not printed again.
    streamed: bool,
    /// Whether the last part has arrived.
    ended: bool,
}

impl DataSink for Printed {
    fn process(&self, tile: &Tile) {
        let mut progress = self.progress.lock().unwrap();
        if progress.ended {
            return;
        }
        let first = progress.whole.is_none();
        match progress.whole.as_mut() {
            None => progress.whole = Some(tile.clone()),
            Some(whole) => whole.merge(tile.clone()),
        }
        let ended = progress.whole.as_ref().is_some_and(Tile::is_terminal);
        let mut lines = self.lines.lock().unwrap();
        if !(first && ended)
            && let Ok(Value::Function(elements)) = read_rows(tile)
        {
            progress.streamed |= !elements.is_empty();
            lines.extend(elements.iter().map(|b| render_value(&b.output)));
        }
        if ended {
            progress.ended = true;
            if !progress.streamed
                && let Some(Ok(value)) = progress.whole.as_ref().map(read_rows)
            {
                lines.push(render_value(&value));
            }
        }
    }
}

/// Ends a run once a pass over the sources changes nothing: the program then waits on its host.
struct UntilQuiet;

impl RunObserver for UntilQuiet {
    fn drained(&mut self, changed: bool) -> ControlFlow<()> {
        match changed {
            true => ControlFlow::Continue(()),
            false => ControlFlow::Break(()),
        }
    }
}

fn main_consumer() -> Box<dyn Consumer> {
    Box::new(|| {})
}

/// A running program and the host's ends of its sources.
pub struct Session {
    ctx: GlobalContext,
    live: LiveProgram,
    stdin: Sender<StdinMessage>,
    printed: Arc<Printed>,
    finished: bool,
}

impl Session {
    /// Compile the program and run it until it waits on input.
    pub fn start(files: &Files, root: &str) -> Result<Self, Failure> {
        let loaded = load(files, root)?;
        let (mut ctx, stdin) = GlobalContext::hosted();
        let live = LiveProgram::start(&mut ctx, &loaded, &main_consumer)
            .map_err(|errors| Failure::compile(&errors, loaded.sources()))?;
        let mut session = Session {
            ctx,
            live,
            stdin,
            printed: Arc::default(),
            finished: false,
        };
        session.advance();
        Ok(session)
    }

    /// Run the program until it waits on input or ends.
    pub fn advance(&mut self) {
        if self.finished {
            return;
        }
        let printed = self.printed.clone();
        let print = move |_: &str| -> Arc<dyn DataSink> { printed.clone() };
        match self.live.run(MORSEL_ROWS, &print, &mut UntilQuiet) {
            Ok(Ended::Paused(_)) => {}
            Ok(Ended::Done(_)) => self.finished = self.live.poll_finished(),
            Err(refused) => {
                self.printed
                    .lines
                    .lock()
                    .unwrap()
                    .push(format!("error: {refused}"));
                self.finished = true;
            }
        }
    }

    /// Whether the program has ended: every source is at its end and every output is whole.
    pub fn finished(&self) -> bool {
        self.finished
    }

    /// What the program printed since the last call.
    pub fn take_printed(&mut self) -> Vec<String> {
        std::mem::take(&mut *self.printed.lines.lock().unwrap())
    }

    /// The `(method, path)` of every route the program serves, in order.
    pub fn routes(&self) -> Vec<(String, String)> {
        let mut routes: Vec<_> = self
            .ctx
            .servers()
            .flat_map(|(_, server)| server.routes())
            .collect();
        routes.sort();
        routes
    }

    /// Send one request and run the program until it replies.
    ///
    /// A program serves at most one port in a host, so the request names none: it goes to the
    /// port that holds a route at its method and path, and to any port's 404 otherwise.
    pub fn request(&mut self, method: &str, target: &str, body: &str) -> Response {
        let slot = Arc::new(Mutex::new(None));
        let path = target.split('?').next().unwrap_or(target);
        let server = self
            .ctx
            .servers()
            .map(|(_, server)| server.clone())
            .min_by_key(|server| {
                !server
                    .routes()
                    .iter()
                    .any(|(m, p)| m == method && p == path)
            });
        let Some(server) = server else {
            return Response {
                status: 404,
                headers: Vec::new(),
                body: "Not Found".into(),
            };
        };
        server.deliver(
            method,
            target,
            &[],
            body.to_string(),
            Box::new(Slot(slot.clone())),
        );
        for _ in 0..REPLY_RUNS {
            if slot.lock().unwrap().is_some() {
                break;
            }
            self.advance();
        }
        slot.lock().unwrap().take().unwrap_or(Response {
            status: 504,
            headers: Vec::new(),
            body: "the program has not replied".into(),
        })
    }

    /// Hand `stdin()` one line, without running the program.
    pub fn send_line(&mut self, line: &str) {
        let _ = self.stdin.send(StdinMessage::Line(line.into()));
    }

    /// End `stdin()`, without running the program.
    pub fn close_stdin(&mut self) {
        let _ = self.stdin.send(StdinMessage::Eof);
    }

    /// Replace the running program with a new version, as the control port's `/reload` does,
    /// and answer how much of the running graph the new version kept.
    pub fn reload(&mut self, files: &Files, root: &str) -> Result<String, Failure> {
        let loaded = load(files, root)?;
        match self
            .live
            .reload(&mut self.ctx, MAIN_BRANCH, &loaded, &main_consumer)
        {
            Ok(report) => {
                self.finished = false;
                self.advance();
                Ok(format!(
                    "reloaded: kept {} of {} operators",
                    report.reuse.kept, report.reuse.bound
                ))
            }
            Err(BranchError::Reload(error)) => {
                let rendered = strip_ansi(&error.render(loaded.sources()));
                Err(match error {
                    crate::live_program::ReloadError::Compile(errors) => {
                        Failure::compile(&errors, loaded.sources())
                    }
                    _ => Failure::message(rendered),
                })
            }
            Err(BranchError::Unknown(name) | BranchError::Refused(name)) => {
                Err(Failure::message(name))
            }
        }
    }
}

/// `value` as the guide writes one.
///
/// A list is `[1, 2]`, a map is `{"ada": 3}`, a record is `(name: "ada", total: 3)`, a tuple is
/// `(1, "a")`, and a constructor's value is `some(3)` or `none`. A record's fields are in name
/// order and a map's entries in key order, so a value has one rendering.
pub fn render_value(value: &Value) -> String {
    match value {
        Value::Int(i) => i.to_string(),
        Value::UInt(u) => u.to_string(),
        Value::String(s) => format!("{s:?}"),
        Value::Bool(b) => b.to_string(),
        Value::Unit => "()".to_string(),
        Value::Function(bindings) => {
            if is_list(bindings) {
                let items: Vec<String> = bindings.iter().map(|b| render_value(&b.output)).collect();
                format!("[{}]", items.join(", "))
            } else {
                let mut entries: Vec<(String, String)> = bindings
                    .iter()
                    .map(|b| (render_value(&b.input), render_value(&b.output)))
                    .collect();
                entries.sort();
                let entries: Vec<String> =
                    entries.iter().map(|(k, v)| format!("{k}: {v}")).collect();
                format!("{{{}}}", entries.join(", "))
            }
        }
        Value::Record(fields) => {
            let fields: BTreeMap<&str, &Value> =
                fields.iter().map(|(k, v)| (k.as_str(), v)).collect();
            let positions: Option<Vec<usize>> = fields
                .keys()
                .map(|name| name.strip_prefix('_')?.parse().ok())
                .collect();
            let parts: Vec<String> = match positions {
                // A tuple's fields are `_0`, `_1`, …, which sort as text past `_9`.
                Some(mut positions) if !fields.is_empty() => {
                    positions.sort_unstable();
                    positions
                        .iter()
                        .map(|i| render_value(fields[format!("_{i}").as_str()]))
                        .collect()
                }
                _ => fields
                    .iter()
                    .map(|(name, v)| format!("{name}: {}", render_value(v)))
                    .collect(),
            };
            format!("({})", parts.join(", "))
        }
        Value::ComputableFunction(fun) => fun.to_string(),
        Value::Union { tag, inner } => match &**inner {
            Value::Unit => tag.to_string(),
            Value::Record(fields) if fields.is_empty() => tag.to_string(),
            payload @ Value::Record(_) => format!("{tag}{}", render_value(payload)),
            payload => format!("{tag}({})", render_value(payload)),
        },
    }
}

/// Whether `bindings` are a list's: every key is a position.
///
/// A list literal is keyed `0`, `1`, …. A filter keeps each element's key, so a filtered list
/// has gaps, and a comprehension over two lists is keyed by a tuple of both positions. A
/// position is a `UInt`, which no CHL literal is, so a map a program writes is never read as a
/// list.
fn is_list(bindings: &[FuncBinding]) -> bool {
    bindings.iter().all(|b| is_position(&b.input))
}

fn is_position(key: &Value) -> bool {
    match key {
        Value::UInt(_) => true,
        Value::Record(fields) => !fields.is_empty() && fields.iter().all(|(_, v)| is_position(v)),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use indoc::indoc;

    use super::*;

    fn one(source: &str) -> Vec<(String, String)> {
        vec![("main.cambra".to_string(), source.to_string())]
    }

    const COUNTER: &str = indoc! {r#"
        import std::http
        import std::string

        run std::http::serve(port="8080", method="POST", path="/hit") as hit

        hits: Cell(Int) := 0
        replies: Feed(http::Response)
        for req in hit::requests:
            n = with begin():
                hits += 1
                hits
            replies << http::ok_text(string::from_int(n))
        hit::respond(replies)
    "#};

    #[test]
    fn a_finite_program_prints_its_value_once() {
        let printed = run(
            &one("(total=1 + 2, names=[\"a\", \"b\"])"),
            "main.cambra",
            "",
        );
        assert_eq!(printed.unwrap(), ["(names: [\"a\", \"b\"], total: 3)"]);
    }

    #[test]
    fn a_filtered_list_prints_as_a_list() {
        let printed = run(&one("[x for x in [1, 2, 3] if x != 2]"), "main.cambra", "");
        assert_eq!(printed.unwrap(), ["[1, 3]"]);
    }

    #[test]
    fn a_stream_prints_each_element_as_its_line_arrives() {
        let mut session = Session::start(&one("[\"> \" + l for l in stdin()]"), "main.cambra")
            .unwrap_or_else(|failure| panic!("{}", failure.rendered));
        session.send_line("a");
        session.advance();
        assert_eq!(session.take_printed(), ["\"> a\""]);
        session.send_line("b");
        session.advance();
        assert_eq!(session.take_printed(), ["\"> b\""]);
        session.close_stdin();
        session.advance();
        assert!(session.take_printed().is_empty());
        assert!(session.finished());
    }

    #[test]
    fn a_refused_program_reports_where() {
        let failure = run(&one("1 +"), "main.cambra", "").unwrap_err();
        assert!(!failure.rendered.contains('\u{1b}'), "{}", failure.rendered);
        let [diagnostic] = failure.diagnostics.as_slice() else {
            panic!("one diagnostic, got {:?}", failure.diagnostics);
        };
        assert_eq!(diagnostic.file, "main.cambra");
        assert!(diagnostic.from <= diagnostic.to && diagnostic.to <= 3);
    }

    #[test]
    fn a_route_answers_through_the_session() {
        let mut session = Session::start(&one(COUNTER), "main.cambra")
            .unwrap_or_else(|failure| panic!("{}", failure.rendered));
        assert_eq!(session.routes(), [("POST".to_string(), "/hit".to_string())]);
        assert_eq!(session.request("POST", "/hit", "").body, "1");
        assert_eq!(session.request("POST", "/hit", "").body, "2");
        assert_eq!(session.request("GET", "/hit", "").status, 404);
    }

    #[test]
    fn a_reload_keeps_state_and_a_refused_one_changes_nothing() {
        let mut session = Session::start(&one(COUNTER), "main.cambra")
            .unwrap_or_else(|failure| panic!("{}", failure.rendered));
        assert_eq!(session.request("POST", "/hit", "").body, "1");

        let by_ten = COUNTER.replace("hits += 1", "hits += 10");
        session
            .reload(&one(&by_ten), "main.cambra")
            .unwrap_or_else(|failure| panic!("{}", failure.rendered));
        assert_eq!(session.request("POST", "/hit", "").body, "11");

        let retyped = by_ten.replace("hits: Cell(Int) := 0", "hits: Cell(String) := \"\"");
        assert!(session.reload(&one(&retyped), "main.cambra").is_err());
        assert_eq!(session.request("POST", "/hit", "").body, "21");
    }

    #[test]
    fn a_module_is_checked_on_its_own() {
        let files = one(indoc! {r#"
            pub def double(n: Int) => Int:
                n * 2
        "#});
        let interface = check(&files, "main.cambra").unwrap_or_else(|f| panic!("{}", f.rendered));
        assert!(interface.contains("pub double: Int => Int"), "{interface}");
    }
}
