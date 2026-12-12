//! Running a program inside a host that owns its input and output.
//!
//! A host holds the program's files as text, hands the program each line of standard input and
//! each HTTP request, and reads back what the program printed and replied. Nothing here reads a
//! file, binds a socket or writes to the terminal, as the command line does. Two hosts use this
//! module: the WebAssembly build that the language guide's pages run
//! (`src/wasm_api.rs`), and the test that runs the guide's programs natively
//! (`guide/check/tests/guide.rs`). A program's output is what it writes to standard output and what its
//! routes reply, as under the `cambra` executable.
//!
//! [`run`] runs a program to its end. [`Session`] holds one that serves routes or reads
//! standard input: each call hands it input and returns once the program has nothing left to do
//! with what it holds. Nothing here starts a thread or reads a clock.

use std::{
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
        DataSink, StdinMessage, Value,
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
    check_program(&mut GlobalContext::for_sinks(), &loaded)
        .map_err(|failed| Failure::compile(&failed.errors, loaded.sources()))
}

/// Run the program to its end and answer what it printed, a line per entry. `stdin` is the
/// whole of what standard input reads.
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

/// What the program has written to standard output (`std::io::stdout`) and the host has not
/// read.
#[derive(Default)]
struct Printed {
    /// Each line the program has completed.
    lines: Mutex<Vec<String>>,
    /// The text after the last newline, which is a line once the program ends
    /// ([`Session::take_printed`]).
    unfinished_line: Mutex<String>,
}

struct HostStdout(Arc<Printed>);

impl DataSink for HostStdout {
    fn process(&self, tile: &Tile) {
        let Ok(Value::Function(rows)) = read_rows(tile) else {
            unreachable!("stdout receives a collection of strings");
        };
        let mut unfinished = self.0.unfinished_line.lock().unwrap();
        for row in &rows {
            let Value::String(text) = &row.output else {
                unreachable!("stdout receives a collection of strings");
            };
            unfinished.push_str(text);
        }
        if let Some(end) = unfinished.rfind('\n') {
            let finished: String = unfinished.drain(..=end).collect();
            let mut lines = self.0.lines.lock().unwrap();
            lines.extend(finished.lines().map(str::to_string));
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
        let printed = Arc::<Printed>::default();
        let (mut ctx, stdin) = GlobalContext::hosted(Arc::new(HostStdout(printed.clone())));
        let live = LiveProgram::start(&mut ctx, &loaded)
            .map_err(|errors| Failure::compile(&errors, loaded.sources()))?;
        let mut session = Session {
            ctx,
            live,
            stdin,
            printed,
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
        match self.live.run_sinks(MORSEL_ROWS, &mut UntilQuiet) {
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
        let mut lines = std::mem::take(&mut *self.printed.lines.lock().unwrap());
        if self.finished {
            let unfinished = std::mem::take(&mut *self.printed.unfinished_line.lock().unwrap());
            if !unfinished.is_empty() {
                lines.push(unfinished);
            }
        }
        lines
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

    /// Send one request and run the program until it replies. `headers` are the request's
    /// header fields, in order, as a route reads them (`std::http::Request::headers`).
    ///
    /// The request names no port. It goes to the lowest port that holds a route at its method
    /// and path, and to the lowest port's 404 where none does.
    pub fn request(
        &mut self,
        method: &str,
        target: &str,
        headers: &[(String, String)],
        body: &str,
    ) -> Response {
        let slot = Arc::new(Mutex::new(None));
        let path = target.split('?').next().unwrap_or(target);
        let server = self
            .ctx
            .servers()
            .min_by_key(|(port, server)| {
                let serves = server
                    .routes()
                    .iter()
                    .any(|(m, p)| m == method && p == path);
                (!serves, *port)
            })
            .map(|(_, server)| server.clone());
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
            headers,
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

    /// Hand standard input one line, without running the program.
    pub fn send_line(&mut self, line: &str) {
        let _ = self.stdin.send(StdinMessage::Line(line.into()));
    }

    /// End standard input, without running the program.
    pub fn close_stdin(&mut self) {
        let _ = self.stdin.send(StdinMessage::Eof);
    }

    /// Replace the running program with a new version, as the control port's `/reload` does,
    /// and answer how much of the running graph the new version kept.
    pub fn reload(&mut self, files: &Files, root: &str) -> Result<String, Failure> {
        let loaded = load(files, root)?;
        match self.live.reload(&mut self.ctx, MAIN_BRANCH, &loaded) {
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

    const PRELUDE: &str = "import std::io::stdout\nimport std::string\n";

    fn printed(statement: &str) -> Vec<String> {
        let program = format!("{PRELUDE}{statement}\n");
        run(&one(&program), "main.cambra", "").unwrap_or_else(|f| panic!("{}", f.rendered))
    }

    #[test]
    fn a_finite_program_prints_what_it_writes() {
        assert_eq!(printed("stdout::writeln(string::from_int(1 + 2))"), ["3"]);
    }

    #[test]
    fn text_after_the_last_newline_prints_when_the_program_ends() {
        assert_eq!(printed("stdout::write(\"no newline\")"), ["no newline"]);
    }

    #[test]
    fn a_program_that_writes_nothing_is_refused() {
        let failure = run(&one("x = 1 + 2"), "main.cambra", "").unwrap_err();
        assert!(
            failure.rendered.contains("AffectWorld"),
            "{}",
            failure.rendered
        );
    }

    #[test]
    fn a_reload_prints_what_the_new_version_writes() {
        let version = |n: u8| {
            one(&format!(
                "{PRELUDE}stdout::writeln(string::from_int({n}))\n"
            ))
        };
        let mut session =
            Session::start(&version(3), "main.cambra").unwrap_or_else(|f| panic!("{}", f.rendered));
        assert_eq!(session.take_printed(), ["3"]);
        session
            .reload(&version(4), "main.cambra")
            .unwrap_or_else(|f| panic!("{}", f.rendered));
        assert_eq!(session.take_printed(), ["4"]);
    }

    #[test]
    fn standard_output_prints_each_line_it_completes() {
        let program = indoc! {r#"
            import std::io::stdin
            import std::io::stdout

            for line in stdin::lines():
                stdout::writeln("> " + line)
        "#};
        let mut session = Session::start(&one(program), "main.cambra")
            .unwrap_or_else(|failure| panic!("{}", failure.rendered));
        session.send_line("a");
        session.advance();
        assert_eq!(session.take_printed(), ["> a"]);
        session.send_line("b");
        session.advance();
        assert_eq!(session.take_printed(), ["> b"]);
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
        assert_eq!(session.request("POST", "/hit", &[], "").body, "1");
        assert_eq!(session.request("POST", "/hit", &[], "").body, "2");
        assert_eq!(session.request("GET", "/hit", &[], "").status, 404);
    }

    /// A route reads the header fields the host sends with a request, in order.
    #[test]
    fn a_route_reads_the_request_headers() {
        let program = indoc! {r#"
            import std::http

            run std::http::serve(port="8080", method="GET", path="/tags") as tags

            def handle(req: http::Request) => http::Response:
                seen := ""
                for h in req.headers():
                    if h.name() == "X-Tag":
                        seen += h.value() + ";"
                http::ok_text(seen)
            tags::respond([handle(req) for req in tags::requests])
        "#};
        let mut session = Session::start(&one(program), "main.cambra")
            .unwrap_or_else(|failure| panic!("{}", failure.rendered));
        let headers = [("X-Tag", "a"), ("Accept", "text/plain"), ("X-Tag", "b")]
            .map(|(name, value)| (name.to_string(), value.to_string()));
        assert_eq!(session.request("GET", "/tags", &headers, "").body, "a;b;");
        assert_eq!(session.request("GET", "/tags", &[], "").body, "");
    }

    #[test]
    fn a_reload_keeps_state_and_a_refused_one_changes_nothing() {
        let mut session = Session::start(&one(COUNTER), "main.cambra")
            .unwrap_or_else(|failure| panic!("{}", failure.rendered));
        assert_eq!(session.request("POST", "/hit", &[], "").body, "1");

        let by_ten = COUNTER.replace("hits += 1", "hits += 10");
        session
            .reload(&one(&by_ten), "main.cambra")
            .unwrap_or_else(|failure| panic!("{}", failure.rendered));
        assert_eq!(session.request("POST", "/hit", &[], "").body, "11");

        let retyped = by_ten.replace("hits: Cell(Int) := 0", "hits: Cell(String) := \"\"");
        assert!(session.reload(&one(&retyped), "main.cambra").is_err());
        assert_eq!(session.request("POST", "/hit", &[], "").body, "21");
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
