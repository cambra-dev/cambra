//! What the cases drive: the programs, and the plumbing that runs one.
//!
//! Split from [`cases`](super::cases) because it is the larger half — a running
//! program, a control port and a swap are more setup than any one case's
//! assertion. See `tests/it/hot_reload.rs` for what the programs are and what a
//! reload may do to them.

use std::sync::PoisonError;
use std::{
    thread,
    time::{Duration, Instant},
};

use cambra::interpreter::Value;
use cambra::{
    ccl::context::{CompileError, GlobalContext, Phase},
    ccl::load::LoadedProgram,
    live_program::{
        BranchError, Created, DiffReport, LiveProgram, MainConsumerFactory, ReloadReport,
    },
};

use super::serving::{raw_http, reserve_test_port};
/// Run a `stdin`-sourced program under `--control`, feeding it `before`, then
/// swapping it for `reloaded` and feeding it `after`.
///
/// Driven as a subprocess because a `main` output belongs to the binary's own
/// loop, not to a sink a test can pump. Such a program is not short-lived: its
/// source is unbounded, so it keeps running and is as reloadable as any other.
pub(crate) fn stdin_across_reload(
    program: &str,
    reloaded: &str,
    before: &str,
    after: &str,
) -> (String, String) {
    use std::io::Write;

    let mut launched = launch_under_control(program);
    let control = launched.control;
    let v2 = launched.spawned.program.dir.join("v2.cambra");
    std::fs::write(&v2, reloaded).expect("write v2");
    let mut input = launched.spawned.input.take().expect("piped stdin");
    let collected = launched.spawned.collected.clone();
    let reader = launched.spawned.reader.take().expect("reader thread");

    writeln!(input, "{before}").expect("write before");
    input.flush().expect("flush");
    thread::sleep(Duration::from_millis(400));

    let body = std::fs::read_to_string(&v2).expect("read v2");
    let reply = raw_http(
        control,
        &format!(
            "POST /reload HTTP/1.1\r\nHost: 127.0.0.1:{control}\r\nContent-Length: {}\r\n\
             Connection: close\r\n\r\n{body}",
            body.len()
        ),
    );
    writeln!(input, "{after}").expect("write after");
    input.flush().expect("flush");
    thread::sleep(Duration::from_millis(400));
    drop(input);

    launched
        .spawned
        .program
        .wait_for_exit(Duration::from_secs(10));
    reader.join().expect("reader thread");
    let text = collected.lock().unwrap().clone();
    (reply, text)
}

/// A spawned `cambra` binary, with its `stdin` held open and its `stdout`
/// collected.
///
/// Every launch starts here. [`Launched`] adds a control port to it.
pub(crate) struct Spawned {
    pub(crate) program: RunningProgram,
    /// The program's `stdin`, for a test that feeds it. `None` once taken.
    pub(crate) input: Option<std::process::ChildStdin>,
    /// Every line the program has written, accumulated by [`reader`](Self::reader).
    pub(crate) collected: std::sync::Arc<std::sync::Mutex<String>>,
    pub(crate) reader: Option<thread::JoinHandle<()>>,
}

impl Spawned {
    /// Wait until the program has written every one of `needles`, failing the
    /// test after `within`.
    pub(crate) fn wait_for_output(&self, needles: &[&str], within: Duration) {
        let deadline = Instant::now() + within;
        loop {
            let out = self.collected.lock().unwrap().clone();
            if needles.iter().all(|n| out.contains(n)) {
                return;
            }
            assert!(
                Instant::now() < deadline,
                "the program never wrote all of {needles:?}: {out}"
            );
            thread::sleep(Duration::from_millis(20));
        }
    }
}

/// A program running under `--control`, with its control port already answering.
///
/// Split out of [`stdin_across_reload`] because a test that only asks the control
/// port a question needs the launch and none of the feeding.
pub(crate) struct Launched {
    pub(crate) spawned: Spawned,
    pub(crate) control: u16,
}

impl Launched {
    /// Wait until the program has finished, and return the control port's whole
    /// response to the first request it no longer serves.
    ///
    /// A program that ends prints its value and then leaves the driver loop, and
    /// the control port answers `200` until it has. So this waits for the value,
    /// then repeats `GET /branches` until the status is something else, failing
    /// the test after `within`. Each request has a read timeout: a control port
    /// that never answers fails the test rather than hanging it.
    pub(crate) fn wait_until_finished(&self, within: Duration) -> String {
        use std::io::{Read, Write};

        self.spawned.wait_for_output(&["Got value"], within);
        let control = self.control;
        let deadline = Instant::now() + within;
        loop {
            let mut stream = std::net::TcpStream::connect(("127.0.0.1", control)).expect("connect");
            stream
                .set_read_timeout(Some(within))
                .expect("a read timeout");
            write!(
                stream,
                "GET /branches HTTP/1.1\r\nHost: 127.0.0.1:{control}\r\nConnection: close\r\n\r\n"
            )
            .expect("write the request");
            let mut response = String::new();
            stream
                .read_to_string(&mut response)
                .expect("the control port answers rather than hanging");
            if !response.starts_with("HTTP/1.1 200") {
                return response;
            }
            assert!(
                Instant::now() < deadline,
                "the program never finished: the control port still serves"
            );
            thread::sleep(Duration::from_millis(50));
        }
    }
}

/// Spawn `program` under `--control` on a reserved port and wait for that port to
/// answer.
///
/// The wait is not optional: the program binds its control port during
/// compilation, so a request sent before then is refused rather than served.
pub(crate) fn launch_under_control(program: &str) -> Launched {
    launch_under_control_with(program, &[])
}

/// [`launch_under_control`], passing `extra` to the binary as well.
pub(crate) fn launch_under_control_with(program: &str, extra: &[String]) -> Launched {
    let control = reserve_test_port();
    let mut args = vec![format!("--control={control}")];
    args.extend_from_slice(extra);
    let spawned = launch_with(program, &args);

    let deadline = Instant::now() + Duration::from_secs(10);
    while std::net::TcpStream::connect(("127.0.0.1", control)).is_err() {
        assert!(Instant::now() < deadline, "control port never opened");
        thread::sleep(Duration::from_millis(50));
    }

    Launched { spawned, control }
}

/// Spawn `program` as the `cambra` binary with `args`, from a scratch directory
/// of its own.
pub(crate) fn launch_with(program: &str, args: &[String]) -> Spawned {
    use std::io::{BufRead, BufReader};
    use std::process::Stdio;

    // The process id keeps two test binaries apart, the counter two tests in one.
    static LAUNCHES: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let launch = LAUNCHES.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("cambra-live-{}-{launch}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("scratch dir");
    let v1 = dir.join("v1.cambra");
    std::fs::write(&v1, program).expect("write v1");

    let mut program = RunningProgram {
        child: crate::it::cli::command()
            .args(args)
            .arg(&v1)
            .env("CAMBRA_MORSEL_ROWS", "1")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn cambra"),
        dir,
        stderr: None,
    };
    let stderr = program.child.stderr.take().expect("piped stderr");
    program.stderr = Some(thread::spawn(move || {
        use std::io::Read;
        let mut text = String::new();
        BufReader::new(stderr)
            .read_to_string(&mut text)
            .expect("read stderr");
        text
    }));

    let input = program.child.stdin.take().expect("piped stdin");
    let out = program.child.stdout.take().expect("piped stdout");
    let collected = std::sync::Arc::new(std::sync::Mutex::new(String::new()));
    let sink = collected.clone();
    let reader = thread::spawn(move || {
        for line in BufReader::new(out).lines().map_while(Result::ok) {
            sink.lock().unwrap().push_str(&line);
            sink.lock().unwrap().push('\n');
        }
    });

    Spawned {
        program,
        input: Some(input),
        collected,
        reader: Some(reader),
    }
}

/// A spawned program and its scratch directory, both cleaned up on drop.
///
/// Every assertion between the spawn and the last read can fail, and a program
/// left running holds the control port it bound. A port reservation's lock dies
/// with the process that took it, so the next run's allocator hands that port
/// out again and the bind fails.
pub(crate) struct RunningProgram {
    pub(crate) child: std::process::Child,
    pub(crate) dir: std::path::PathBuf,
    stderr: Option<thread::JoinHandle<String>>,
}

impl RunningProgram {
    /// A dispatched program a test spawned itself, reading its stderr on its own.
    pub(crate) fn from_child(child: std::process::Child, dir: std::path::PathBuf) -> Self {
        Self {
            child,
            dir,
            stderr: None,
        }
    }

    /// Give the program `within` to exit on its own once its input has closed.
    ///
    /// Polled rather than waited on: a program that never exits fails the test
    /// here instead of hanging the run.
    pub(crate) fn wait_for_exit(&mut self, within: Duration) {
        let deadline = Instant::now() + within;
        while Instant::now() < deadline {
            if self.child.try_wait().expect("wait on cambra").is_some() {
                return;
            }
            thread::sleep(Duration::from_millis(20));
        }
        panic!("the program did not exit when its input closed");
    }
}

impl Drop for RunningProgram {
    fn drop(&mut self) {
        // Both calls fail for a program that already exited, which is the
        // ordinary path; reaping it is what has to happen either way.
        let _ = self.child.kill();
        let _ = self.child.wait();
        let _ = std::fs::remove_dir_all(&self.dir);
        if let Some(reader) = self.stderr.take() {
            reader.join().expect("stderr reader");
        }
    }
}

/// Wait for `port` to stop accepting connections.
///
/// Releasing a port is not synchronous with the reload that stopped serving it:
/// dropping the last handle unblocks the dispatcher thread, and the socket closes
/// when that thread notices. The contract is that the port *is* released, not that
/// it is released before `reload` returns.
pub(crate) fn assert_port_released(port: u16) {
    let deadline = Instant::now() + Duration::from_secs(5);
    while std::net::TcpStream::connect(("127.0.0.1", port)).is_ok() {
        assert!(
            Instant::now() < deadline,
            "port {port} is still accepting connections after its last route went",
        );
        thread::sleep(Duration::from_millis(20));
    }
}

/// The programs the cases below drive, other than the two the gallery keeps as
/// files.
///
/// Inline because they are scaffolding rather than demonstrations: each is one
/// base program's variant differing by the single edit its case is about, and a
/// gallery directory holds a program, not a fixture set. `{PORT}` is substituted
/// by [`source`].
pub(crate) mod fixtures {

    use indoc::indoc;

    pub(crate) const BUMP_OVER_SOURCE: &str = indoc! {r#"
        import std::http as http_api
        n := ""
        run std::http::serve(port="{PORT}", method="POST", path="/bump") as http_resps
        http_resps_replies: Feed(http_api::Response)
        reqs = [request.body() for request in http_resps::requests]
        for r in reqs:
            n := n + "a"
            http_resps_replies << http_api::ok_text(n + "\n")
        http_resps::respond(http_resps_replies)
    "#};

    /// `BUMP_OVER_SOURCE` with a different declared init, and nothing else
    /// changed — for the rule that a carried value wins over the init, which is
    /// only ever read on a fresh start.
    pub(crate) const BUMP_OVER_SOURCE_RESEEDED: &str = indoc! {r#"
        import std::http as http_api
        n := "seed"
        run std::http::serve(port="{PORT}", method="POST", path="/bump") as http_resps
        http_resps_replies: Feed(http_api::Response)
        reqs = [request.body() for request in http_resps::requests]
        for r in reqs:
            n := n + "a"
            http_resps_replies << http_api::ok_text(n + "\n")
        http_resps::respond(http_resps_replies)
    "#};

    /// A record-valued accumulator, and the same program with one field at
    /// another type — for the "records included" half of the retype refusal.
    /// Neither program can be written with the field at two types, so the change
    /// only exists between versions.
    pub(crate) const RECORD_ACCUMULATOR: &str = indoc! {r#"
        import std::http as http_api
        n := (a=0, b=1)
        run std::http::serve(port="{PORT}", method="POST", path="/bump") as http_resps
        http_resps_replies: Feed(http_api::Response)
        reqs = [request.body() for request in http_resps::requests]
        for r in reqs:
            n := (a=n.a + 1, b=n.b)
            http_resps_replies << http_api::ok_text("ok\n")
        http_resps::respond(http_resps_replies)
    "#};

    pub(crate) const RECORD_ACCUMULATOR_RETYPED_FIELD: &str = indoc! {r#"
        import std::http as http_api
        n := (a=0, b="x")
        run std::http::serve(port="{PORT}", method="POST", path="/bump") as http_resps
        http_resps_replies: Feed(http_api::Response)
        reqs = [request.body() for request in http_resps::requests]
        for r in reqs:
            n := (a=n.a + 1, b=n.b)
            http_resps_replies << http_api::ok_text("ok\n")
        http_resps::respond(http_resps_replies)
    "#};

    pub(crate) const BUMP_OVER_A_FIXED_LIST: &str = indoc! {r#"
        import std::http as http_api
        n := ""
        run std::http::serve(port="{PORT}", method="POST", path="/bump") as http_resps
        http_resps_replies: Feed(http_api::Response)
        reqs = [request.body() for request in http_resps::requests]
        for x in ["y", "z"]:
            n := n + x
        for r in reqs:
            http_resps_replies << http_api::ok_text(n + "\n")
        http_resps::respond(http_resps_replies)
    "#};

    pub(crate) const BUMP_OVER_A_MARKED_LIST: &str = indoc! {r#"
        import std::http as http_api
        n := ""
        run std::http::serve(port="{PORT}", method="POST", path="/bump") as http_resps
        http_resps_replies: Feed(http_api::Response)
        reqs = [request.body() for request in http_resps::requests]
        for x in ["y", "z"]:
            n := n + x + "!"
        for r in reqs:
            http_resps_replies << http_api::ok_text(n + "\n")
        http_resps::respond(http_resps_replies)
    "#};

    pub(crate) const BUMP_OVER_ANOTHER_FIXED_LIST: &str = indoc! {r#"
        import std::http as http_api
        n := ""
        run std::http::serve(port="{PORT}", method="POST", path="/bump") as http_resps
        http_resps_replies: Feed(http_api::Response)
        reqs = [request.body() for request in http_resps::requests]
        for x in ["p", "q"]:
            n := n + x
        for r in reqs:
            http_resps_replies << http_api::ok_text(n + "\n")
        http_resps::respond(http_resps_replies)
    "#};

    pub(crate) const GUESTBOOK_ADDS_ROUTE: &str = indoc! {r#"
        import std::http as http_api
        entries := ""

        run std::http::serve(port="{PORT}", method="POST", path="/sign") as http_sign_resps
        http_sign_resps_replies: Feed(http_api::Response)
        sign_reqs = [request.body() for request in http_sign_resps::requests]
        run std::http::serve(port="{PORT}", method="GET", path="/peek") as http_peek_resps
        http_peek_resps_replies: Feed(http_api::Response)
        peek_reqs = [request.body() for request in http_peek_resps::requests]
        run std::http::serve(port="{PORT}", method="GET", path="/added") as http_added_resps
        http_added_resps_replies: Feed(http_api::Response)
        added_reqs = [request.body() for request in http_added_resps::requests]

        for entry in sign_reqs:
            entries := entries + entry + "\n"
            http_sign_resps_replies << http_api::ok_text(entries)

        for req in peek_reqs:
            http_peek_resps_replies << http_api::ok_text("peek\n")

        for req in added_reqs:
            http_added_resps_replies << http_api::ok_text("added\n")
        http_sign_resps::respond(http_sign_resps_replies)
        http_peek_resps::respond(http_peek_resps_replies)
        http_added_resps::respond(http_added_resps_replies)
    "#};

    pub(crate) const GUESTBOOK_DROPS_ROUTE: &str = indoc! {r#"
        import std::http as http_api
        entries := ""

        run std::http::serve(port="{PORT}", method="POST", path="/sign") as http_sign_resps
        http_sign_resps_replies: Feed(http_api::Response)
        sign_reqs = [request.body() for request in http_sign_resps::requests]

        for entry in sign_reqs:
            entries := entries + entry + "\n"
            http_sign_resps_replies << http_api::ok_text(entries)
        http_sign_resps::respond(http_sign_resps_replies)
    "#};

    pub(crate) const GUESTBOOK_DROPS_STATE: &str = indoc! {r#"
        import std::http as http_api
        run std::http::serve(port="{PORT}", method="POST", path="/sign") as http_sign_resps
        http_sign_resps_replies: Feed(http_api::Response)
        sign_reqs = [request.body() for request in http_sign_resps::requests]
        run std::http::serve(port="{PORT}", method="GET", path="/peek") as http_peek_resps
        http_peek_resps_replies: Feed(http_api::Response)
        peek_reqs = [request.body() for request in http_peek_resps::requests]

        for entry in sign_reqs:
            http_sign_resps_replies << http_api::ok_text(entry + "\n")

        for req in peek_reqs:
            http_peek_resps_replies << http_api::ok_text("peek\n")
        http_sign_resps::respond(http_sign_resps_replies)
        http_peek_resps::respond(http_peek_resps_replies)
    "#};

    pub(crate) const GUESTBOOK_RETYPES_STATE: &str = indoc! {r#"
        import std::http as http_api
        entries := 0

        run std::http::serve(port="{PORT}", method="POST", path="/sign") as http_sign_resps
        http_sign_resps_replies: Feed(http_api::Response)
        sign_reqs = [request.body() for request in http_sign_resps::requests]
        run std::http::serve(port="{PORT}", method="GET", path="/peek") as http_peek_resps
        http_peek_resps_replies: Feed(http_api::Response)
        peek_reqs = [request.body() for request in http_peek_resps::requests]

        for entry in sign_reqs:
            entries := entries + 1
            http_sign_resps_replies << http_api::ok_text("signed\n")

        for req in peek_reqs:
            http_peek_resps_replies << http_api::ok_text("peek\n")
        http_sign_resps::respond(http_sign_resps_replies)
        http_peek_resps::respond(http_peek_resps_replies)
    "#};

    pub(crate) const GUESTBOOK_RETYPES_STATE_ADDS_ROUTE: &str = indoc! {r#"
        import std::http as http_api
        entries := 0

        run std::http::serve(port="{PORT}", method="POST", path="/sign") as http_sign_resps
        http_sign_resps_replies: Feed(http_api::Response)
        sign_reqs = [request.body() for request in http_sign_resps::requests]
        run std::http::serve(port="{PORT}", method="GET", path="/peek") as http_peek_resps
        http_peek_resps_replies: Feed(http_api::Response)
        peek_reqs = [request.body() for request in http_peek_resps::requests]
        run std::http::serve(port="{PORT}", method="GET", path="/added") as http_added_resps
        http_added_resps_replies: Feed(http_api::Response)
        added_reqs = [request.body() for request in http_added_resps::requests]

        for entry in sign_reqs:
            entries := entries + 1
            http_sign_resps_replies << http_api::ok_text("signed\n")

        for req in peek_reqs:
            http_peek_resps_replies << http_api::ok_text("peek\n")

        for req in added_reqs:
            http_added_resps_replies << http_api::ok_text("added\n")
        http_sign_resps::respond(http_sign_resps_replies)
        http_peek_resps::respond(http_peek_resps_replies)
        http_added_resps::respond(http_added_resps_replies)
    "#};

    pub(crate) const GUESTBOOK_STATELESS_EDIT: &str = indoc! {r#"
        import std::http as http_api
        entries := ""

        run std::http::serve(port="{PORT}", method="POST", path="/sign") as http_sign_resps
        http_sign_resps_replies: Feed(http_api::Response)
        sign_reqs = [request.body() for request in http_sign_resps::requests]
        run std::http::serve(port="{PORT}", method="GET", path="/peek") as http_peek_resps
        http_peek_resps_replies: Feed(http_api::Response)
        peek_reqs = [request.body() for request in http_peek_resps::requests]

        for entry in sign_reqs:
            entries := entries + entry + "\n"
            http_sign_resps_replies << http_api::ok_text(entries)

        for req in peek_reqs:
            http_peek_resps_replies << http_api::ok_text("peek edited\n")
        http_sign_resps::respond(http_sign_resps_replies)
        http_peek_resps::respond(http_peek_resps_replies)
    "#};

    pub(crate) const LATEST_WRITE: &str = indoc! {r#"
        import std::http as http_api
        run std::http::serve(port="{PORT}", method="POST", path="/set") as http_set_resps
        http_set_resps_replies: Feed(http_api::Response)
        set_reqs = [request.body() for request in http_set_resps::requests]
        run std::http::serve(port="{PORT}", method="GET", path="/get") as http_get_resps
        http_get_resps_replies: Feed(http_api::Response)
        get_reqs = [request.body() for request in http_get_resps::requests]

        latest: Cell(String) := "(none)"

        for msg in set_reqs:
            with begin():
                latest := msg
            http_set_resps_replies << http_api::ok_text("ok\n")

        for req in get_reqs:
            with begin():
                http_get_resps_replies << http_api::ok_text(latest)
        http_set_resps::respond(http_set_resps_replies)
        http_get_resps::respond(http_get_resps_replies)
    "#};

    /// [`LATEST_WRITE`] with `latest` retired and a new variable seeded from the
    /// value it held. The one program shape the `@LoadFrom` cases vary.
    pub(crate) const LATEST_WRITE_MIGRATED: &str = indoc! {r#"
        import std::http as http_api
        run std::http::serve(port="{PORT}", method="POST", path="/set") as http_set_resps
        http_set_resps_replies: Feed(http_api::Response)
        set_reqs = [request.body() for request in http_set_resps::requests]
        run std::http::serve(port="{PORT}", method="GET", path="/get") as http_get_resps
        http_get_resps_replies: Feed(http_api::Response)
        get_reqs = [request.body() for request in http_get_resps::requests]

        @LoadFrom(latest)
        held: String

        marked: Cell(String) := held + "!"

        for msg in set_reqs:
            with begin():
                marked := msg + "!"
            http_set_resps_replies << http_api::ok_text("ok\n")

        for req in get_reqs:
            with begin():
                http_get_resps_replies << http_api::ok_text(marked)
        http_set_resps::respond(http_set_resps_replies)
        http_get_resps::respond(http_get_resps_replies)
    "#};

    /// [`LATEST_WRITE_MIGRATED`] keeping `latest` as well — the declared-and-loaded
    /// case, where a version seeds a new variable from one it goes on holding.
    pub(crate) const LATEST_WRITE_MIGRATED_BESIDE: &str = indoc! {r#"
        import std::http as http_api
        run std::http::serve(port="{PORT}", method="POST", path="/set") as http_set_resps
        http_set_resps_replies: Feed(http_api::Response)
        set_reqs = [request.body() for request in http_set_resps::requests]
        run std::http::serve(port="{PORT}", method="GET", path="/get") as http_get_resps
        http_get_resps_replies: Feed(http_api::Response)
        get_reqs = [request.body() for request in http_get_resps::requests]

        latest: Cell(String) := "(none)"
        @LoadFrom(latest)
        held: String

        marked: Cell(String) := held + "!"

        for msg in set_reqs:
            with begin():
                latest := msg
            http_set_resps_replies << http_api::ok_text("ok\n")

        for req in get_reqs:
            with begin():
                http_get_resps_replies << http_api::ok_text(latest + "/" + marked)
        http_set_resps::respond(http_set_resps_replies)
        http_get_resps::respond(http_get_resps_replies)
    "#};

    /// [`LATEST_WRITE_MIGRATED`] loading a name no version ever declared.
    pub(crate) const LATEST_WRITE_LOADS_A_STRANGER: &str = indoc! {r#"
        import std::http as http_api
        run std::http::serve(port="{PORT}", method="POST", path="/set") as http_set_resps
        http_set_resps_replies: Feed(http_api::Response)
        set_reqs = [request.body() for request in http_set_resps::requests]
        run std::http::serve(port="{PORT}", method="GET", path="/get") as http_get_resps
        http_get_resps_replies: Feed(http_api::Response)
        get_reqs = [request.body() for request in http_get_resps::requests]

        @LoadFrom(nonesuch)
        held: String

        marked: Cell(String) := held + "!"

        for msg in set_reqs:
            with begin():
                marked := msg + "!"
            http_set_resps_replies << http_api::ok_text("ok\n")

        for req in get_reqs:
            with begin():
                http_get_resps_replies << http_api::ok_text(marked)
        http_set_resps::respond(http_set_resps_replies)
        http_get_resps::respond(http_get_resps_replies)
    "#};

    /// [`LATEST_WRITE_MIGRATED`] reading the loaded value as an `Int`, which is
    /// not what `latest` holds.
    pub(crate) const LATEST_WRITE_MIGRATED_RETYPED: &str = indoc! {r#"
        import std::http as http_api
        run std::http::serve(port="{PORT}", method="POST", path="/set") as http_set_resps
        http_set_resps_replies: Feed(http_api::Response)
        set_reqs = [request.body() for request in http_set_resps::requests]
        run std::http::serve(port="{PORT}", method="GET", path="/get") as http_get_resps
        http_get_resps_replies: Feed(http_api::Response)
        get_reqs = [request.body() for request in http_get_resps::requests]

        @LoadFrom(latest)
        held: Int

        marked: Cell(Int) := held + 1

        for msg in set_reqs:
            with begin():
                marked := marked + 1
            http_set_resps_replies << http_api::ok_text("ok\n")

        for req in get_reqs:
            with begin():
                http_get_resps_replies << http_api::ok_text("ok\n")
        http_set_resps::respond(http_set_resps_replies)
        http_get_resps::respond(http_get_resps_replies)
    "#};

    pub(crate) const LATEST_WRITE_WRITER_EDIT: &str = indoc! {r#"
        import std::http as http_api
        run std::http::serve(port="{PORT}", method="POST", path="/set") as http_set_resps
        http_set_resps_replies: Feed(http_api::Response)
        set_reqs = [request.body() for request in http_set_resps::requests]
        run std::http::serve(port="{PORT}", method="GET", path="/get") as http_get_resps
        http_get_resps_replies: Feed(http_api::Response)
        get_reqs = [request.body() for request in http_get_resps::requests]

        latest: Cell(String) := "(none)"

        for msg in set_reqs:
            with begin():
                latest := msg + "!"
            http_set_resps_replies << http_api::ok_text("ok\n")

        for req in get_reqs:
            with begin():
                http_get_resps_replies << http_api::ok_text(latest)
        http_set_resps::respond(http_set_resps_replies)
        http_get_resps::respond(http_get_resps_replies)
    "#};

    pub(crate) const ONE_STATEFUL_LOOP: &str = indoc! {r#"
        import std::http as http_api
        n := ""
        run std::http::serve(port="{PORT}", method="POST", path="/p") as http_pr
        http_pr_replies: Feed(http_api::Response)
        p = [request.body() for request in http_pr::requests]
        run std::http::serve(port="{PORT}", method="POST", path="/q") as http_qr
        http_qr_replies: Feed(http_api::Response)
        q = [request.body() for request in http_qr::requests]
        for x in p:
            n := n + "a"
            http_pr_replies << http_api::ok_text(n + "\n")
        for y in q:
            http_qr_replies << http_api::ok_text("q\n")
        http_pr::respond(http_pr_replies)
        http_qr::respond(http_qr_replies)
    "#};

    pub(crate) const ONE_STATEFUL_LOOP_BOTH: &str = indoc! {r#"
        import std::http as http_api
        n := ""
        m := ""
        run std::http::serve(port="{PORT}", method="POST", path="/p") as http_pr
        http_pr_replies: Feed(http_api::Response)
        p = [request.body() for request in http_pr::requests]
        run std::http::serve(port="{PORT}", method="POST", path="/q") as http_qr
        http_qr_replies: Feed(http_api::Response)
        q = [request.body() for request in http_qr::requests]
        for x in p:
            n := n + "a"
            http_pr_replies << http_api::ok_text(n + "\n")
        for y in q:
            m := m + "b"
            http_qr_replies << http_api::ok_text(m + "\n")
        http_pr::respond(http_pr_replies)
        http_qr::respond(http_qr_replies)
    "#};

    pub(crate) const ONE_STATEFUL_LOOP_MOVED: &str = indoc! {r#"
        import std::http as http_api
        n := ""
        run std::http::serve(port="{PORT}", method="POST", path="/p") as http_pr
        http_pr_replies: Feed(http_api::Response)
        p = [request.body() for request in http_pr::requests]
        run std::http::serve(port="{PORT}", method="POST", path="/q") as http_qr
        http_qr_replies: Feed(http_api::Response)
        q = [request.body() for request in http_qr::requests]
        for x in p:
            http_pr_replies << http_api::ok_text("p\n")
        for y in q:
            n := n + "a"
            http_qr_replies << http_api::ok_text(n + "\n")
        http_pr::respond(http_pr_replies)
        http_qr::respond(http_qr_replies)
    "#};

    pub(crate) const RUNNING_LOG: &str = indoc! {r#"
        import std::http as http_api
        run std::http::serve(port="{PORT}", method="POST", path="/set") as http_set_resps
        http_set_resps_replies: Feed(http_api::Response)
        set_reqs = [request.body() for request in http_set_resps::requests]
        run std::http::serve(port="{PORT}", method="GET", path="/get") as http_get_resps
        http_get_resps_replies: Feed(http_api::Response)
        get_reqs = [request.body() for request in http_get_resps::requests]

        log: Cell(String) := ""

        for msg in set_reqs:
            with begin():
                log := log + msg
            http_set_resps_replies << http_api::ok_text("ok\n")

        for req in get_reqs:
            with begin():
                http_get_resps_replies << http_api::ok_text(log)
        http_set_resps::respond(http_set_resps_replies)
        http_get_resps::respond(http_get_resps_replies)
    "#};

    pub(crate) const RUNNING_LOG_WRITER_EDIT: &str = indoc! {r#"
        import std::http as http_api
        run std::http::serve(port="{PORT}", method="POST", path="/set") as http_set_resps
        http_set_resps_replies: Feed(http_api::Response)
        set_reqs = [request.body() for request in http_set_resps::requests]
        run std::http::serve(port="{PORT}", method="GET", path="/get") as http_get_resps
        http_get_resps_replies: Feed(http_api::Response)
        get_reqs = [request.body() for request in http_get_resps::requests]

        log: Cell(String) := ""

        for msg in set_reqs:
            with begin():
                log := log + "-" + msg
            http_set_resps_replies << http_api::ok_text("ok\n")

        for req in get_reqs:
            with begin():
                http_get_resps_replies << http_api::ok_text(log)
        http_set_resps::respond(http_set_resps_replies)
        http_get_resps::respond(http_get_resps_replies)
    "#};

    pub(crate) const TWO_ACCUMULATORS: &str = indoc! {r#"
        import std::http as http_api
        left := ""
        right := ""

        run std::http::serve(port="{PORT}", method="POST", path="/bump") as http_resps
        http_resps_replies: Feed(http_api::Response)
        reqs = [request.body() for request in http_resps::requests]

        for x in reqs:
            left := left + "a"
            right := right + "B"
            http_resps_replies << http_api::ok_text(left + "|" + right + "\n")
        http_resps::respond(http_resps_replies)
    "#};

    pub(crate) const TWO_ACCUMULATORS_ADDED: &str = indoc! {r#"
        import std::http as http_api
        left := ""
        right := ""
        extra := ""

        run std::http::serve(port="{PORT}", method="POST", path="/bump") as http_resps
        http_resps_replies: Feed(http_api::Response)
        reqs = [request.body() for request in http_resps::requests]

        for x in reqs:
            left := left + "a"
            right := right + "B"
            extra := extra + "c"
            http_resps_replies << http_api::ok_text(left + "|" + right + "|" + extra + "\n")
        http_resps::respond(http_resps_replies)
    "#};

    pub(crate) const TWO_ACCUMULATORS_REORDERED: &str = indoc! {r#"
        import std::http as http_api
        right := ""
        left := ""

        run std::http::serve(port="{PORT}", method="POST", path="/bump") as http_resps
        http_resps_replies: Feed(http_api::Response)
        reqs = [request.body() for request in http_resps::requests]

        for x in reqs:
            right := right + "B"
            left := left + "a"
            http_resps_replies << http_api::ok_text(left + "|" + right + "\n")
        http_resps::respond(http_resps_replies)
    "#};

    pub(crate) const TWO_LOOPS: &str = indoc! {r#"
        import std::http as http_api
        a := ""
        b := ""

        run std::http::serve(port="{PORT}", method="POST", path="/a") as http_a_resps
        http_a_resps_replies: Feed(http_api::Response)
        a_reqs = [request.body() for request in http_a_resps::requests]
        run std::http::serve(port="{PORT}", method="POST", path="/b") as http_b_resps
        http_b_resps_replies: Feed(http_api::Response)
        b_reqs = [request.body() for request in http_b_resps::requests]

        for x in a_reqs:
            a := a + x + "\n"
            http_a_resps_replies << http_api::ok_text(a)

        for y in b_reqs:
            b := b + y + "\n"
            http_b_resps_replies << http_api::ok_text(b)
        http_a_resps::respond(http_a_resps_replies)
        http_b_resps::respond(http_b_resps_replies)
    "#};

    pub(crate) const TWO_LOOPS_ONE_EDITED: &str = indoc! {r#"
        import std::http as http_api
        a := ""
        b := ""

        run std::http::serve(port="{PORT}", method="POST", path="/a") as http_a_resps
        http_a_resps_replies: Feed(http_api::Response)
        a_reqs = [request.body() for request in http_a_resps::requests]
        run std::http::serve(port="{PORT}", method="POST", path="/b") as http_b_resps
        http_b_resps_replies: Feed(http_api::Response)
        b_reqs = [request.body() for request in http_b_resps::requests]

        for x in a_reqs:
            a := a + x + "\n"
            http_a_resps_replies << http_api::ok_text(a)

        for y in b_reqs:
            b := b + "* " + y + "\n"
            http_b_resps_replies << http_api::ok_text(b)
        http_a_resps::respond(http_a_resps_replies)
        http_b_resps::respond(http_b_resps_replies)
    "#};

    /// `TWO_LOOPS` with each loop reading the other's route, so both
    /// variables keep their values and continue on the source they moved to.
    pub(crate) const TWO_LOOPS_SWAPPED: &str = indoc! {r#"
        import std::http as http_api
        a := ""
        b := ""

        run std::http::serve(port="{PORT}", method="POST", path="/a") as http_a_resps
        http_a_resps_replies: Feed(http_api::Response)
        a_reqs = [request.body() for request in http_a_resps::requests]
        run std::http::serve(port="{PORT}", method="POST", path="/b") as http_b_resps
        http_b_resps_replies: Feed(http_api::Response)
        b_reqs = [request.body() for request in http_b_resps::requests]

        for y in b_reqs:
            a := a + y + "\n"
            http_b_resps_replies << http_api::ok_text(a)

        for x in a_reqs:
            b := b + x + "\n"
            http_a_resps_replies << http_api::ok_text(b)
        http_a_resps::respond(http_a_resps_replies)
        http_b_resps::respond(http_b_resps_replies)
    "#};

    pub(crate) const ONE_TRANSACTIONAL_LOOP: &str = indoc! {r#"
        import std::http as http_api
        run std::http::serve(port="{PORT}", method="POST", path="/a") as http_ok_a
        http_ok_a_replies: Feed(http_api::Response)
        set_a = [request.body() for request in http_ok_a::requests]
        run std::http::serve(port="{PORT}", method="POST", path="/b") as http_ok_b
        http_ok_b_replies: Feed(http_api::Response)
        set_b = [request.body() for request in http_ok_b::requests]
        run std::http::serve(port="{PORT}", method="GET", path="/ga") as http_out_a
        http_out_a_replies: Feed(http_api::Response)
        get_a = [request.body() for request in http_out_a::requests]

        x: Cell(String) := ""

        for m in set_a:
            with begin():
                x := x + m
            http_ok_a_replies << http_api::ok_text("ok\n")

        for r in get_a:
            with begin():
                http_out_a_replies << http_api::ok_text(x)

        for m in set_b:
            http_ok_b_replies << http_api::ok_text("b\n")
        http_ok_a::respond(http_ok_a_replies)
        http_ok_b::respond(http_ok_b_replies)
        http_out_a::respond(http_out_a_replies)
    "#};

    pub(crate) const ONE_TRANSACTIONAL_LOOP_BOTH: &str = indoc! {r#"
        import std::http as http_api
        run std::http::serve(port="{PORT}", method="POST", path="/a") as http_ok_a
        http_ok_a_replies: Feed(http_api::Response)
        set_a = [request.body() for request in http_ok_a::requests]
        run std::http::serve(port="{PORT}", method="POST", path="/b") as http_ok_b
        http_ok_b_replies: Feed(http_api::Response)
        set_b = [request.body() for request in http_ok_b::requests]
        run std::http::serve(port="{PORT}", method="GET", path="/ga") as http_out_a
        http_out_a_replies: Feed(http_api::Response)
        get_a = [request.body() for request in http_out_a::requests]
        run std::http::serve(port="{PORT}", method="GET", path="/gb") as http_out_b
        http_out_b_replies: Feed(http_api::Response)
        get_b = [request.body() for request in http_out_b::requests]

        x: Cell(String) := ""
        y: Cell(String) := ""

        for m in set_a:
            with begin():
                x := x + m
            http_ok_a_replies << http_api::ok_text("ok\n")

        for r in get_a:
            with begin():
                http_out_a_replies << http_api::ok_text(x)

        for m in set_b:
            with begin():
                y := y + m
            http_ok_b_replies << http_api::ok_text("ok\n")

        for r in get_b:
            with begin():
                http_out_b_replies << http_api::ok_text(y)
        http_ok_a::respond(http_ok_a_replies)
        http_ok_b::respond(http_ok_b_replies)
        http_out_a::respond(http_out_a_replies)
        http_out_b::respond(http_out_b_replies)
    "#};

    pub(crate) const TWO_TRANSACTIONS: &str = indoc! {r#"
        import std::http as http_api
        run std::http::serve(port="{PORT}", method="POST", path="/a") as http_ok_a
        http_ok_a_replies: Feed(http_api::Response)
        set_a = [request.body() for request in http_ok_a::requests]
        run std::http::serve(port="{PORT}", method="POST", path="/b") as http_ok_b
        http_ok_b_replies: Feed(http_api::Response)
        set_b = [request.body() for request in http_ok_b::requests]
        run std::http::serve(port="{PORT}", method="GET", path="/ga") as http_out_a
        http_out_a_replies: Feed(http_api::Response)
        get_a = [request.body() for request in http_out_a::requests]
        run std::http::serve(port="{PORT}", method="GET", path="/gb") as http_out_b
        http_out_b_replies: Feed(http_api::Response)
        get_b = [request.body() for request in http_out_b::requests]

        x: Cell(String) := ""
        y: Cell(String) := ""

        for m in set_a:
            with begin():
                x := x + m
            http_ok_a_replies << http_api::ok_text("ok\n")

        for r in get_a:
            with begin():
                http_out_a_replies << http_api::ok_text(x)

        for m in set_b:
            with begin():
                y := y + m
            http_ok_b_replies << http_api::ok_text("ok\n")

        for r in get_b:
            with begin():
                http_out_b_replies << http_api::ok_text(y)
        http_ok_a::respond(http_ok_a_replies)
        http_ok_b::respond(http_ok_b_replies)
        http_out_a::respond(http_out_a_replies)
        http_out_b::respond(http_out_b_replies)
    "#};

    pub(crate) const TWO_TRANSACTIONS_SWAPPED: &str = indoc! {r#"
        import std::http as http_api
        run std::http::serve(port="{PORT}", method="POST", path="/a") as http_ok_a
        http_ok_a_replies: Feed(http_api::Response)
        set_a = [request.body() for request in http_ok_a::requests]
        run std::http::serve(port="{PORT}", method="POST", path="/b") as http_ok_b
        http_ok_b_replies: Feed(http_api::Response)
        set_b = [request.body() for request in http_ok_b::requests]
        run std::http::serve(port="{PORT}", method="GET", path="/ga") as http_out_a
        http_out_a_replies: Feed(http_api::Response)
        get_a = [request.body() for request in http_out_a::requests]
        run std::http::serve(port="{PORT}", method="GET", path="/gb") as http_out_b
        http_out_b_replies: Feed(http_api::Response)
        get_b = [request.body() for request in http_out_b::requests]

        x: Cell(String) := ""
        y: Cell(String) := ""

        for m in set_b:
            with begin():
                x := x + m
            http_ok_b_replies << http_api::ok_text("ok\n")

        for r in get_a:
            with begin():
                http_out_a_replies << http_api::ok_text(x)

        for m in set_a:
            with begin():
                y := y + m
            http_ok_a_replies << http_api::ok_text("ok\n")

        for r in get_b:
            with begin():
                http_out_b_replies << http_api::ok_text(y)
        http_ok_a::respond(http_ok_a_replies)
        http_ok_b::respond(http_ok_b_replies)
        http_out_a::respond(http_out_a_replies)
        http_out_b::respond(http_out_b_replies)
    "#};

    pub(crate) const TWO_TRANSACTIONS_ONE_WRITER_EDITED: &str = indoc! {r#"
        import std::http as http_api
        run std::http::serve(port="{PORT}", method="POST", path="/a") as http_ok_a
        http_ok_a_replies: Feed(http_api::Response)
        set_a = [request.body() for request in http_ok_a::requests]
        run std::http::serve(port="{PORT}", method="POST", path="/b") as http_ok_b
        http_ok_b_replies: Feed(http_api::Response)
        set_b = [request.body() for request in http_ok_b::requests]
        run std::http::serve(port="{PORT}", method="GET", path="/ga") as http_out_a
        http_out_a_replies: Feed(http_api::Response)
        get_a = [request.body() for request in http_out_a::requests]
        run std::http::serve(port="{PORT}", method="GET", path="/gb") as http_out_b
        http_out_b_replies: Feed(http_api::Response)
        get_b = [request.body() for request in http_out_b::requests]

        x: Cell(String) := ""
        y: Cell(String) := ""

        for m in set_a:
            with begin():
                x := x + "-" + m
            http_ok_a_replies << http_api::ok_text("ok\n")

        for r in get_a:
            with begin():
                http_out_a_replies << http_api::ok_text(x)

        for m in set_b:
            with begin():
                y := y + m
            http_ok_b_replies << http_api::ok_text("ok\n")

        for r in get_b:
            with begin():
                http_out_b_replies << http_api::ok_text(y)
        http_ok_a::respond(http_ok_a_replies)
        http_ok_b::respond(http_ok_b_replies)
        http_out_a::respond(http_out_a_replies)
        http_out_b::respond(http_out_b_replies)
    "#};

    /// A loop folding a view over its own request source: `seen` is a
    /// comprehension over `bump_reqs`, so its elements are gone once answered.
    /// The base for the two cases about a loop that cannot read its collection
    /// from the start.
    pub(crate) const VIEW_FOLD: &str = indoc! {r#"
        import std::http as http_api
        run std::http::serve(port="{PORT}", method="POST", path="/bump") as http_bump_resps
        http_bump_resps_replies: Feed(http_api::Response)
        bump_reqs = [request.body() for request in http_bump_resps::requests]
        seen = [r + "!" for r in bump_reqs]
        n := ""
        for x in seen:
            n := n + x
            http_bump_resps_replies << http_api::ok_text(n)
        http_bump_resps::respond(http_bump_resps_replies)
    "#};

    /// [`VIEW_FOLD`] with `n` moved to a loop of its own and the `seen` loop
    /// carrying a new variable instead. The `seen` loop then carries nothing, so
    /// it would read `seen` from the beginning — which is the refusal.
    pub(crate) const VIEW_FOLD_REVARIABLED: &str = indoc! {r#"
        import std::http as http_api
        run std::http::serve(port="{PORT}", method="POST", path="/bump") as http_bump_resps
        http_bump_resps_replies: Feed(http_api::Response)
        bump_reqs = [request.body() for request in http_bump_resps::requests]
        run std::http::serve(port="{PORT}", method="POST", path="/tick") as http_tick_resps
        http_tick_resps_replies: Feed(http_api::Response)
        tick_reqs = [request.body() for request in http_tick_resps::requests]
        seen = [r + "!" for r in bump_reqs]
        m := ""
        for x in seen:
            m := m + x
            http_bump_resps_replies << http_api::ok_text(m)
        n := ""
        for z in tick_reqs:
            n := n + z
            http_tick_resps_replies << http_api::ok_text(n)
        http_bump_resps::respond(http_bump_resps_replies)
        http_tick_resps::respond(http_tick_resps_replies)
    "#};

    /// [`VIEW_FOLD`] plus a loop over a second route. The added loop reads a
    /// source rather than a collection, so it starts where that source is.
    pub(crate) const VIEW_FOLD_SECOND_ROUTE: &str = indoc! {r#"
        import std::http as http_api
        run std::http::serve(port="{PORT}", method="POST", path="/bump") as http_bump_resps
        http_bump_resps_replies: Feed(http_api::Response)
        bump_reqs = [request.body() for request in http_bump_resps::requests]
        run std::http::serve(port="{PORT}", method="POST", path="/tick") as http_tick_resps
        http_tick_resps_replies: Feed(http_api::Response)
        tick_reqs = [request.body() for request in http_tick_resps::requests]
        seen = [r + "!" for r in bump_reqs]
        n := ""
        for x in seen:
            n := n + x
            http_bump_resps_replies << http_api::ok_text(n)
        t := ""
        for z in tick_reqs:
            t := t + z
            http_tick_resps_replies << http_api::ok_text(t)
        http_bump_resps::respond(http_bump_resps_replies)
        http_tick_resps::respond(http_tick_resps_replies)
    "#};
}

/// [`LiveProgram`]'s calls that take a version, for a version that is one
/// file.
///
/// Every case writes a version as one program text. These build its one-file
/// [`LoadedProgram`], so a case passes the text as it reads.
pub(crate) trait OneFile: Sized {
    fn start_text(
        ctx: &mut GlobalContext,
        text: &str,
        main_consumer: MainConsumerFactory<'_>,
    ) -> Result<Self, Vec<CompileError>>;

    fn reload_text(
        &mut self,
        ctx: &mut GlobalContext,
        branch: &str,
        text: &str,
        main_consumer: MainConsumerFactory<'_>,
    ) -> Result<ReloadReport, BranchError>;

    fn diff_text(
        &self,
        ctx: &GlobalContext,
        branch: &str,
        text: &str,
        phase: Phase,
    ) -> Result<DiffReport, BranchError>;

    fn create_branch_text(
        &mut self,
        ctx: &mut GlobalContext,
        name: &str,
        parent: &str,
        text: &str,
        main_consumer: MainConsumerFactory<'_>,
    ) -> Result<Created, BranchError>;
}

impl OneFile for LiveProgram {
    fn start_text(
        ctx: &mut GlobalContext,
        text: &str,
        main_consumer: MainConsumerFactory<'_>,
    ) -> Result<Self, Vec<CompileError>> {
        LiveProgram::start(ctx, &LoadedProgram::test(text), main_consumer)
    }

    fn reload_text(
        &mut self,
        ctx: &mut GlobalContext,
        branch: &str,
        text: &str,
        main_consumer: MainConsumerFactory<'_>,
    ) -> Result<ReloadReport, BranchError> {
        self.reload(ctx, branch, &LoadedProgram::test(text), main_consumer)
    }

    fn diff_text(
        &self,
        ctx: &GlobalContext,
        branch: &str,
        text: &str,
        phase: Phase,
    ) -> Result<DiffReport, BranchError> {
        self.diff_against(ctx, branch, &LoadedProgram::test(text), phase)
    }

    fn create_branch_text(
        &mut self,
        ctx: &mut GlobalContext,
        name: &str,
        parent: &str,
        text: &str,
        main_consumer: MainConsumerFactory<'_>,
    ) -> Result<Created, BranchError> {
        self.create_branch(ctx, name, parent, &LoadedProgram::test(text), main_consumer)
    }
}

pub(crate) fn source(name: &str, port: u16) -> String {
    let text = match name {
        "guestbook" => include_str!("../../programs/hot_reload/program.cambra"),
        "bump-over-source" => fixtures::BUMP_OVER_SOURCE,
        "bump-over-source-reseeded" => fixtures::BUMP_OVER_SOURCE_RESEEDED,
        "record-accumulator" => fixtures::RECORD_ACCUMULATOR,
        "record-accumulator-retyped-field" => fixtures::RECORD_ACCUMULATOR_RETYPED_FIELD,
        "bump-over-a-fixed-list" => fixtures::BUMP_OVER_A_FIXED_LIST,
        "bump-over-a-marked-list" => fixtures::BUMP_OVER_A_MARKED_LIST,
        "bump-over-another-fixed-list" => fixtures::BUMP_OVER_ANOTHER_FIXED_LIST,
        "guestbook-adds-route" => fixtures::GUESTBOOK_ADDS_ROUTE,
        "guestbook-drops-route" => fixtures::GUESTBOOK_DROPS_ROUTE,
        "guestbook-drops-state" => fixtures::GUESTBOOK_DROPS_STATE,
        "guestbook-retypes-state" => fixtures::GUESTBOOK_RETYPES_STATE,
        "guestbook-retypes-state-adds-route" => fixtures::GUESTBOOK_RETYPES_STATE_ADDS_ROUTE,
        "guestbook-stateful-edit" => include_str!("../../programs/hot_reload/reloaded.cambra"),
        "guestbook-stateless-edit" => fixtures::GUESTBOOK_STATELESS_EDIT,
        "latest-write" => fixtures::LATEST_WRITE,
        "latest-write-writer-edit" => fixtures::LATEST_WRITE_WRITER_EDIT,
        "latest-write-migrated" => fixtures::LATEST_WRITE_MIGRATED,
        "latest-write-migrated-beside" => fixtures::LATEST_WRITE_MIGRATED_BESIDE,
        "latest-write-migrated-retyped" => fixtures::LATEST_WRITE_MIGRATED_RETYPED,
        "latest-write-loads-a-stranger" => fixtures::LATEST_WRITE_LOADS_A_STRANGER,
        "one-stateful-loop" => fixtures::ONE_STATEFUL_LOOP,
        "one-stateful-loop-both" => fixtures::ONE_STATEFUL_LOOP_BOTH,
        "one-stateful-loop-moved" => fixtures::ONE_STATEFUL_LOOP_MOVED,
        "running-log" => fixtures::RUNNING_LOG,
        "running-log-writer-edit" => fixtures::RUNNING_LOG_WRITER_EDIT,
        "two-accumulators" => fixtures::TWO_ACCUMULATORS,
        "two-accumulators-added" => fixtures::TWO_ACCUMULATORS_ADDED,
        "two-accumulators-reordered" => fixtures::TWO_ACCUMULATORS_REORDERED,
        "two-loops" => fixtures::TWO_LOOPS,
        "two-loops-swapped" => fixtures::TWO_LOOPS_SWAPPED,
        "two-loops-one-edited" => fixtures::TWO_LOOPS_ONE_EDITED,
        "one-transactional-loop" => fixtures::ONE_TRANSACTIONAL_LOOP,
        "one-transactional-loop-both" => fixtures::ONE_TRANSACTIONAL_LOOP_BOTH,
        "two-transactions" => fixtures::TWO_TRANSACTIONS,
        "two-transactions-one-writer-edited" => fixtures::TWO_TRANSACTIONS_ONE_WRITER_EDITED,
        "two-transactions-swapped" => fixtures::TWO_TRANSACTIONS_SWAPPED,
        "view-fold" => fixtures::VIEW_FOLD,
        "view-fold-revariabled" => fixtures::VIEW_FOLD_REVARIABLED,
        "view-fold-second-route" => fixtures::VIEW_FOLD_SECOND_ROUTE,
        other => panic!("no such program: {other}"),
    };
    text.replace("{PORT}", &port.to_string())
}

/// Run `v1` over a live `source1()` of integers holding `before`, reload it to `v2`, then
/// deliver `after`, complete the source, and answer the program's integer value.
///
/// `before` sits at positions `0..`, and `after` at the positions following it. The source
/// calls `before` complete and stays live across the reload, so what the replacement is
/// offered is what the retired version's readers left unreleased.
pub(crate) fn int_value_across_a_reload_over_a_live_source(
    v1: &str,
    v2: &str,
    before: &[i64],
    after: &[i64],
) -> cambra::int::Int {
    use cambra::{
        ccl::load::LoadedProgram,
        ccl::{Type, context::GlobalContext},
        interpreter::{BaseType, ColumnValue, Extent, Predicate, TestDataSource, Tile, Value},
        live_program::{LiveProgram, MAIN_BRANCH},
    };

    use super::serving::no_main;

    let mut ctx = GlobalContext::default();
    let source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(source.clone());
    let rows = |from: usize, values: &[i64]| -> Vec<(Value, Value)> {
        values
            .iter()
            .enumerate()
            .map(|(i, v)| (Value::uint_from_row(from + i), Value::int(*v)))
            .collect()
    };
    let pull = |_ctx: &mut GlobalContext, live: &mut LiveProgram| -> Tile {
        crate::it::serving::run_branch_to_idle(live, MAIN_BRANCH)
    };

    let mut live =
        LiveProgram::start(&mut ctx, &LoadedProgram::test(v1), &no_main).expect("v1 compiles");
    source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&rows(0, before));
    source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::at_or_below(Value::uint_from_row(
            before.len() - 1,
        )));
    pull(&mut ctx, &mut live);
    live.reload(&mut ctx, MAIN_BRANCH, &LoadedProgram::test(v2), &no_main)
        .expect("v2 replaces v1");
    source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&rows(before.len(), after));
    source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    let tile = pull(&mut ctx, &mut live);
    assert!(
        tile.is_terminal(),
        "the replacement settles after its source closes"
    );
    let Tile::Scalar(ColumnValue::Ints(v)) = tile else {
        panic!("an integer value")
    };
    v.get(0).expect("the final integer")
}

pub(super) fn source_prefix(
    ctx: &mut GlobalContext,
    values: &[Value],
    cut: usize,
    ty: cambra::ccl::BaseType,
) -> cambra::ccl::SourceDefinition<cambra::interpreter::TestDataSource> {
    use cambra::interpreter::{BaseType, Extent, Predicate, TestDataSource};
    let source = TestDataSource::new(
        "source1",
        cambra::ccl::Type::Base(ty.clone()),
        Extent::Base(match ty {
            BaseType::String => BaseType::String,
            _ => BaseType::Int,
        }),
    );
    ctx.register_source(source.clone());
    let rows: Vec<_> = values[..cut]
        .iter()
        .enumerate()
        .map(|(i, value)| (Value::uint_from_row(i), value.clone()))
        .collect();
    source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&rows);
    if cut > 0 {
        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .set_yield_predicate(Predicate::at_or_below(Value::uint_from_row(cut - 1)));
    }
    source
}

pub(super) fn finish_source(
    source: &cambra::ccl::SourceDefinition<cambra::interpreter::TestDataSource>,
    values: &[Value],
    cut: usize,
) {
    let rows: Vec<_> = values
        .iter()
        .enumerate()
        .skip(cut)
        .map(|(i, value)| (Value::uint_from_row(i), value.clone()))
        .collect();
    source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&rows);
    source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(cambra::interpreter::Predicate::True);
}
