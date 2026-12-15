//! CLI output, incremental stdin delivery, and HTTP execution through the dispatcher.

use indoc::indoc;
use std::io::Write;
use std::process::{Output, Stdio};

fn run_with(name: &str, source: &str, rows: Option<&str>, input: &str) -> Output {
    run_with_modules(name, source, &[], rows, input)
}

/// [`run_with`], with each of `modules` written beside the program as `<name>.cambra`.
fn run_with_modules(
    name: &str,
    source: &str,
    modules: &[(&str, &str)],
    rows: Option<&str>,
    input: &str,
) -> Output {
    let dir =
        std::env::temp_dir().join(format!("cambra-dispatch-cli-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("scratch directory");
    let path = dir.join("program.cambra");
    std::fs::write(&path, source).expect("program");
    for (module, text) in modules {
        std::fs::write(dir.join(format!("{module}.cambra")), text).expect("module");
    }
    let input_path = dir.join("input");
    std::fs::write(&input_path, input).expect("input");
    let mut command = crate::it::cli::command();
    command.arg(&path);
    if let Some(rows) = rows {
        command.env("CAMBRA_MORSEL_ROWS", rows);
    }
    let output = command
        .stdin(std::fs::File::open(input_path).expect("input file"))
        .output()
        .expect("run binary");
    std::fs::remove_dir_all(dir).expect("remove scratch directory");
    assert!(
        output.status.success(),
        "{name}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    output
}

/// Integer value columns, excluding UInt domain keys, across printed output tiles.
fn printed_ints(output: &Output) -> Vec<i64> {
    let flat: String = String::from_utf8_lossy(&output.stdout)
        .chars()
        .filter(|c| !c.is_whitespace())
        .collect();
    flat.match_indices("Ints([")
        .filter(|(at, _)| *at == 0 || flat.as_bytes()[at - 1] != b'U')
        .flat_map(|(at, _)| {
            flat[at + 6..]
                .split(']')
                .next()
                .unwrap()
                .split(',')
                .filter(|v| !v.is_empty())
                .map(|v| v.parse::<i64>().expect("integer value"))
                .collect::<Vec<_>>()
        })
        .collect()
}
fn printed_strings(output: &Output) -> Vec<String> {
    String::from_utf8_lossy(&output.stdout)
        .lines()
        .filter_map(|line| {
            line.trim()
                .strip_prefix('"')?
                .strip_suffix("\",")
                .map(str::to_owned)
        })
        .collect()
}

#[rstest::rstest]
#[case::scalar("scalar", "1 + 2", 3)]
#[case::loop_sum("loop", indoc! {"
    total := 0
    for x in [1, 2, 3]:
        total += x
    total * 2
"}, 12)]
#[case::sum("sum", "sum([x * x for x in [1, 2, 3, 4]])", 30)]
fn a_pure_program_prints_its_value(
    #[case] name: &str,
    #[case] source: &str,
    #[case] expected: i64,
) {
    assert_eq!(printed_ints(&run_with(name, source, None, "")), [expected]);
}

#[rstest::rstest]
#[case::small("small", vec![1, 2, 3], Some("1"))]
#[case::large("large", (0..1100).collect(), None)]
fn morsels_preserve_every_output_value(
    #[case] name: &str,
    #[case] input: Vec<i64>,
    #[case] rows: Option<&str>,
) {
    let source = format!(
        "[x * 10 for x in [{}]]",
        input
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(", ")
    );
    assert_eq!(
        printed_ints(&run_with(name, &source, rows, "")),
        input.iter().map(|x| x * 10).collect::<Vec<_>>()
    );
}

#[test]
fn a_directly_returned_flat_union_finishes_after_releasing_every_tag() {
    // Binding the conditional before returning it puts a memo between the sink and the union.
    let source = indoc! {"
        x: Map({`a | `b{Int}}, Int) = box(map([(`b(0), 1), (`b(1), 2)]))
        x if True else box(map([(`a, 0)]))
    "};
    let output = run_with("flat-union-tag-release", source, Some("1"), "");
    // The printed map holds the payloads of its b keys, then the corresponding values.
    assert_eq!(printed_ints(&output), [0, 1, 1, 2]);
}

#[test]
fn a_live_product_runs_dispatched() {
    assert_eq!(
        printed_ints(&run_with(
            "live-product",
            "import std::io::stdin\nsum([1 for line in stdin::lines() for s in [1, 2]])",
            None,
            "a\nb\n"
        )),
        [4]
    );
}

#[rstest::rstest]
#[case::map("stdin_map", "import std::io::stdin\n[\"> \" + line for line in stdin::lines()]", &[], &["> a", "> b", "> c"])]
#[case::filter("stdin_filter", "import std::io::stdin\nsum([1 for line in stdin::lines() if line != \"b\"])", &[2], &[])]
#[case::sum("stdin_sum", "import std::io::stdin\nsum([1 for line in stdin::lines()])", &[3], &[])]
#[case::loop_count("stdin_loop", indoc! {"
    import std::io::stdin
    count := 0
    for line in stdin::lines():
        count += 1
    count
"}, &[3], &[])]
fn stdin_programs_print_expected_values(
    #[case] name: &str,
    #[case] source: &str,
    #[case] ints: &[i64],
    #[case] strings: &[&str],
) {
    let output = run_with(name, source, None, "a\nb\nc\n");
    assert_eq!(printed_ints(&output), ints);
    assert_eq!(printed_strings(&output), strings);
}

#[test]
fn stdout_writes_raw_text_and_uses_runtime_row_order() {
    let output = run_with(
        "stdout",
        indoc! {r#"
            import std::io::stdin
            import std::io::stdout use (write, writeln)
            write("raw\n")
            write("café\n")
            for chunk in ["computed"]:
                write(chunk + "\n")
            chunks: List(String) = box(["boxed"])
            for chunk in chunks:
                writeln(chunk)
            for line in stdin::lines():
                if line != "skip":
                    writeln(line)
            writeln("a")
            42
        "#},
        Some("1"),
        "a\nskip\nb\n",
    );
    let output = String::from_utf8(output.stdout).expect("stdout is UTF-8");
    let mut lines: Vec<_> = output.split_inclusive('\n').collect();
    lines.sort_unstable();
    assert_eq!(
        lines,
        [
            "a\n",
            "a\n",
            "b\n",
            "boxed\n",
            "café\n",
            "computed\n",
            "raw\n"
        ]
    );
}

/// Importing `std::io::stdout` binds its feed to the process's standard output whether or not
/// anything writes it, and a program with an output writes only its outputs.
#[test]
fn stdout_import_and_uncalled_writer_are_silent() {
    let output = run_with(
        "stdout-unused",
        indoc! {"
            import std::io::stdout use writeln
            def report():
                writeln(\"unused\")
            42
        "},
        None,
        "",
    );
    assert!(output.stdout.is_empty());
}

/// Writes through a function reach standard output from nested loops, and from an argument
/// whose type a `match` refines (`Option.unwrap_or`).
#[test]
fn stdout_writes_through_functions_in_loops() {
    let output = run_with(
        "stdout-functions",
        indoc! {r#"
            import std::http
            import std::io::stdout use writeln
            def say(text: String):
                writeln(text)
            for a in ["x", "y"]:
                for b in ["1", "2"]:
                    say(a + b)
            for target in ["/foo?q=hello", "/bar"]:
                writeln(http::query_param(target, "q").unwrap_or("-"))
        "#},
        None,
        "",
    );
    let output = String::from_utf8(output.stdout).expect("stdout is UTF-8");
    let mut lines: Vec<_> = output.split_inclusive('\n').collect();
    lines.sort_unstable();
    assert_eq!(lines, ["-\n", "hello\n", "x1\n", "x2\n", "y1\n", "y2\n"]);
}

/// A module that writes standard output only through the functions it exports is imported,
/// not run: appending to the process's standard output causes `AffectWorld` where it runs
/// (`docs/chl-spec.md`, "Shareable modules").
#[test]
fn a_module_exporting_a_stdout_writer_is_imported() {
    let output = run_with_modules(
        "stdout-library",
        indoc! {r#"
            import log
            log::say("hi")
        "#},
        &[(
            "log",
            "import std::io::stdout\npub def say(text: String):\n    stdout::writeln(\"> \" + text)\n",
        )],
        None,
        "",
    );
    assert_eq!(String::from_utf8_lossy(&output.stdout), "> hi\n");
}

/// A feed's contributions from a block whose transaction aborts never reach it, so a loop
/// writing the feed to standard output afterwards writes only the committed ones.
#[test]
fn stdout_reads_the_committed_contributions_of_a_feed() {
    let output = run_with(
        "stdout-transaction",
        indoc! {r#"
            import std::io::stdout use writeln
            count: Cell(Int) := 0
            lines: Feed(String)
            for r in [1, 2]:
                try:
                    with begin():
                        count += r
                        if r == 1:
                            lines << "committed"
                        else:
                            lines << "aborted"
                            raise r
                except Int:
                    lines << "caught"
            for line in lines:
                writeln(line)
        "#},
        Some("1"),
        "",
    );
    let output = String::from_utf8(output.stdout).expect("stdout is UTF-8");
    let mut lines: Vec<_> = output.split_inclusive('\n').collect();
    lines.sort_unstable();
    assert_eq!(lines, ["caught\n", "committed\n"]);
}

/// A write to standard output inside a `with begin():` block rides the block's commit, so the
/// write of an attempt that raises never reaches standard output (`docs/chl-spec.md`, "Output
/// outside the program").
#[test]
fn stdout_writes_inside_a_block_only_when_it_commits() {
    let output = run_with(
        "stdout-in-block",
        indoc! {r#"
            import std::io::stdout use writeln
            count: Cell(Int) := 0
            for r in [1, 2]:
                try:
                    with begin():
                        count += r
                        writeln("wrote")
                        if r == 2:
                            raise r
                except Int:
                    writeln("caught")
        "#},
        Some("1"),
        "",
    );
    let output = String::from_utf8(output.stdout).expect("stdout is UTF-8");
    let mut lines: Vec<_> = output.split_inclusive('\n').collect();
    lines.sort_unstable();
    assert_eq!(lines, ["caught\n", "wrote\n"]);
}

/// A map over stdin at the `main` output prints each line's answer before the next line arrives,
/// each line is written to the binary's stdin once the answer to the
/// line before it is printed.
#[rstest::rstest]
fn a_map_over_stdin_prints_each_line_as_it_arrives() {
    use std::io::{BufRead, BufReader};
    use std::sync::mpsc;
    use std::time::Duration;

    let source = "import std::io::stdin\n[\"> \" + line for line in stdin::lines()]\n";
    let dir = std::env::temp_dir().join(format!(
        "cambra-dispatch-cli-{}-stdin-stream",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).expect("the temporary directory is writable");
    let path = dir.join("stream.cambra");
    std::fs::write(&path, source).expect("the program file is writable");
    let mut child = crate::it::cli::command()
        .arg(&path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("the binary runs");
    // The printed strings, one per line of the tiles' `Debug` rendering that holds one.
    let stdout = child.stdout.take().expect("the binary's stdout is piped");
    let (printed, strings) = mpsc::channel();
    let reader = std::thread::spawn(move || {
        for line in BufReader::new(stdout).lines() {
            let line = line.expect("the binary prints text");
            if let Some(string) = line.trim().strip_suffix(',')
                && let Some(string) = string.strip_prefix('"')
                && let Some(string) = string.strip_suffix('"')
                && printed.send(string.to_string()).is_err()
            {
                return;
            }
        }
    });
    let mut stdin = child.stdin.take().expect("the binary's stdin is piped");
    for line in ["a", "b", "c"] {
        writeln!(stdin, "{line}").expect("the binary takes its input");
        stdin.flush().expect("the line reaches the binary");
        let answer = strings
            .recv_timeout(Duration::from_secs(20))
            .unwrap_or_else(|_| panic!("the answer to {line:?} prints within 20 s"));
        assert_eq!(
            answer,
            format!("> {line}"),
            "the answer to {line:?}, before the next line"
        );
    }
    drop(stdin);
    let output = child
        .wait_with_output()
        .expect("the binary runs to its end");
    // The reader has sent every string the binary printed once it has read stdout to its end.
    reader.join().expect("the reader reads stdout to its end");
    std::fs::remove_dir_all(&dir).expect("the temporary directory is removable");
    assert!(
        output.status.success(),
        "the binary exits once stdin closes"
    );
    assert_eq!(
        strings.try_iter().collect::<Vec<_>>(),
        Vec::<String>::new(),
        "nothing prints after the last answer"
    );
}

/// A server the test started, stopped and its program's directory removed when the guard drops,
/// so a test that fails or times out leaves no server behind.
struct Server {
    child: Option<std::process::Child>,
    dir: std::path::PathBuf,
}

impl Server {
    /// Stop the server and answer what it wrote.
    fn stop(mut self) -> Output {
        let mut child = self.child.take().expect("the server runs until stopped");
        child.kill().expect("the server is stopped");
        child.wait_with_output().expect("the server exits")
    }
}

impl Drop for Server {
    fn drop(&mut self) {
        if let Some(child) = &mut self.child {
            let _ = child.kill();
            let _ = child.wait();
        }
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// An HTTP server program runs dispatched: its request sources are live sources whose
/// deliveries the run notifies the routes' pipelines of, and each request is answered while the
/// run polls. The connection and the answer share one 20-second bound.
#[test]
fn an_http_server_answers_requests_dispatched() {
    use std::io::Read;
    use std::net::TcpStream;
    use std::time::{Duration, Instant};

    let port = cambra::interpreter::http_server::reserve_test_port();
    let source = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/programs/http_greeter/program.cambra"
    ))
    .expect("the greeter is readable")
    .replace("{PORT}", &port.to_string());
    let dir = std::env::temp_dir().join(format!("cambra-dispatch-http-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("the temporary directory is writable");
    let path = dir.join("greeter.cambra");
    std::fs::write(&path, source).expect("the program file is writable");
    let server = Server {
        child: Some(
            crate::it::cli::command()
                .arg(&path)
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .expect("the binary runs"),
        ),
        dir,
    };
    let deadline = Instant::now() + Duration::from_secs(20);
    let left = || {
        deadline
            .checked_duration_since(Instant::now())
            .filter(|left| !left.is_zero())
            .expect("the server answers within 20 s")
    };
    let answer = loop {
        if let Ok(mut stream) = TcpStream::connect(("127.0.0.1", port)) {
            stream
                .set_write_timeout(Some(left()))
                .expect("the write is bounded");
            stream
                .write_all(b"GET /greet HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n")
                .expect("the request is sent");
            // Each read waits at most what is left of the bound, so a server that answers a byte
            // at a time cannot hold the test past it.
            let mut answer = Vec::new();
            let mut chunk = [0; 4096];
            loop {
                stream
                    .set_read_timeout(Some(left()))
                    .expect("the read is bounded");
                match stream
                    .read(&mut chunk)
                    .expect("the server answers within 20 s")
                {
                    0 => break,
                    read => answer.extend_from_slice(&chunk[..read]),
                }
            }
            break String::from_utf8_lossy(&answer).into_owned();
        }
        left();
        std::thread::sleep(Duration::from_millis(50));
    };
    server.stop();
    assert!(answer.contains("Hello, stranger!"), "the answer: {answer}");
}
