//! CLI output and incremental stdin delivery through the dispatcher.

use indoc::indoc;
use std::io::Write;
use std::process::{Output, Stdio};

use crate::it::cli::{self, RunningProgram, ScratchDir};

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
    let output = run_cli(source, modules, rows, input);
    assert!(
        output.status.success(),
        "{name}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    output
}

/// Run `source` through the executable, with each of `modules` written beside it as
/// `<name>.cambra`.
fn run_cli(source: &str, modules: &[(&str, &str)], rows: Option<&str>, input: &str) -> Output {
    let dir = ScratchDir::new();
    let path = dir.write("program.cambra", source);
    for (module, text) in modules {
        dir.write(&format!("{module}.cambra"), text);
    }
    let mut command = cli::command();
    command.arg(path);
    if let Some(rows) = rows {
        command.env("CAMBRA_MORSEL_ROWS", rows);
    }
    cli::run_output(command, dir, input)
}

/// The imports a program here writes standard output with, which a test puts on the lines above
/// its program. `indoc!` leaves no newline after the last line.
const OUTPUT_IMPORTS: &str = indoc! {"
    import std::io::stdout
    import std::string
"};

#[rstest::rstest]
#[case::scalar("scalar", "stdout::writeln(string::from_int(1 + 2))", "3\n")]
#[case::loop_sum("loop", indoc! {"
    total := 0
    for x in [1, 2, 3]:
        total += x
    stdout::writeln(string::from_int(total * 2))
"}, "12\n")]
#[case::sum(
    "sum",
    "stdout::writeln(string::from_int(sum([x * x for x in [1, 2, 3, 4]])))",
    "30\n"
)]
fn finite_programs_write_stdout(#[case] name: &str, #[case] source: &str, #[case] expected: &str) {
    let output = run_with(name, &format!("{OUTPUT_IMPORTS}\n{source}"), None, "");
    assert_eq!(output.stdout, expected.as_bytes());
}

#[rstest::rstest]
#[case::small("small", vec![1, 2, 3], Some("1"))]
#[case::large("large", (0..1100).collect(), None)]
fn morsels_preserve_every_output_value(
    #[case] name: &str,
    #[case] input: Vec<i64>,
    #[case] rows: Option<&str>,
) {
    let values = input
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(", ");
    let source = indoc::formatdoc! {"
        for x in [{values}]:
            stdout::writeln(string::from_int(x * 10))
    "};
    let output = run_with(name, &format!("{OUTPUT_IMPORTS}\n{source}"), rows, "");
    let mut actual: Vec<i64> = String::from_utf8(output.stdout)
        .expect("stdout is UTF-8")
        .lines()
        .map(|line| line.parse().expect("integer line"))
        .collect();
    actual.sort_unstable();
    assert_eq!(actual, input.iter().map(|x| x * 10).collect::<Vec<_>>());
}

#[test]
fn a_live_product_runs_dispatched() {
    let output = run_with(
        "live-product",
        &format!(
            "{OUTPUT_IMPORTS}\n{}",
            indoc! {"
                import std::io::stdin
                stdout::writeln(string::from_int(sum([1 for line in stdin::lines() for s in [1, 2]])))
            "}
        ),
        None,
        "a\nb\n",
    );
    assert_eq!(output.stdout, b"4\n");
}

#[rstest::rstest]
#[case::map("stdin_map", indoc! {r#"
    import std::io::stdin
    for line in stdin::lines():
        stdout::writeln("> " + line)
"#}, &["> a", "> b", "> c"])]
#[case::filter("stdin_filter", indoc! {r#"
    import std::io::stdin
    stdout::writeln(string::from_int(sum([1 for line in stdin::lines() if line != "b"])))
"#}, &["2"])]
#[case::sum("stdin_sum", indoc! {"
    import std::io::stdin
    stdout::writeln(string::from_int(sum([1 for line in stdin::lines()])))
"}, &["3"])]
#[case::loop_count("stdin_loop", indoc! {"
    import std::io::stdin
    count := 0
    for line in stdin::lines():
        count += 1
    stdout::writeln(string::from_int(count))
"}, &["3"])]
fn stdin_programs_print_expected_values(
    #[case] name: &str,
    #[case] source: &str,
    #[case] expected: &[&str],
) {
    let output = run_with(
        name,
        &format!("{OUTPUT_IMPORTS}\n{source}"),
        None,
        "a\nb\nc\n",
    );
    cli::assert_stdout_lines(&output.stdout, expected);
}

#[test]
fn stdout_writes_raw_text_and_uses_runtime_row_order() {
    let output = run_cli(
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
        "#},
        &[],
        Some("1"),
        "a\nskip\nb\n",
    );
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    cli::assert_stdout_lines(
        &output.stdout,
        &["a", "a", "b", "boxed", "café", "computed", "raw"],
    );
}

#[test]
fn the_executable_rejects_a_trailing_value_even_with_a_sink() {
    for source in [
        "42\n",
        indoc! {r#"
            import std::io::stdout
            stdout::writeln("before")
            42
        "#},
    ] {
        let output = run_cli(source, &[], None, "");
        assert!(!output.status.success());
        assert!(output.stdout.is_empty());
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains("causes nothing"), "{stderr}");
    }
}

/// Running a program refuses one that causes no `AffectWorld`, which would output nothing
/// (`docs/chl-spec.md`, "9.17 No trailing expressions"): one that binds no sink, an empty file, one
/// that imports `std::io::stdout` and never writes it, and one whose transaction writes only a
/// cell. `cambra check` accepts each, since it judges the file as a module.
#[test]
fn the_executable_refuses_a_program_that_outputs_nothing() {
    for source in [
        "x = 42\n",
        "",
        indoc! {r#"
            import std::io::stdout use writeln
            def report():
                writeln("unused")
            x = 42
        "#},
        indoc! {"
            count: Cell(Int) := 0
            with begin():
                count += 1
        "},
    ] {
        let output = run_cli(source, &[], None, "");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "{source}");
        assert!(output.stdout.is_empty());
        assert!(stderr.contains("causes no `AffectWorld`"), "{stderr}");

        let dir = ScratchDir::new();
        let checked = cli::command()
            .arg("check")
            .arg(dir.write("program.cambra", source))
            .output()
            .expect("the command line spawns");
        assert!(
            checked.status.success(),
            "{source}: {}",
            String::from_utf8_lossy(&checked.stderr)
        );
    }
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
    cli::assert_stdout_lines(&output.stdout, &["-", "hello", "x1", "x2", "y1", "y2"]);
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
            indoc! {r#"
                import std::io::stdout
                pub def say(text: String):
                    stdout::writeln("> " + text)
            "#},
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
    cli::assert_stdout_lines(&output.stdout, &["caught", "committed"]);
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

/// Each input line is sent only after the previous line's answer arrives.
#[test]
fn a_map_over_stdin_prints_each_line_as_it_arrives() {
    use std::io::{BufRead, BufReader};
    use std::sync::mpsc;
    use std::time::Duration;

    let dir = ScratchDir::new();
    let path = dir.write(
        "stream.cambra",
        indoc! {r#"
        import std::io::stdin
        import std::io::stdout
        for line in stdin::lines():
            stdout::writeln("> " + line)
        "#},
    );
    let stderr = dir.create("stderr");
    let mut program = RunningProgram::spawn(
        cli::command()
            .arg(path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(stderr),
        dir,
    );
    let stdout = program
        .child
        .stdout
        .take()
        .expect("the binary's stdout is piped");
    let (printed, strings) = mpsc::channel();
    let reader = std::thread::spawn(move || {
        for line in BufReader::new(stdout).lines() {
            if printed.send(line.expect("the binary prints text")).is_err() {
                return;
            }
        }
    });
    let mut stdin = program
        .child
        .stdin
        .take()
        .expect("the binary's stdin is piped");
    for line in ["a", "b", "c"] {
        writeln!(stdin, "{line}").expect("the binary takes its input");
        stdin.flush().expect("the line reaches the binary");
        let answer = strings
            .recv_timeout(Duration::from_secs(20))
            .unwrap_or_else(|_| panic!("the answer to {line:?} prints within 20 s"));
        assert_eq!(answer, format!("> {line}"));
    }
    drop(stdin);
    program.wait_for_success(Duration::from_secs(20));
    reader.join().expect("the reader reads stdout to its end");
    assert_eq!(strings.try_iter().collect::<Vec<_>>(), Vec::<String>::new());
}
