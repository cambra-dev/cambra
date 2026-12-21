//! Run demo programs through the executable entry point.

use std::{path::Path, process::Stdio, time::Duration};

use super::serving::{http_get, http_post, raw_http_response, reserve_test_port};
use crate::it::cli::{self, RunningProgram, ScratchDir};

fn program_path(program_name: &str) -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/programs")
        .join(program_name)
        .join("program.cambra")
}

/// Run a finite gallery program and compare its stdout lines.
pub fn expect_stdout(program_name: &str, expected: &[&str]) {
    expect_stdin_program(program_name, "", expected);
}

/// Run a gallery program with input piped to its stdin.
pub fn expect_stdin_program(program_name: &str, stdin_input: &str, expected: &[&str]) {
    expect_stdout_file(&program_path(program_name), stdin_input, expected);
}

/// Compare complete stdout lines as a multiset: stdout does not specify row order.
pub fn expect_stdout_file(program_path: &Path, stdin_input: &str, expected: &[&str]) {
    let mut command = cli::command();
    command.arg(program_path);
    let output = cli::run_output(command, ScratchDir::new(), stdin_input);
    assert_output(program_path, output, expected);
}

/// A finite gallery run with a caller-supplied budget for the whole process.
pub fn expect_stdin_program_within(
    program_name: &str,
    stdin_input: &str,
    expected: &[&str],
    limit: Duration,
) {
    let path = program_path(program_name);
    let mut command = cli::command();
    command.arg(&path);
    let output = cli::run_output_within(command, ScratchDir::new(), stdin_input, limit);
    assert_output(&path, output, expected);
}

fn assert_output(program_path: &Path, output: std::process::Output, expected: &[&str]) {
    let stdout = String::from_utf8(output.stdout).expect("stdout is UTF-8");
    let stderr = String::from_utf8_lossy(&output.stderr);

    assert!(
        output.status.success(),
        "{} exited with status {:?}\nstdout:\n{stdout}\nstderr:\n{stderr}",
        program_path.display(),
        output.status,
    );

    cli::assert_stdout_lines(stdout.as_bytes(), expected);
}

/// Assert that the executable rejects a program with a diagnostic containing `needle`.
/// Replace the assertion with a sink-output test when the program compiles.
pub fn expect_compile_error(source: &str, needle: &str) {
    let _ = compile_error_message(source, needle);
}

/// As [`expect_compile_error`], and additionally that the report does not mention `cleared`.
/// A diagnostic echoes the offending source line, so naming only a source fragment cannot
/// distinguish a newly reached blocker on the same line.
pub fn expect_compile_error_past(source: &str, needle: &str, cleared: &str) {
    let msg = compile_error_message(source, needle);
    assert!(
        !msg.contains(cleared),
        "expected the report not to mention {cleared:?}, which this program now parses; got: {msg}",
    );
}

fn compile_error_message(source: &str, needle: &str) -> String {
    let source = if source.contains("{PORT}") || source.contains("port=\"8080\"") {
        with_port(source, reserve_test_port())
    } else {
        source.to_owned()
    };
    let dir = ScratchDir::new();
    let path = dir.write("program.cambra", &source);
    let mut command = cli::command();
    command.arg(path);
    let output = cli::run_output(command, dir, "");
    let msg = String::from_utf8_lossy(&output.stderr).into_owned();
    assert!(
        !output.status.success(),
        "expected a compile error; program ran: {msg}"
    );
    assert!(
        msg.contains(needle),
        "expected diagnostic to contain {needle:?}; got: {msg}"
    );
    msg
}

pub(super) fn with_port(source: &str, port: u16) -> String {
    source
        .replace("{PORT}", &port.to_string())
        .replace("port=\"8080\"", &format!("port=\"{port}\""))
}

/// A gallery HTTP program runs in its own process until this handle is dropped.
pub struct Server {
    port: u16,
    control: Option<u16>,
    _program: RunningProgram,
}

impl Server {
    pub fn start(source: &str) -> Self {
        Self::launch(source, None)
    }

    pub fn start_controlled(source: &str) -> Self {
        Self::launch(source, Some(reserve_test_port()))
    }

    fn launch(source: &str, control: Option<u16>) -> Self {
        let port = reserve_test_port();
        let dir = ScratchDir::new();
        let path = dir.write("program.cambra", &with_port(source, port));
        let mut command = cli::command();
        command
            .arg(path)
            .stdin(Stdio::null())
            .stdout(dir.create("stdout"))
            .stderr(dir.create("stderr"));
        if let Some(port) = control {
            command.arg(format!("--control={port}"));
        }
        let mut program = RunningProgram::spawn(&mut command, dir);
        program.wait_for_port(port, Duration::from_secs(20));
        if let Some(port) = control {
            program.wait_for_port(port, Duration::from_secs(20));
        }
        Self {
            port,
            control,
            _program: program,
        }
    }

    pub fn get(&self, path: &str) -> String {
        http_get(self.port, path)
    }

    pub fn post(&self, path: &str, body: &str) -> String {
        http_post(self.port, path, body)
    }

    pub fn reload(&self, source: &str) {
        let control = self.control.expect("the program has a control port");
        let body = with_port(source, self.port);
        let response = raw_http_response(
            control,
            &format!(
                "POST /reload HTTP/1.1\r\nHost: 127.0.0.1:{control}\r\nContent-Length: {}\r\n\
             Connection: close\r\n\r\n{body}",
                body.len(),
            ),
        );
        assert!(
            response.starts_with("HTTP/1.1 200"),
            "reload refused: {response}"
        );
    }
}
