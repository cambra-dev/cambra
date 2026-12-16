//! The `cambra` executable, run without a program.
//!
//! This target exists so that `cargo test` builds the executable: Cargo builds a package's
//! executables for a test run only when the package has an integration-test target. The suite
//! spawns that executable for every test of the command line (`tests/it/mod.rs`, `cli`).

use std::process::Command;

/// Without an input file, `cambra` prints its usage to the standard error and exits with 1.
#[test]
fn without_an_input_file_prints_the_usage() {
    let output = Command::new(env!("CARGO_BIN_EXE_cambra"))
        .output()
        .expect("cambra runs");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{stderr}");
    assert!(stderr.starts_with("Usage: cambra "), "{stderr}");
    assert!(output.stdout.is_empty());
}
