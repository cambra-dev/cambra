//! The command line's solver preflight (`solver_preflight` in `src/ccl/infer/solver/smt.rs`)
//! and the `CAMBRA_Z3` variable that names the solver binary.

use std::path::PathBuf;
use std::process::Output;

/// Runs `cambra` on the one-line program `source` with `CAMBRA_Z3` set to `solver`.
fn run_with_solver(name: &str, solver: &std::ffi::OsStr, source: &str) -> Output {
    let dir = std::env::temp_dir().join(format!(
        "cambra-solver-preflight-{}-{name}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).expect("scratch directory");
    let path = dir.join("program.cambra");
    std::fs::write(&path, source).expect("program");
    let output = crate::it::cli::command()
        .arg(&path)
        .env("CAMBRA_Z3", solver)
        .output()
        .expect("run binary");
    std::fs::remove_dir_all(dir).expect("remove scratch directory");
    output
}

/// The absolute path of `z3` on PATH, which `./ci.sh solver` requires.
fn z3_on_path() -> PathBuf {
    let path = std::env::var_os("PATH").expect("PATH is set");
    std::env::split_paths(&path)
        .map(|dir| dir.join("z3"))
        .find(|candidate| candidate.is_file())
        .expect("z3 on PATH")
}

#[test]
fn a_solver_that_does_not_start_stops_the_compile_with_the_install_steps() {
    let output = run_with_solver("missing", "/nonexistent/z3".as_ref(), "1 + 2");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{stderr}");
    assert!(
        stderr.contains("Cambra needs z3 to compile any program")
            && stderr.contains("`/nonexistent/z3`, named by CAMBRA_Z3,")
            && stderr.contains("brew install z3"),
        "{stderr}"
    );
    assert!(!stderr.contains("panicked"), "{stderr}");
}

#[test]
fn cambra_z3_naming_the_solver_compiles_and_runs_a_program() {
    let output = run_with_solver("present", z3_on_path().as_os_str(), "1 + 2");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stderr}");
    assert!(String::from_utf8_lossy(&output.stdout).contains('3'));
}
