//! The integration tests, as a `cfg(test)` module of the library (`src/lib.rs`).
//!
//! They are part of the library's own test build rather than a crate linking the library, so
//! the suite compiles the library once: a test crate would need the library compiled again
//! without `cfg(test)`, the largest compile in the suite. They still reach it through its
//! public paths, `cambra::` (the library names itself so in test builds), and each file under
//! `tests/it/` is a module here. The tests that cannot be part of the suite are top-level
//! `tests/*.rs` files, each declared as a `[[test]]` in `Cargo.toml` with the reason;
//! [`test_layout`] fails on a top-level file that is not, and on a module file no `mod` line
//! names.

// Support modules the test modules share, mounted once: a file loaded as two
// modules of one crate is two copies of it (`clippy::duplicate_mod`).
#[path = "../support/differential.rs"]
mod differential;
#[path = "../support/panic_message.rs"]
mod panic_message;
#[path = "../support/quiet_panics.rs"]
mod quiet_panics;
#[path = "../support/serving.rs"]
mod serving;
#[path = "../type_gen/mod.rs"]
mod type_gen;

pub(crate) mod alloc_probe;
mod binding_nodes;
mod chl_parser_roundtrip;
mod cli_driver_convergence;
mod compilation_pipeline;
mod constraint_order_fuzz;
mod differential_interp;
mod dispatch_cli;
// The tests read the child's Unix signal and arm the debug-only hook in `durability::abort_point`.
#[cfg(all(unix, debug_assertions))]
mod durable_cli;
mod editor_grammars;
mod generated_pairs;
mod hot_reload;
mod http_server;
mod inference_variants;
mod inspector_wire;
mod live_keys_readers;
mod loop_body_binding_cost;
mod nested_extract_allocations;
mod nested_filter_cost;
mod predicate_sharing;
mod predicate_sharing_review;
mod program_teardown;
// The gallery stays at `tests/programs/`: its `program.cambra` paths are read at run time
// and recorded in the inspector's dumps (`inspector_wire.rs`). Its root is `mod.rs` rather than
// `main.rs`, which autodiscovery would build as a binary of its own.
#[path = "../programs/mod.rs"]
mod programs;
mod reserve_port;
mod scope_walk_allocations;
mod std_root;
mod subtype_transitivity_fuzz;
mod test_layout;
mod test_sink;
mod type_check;
mod type_predicates;

/// The `cambra` command line, run as the package's own executable.
///
/// A test spawns `target/<profile>/cambra`, which `cargo test` builds because the package has an
/// integration-test target (`tests/cli.rs`). `cargo test --lib` builds no executable: a run that
/// passes it spawns the executable an earlier build of the same profile left, which can be
/// stale, and panics in [`executable`] when there is none.
pub(crate) mod cli {
    use std::path::PathBuf;
    use std::process::Command;

    /// The `cambra` executable of this test build's profile: in the directory above `deps/`,
    /// which holds this test executable.
    pub(crate) fn executable() -> PathBuf {
        let test_executable = std::env::current_exe().expect("the test executable has a path");
        let mut dir = test_executable
            .parent()
            .expect("the test executable is in a directory")
            .to_path_buf();
        if dir.ends_with("deps") {
            dir.pop();
        }
        let path = dir.join(format!("cambra{}", std::env::consts::EXE_SUFFIX));
        assert!(
            path.is_file(),
            "no `cambra` executable at {}: `cargo test --lib` does not build it. Run `cargo test` \
             without `--lib`, or add `--test cli`, which builds it.",
            path.display()
        );
        path
    }

    /// `cambra`, with no arguments yet.
    pub(crate) fn command() -> Command {
        Command::new(executable())
    }
}
