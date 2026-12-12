//! The language guide's programs, compiled and run.
//!
//! [`cambra::guide_check`] plays each chapter under `guide/` through the host the guide's pages
//! run in the browser, and compares what each program prints, replies and is refused with
//! against the block that states it. A change to the language that changes a guide program's
//! behaviour fails here, so the chapter is updated in the commit that makes the change.
//!
//! The test also records Z3's answer to each query the guide's programs raise, and
//! `guide/wasm/solver-answers.json` holds the records. The browser build replays them
//! (`src/ccl/infer/solver/smt.rs`, `answers`), so the file is checked here against a fresh
//! recording. `CAMBRA_BLESS=1` rewrites it, and rewrites each `text output` block that differs
//! from what its program prints.

use std::path::{Path, PathBuf};

use cambra::ccl::infer::solver::smt::answers;
use cambra::guide_check::{bless_chapter, check_chapter};

fn guide_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("guide")
}

/// Every chapter: the index and each numbered file directly under `guide/`, in name order.
fn chapters() -> Vec<(String, String)> {
    let mut chapters: Vec<(String, String)> = std::fs::read_dir(guide_dir())
        .expect("the guide directory is readable")
        .map(|entry| entry.expect("a guide entry is readable").path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "md"))
        .map(|path| {
            (
                path.file_name().unwrap().to_string_lossy().into_owned(),
                path,
            )
        })
        // The index and the numbered chapters. `guide/AUTHORING.md` shows blocks without programs.
        .filter(|(name, _)| name == "README.md" || name.starts_with(|c: char| c.is_ascii_digit()))
        .map(|(name, path)| {
            let text = std::fs::read_to_string(&path).expect("a chapter is readable");
            (name, text)
        })
        .collect();
    chapters.sort();
    chapters
}

/// Runs every chapter's blocks, and checks the recorded solver answers against this run's.
///
/// One test, on one thread: the recording is the thread's, and the file holds the answers of
/// every chapter together. The thread's stack is 64 MB because exception elimination recurses
/// without `stacker::maybe_grow` (`tests/programs/skill_examples.rs`, `on_large_stack`).
#[test]
fn guide_programs_run_as_written() {
    let run = || {
        let ((), recorded) = answers::recording(|| {
            for (name, text) in chapters() {
                if std::env::var_os("CAMBRA_BLESS").is_some() {
                    match bless_chapter(&name, &text) {
                        Ok(blessed) if blessed != text => {
                            std::fs::write(guide_dir().join(&name), blessed)
                                .expect("writing the chapter's outputs");
                        }
                        Ok(_) => {}
                        Err(differs) => panic!("{differs}"),
                    }
                    continue;
                }
                if let Err(differs) = check_chapter(&name, &text) {
                    panic!("{differs}");
                }
            }
        });
        let path = guide_dir().join("wasm/solver-answers.json");
        let fresh =
            serde_json::to_string_pretty(&recorded).expect("a map of strings serializes") + "\n";
        if std::env::var_os("CAMBRA_BLESS").is_some() {
            std::fs::write(&path, &fresh).expect("writing the recorded solver answers");
        }
        let held = std::fs::read_to_string(&path).unwrap_or_default();
        assert!(
            held == fresh,
            "guide/wasm/solver-answers.json does not hold the answers this run recorded ({} \
             queries). The browser build replays that file, so a guide program whose queries \
             changed needs it rewritten: rerun with CAMBRA_BLESS=1 and commit the file.",
            recorded.len(),
        );
    };
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(run)
        .expect("the test thread spawns")
        .join()
        .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
}
