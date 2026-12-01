//! An abort at a chosen abort point of a durable run, for exercising recovery from the command
//! line (`CAMBRA_ABORT_AFTER_POINTS`, `src/cli.rs`). Only a build with debug assertions compiles
//! it.
//!
//! An abort point is a package's acknowledgement, before the queue records it, or a pipeline's
//! finish, after it, on any thread of the run ([`pass`]). It is not the run's step (`DurableRun::step`), which the coordinator takes, and not
//! the in-process recovery test's crash point (`Persisting` in `program_run_tests.rs`). The count
//! is process-wide, as the abort is: a run with several workers runs most packages off the
//! coordinator thread, and a count of the coordinator's packages alone can end before an early
//! abort point.

use std::sync::atomic::{AtomicUsize, Ordering};

/// The abort point after which the process aborts; zero where nothing has armed it.
static ABORT_AFTER: AtomicUsize = AtomicUsize::new(0);

/// The abort points passed since [`arm`].
static PASSED: AtomicUsize = AtomicUsize::new(0);

/// Abort the process after `points` abort points, as a crash does, without unwinding.
///
/// # Panics
///
/// Where `points` is zero.
pub(crate) fn arm(points: usize) {
    assert!(points > 0, "an abort comes after at least one abort point");
    PASSED.store(0, Ordering::SeqCst);
    ABORT_AFTER.store(points, Ordering::SeqCst);
}

/// Pass one abort point, and abort the process where it is the armed one.
pub(crate) fn pass() {
    let abort_after = ABORT_AFTER.load(Ordering::Relaxed);
    if abort_after == 0 {
        return;
    }
    let passed = PASSED.fetch_add(1, Ordering::SeqCst) + 1;
    if passed == abort_after {
        eprintln!("aborting after abort point {passed} to exercise recovery");
        std::process::abort();
    }
}
