//! Solving barrier variables: checking each barrier variable's ([`InferVar::opaque`]) upper
//! bounds against its
//! resolution, the phase that runs between constraint emission and compaction.
//!
//! A barrier variable's resolution is the join of its lower bounds with the refinements at
//! its positive positions dropped ([`super::compact::barrier_resolution`]). The check of
//! an upper bound against it is a `constrain`, which records bounds on every variable it
//! reaches, including other barrier variables. Compaction reads the graph and must leave
//! it as it found it, so the checks run here, before any compaction reads a position they
//! could change. See `src/ccl/design/type-inference.md`, "A lambda's codomain drops the
//! body's opaque binders".

use crate::ccl::infer::solver::Solver;
use std::rc::Rc;

use crate::ccl::infer::InferError;
use crate::ccl::infer_var::{BarrierCheck, Origin};
use crate::ccl::{InferVar, Name, Type};

use super::coalesce::coalesce_position;
use super::constrain::{ConstrainCache, ConstrainError, constrain_opaque_upper};

/// The error a failed check of a barrier variable's upper bound reports: the one the edge that
/// recorded the bound raises when it fails as it is drawn. The check runs after emission, when
/// that edge's typing rule is no longer there to choose it.
#[derive(Debug)]
pub(crate) enum EdgeReport {
    /// The constraint's error, rendered by `map_constrain_err` under this label, as
    /// `InferCtx::require_sub` raises it.
    Labeled(String),
    /// This error, whatever the constraint's: an annotation's mismatch, as
    /// `InferCtx::reconcile_annotation` raises it.
    Fixed(InferError),
}

/// A barrier variable whose check failed.
#[derive(Debug, Clone)]
pub(crate) enum BarrierFailure {
    /// The resolution keeps, at a negative position, a refinement naming an opaque binder
    /// the variable sits outside of (see `CompactType::resolve_barrier_refinements`).
    Escape {
        /// The opaque binders the kept refinements name.
        names: Vec<Name>,
        /// The resolution, in the variable's own context.
        resolved: Type,
        /// Where the first lower bound came from.
        origin: Option<Origin>,
    },
    /// The resolution failed the subtype check against an upper bound.
    Upper {
        /// The failed check.
        error: ConstrainError,
        /// Where the upper bound came from.
        origin: Option<Origin>,
        /// What the edge that recorded the upper bound reports.
        report: Option<Rc<EdgeReport>>,
        /// The origins of the innermost failing edge: the value's and the demand's
        /// ([`ConstrainCache::take_failure`]).
        failure: (Option<Origin>, Option<Origin>),
    },
}

/// The most rounds [`solve_barrier_vars`] runs before it reports non-convergence. A round
/// checks something only when a resolution changed or an upper bound arrived since the
/// previous round.
const MAX_ROUNDS: usize = 64;

/// Check every barrier variable of the active inference run whose resolution or upper
/// bounds changed since its last check, until a round checks nothing.
///
/// A check runs `constrain`, which can add a lower bound to another barrier variable or a
/// bound to a variable inside another one's resolution, so one round is not enough: the
/// loop runs until every variable's memo ([`InferVar::checked`]) matches the graph. A
/// variable whose resolution is unchanged has only its newly arrived upper bounds checked.
/// A variable that fails is reported once and not checked again.
///
/// Run once the emitted graph is complete, and again after each specialization pin, which
/// adds bounds to the clone's freshened barrier variables (`solve::specialize_use`).
pub(crate) fn solve_barrier_vars(solver: &mut Solver) -> Vec<BarrierFailure> {
    let mut failures = Vec::new();
    for _ in 0..MAX_ROUNDS {
        let mut checked_any = false;
        for barrier in solver.barrier_vars() {
            checked_any |= check_barrier(solver, &barrier, &mut failures);
        }
        if !checked_any {
            return failures;
        }
    }
    panic!(
        "barrier variable checks did not converge in {MAX_ROUNDS} rounds: each round's \
         constraints changed another barrier variable's resolution"
    )
}

/// Check `barrier` against its memo, recording a failure in `failures`. Whether any upper
/// bound was checked, which is when the graph may have changed.
fn check_barrier(
    solver: &mut Solver,
    barrier: &Rc<InferVar>,
    failures: &mut Vec<BarrierFailure>,
) -> bool {
    let previous = barrier.checked(solver);
    let (checked_resolution, checked_uppers) = match previous {
        Some(BarrierCheck::Failed) => return false,
        Some(BarrierCheck::Passed { resolution, uppers }) => (resolution, uppers),
        None => (None, 0),
    };
    let uppers = barrier.barrier_uppers(solver);
    let (own, escaped) = super::compact::barrier_resolution(solver, barrier);
    if uppers.is_empty() && escaped.is_empty() {
        barrier.record_check(
            solver,
            BarrierCheck::Passed {
                resolution: None,
                uppers: 0,
            },
        );
        return false;
    }
    // A resolution that does not materialize is not checked: the same join is what the
    // variable's position compacts to, so coalescing that position reports it. A
    // recursive resolution is one of them (`CoalesceError::RecursiveType`). Nor is one
    // nothing determines: it materializes as a variable minted for it alone, and afresh
    // each time, so a check records bounds on that variable and nothing else, and the memo
    // would never match it.
    let materialized = if own.rec_vars.is_empty() {
        coalesce_position(solver, &own.term, true)
            .ok()
            .filter(|resolved| !matches!(resolved, Type::Infer(_)))
    } else {
        None
    };
    let Some(resolved) = materialized else {
        barrier.record_check(
            solver,
            BarrierCheck::Passed {
                resolution: None,
                uppers: uppers.len(),
            },
        );
        return false;
    };
    if !escaped.is_empty() {
        let origin = barrier.bounds(solver).lower().iter().find_map(|b| b.origin);
        failures.push(BarrierFailure::Escape {
            names: escaped,
            resolved,
            origin,
        });
        barrier.record_check(solver, BarrierCheck::Failed);
        return false;
    }
    // An unchanged resolution has passed every upper bound already checked against it.
    let first_unchecked = if checked_resolution.as_ref() == Some(&resolved) {
        checked_uppers
    } else {
        0
    };
    if first_unchecked == uppers.len() {
        return false;
    }
    // The resolution's value comes from the lower bounds, as an `Escape` reports it.
    let value = barrier.bounds(solver).lower().iter().find_map(|b| b.origin);
    let mut cache = ConstrainCache::new();
    for upper in &uppers[first_unchecked..] {
        if let Err(error) = constrain_opaque_upper(solver, &resolved, value, upper, &mut cache) {
            failures.push(BarrierFailure::Upper {
                error,
                origin: upper.bound.origin,
                report: upper.report.clone(),
                failure: cache.take_failure(),
            });
            barrier.record_check(solver, BarrierCheck::Failed);
            return true;
        }
    }
    barrier.record_check(
        solver,
        BarrierCheck::Passed {
            resolution: Some(resolved),
            uppers: uppers.len(),
        },
    );
    true
}
