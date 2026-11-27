//! The publication gate: what keeps a transaction store from publishing a commit before the
//! checkpoints that record it are durable (`docs/durability.md`, "The prototype").

use std::collections::VecDeque;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, PoisonError};

use crate::interpreter::Position;

/// The commits of a transaction store, each by the step it was made in, and the tick through
/// which a durable batch covers them.
///
/// A store with a gate renders and publishes its engine only through
/// [`publishable`](Self::publishable). A proposal reads the published frontier, and its engine
/// decides it against every commit, so it goes stale where an unpublished commit wrote a key it
/// read. The run moves `publishable` at each step ([`durable`](Self::durable)), and the store
/// publishes up to it at a writer's next attempt or at the run's poll
/// (`CommitProducer::publish_durable`).
pub struct PublicationGate {
    /// The step a commit made now belongs to, which the durable run advances.
    epoch: Arc<AtomicU64>,
    // shared-state-ok: the gate's own record, which a commit and the run's step reach on any
    // worker thread; no operator reads it.
    state: Mutex<GateState>,
}

struct GateState {
    /// The latest tick each step committed, in step order, for the steps no durable batch covers
    /// yet.
    pending: VecDeque<(u64, Position)>,
    /// The latest tick a durable batch covers.
    publishable: Position,
}

impl PublicationGate {
    /// A gate on a store whose commits through `durable` are durable, whose commits belong to the
    /// step `epoch` holds when they are made.
    pub(crate) fn new(epoch: Arc<AtomicU64>, durable: Position) -> Self {
        Self {
            epoch,
            state: Mutex::new(GateState {
                pending: VecDeque::new(),
                publishable: durable,
            }),
        }
    }

    fn state(&self) -> std::sync::MutexGuard<'_, GateState> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Record the store's commit at `tick`. The epoch is read under the gate's lock, which keeps
    /// `pending` in step order.
    pub(crate) fn committed(&self, tick: Position) {
        let mut state = self.state();
        let epoch = self.epoch.load(Ordering::SeqCst);
        match state.pending.back_mut() {
            Some((last, latest)) if *last == epoch => *latest = tick,
            back => {
                debug_assert!(
                    back.is_none_or(|(last, _)| *last < epoch),
                    "a gate's pending commits are in step order"
                );
                state.pending.push_back((epoch, tick));
            }
        }
    }

    /// Let the store publish through the latest tick the steps through `durable` committed.
    pub(crate) fn durable(&self, durable: u64) {
        let mut state = self.state();
        while state
            .pending
            .front()
            .is_some_and(|(epoch, _)| *epoch <= durable)
        {
            if let Some((_, tick)) = state.pending.pop_front() {
                state.publishable = tick;
            }
        }
    }

    /// The latest tick the store may publish.
    pub(crate) fn publishable(&self) -> Position {
        self.state().publishable.clone()
    }

    /// Whether the store holds a commit no durable batch covers yet.
    pub(crate) fn holds(&self) -> bool {
        !self.state().pending.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;
    use std::sync::atomic::{AtomicU64, Ordering};

    use super::PublicationGate;
    use crate::interpreter::{Position, Value};

    fn tick(at: u64) -> Position {
        Position::new(Value::UInt(at))
    }

    #[test]
    fn a_gate_publishes_the_commits_of_the_durable_steps() {
        let epoch = Arc::new(AtomicU64::new(0));
        let gate = PublicationGate::new(epoch.clone(), tick(0));
        gate.committed(tick(1));
        gate.committed(tick(2));
        epoch.store(1, Ordering::SeqCst);
        gate.committed(tick(3));
        assert_eq!(gate.publishable(), tick(0), "nothing is durable yet");
        assert!(gate.holds());
        gate.durable(0);
        assert_eq!(
            gate.publishable(),
            tick(2),
            "step 0's latest commit is durable"
        );
        assert!(gate.holds(), "step 1's commit waits for its batch");
        gate.durable(1);
        assert_eq!(gate.publishable(), tick(3));
        assert!(!gate.holds());
    }
}
