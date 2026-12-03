//! The publication gate: what keeps a transaction store from publishing a commit before the
//! checkpoints that record it are durable (`docs/durability.md`, "The implementation").

use std::collections::VecDeque;
use std::sync::{Mutex, PoisonError};

use crate::interpreter::Position;

/// The commits of a transaction store, each by the token of the store's operation that made it,
/// and the tick through which durable records cover them.
///
/// A store with a gate renders and publishes its engine only through
/// [`publishable`](Self::publishable). A proposal reads the published frontier, and its engine
/// decides it against every commit, so it goes stale where an unpublished commit wrote a key it
/// read. The run moves `publishable` at each step ([`durable`](Self::durable)), and the store
/// publishes up to it at a writer's next attempt or at the run's poll
/// (`CommitProducer::publish_durable`).
pub struct PublicationGate {
    // shared-state-ok: the gate's own record, which a commit and the run's step reach on any
    // worker thread; no operator reads it.
    state: Mutex<GateState>,
}

struct GateState {
    /// The latest tick each operation committed, in the order committed, with the operation's
    /// token, for the operations no durable record covers yet.
    pending: VecDeque<(Vec<u64>, Position)>,
    /// The latest tick a durable record covers.
    publishable: Position,
}

impl PublicationGate {
    /// A gate on a store whose commits through `durable` are durable.
    pub(crate) fn new(durable: Position) -> Self {
        Self {
            state: Mutex::new(GateState {
                pending: VecDeque::new(),
                publishable: durable,
            }),
        }
    }

    fn state(&self) -> std::sync::MutexGuard<'_, GateState> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Record the store's commit at `tick`, resting on the operations `tokens` names
    /// ([`capture::current`](super::capture::current)).
    pub(crate) fn committed(&self, tick: Position, tokens: Vec<u64>) {
        assert!(
            !tokens.is_empty(),
            "a store commits inside an operation a durable run captures"
        );
        let mut state = self.state();
        match state.pending.back_mut() {
            Some((last, latest)) if !tokens.is_empty() && *last == tokens => *latest = tick,
            _ => state.pending.push_back((tokens, tick)),
        }
    }

    /// Let the store publish through the latest tick of the operations whose tokens, and every
    /// earlier operation's, `covered` answers durable.
    pub(crate) fn durable(&self, covered: impl Fn(u64) -> Option<bool>) {
        let mut state = self.state();
        while state
            .pending
            .front()
            .is_some_and(|(tokens, _)| super::capture::all_covered(tokens, &covered))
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
    use super::PublicationGate;
    use crate::interpreter::{Position, Value};

    fn tick(at: u64) -> Position {
        Position::new(Value::UInt(at))
    }

    #[test]
    fn a_gate_publishes_the_commits_of_the_durable_operations() {
        let gate = PublicationGate::new(tick(0));
        gate.committed(tick(1), vec![0]);
        gate.committed(tick(2), vec![0]);
        gate.committed(tick(3), vec![1]);
        assert_eq!(gate.publishable(), tick(0), "nothing is durable yet");
        assert!(gate.holds());
        gate.durable(|token| Some(token == 0));
        assert_eq!(
            gate.publishable(),
            tick(2),
            "operation 0's latest commit is durable"
        );
        assert!(gate.holds(), "operation 1's commit waits for its record");
        gate.durable(|_| Some(true));
        assert_eq!(gate.publishable(), tick(3));
        assert!(!gate.holds());
    }
}
