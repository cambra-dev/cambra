//! The release gate: what keeps a data holder from reclaiming a released region before the
//! checkpoints that cover the release are durable (`docs/durability.md`, "Checkpoints").

use std::collections::VecDeque;
use std::sync::{Mutex, PoisonError};

use crate::interpreter::{TileGuard, Tiling};

/// The releases a data holder has been issued, each tagged with the tokens of the operations it
/// rests on, and which of them the run has passed on. [`issue`](Self::issue) holds a release, and
/// [`durable`](Self::durable) answers what the holder may reclaim once durable records cover the
/// operations behind it. No operator sees it.
pub(crate) struct ReleaseGate {
    /// The holder's tiling, which `issued` is closed over.
    tiling: Tiling,
    // shared-state-ok: the gate's own record, which a release and the run's forward reach on any
    // worker thread; no operator reads it.
    state: Mutex<GateState>,
}

struct GateState {
    /// Every release the holder has been issued, united.
    issued: TileGuard,
    /// The `issued` at each release, in the order issued, with the tokens of the operations it
    /// rests on. Each entry is at least the one before it, since `issued` only grows. An entry
    /// resting on no token is never covered ([`all_covered`]), so it holds the gate for good.
    pending: VecDeque<(Vec<u64>, TileGuard)>,
    /// What the gate has passed on to the holder.
    forwarded: TileGuard,
}

impl ReleaseGate {
    /// A gate on a holder over `tiling` whose consumer has released `released`.
    pub(crate) fn new(tiling: Tiling, released: TileGuard) -> Self {
        Self {
            tiling,
            state: Mutex::new(GateState {
                issued: released.clone(),
                pending: VecDeque::new(),
                forwarded: released,
            }),
        }
    }

    fn state(&self) -> std::sync::MutexGuard<'_, GateState> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Hold `guard`, a release issued to the holder. `issued` accumulates it as a producer's
    /// `obsolete_guard` does, closed over the tiling, so a region covering everything reads as
    /// universal.
    ///
    /// `tokens` are those of the operations it rests on
    /// (`capture::current`).
    pub(crate) fn issue(&self, guard: &TileGuard, tokens: Vec<u64>) {
        let mut state = self.state();
        state.issued = state.issued.union(guard).closed_over(&self.tiling);
        let issued = state.issued.clone();
        match state.pending.back_mut() {
            Some((last, latest)) if !tokens.is_empty() && *last == tokens => *latest = issued,
            _ => state.pending.push_back((tokens, issued)),
        }
    }

    /// Everything the holder has been issued.
    pub(crate) fn issued(&self) -> TileGuard {
        self.state().issued.clone()
    }

    /// Whether the holder has been issued a release the gate has not passed on.
    #[cfg(test)]
    pub(crate) fn holds(&self) -> bool {
        let state = self.state();
        state.issued != state.forwarded
    }

    /// What the gate has passed on to the holder.
    #[cfg(test)]
    pub(crate) fn forwarded(&self) -> TileGuard {
        self.state().forwarded.clone()
    }

    /// The release to pass on to the holder: what it had been issued at the latest release whose
    /// tokens, and every earlier release's, `covered` answers durable, where that differs from what
    /// the gate has passed on. `covered` answers `None` for a token not resolved yet.
    ///
    /// The comparison is by form, not by region: a holder can read a region from its form, as
    /// `MapResultWithSource` releases a source position only from a guard over its component, so
    /// a union that covers every position and the universal guard release different positions
    /// upstream.
    pub(crate) fn durable(&self, covered: impl Fn(u64) -> Option<bool>) -> Option<TileGuard> {
        let mut state = self.state();
        let mut covered_release = None;
        while state
            .pending
            .front()
            .is_some_and(|(tokens, _)| all_covered(tokens, &covered))
        {
            covered_release = state.pending.pop_front().map(|(_, issued)| issued);
        }
        debug_assert!(
            covered_release
                .as_ref()
                .is_none_or(|release| state.issued.subsumes(release)),
            "a gate passes on only what its holder was issued: {covered_release:?} past {:?}",
            state.issued
        );
        let release = covered_release.filter(|issued| *issued != state.forwarded)?;
        state.forwarded = release.clone();
        Some(release)
    }
}

/// Whether durable records cover a release resting on `tokens`: each resolved and covered. A
/// release resting on no token was issued outside every operation and is never covered.
fn all_covered(tokens: &[u64], covered: &impl Fn(u64) -> Option<bool>) -> bool {
    !tokens.is_empty() && tokens.iter().all(|token| covered(*token) == Some(true))
}

#[cfg(test)]
mod tests {
    use super::{ReleaseGate, all_covered};
    use crate::interpreter::{FunctionGuard, Predicate, TileGuard, Value};

    #[test]
    fn a_release_resting_on_no_operation_is_never_covered() {
        assert!(!all_covered(&[], &|_| Some(true)));
        assert!(all_covered(&[1, 2], &|_| Some(true)));
        assert!(
            !all_covered(&[1, 2], &|token| (token == 1).then_some(true)),
            "a token not resolved yet holds the release"
        );
    }

    fn through(last: u64) -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(Predicate::at_or_below(Value::UInt(
            last,
        ))))
    }

    #[test]
    fn a_gate_passes_on_what_the_durable_operations_issued() {
        let tiling = crate::interpreter::Tiling::data_function(
            crate::interpreter::Extent::Base(crate::interpreter::BaseType::UInt),
            crate::interpreter::Tiling::Scalar(crate::interpreter::Extent::Base(
                crate::interpreter::BaseType::Int,
            )),
        );
        let gate = ReleaseGate::new(tiling.clone(), tiling.empty_guard());
        gate.issue(&through(3), vec![0]);
        gate.issue(&through(7), vec![1]);
        gate.issue(&through(9), vec![2]);
        gate.issue(&through(11), vec![2]);
        let durable = |through: u64| move |token: u64| Some(token <= through);
        assert_eq!(gate.durable(durable(0)), Some(through(3)));
        assert_eq!(
            gate.durable(durable(0)),
            None,
            "a gate passes a region on once"
        );
        assert_eq!(
            gate.durable(|token| (token == 0).then_some(true)),
            None,
            "a release waits for every earlier one"
        );
        assert_eq!(gate.durable(durable(1)), Some(through(7)));
        assert_eq!(
            gate.issued(),
            through(11),
            "what no durable operation issued stays issued and held"
        );
        assert!(gate.holds());
        assert_eq!(
            gate.durable(durable(2)),
            Some(through(11)),
            "an operation's later release replaces its earlier one"
        );
        assert!(!gate.holds());
        gate.issue(&through(13), vec![3, 9]);
        assert_eq!(
            gate.durable(durable(3)),
            None,
            "a release waits for every operation it rests on"
        );
        assert_eq!(gate.durable(durable(9)), Some(through(13)));
        gate.issue(&through(15), Vec::new());
        assert_eq!(
            gate.durable(durable(9)),
            None,
            "a release outside every operation stays held"
        );
    }

    /// A gate starts holding what its holder's consumer had released, and passes on only a
    /// release past it. A release that covers the whole tiling closes to the universal guard, the
    /// form the holder reads.
    #[test]
    fn a_gate_starts_at_its_release_and_closes_a_covering_release_to_universal() {
        let tiling = crate::interpreter::Tiling::data_function(
            crate::interpreter::Extent::Base(crate::interpreter::BaseType::UInt),
            crate::interpreter::Tiling::Scalar(crate::interpreter::Extent::Base(
                crate::interpreter::BaseType::Int,
            )),
        );
        let gate = ReleaseGate::new(tiling.clone(), through(3));
        assert!(!gate.holds(), "the starting release is passed on already");
        gate.issue(&through(2), vec![0]);
        assert_eq!(
            gate.durable(|_| Some(true)),
            None,
            "a release within the starting one passes nothing on"
        );
        gate.issue(&tiling.universal_guard(), vec![1]);
        assert_eq!(gate.issued(), tiling.universal_guard());
        assert_eq!(gate.durable(|_| Some(true)), Some(tiling.universal_guard()));
        assert_eq!(gate.forwarded(), tiling.universal_guard());
    }
}
