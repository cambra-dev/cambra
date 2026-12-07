//! The release gate: what keeps a data holder from reclaiming a released region before the
//! checkpoints that cover the release are durable (`docs/durability.md`, "Checkpoints").

use std::collections::VecDeque;
use std::sync::{PoisonError, RwLock, RwLockReadGuard, RwLockWriteGuard};

use crate::interpreter::{TileGuard, Tiling};

/// The releases a data holder has been issued, each tagged with the tokens of the operations it
/// rests on, and which of them the run has passed on. [`issue`](Self::issue) holds a release, and
/// [`durable`](Self::durable) answers what the holder may reclaim once durable records cover the
/// operations behind it. No operator sees it.
pub(crate) struct ReleaseGate {
    // shared-state-ok: the gate's own record, which a release and the run's forward reach on any
    // worker thread; no operator reads it. A pull of the holder only reads it, so concurrent pulls
    // share the lock.
    state: RwLock<GateState>,
}

struct GateState {
    /// One entry per release, in issue order: what the holder had been issued through that release,
    /// with the tokens of the operations it rests on. Each entry is at least the one before it. The
    /// last entry is everything the holder has been issued ([`issued`](GateState::issued)). An entry
    /// resting on no token is never covered ([`all_covered`]), so it holds the gate for good.
    pending: VecDeque<(Vec<u64>, TileGuard)>,
    /// What the gate has passed on to the holder: the starting release, then the last entry
    /// [`durable`](ReleaseGate::durable) took off `pending`. With `pending` empty, it is everything
    /// the holder has been issued.
    forwarded: TileGuard,
}

impl GateState {
    /// Every release the holder has been issued, united and closed over its tiling.
    fn issued(&self) -> &TileGuard {
        self.pending
            .back()
            .map_or(&self.forwarded, |(_, issued)| issued)
    }
}

impl ReleaseGate {
    /// A gate on a holder whose consumer has released `released`.
    pub(crate) fn new(released: TileGuard) -> Self {
        Self {
            state: RwLock::new(GateState {
                pending: VecDeque::new(),
                forwarded: released,
            }),
        }
    }

    fn read(&self) -> RwLockReadGuard<'_, GateState> {
        self.state.read().unwrap_or_else(PoisonError::into_inner)
    }

    fn write(&self) -> RwLockWriteGuard<'_, GateState> {
        self.state.write().unwrap_or_else(PoisonError::into_inner)
    }

    /// Hold `guard`, a release issued to the holder over `tiling`. What the holder has been issued
    /// accumulates it as a producer's `obsolete_guard` does, closed over `tiling`, so a region
    /// covering everything reads as universal.
    ///
    /// `tokens` are those of the operations it rests on
    /// (`capture::current`).
    pub(crate) fn issue(&self, guard: &TileGuard, tiling: &Tiling, tokens: Vec<u64>) {
        let mut state = self.write();
        let issued = state.issued().union(guard).closed_over(tiling);
        match state.pending.back_mut() {
            Some((last, latest)) if !tokens.is_empty() && *last == tokens => *latest = issued,
            _ => state.pending.push_back((tokens, issued)),
        }
    }

    /// Everything the holder has been issued.
    pub(crate) fn issued(&self) -> TileGuard {
        self.read().issued().clone()
    }

    /// Whether the holder has been issued a release the gate has not passed on.
    #[cfg(test)]
    pub(crate) fn holds(&self) -> bool {
        let state = self.read();
        *state.issued() != state.forwarded
    }

    /// What the gate has passed on to the holder: everything the holder has reclaimed.
    pub(crate) fn forwarded(&self) -> TileGuard {
        self.read().forwarded.clone()
    }

    /// Whether [`durable`](Self::durable) would pass a release on with `covered` as it answers
    /// now: the latest release whose tokens, and every earlier release's, `covered` answers
    /// durable differs from what the gate has passed on.
    pub(crate) fn advances(&self, covered: impl Fn(u64) -> bool) -> bool {
        let state = self.read();
        state
            .pending
            .iter()
            .take_while(|(tokens, _)| all_covered(tokens, &covered))
            .last()
            .is_some_and(|(_, issued)| *issued != state.forwarded)
    }

    /// Take off the gate the releases at its front that `covered` answers durable and that pass
    /// nothing on, each equal to what the gate has passed on. The gate passes nothing on here, so
    /// the holder needs no operation for it.
    pub(crate) fn drain_unchanged(&self, covered: impl Fn(u64) -> bool) {
        let mut state = self.write();
        while let Some((tokens, issued)) = state.pending.front()
            && all_covered(tokens, &covered)
            && *issued == state.forwarded
        {
            state.pending.pop_front();
        }
    }

    /// The release to pass on to the holder: what it had been issued at the latest release whose
    /// tokens, and every earlier release's, `covered` answers durable, where that differs from what
    /// the gate has passed on.
    ///
    /// The comparison is by form, not by region: a holder can read a region from its form, as
    /// `MapResultWithSource` releases a source position only from a guard over its component, so
    /// a union that covers every position and the universal guard release different positions
    /// upstream.
    pub(crate) fn durable(&self, covered: impl Fn(u64) -> bool) -> Option<TileGuard> {
        let mut state = self.write();
        // What the holder had been issued before the drain, which the debug check below bounds the
        // release by: the drain can empty `pending`, after which `issued` reads `forwarded`.
        let issued = cfg!(debug_assertions).then(|| state.issued().clone());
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
                .zip(issued.as_ref())
                .is_none_or(|(release, issued)| issued.subsumes(release)),
            "a gate passes on only what its holder was issued: {covered_release:?} past {issued:?}",
        );
        let release = covered_release?;
        if release == state.forwarded {
            return None;
        }
        state.forwarded = release.clone();
        Some(release)
    }
}

/// Whether durable records cover a release resting on `tokens`: each covered. A
/// release resting on no token was issued outside every operation and is never covered.
fn all_covered(tokens: &[u64], covered: &impl Fn(u64) -> bool) -> bool {
    !tokens.is_empty() && tokens.iter().all(|token| covered(*token))
}

#[cfg(test)]
mod tests {
    use super::{ReleaseGate, all_covered};
    use crate::interpreter::{FunctionGuard, Predicate, TileGuard, Value};

    #[test]
    fn a_release_resting_on_no_operation_is_never_covered() {
        assert!(!all_covered(&[], &|_| true));
        assert!(all_covered(&[1, 2], &|_| true));
        assert!(
            !all_covered(&[1, 2], &|token| token == 1),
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
        let gate = ReleaseGate::new(tiling.empty_guard());
        gate.issue(&through(3), &tiling, vec![0]);
        gate.issue(&through(7), &tiling, vec![1]);
        gate.issue(&through(9), &tiling, vec![2]);
        gate.issue(&through(11), &tiling, vec![2]);
        let durable = |through: u64| move |token: u64| token <= through;
        assert_eq!(gate.durable(durable(0)), Some(through(3)));
        assert_eq!(
            gate.durable(durable(0)),
            None,
            "a gate passes a region on once"
        );
        assert_eq!(
            gate.durable(|token| token != 1),
            None,
            "a covered release waits for an uncovered release issued before it"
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
        gate.issue(&through(13), &tiling, vec![3, 9]);
        assert_eq!(
            gate.durable(durable(3)),
            None,
            "a release waits for every operation it rests on"
        );
        assert_eq!(gate.durable(durable(9)), Some(through(13)));
        gate.issue(&through(15), &tiling, Vec::new());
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
        let gate = ReleaseGate::new(through(3));
        assert!(!gate.holds(), "the starting release is passed on already");
        gate.issue(&through(2), &tiling, vec![0]);
        assert_eq!(
            gate.durable(|_| true),
            None,
            "a release within the starting one passes nothing on"
        );
        gate.issue(&tiling.universal_guard(), &tiling, vec![1]);
        assert!(gate.advances(|_| true));
        assert_eq!(gate.issued(), tiling.universal_guard());
        assert_eq!(gate.durable(|_| true), Some(tiling.universal_guard()));
        assert_eq!(gate.forwarded(), tiling.universal_guard());
    }

    /// A covered release equal to what the gate has passed on advances nothing, as a repeated
    /// release does: the drain takes it off without passing anything on, and a release past it
    /// advances the gate.
    #[test]
    fn a_repeated_release_drains_without_advancing() {
        let tiling = crate::interpreter::Tiling::data_function(
            crate::interpreter::Extent::Base(crate::interpreter::BaseType::UInt),
            crate::interpreter::Tiling::Scalar(crate::interpreter::Extent::Base(
                crate::interpreter::BaseType::Int,
            )),
        );
        let gate = ReleaseGate::new(through(3));
        gate.issue(&through(3), &tiling, vec![0]);
        gate.issue(&through(2), &tiling, vec![1]);
        let covered = |_| true;
        assert!(
            !gate.advances(covered),
            "a repeated release passes nothing on"
        );
        gate.drain_unchanged(covered);
        assert!(
            gate.read().pending.is_empty(),
            "draining removes covered entries that repeat the forwarded guard"
        );
        assert!(!gate.holds() && gate.durable(covered).is_none());
        gate.issue(&through(5), &tiling, vec![2]);
        assert!(!gate.advances(|token| token < 2));
        assert!(gate.advances(covered));
        assert_eq!(gate.durable(covered), Some(through(5)));
    }
}
