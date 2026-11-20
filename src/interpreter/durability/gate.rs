//! The release gate: what keeps a data holder from reclaiming a released region before the
//! checkpoints that cover the release are durable (`docs/durability.md`, "Checkpoints").

use std::collections::VecDeque;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, PoisonError};

use crate::interpreter::{TileGuard, Tiling};

/// The releases a data holder has been issued, each by the step it was issued in, and which of
/// them the run has passed on.
///
/// It sits in the holder's [`ProducerBase`](crate::interpreter::tile_operators::ProducerBase):
/// the holder's [`release`](crate::interpreter::tile_operators::TileProducer::release) unites the
/// guard into [`issued`](Self::issued), tags it with the step it belongs to, and returns. The run
/// passes on what the steps a durable batch covers have issued ([`durable`](Self::durable)). No
/// operator sees it.
pub(crate) struct ReleaseGate {
    /// The holder's tiling, which `issued` is closed over.
    tiling: Tiling,
    /// The step a release issued now belongs to, which the durable run advances.
    epoch: Arc<AtomicU64>,
    // shared-state-ok: the gate's own record, which a release and the run's forward reach on any
    // worker thread; no operator reads it.
    state: Mutex<GateState>,
}

struct GateState {
    /// Every release the holder has been issued, united.
    issued: TileGuard,
    /// The `issued` at the latest release of each step that issued one, in epoch order. Each is
    /// at least the one before it, since `issued` only grows.
    pending: VecDeque<(u64, TileGuard)>,
    /// What the gate has passed on to the holder.
    forwarded: TileGuard,
}

impl ReleaseGate {
    /// A gate on a holder over `tiling` that has released `taken`, whose releases belong to the
    /// step `epoch` holds when they are issued.
    pub(crate) fn new(tiling: Tiling, taken: TileGuard, epoch: Arc<AtomicU64>) -> Self {
        Self {
            tiling,
            epoch,
            state: Mutex::new(GateState {
                issued: taken.clone(),
                pending: VecDeque::new(),
                forwarded: taken,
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
    /// The epoch is read under the gate's lock, which keeps `pending` in epoch order.
    pub(crate) fn issue(&self, guard: &TileGuard) {
        let mut state = self.state();
        let epoch = self.epoch.load(Ordering::SeqCst);
        state.issued = state.issued.union(guard).closed_over(&self.tiling);
        let issued = state.issued.clone();
        match state.pending.back_mut() {
            Some((last, latest)) if *last == epoch => *latest = issued,
            back => {
                debug_assert!(
                    back.is_none_or(|(last, _)| *last < epoch),
                    "a gate's pending releases are in epoch order"
                );
                state.pending.push_back((epoch, issued));
            }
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

    /// The release to pass on to the holder once durable batches cover every step through
    /// `durable`: what the holder had been issued by the end of the latest such step, where it
    /// differs from what the gate has passed on. The comparison is by form, not by region: a
    /// holder can read a region from its form, as `MapResultWithSource` releases a source position
    /// only from a guard over its component, so a union that covers every position and the
    /// universal guard release different positions upstream.
    pub(crate) fn durable(&self, durable: u64) -> Option<TileGuard> {
        let mut state = self.state();
        let mut covered = None;
        while state
            .pending
            .front()
            .is_some_and(|(epoch, _)| *epoch <= durable)
        {
            covered = state.pending.pop_front().map(|(_, issued)| issued);
        }
        debug_assert!(
            covered
                .as_ref()
                .is_none_or(|covered| state.issued.subsumes(covered)),
            "a gate passes on only what its holder was issued: {covered:?} past {:?}",
            state.issued
        );
        let covered = covered.filter(|issued| *issued != state.forwarded)?;
        state.forwarded = covered.clone();
        Some(covered)
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;
    use std::sync::atomic::{AtomicU64, Ordering};

    use super::ReleaseGate;
    use crate::interpreter::{FunctionGuard, Predicate, TileGuard, Value};

    fn through(last: u64) -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(Predicate::at_or_below(Value::UInt(
            last,
        ))))
    }

    #[test]
    fn a_gate_passes_on_what_the_durable_steps_issued() {
        let tiling = crate::interpreter::Tiling::data_function(
            crate::interpreter::Extent::Base(crate::interpreter::BaseType::UInt),
            crate::interpreter::Tiling::Scalar(crate::interpreter::Extent::Base(
                crate::interpreter::BaseType::Int,
            )),
        );
        let epoch = Arc::new(AtomicU64::new(0));
        let gate = ReleaseGate::new(tiling.clone(), tiling.empty_guard(), epoch.clone());
        gate.issue(&through(3));
        epoch.store(1, Ordering::SeqCst);
        gate.issue(&through(7));
        epoch.store(2, Ordering::SeqCst);
        gate.issue(&through(9));
        gate.issue(&through(11));
        assert_eq!(gate.durable(0), Some(through(3)));
        assert_eq!(gate.durable(0), None, "a gate passes a region on once");
        assert_eq!(gate.durable(1), Some(through(7)));
        assert_eq!(
            gate.issued(),
            through(11),
            "what no durable step issued stays issued and held"
        );
        assert!(gate.holds());
        assert_eq!(
            gate.durable(2),
            Some(through(11)),
            "a step's later release replaces its earlier one"
        );
        assert!(!gate.holds());
    }
}
