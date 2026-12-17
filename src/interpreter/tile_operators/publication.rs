//! A producer announces each region once per subscription. A new plan starts
//! with a fresh publisher even when it reuses the producer after recovery.
use super::*;
use crate::interpreter::dispatcher::Output;

pub(crate) struct Publisher {
    pub(crate) output: Output,
    // shared-state-ok: concurrent workers publish one producer's output in reservation order.
    announced: Mutex<Option<TileGuard>>,
}

impl Publisher {
    pub(crate) fn new(output: Output) -> Self {
        Self {
            output,
            announced: Mutex::default(),
        }
    }

    fn offer(
        &self,
        pushes: &mut Pushes<'_>,
        port: usize,
        offered: &TileGuard,
        advance: impl FnOnce(&TileGuard, &TileGuard) -> TileGuard,
        obsolete: Option<&TileGuard>,
        cut: impl FnOnce(&TileGuard, usize) -> Vec<TileGuard>,
    ) {
        let tiling = &self.output.tiling;
        debug_assert!(
            offered.check_from(tiling),
            "completion uses its output's coordinates"
        );
        let mut announced = self
            .announced
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        let region = match &*announced {
            Some(before) => guard_minus(offered, before),
            None => offered.clone(),
        };
        if region.is_empty() {
            return;
        }
        let complete = match &*announced {
            Some(before) => advance(before, &region),
            None => offered.clone(),
        };
        let terminal = complete.is_universal();
        *announced = Some(complete);
        pushes.deliver(port, terminal, |rows| {
            // A concurrent terminal snapshot can reserve only after this delivery counts.
            drop(announced);
            let region = match obsolete {
                Some(obsolete) => for_delivery(region, obsolete, tiling),
                None => region,
            };
            if region.is_empty() {
                return Vec::new();
            }
            let morsels = cut(&region, rows);
            debug_assert!(
                partition_gap(&region, &morsels).is_none(),
                "the morsels of a pushed guard partition it: {}",
                partition_gap(&region, &morsels).unwrap_or_default()
            );
            morsels
        });
    }
}

impl Pushes<'_> {
    /// Reserves the newly completed region a projection can name. The publication lock
    /// makes concurrent reservations disjoint. The producer filters released rows
    /// after reservation and cuts the remainder into morsels.
    ///
    /// # Panics
    ///
    /// Panics if [`guard_minus`] cannot express the exact difference. Debug builds also
    /// check that the morsels partition the region for delivery ([`partition_gap`]).
    pub fn push_final<B: BreakingProducer + ?Sized>(&mut self, breaker: &B) {
        if !self.has_readers() || breaker.base().downstream.is_none() {
            return;
        }
        // A collection field of a record can be complete through only some rows.
        // A later snapshot includes any completion a projection cannot yet name.
        // Finish checks that the entire region has a spelling.
        let complete = breaker.complete();
        let spelled = spelled_part(&complete).unwrap_or_else(|| breaker.tiling().empty_guard());
        self.set_unspelled(Projection::of(&complete).is_err() && !complete.is_empty());
        self.snapshot(
            0,
            &spelled,
            Some(&breaker.obsolete_guard()),
            |guard, rows| breaker.morsels(guard, rows),
        );
    }

    /// Reserve exactly the newly visible region. A terminal reservation
    /// closes its feed only after all older reservations have also landed.
    pub fn publish(
        &mut self,
        port: usize,
        complete: &TileGuard,
        cut: impl FnOnce(&TileGuard, usize) -> Vec<TileGuard>,
    ) {
        self.snapshot(port, complete, None, cut);
    }

    pub(crate) fn snapshot(
        &mut self,
        port: usize,
        complete: &TileGuard,
        obsolete: Option<&TileGuard>,
        cut: impl FnOnce(&TileGuard, usize) -> Vec<TileGuard>,
    ) {
        if !self.has_readers() {
            return;
        }
        self.output(port).offer(self, port, complete, |before, _| {
            debug_assert!(
                complete.subsumes(before),
                "a growing snapshot covers every prior announcement on port {port}: {complete:?} after {before:?}"
            );
            complete.clone()
        }, obsolete, cut);
    }

    pub(crate) fn contribute(
        &mut self,
        delta: &TileGuard,
        obsolete: Option<&TileGuard>,
        cut: impl FnOnce(&TileGuard, usize) -> Vec<TileGuard>,
    ) {
        if !self.has_readers() || delta.is_empty() {
            return;
        }
        self.output(0)
            .offer(self, 0, delta, TileGuard::union, obsolete, cut);
    }

    #[cfg(test)]
    pub(crate) fn push(
        &mut self,
        guard: &TileGuard,
        cut: impl FnOnce(&TileGuard, usize) -> Vec<TileGuard>,
    ) {
        if !self.has_readers() || guard.is_empty() {
            return;
        }
        let mut fresh = false;
        self.contribute(guard, None, |delta, rows| {
            fresh = delta == guard;
            cut(delta, rows)
        });
        debug_assert!(
            fresh,
            "the reader of pipeline {} consumes each region once",
            self.pipeline_id()
        );
    }
}
