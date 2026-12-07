//! The redelivery of a recovered round's or attempt's rows to the body readers whose records took
//! less than the holder in front of them (`docs/durability.md`, "Recovery").

use super::*;

impl Offered {
    /// Whether a region [`Body::deliver_again`] gave a reader is not queued yet.
    pub(in crate::interpreter::dispatcher) fn redelivery_waits(&self) -> bool {
        !self.redelivered.is_empty()
    }

    /// Remove the redelivered regions at `queued`, the ascending indices and readers that
    /// [`Body::ready_redelivered`] answered, once they are queued. The scope's schedule or phase
    /// lock is held from that answer through this call, and every write of
    /// [`redelivered`](Self::redelivered) takes it, so the indices still name those regions.
    pub(in crate::interpreter::dispatcher) fn remove_redelivered(
        &mut self,
        queued: &[(usize, PipelineId)],
    ) {
        debug_assert!(
            queued.windows(2).all(|pair| pair[0].0 < pair[1].0),
            "the queued indices ascend: {:?}",
            queued.iter().map(|(at, _)| at).collect::<Vec<_>>()
        );
        for &(at, reader) in queued.iter().rev() {
            let (removed, _) = self.redelivered.remove(at);
            debug_assert_eq!(
                removed.0, reader.0,
                "the redelivered regions do not change between their answer and their removal"
            );
        }
    }
}

impl Body {
    /// Give each inner reader the region its holder states and the reader's input has not
    /// released, where the driver has not stepped since a restore
    /// ([`Drive::emitted_before_restore`]). The driver's consume of a row it emitted before
    /// the restore pushes nothing new, and a holder's consume pushes only what it newly states, so
    /// no push reaches a reader whose record took less than its holder's. The walk starts at the
    /// driver and goes on through each reader whose input has released what it reads. A reader
    /// given a region pushes on what it takes. `guard`, where given, is a region of the driver's
    /// output that its rendering may not state yet: a loop round's position. The rule is the
    /// [durability](crate::interpreter::durability) module's, on deliveries.
    ///
    /// The regions wait in [`Offered::redelivered`] until the scope queues them
    /// ([`ready_redelivered`](Self::ready_redelivered)).
    pub(in crate::interpreter::dispatcher) fn deliver_again(&self, guard: Option<&TileGuard>) {
        let mut given = Vec::new();
        let count = self.members.len();
        let drive = self.driver;
        let mut reached = vec![false; count];
        reached[drive.0] = true;
        let mut holders = vec![drive];
        while let Some(holder) = holders.pop() {
            let readers: Vec<PipelineId> = (0..count)
                .map(PipelineId)
                .filter(|&reader| !reached[reader.0] && self.reads[reader.0].contains(&holder.0))
                .collect();
            if readers.is_empty() {
                continue;
            }
            for (reader, row) in self.stated_to(holder, guard, &readers) {
                if reached[reader.0] {
                    continue;
                }
                reached[reader.0] = true;
                // A nested loop that has not decided the round's whole row takes it from
                // `round_on`, and its own drive reads its source again. One that has decided it
                // runs no request for it and pushes nothing, and its store's push of the row
                // reached a process before the restore, so it holds the row for its readers. Only
                // a loop's round has nested loops to ask: a transaction writer's body holds none
                // (`ScopeRuns::install_transaction`), and its attempt names no position.
                if let Member::Scope(_) = &self.members[reader.0] {
                    debug_assert!(
                        guard.is_some(),
                        "a body with a nested loop redelivers a round's position"
                    );
                    let mut decided = false;
                    if let Some(guard) = guard {
                        self.reach(reader, &mut |breaker, input| {
                            debug_assert!(
                                guard.check_from(&breaker.input_tiling(input)),
                                "a round's position names rows of a nested loop's input: \
                                 {guard:?}"
                            );
                            decided = guard_covers(&breaker.input_released(input), guard)
                        });
                    }
                    if decided {
                        holders.push(reader);
                    }
                    continue;
                }
                let mut released = false;
                self.reach(reader, &mut |breaker, input| {
                    released = guard_covers(&breaker.input_released(input), &row)
                });
                if released {
                    // The reader holds what it reads, and a reader behind it may not.
                    holders.push(reader);
                } else {
                    given.push((self.global(reader), row));
                }
            }
        }
        let mut offered = self.offers.lock().unwrap_or_else(PoisonError::into_inner);
        debug_assert!(
            !offered.redelivery_waits(),
            "the step before a round or an attempt waits until every redelivered region is queued"
        );
        offered.redelivered = given;
    }

    /// The regions [`deliver_again`](Self::deliver_again) gave readers that may be queued now,
    /// with their indices in [`Offered::redelivered`]: those whose reader's reads are all
    /// quiescent and that no other waiting region is upstream of. A waiting region is no package
    /// yet, so the pipeline it is for reads as quiescent until it is queued. A reader that also
    /// reads a pipeline the same redelivery feeds waits until that pipeline has consumed its region
    /// and pushed: in a body where 10 reads 9, 11 reads 10, and 12 reads 9, 10 and 11, a region
    /// given to 12 waits until 10 and 11 have consumed theirs. If its region were queued with
    /// theirs, 12 could consume first, read part of the row from 11, and leave the position
    /// undecided. The caller queues the regions once it has released the store
    /// (`src/interpreter/design-dispatcher.md`, "Bodies on workers") and then removes them
    /// ([`Offered::remove_redelivered`]), so the body's step waits until every region is queued.
    pub(in crate::interpreter::dispatcher) fn ready_redelivered(
        &self,
        dispatcher: &Dispatcher,
    ) -> Vec<(usize, PipelineId, TileGuard)> {
        let offered = self.offers.lock().unwrap_or_else(PoisonError::into_inner);
        let waiting = &offered.redelivered;
        #[cfg(debug_assertions)]
        for &(reader, _) in waiting {
            self.check_redelivered_reads(dispatcher, reader);
        }
        // Each waiting reader's reads are read once: workers change them meanwhile, and the
        // check below holds only against the same reading the choice used.
        let quiescent: Vec<bool> = waiting
            .iter()
            .map(|&(reader, _)| {
                dispatcher.quiescent(dispatcher.infos[reader.0].reads.iter().copied())
            })
            .collect();
        let ready: Vec<(usize, PipelineId, TileGuard)> = waiting
            .iter()
            .enumerate()
            .filter(|&(at, &(reader, _))| {
                let behind = |pipeline: PipelineId| {
                    pipeline.0 != reader.0 && dispatcher.reads_through(reader, pipeline)
                };
                !waiting.iter().any(|&(other, _)| behind(other)) && quiescent[at]
            })
            .map(|(at, (reader, region))| (at, *reader, region.clone()))
            .collect();
        // A waiting region that no other waiting region is upstream of waits only for its reads.
        // So a pass that queues none while every waiting reader's reads are quiescent has two
        // regions each upstream of the other, and none would ever be queued.
        debug_assert!(
            !ready.is_empty() || quiescent.iter().any(|quiet| !quiet) || waiting.is_empty(),
            "a pass over waiting redelivered regions queues one, or a waiting reader's reads have \
             work left: {:?}",
            waiting
                .iter()
                .map(|(reader, _)| reader.0)
                .collect::<Vec<_>>()
        );
        ready
    }

    /// Check that a region waiting for `reader` can be queued: the scope's own pipeline has the
    /// request's package outstanding until the request completes, so a reader that read it,
    /// directly or through other pipelines, would never find its reads quiescent.
    #[cfg(debug_assertions)]
    fn check_redelivered_reads(&self, dispatcher: &Dispatcher, reader: PipelineId) {
        let pipeline = self.attached().pipeline;
        debug_assert!(
            !dispatcher.reads_through(reader, pipeline),
            "redelivered reader {} reads its scope's pipeline {}",
            reader.0,
            pipeline.0
        );
    }

    /// Whether a region [`deliver_again`](Self::deliver_again) gave a reader is not queued yet.
    pub(in crate::interpreter::dispatcher) fn redelivery_waits(&self) -> bool {
        self.offers
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .redelivery_waits()
    }

    /// What `holder` states, as each of `readers` reads it: where the holder's push of the region
    /// its breaker states complete lands on each. The driver's region also names `guard`.
    fn stated_to(
        &self,
        holder: PipelineId,
        guard: Option<&TileGuard>,
        readers: &[PipelineId],
    ) -> Vec<(PipelineId, TileGuard)> {
        let mut consumer = None;
        let mut stated = None;
        self.reach(holder, &mut |breaker, _| {
            let producer = breaker.as_producer();
            stated = producer.map(|producer| producer.complete());
            consumer = producer.and_then(|producer| producer.base().downstream.clone());
        });
        let mut stated = stated.expect("a holder that pipelines read is a producer");
        if holder.0 == self.driver.0
            && let Some(guard) = guard
        {
            stated = stated.union(guard);
        }
        if stated.is_empty() {
            return Vec::new();
        }
        let consumer = consumer.expect("a holder that pipelines read pushes to them");
        let region = Projection::of(&stated)
            .unwrap_or_else(|why| panic!("a holder states a projection of its keys: {why}"));
        let mut landing = Landing::probe(self.global(holder));
        crate::interpreter::notifications::notify_shared(&consumer, &region, &mut landing);
        let arrivals = landing.arrivals();
        let mut landed: Vec<(PipelineId, TileGuard)> = Vec::new();
        for &reader in readers {
            let global = self.global(reader).0;
            let row = arrivals
                .iter()
                .filter(|arrival| arrival.pipeline.0 == global)
                .map(|arrival| arrival.guard.clone())
                .reduce(|left, right| left.union(&right));
            if let Some(row) = row {
                landed.push((reader, row));
            }
        }
        landed
    }
}
