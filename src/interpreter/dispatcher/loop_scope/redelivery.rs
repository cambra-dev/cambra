//! The redelivery of a recovered round's or attempt's rows to the body readers whose records took
//! less than the holder in front of them (`docs/durability.md`, "Recovery").

use super::*;

impl Body {
    /// Give each inner reader the region its holders state and the reader's input has not
    /// released. A transaction attempt calls it where the drive has not stepped since a restore
    /// (`Drive::emitted_before_restore`), and a loop's first round under a plan where it runs a
    /// position emitted before the plan. The driver's consume of a row it emitted before the
    /// restore pushes nothing new, and a holder's consume pushes only what it newly states, so no
    /// push reaches a reader whose record took less than its holder's. `guard`, where given, is a
    /// region of the driver's output that its rendering may not state yet: a loop round's
    /// position. The rule is the [durability](crate::interpreter::durability) module's, on
    /// deliveries.
    ///
    /// The walk starts at the driver and goes on through each reader whose input has released
    /// everything that has arrived at it. Each holder is visited once, so each edge from a holder
    /// to a reader is examined once. A reader that reads several holders holds what it reads only
    /// where its input has released every arrival: the holders' regions can land on disjoint parts
    /// of its input, as the arms of a tagged union do, and its input may have released one part
    /// and not the other. A reader short of any arrival takes the union of the arrivals its input
    /// has not released, and no arrival it has released: after a release the reader requests
    /// nothing in the released region again (`src/interpreter/design-operators.md`, "The release
    /// contract"). A reader that has become a holder and is then found short of a later arrival
    /// also takes the arrivals it is short of; its readers already walked hold what it states of
    /// the arrivals it had released.
    ///
    /// The body holds the regions until [`take_ready_redelivered`](Self::take_ready_redelivered)
    /// takes them for dispatch.
    pub(in crate::interpreter::dispatcher) fn deliver_again(&mut self, guard: Option<&TileGuard>) {
        let count = self.members.len();
        let drive = self.driver;
        // Per local reader: the union of the arrivals its input has not released, `None` while
        // its input has released every arrival.
        let mut short: Vec<Option<TileGuard>> = vec![None; count];
        let mut holding = vec![false; count];
        holding[drive.0] = true;
        let mut given: Vec<(PipelineId, TileGuard)> = Vec::new();
        let mut holders = vec![drive];
        while let Some(holder) = holders.pop() {
            let readers: Vec<PipelineId> = (0..count)
                .map(PipelineId)
                .filter(|&reader| reader.0 != drive.0 && self.reads[reader.0].contains(&holder.0))
                .collect();
            if readers.is_empty() {
                continue;
            }
            for (reader, row) in self.stated_to(holder, guard, &readers) {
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
                    if decided && !holding[reader.0] {
                        holding[reader.0] = true;
                        holders.push(reader);
                    }
                    continue;
                }
                // The input has released the union of the arrivals exactly where it has released
                // each one, so each is checked as it lands.
                let mut released = false;
                self.reach(reader, &mut |breaker, input| {
                    released = guard_covers(&breaker.input_released(input), &row)
                });
                if !released {
                    short[reader.0] = Some(match short[reader.0].take() {
                        Some(before) => before.union(&row),
                        None => row,
                    });
                }
                let Some(region) = short[reader.0].clone() else {
                    // The reader holds what it reads, and a reader behind it may not.
                    if !holding[reader.0] {
                        holding[reader.0] = true;
                        holders.push(reader);
                    }
                    continue;
                };
                match given.iter_mut().find(|(at, _)| at.0 == reader.0) {
                    Some((_, taken)) => *taken = region,
                    None => given.push((reader, region)),
                }
            }
        }
        debug_assert!(
            !self.redelivery_waits(),
            "the step before a round or an attempt waits until every redelivered region is queued"
        );
        self.redelivered = given
            .into_iter()
            .map(|(reader, region)| (self.global(reader), region))
            .collect();
    }

    /// Take the regions from [`deliver_again`](Self::deliver_again) whose readers' inputs are all
    /// quiescent and which have no waiting region upstream. A waiting region is no package
    /// yet, so the pipeline it is for reads as quiescent until it is queued. A reader that also
    /// reads a pipeline the same redelivery feeds waits until that pipeline has consumed its region
    /// and pushed: in a body where 10 reads 9, 11 reads 10, and 12 reads 9, 10 and 11, a region
    /// given to 12 waits until 10 and 11 have consumed theirs. If its region were queued with
    /// theirs, 12 could consume first, read part of the row from 11, and leave the position
    /// undecided. Select against all waiting regions before moving any of them.
    pub(in crate::interpreter::dispatcher) fn take_ready_redelivered(
        &mut self,
        dispatcher: &Dispatcher,
    ) -> Vec<(PipelineId, TileGuard)> {
        let waiting = &self.redelivered;
        if waiting.is_empty() {
            return Vec::new();
        }
        let mut selected = Vec::with_capacity(waiting.len());
        let mut all_quiescent = true;
        for &(reader, _) in waiting {
            #[cfg(debug_assertions)]
            self.check_redelivered_reads(dispatcher, reader);
            // Workers can change the inputs. Use the same observation for selection and the check.
            let quiet = dispatcher.quiescent(dispatcher.infos[reader.0].reads.iter().copied());
            all_quiescent &= quiet;
            selected.push(
                quiet
                    && !waiting.iter().any(|&(other, _)| {
                        other.0 != reader.0 && dispatcher.reads_through(reader, other)
                    }),
            );
        }
        // A waiting region that no other waiting region is upstream of waits only for its reads.
        // So a pass that queues none while every waiting reader's reads are quiescent has two
        // regions each upstream of the other, and none would ever be queued.
        debug_assert!(
            selected.contains(&true) || !all_quiescent,
            "a pass over waiting redelivered regions queues one, or a waiting reader's reads have \
             work left: {:?}",
            waiting
                .iter()
                .map(|(reader, _)| reader.0)
                .collect::<Vec<_>>()
        );
        let mut selected = selected.into_iter();
        self.redelivered
            .extract_if(.., |_| {
                selected
                    .next()
                    .expect("one readiness flag per waiting region")
            })
            .collect()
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
        !self.redelivered.is_empty()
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
