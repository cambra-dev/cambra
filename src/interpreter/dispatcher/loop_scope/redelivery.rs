//! The delivery of what restored breakers owe the body's readers whose records took less than the
//! breaker in front of them (`docs/durability.md`, "Redelivery after a restore").

use super::*;

impl Body {
    /// Deliver what each inner breaker restored from its record owes its readers
    /// ([`ProducerBase::take_owed`](crate::interpreter::tile_operators::ProducerBase::take_owed)):
    /// each reader takes the part of each owed region that lands on it and that its input has not
    /// released. A loop's round and a transaction's attempt call it before they queue their
    /// packages. Recovery seeds an owed region once, and this takes it, so each is delivered at most
    /// once in a run, whichever plan's round takes it.
    ///
    /// The delivery and a push of the breaker are ordered by the breaker's pipeline's record of
    /// its pushes, not by quiescence: a nested loop's retry can run while a loop opens a request.
    /// Under that record's lock the delivery takes the part of the owed region the pipeline has
    /// not pushed in this plan and records it as pushed ([`Dispatcher::record_unpushed`]), so the
    /// delivery and every push name disjoint regions. The pushed part reached the readers already.
    ///
    /// A reader whose input has released an arrival holds it, and takes nothing of it. A reader
    /// short of any part of an arrival takes the whole arrival: its input reads nothing of the
    /// released part again (`src/interpreter/design-operators.md`, "The release contract"). This
    /// filter, not the owed region, leaves out what each reader released. A reader whose own record
    /// holds less than the breaker in front of it owes its readers none of what it lacks, since its
    /// final guard leaves it out; the push of its consume of the delivered region carries it on. So
    /// each breaker answers for its own readers, and no walk from the drive is needed.
    ///
    /// A nested loop's scope takes no package from this: the rows the breakers it reads state are
    /// offered to it when the body is planned ([`offer_stated_rows`](Self::offer_stated_rows)). Its
    /// store owes its own readers what its record decided.
    ///
    /// The body holds the regions until [`take_ready_redelivered`](Self::take_ready_redelivered)
    /// takes them for dispatch.
    pub(in crate::interpreter::dispatcher) fn deliver_owed(&mut self, dispatcher: &Dispatcher) {
        debug_assert!(
            !self.redelivery_waits(),
            "the step before a round or an attempt waits until every redelivered region is queued"
        );
        let count = self.members.len();
        let mut given: Vec<(PipelineId, TileGuard)> = Vec::new();
        for holder in (0..count).map(PipelineId) {
            let mut owed = None;
            self.reach(holder, &mut |breaker, _| {
                let Some(producer) = breaker.as_producer() else {
                    return;
                };
                // A breaker whose state a round rebuilds, as a transaction writer's at each
                // attempt, can hold less than recovery left it holding. What it no longer holds it
                // pushes again once it holds it again.
                owed = producer.base().take_owed().map(|owed| {
                    let held = spelled_part(&producer.final_guard())
                        .unwrap_or_else(|| producer.tiling().empty_guard());
                    owed.intersect(&held)
                });
            });
            let Some(owed) = owed else {
                continue;
            };
            let owed = dispatcher.record_unpushed(self.global(holder), &owed);
            if owed.is_empty() {
                continue;
            }
            for (reader, row) in self.landed(holder, &owed) {
                if matches!(self.members[reader.0], Member::Scope(_)) {
                    continue;
                }
                let mut released = false;
                self.reach(reader, &mut |breaker, input| {
                    released = guard_covers(&breaker.input_released(input), &row)
                });
                if released {
                    continue;
                }
                match given.iter_mut().find(|(at, _)| at.0 == reader.0) {
                    Some((_, taken)) => *taken = taken.union(&row),
                    None => given.push((reader, row)),
                }
            }
        }
        self.redelivered = given
            .into_iter()
            .map(|(reader, region)| (self.global(reader), region))
            .collect();
    }

    /// Take the regions from [`deliver_owed`](Self::deliver_owed) whose readers' inputs are all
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

    /// Whether a region [`deliver_owed`](Self::deliver_owed) gave a reader is not queued yet.
    pub(in crate::interpreter::dispatcher) fn redelivery_waits(&self) -> bool {
        !self.redelivered.is_empty()
    }

    /// Where `region`, a region of `holder`'s output, lands on each pipeline that reads it, by
    /// local id: the arrivals a push of it through the holder's consumer would queue for each.
    fn landed(&self, holder: PipelineId, region: &TileGuard) -> Vec<(PipelineId, TileGuard)> {
        let mut consumer = None;
        self.reach(holder, &mut |breaker, _| {
            consumer = breaker
                .as_producer()
                .and_then(|producer| producer.base().downstream.clone());
        });
        let consumer = consumer.expect("a holder that pipelines read pushes to them");
        let region = Projection::of(region)
            .unwrap_or_else(|why| panic!("an owed region is a projection of its keys: {why}"));
        let mut landing = Landing::probe(self.global(holder));
        crate::interpreter::notifications::notify_shared(&consumer, &region, &mut landing);
        let base = self.attached().base;
        let mut landed: Vec<(PipelineId, TileGuard)> = Vec::new();
        for arrival in landing.arrivals() {
            // The delivery records the whole region as the holder's push, so an arrival outside
            // the body would be recorded and never delivered.
            let local = arrival
                .pipeline
                .0
                .checked_sub(base)
                .filter(|&local| local < self.members.len());
            debug_assert!(
                local.is_some(),
                "a body breaker's readers are its body's pipelines and nested scopes: pipeline {} \
                 reads pipeline {}",
                arrival.pipeline.0,
                self.global(holder).0
            );
            let Some(local) = local else {
                continue;
            };
            let reader = PipelineId(local);
            match landed.iter_mut().find(|(at, _)| at.0 == reader.0) {
                Some((_, row)) => *row = row.union(&arrival.guard),
                None => landed.push((reader, arrival.guard)),
            }
        }
        landed
    }
}
