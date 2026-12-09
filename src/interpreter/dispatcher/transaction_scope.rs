//! Transaction requests and attempts on the run's shared dispatcher.
//!
//! As for loop rounds, request and step handlers control the recurrence boundary. The
//! driver, body breakers and proposal writer are ordinary pipelines between those handlers.

use super::loop_scope::{Body, RoundWork};
use super::*;
use crate::interpreter::commit_operator::CommitProducer;
use crate::interpreter::tile_operators::{StoreBorrow, StoreCell};

/// A seed claim owns the store through its breaker call. The borrow ends before the
/// resulting pushes land, since a reader can reach the same store.
pub(super) struct ReservedSeed<'a> {
    pub(super) store: StoreBorrow<'a>,
    pub(super) input: InputId,
}

impl ReservedSeed<'_> {
    pub(super) fn reach(self, call: &mut Call<'_>) {
        call(
            self.store
                .as_breaking()
                .expect("a transaction seed breaker"),
            self.input,
        );
    }
}

#[cfg(test)]
thread_local! {
    /// The requests on this thread that ended with positions waiting for inputs
    /// ([`CommitProducer::finish_request`]'s stall), for a test that has to see that path taken.
    /// A run's worker threads add their counts to the thread that runs it once they join
    /// (`WorkerPool::hand_over_counters`).
    pub(crate) static STALLS: Cell<usize> = const { Cell::new(0) };
    /// The waits for a store's durable record that writers' steps on this thread completed
    /// ([`WriterPhase::publish_durable`]), handed over as `STALLS` is.
    pub(crate) static DURABLE_WAITS: Cell<usize> = const { Cell::new(0) };
}

pub(crate) struct TransactionRun {
    pub(super) writers: Vec<Body>,
    /// Incremented whenever an attempt can change what another writer reads.
    pub(super) progress: u64,
}

impl TransactionRun {
    /// The planned driver is stable for the run even while another worker is pulling its fan-out.
    pub(crate) fn writer_driver(&self, writer: usize) -> &BreakerHandle {
        let body = &self.writers[writer];
        let loop_scope::Member::Chain(driver) = &body.members[body.driver.0] else {
            unreachable!("a transaction driver is a chain")
        };
        driver
    }

    /// Wake parked peers on progress. An incomplete request may park once it has tried the
    /// current epoch. Overlapping attempts that read an older epoch get another turn.
    pub(super) fn settle(&mut self, writer: usize, queued_at: u64, progressed: bool) -> bool {
        if progressed {
            self.progress += 1;
            for (index, peer) in self.writers.iter().enumerate() {
                if index != writer {
                    peer.offer_waiting();
                }
            }
        }
        // An overlapping attempt may have read the old snapshot. Retry it once at the new epoch.
        queued_at == self.progress
    }
}

/// A writer's attempt state, which its request and step handlers advance one at a time under the
/// scope's own cell (`Scope::Writer` in `scope.rs`).
#[derive(Default)]
pub(super) enum WriterPhase {
    /// No attempt or drain is active. The dispatcher owns the closed pipeline.
    #[default]
    Inactive,
    Attempt {
        /// The outstanding request, or `None` for the final attempt.
        request: Option<WorkPackage>,
        guard: TileGuard,
        queued_at: u64,
    },
    /// The final attempt has settled and waits for its store to publish: the store has not
    /// acknowledged one of its commits, or it holds a stale item and the store holds commits it
    /// has not published, past which the item's retry reads. A gated store publishes a commit once
    /// a durable record holds it ([`CommitProducer::writer_publication`]). The step that set the
    /// phase waits for that record, publishes, and queues the final attempt again
    /// ([`WriterPhase::publish_durable`]).
    AwaitingPublication,
    /// The final attempt has settled and the inner sources and step have closed.
    Draining,
}

impl WriterPhase {
    /// Open the request `package`, a claim of the writer's own pipeline.
    pub(super) fn begin(
        &mut self,
        store: &StoreCell,
        writer: usize,
        dispatcher: &Dispatcher,
        package: WorkPackage,
    ) {
        let work = transaction(store).begin_request(self, dispatcher, writer, package);
        work.queue(dispatcher);
    }

    /// End the attempt whose step claimed `package`: queue a retry, or complete the request.
    ///
    /// Where a durable run gates the store's publication, the step then waits until a durable
    /// record holds what the store has decided, and publishes it ([`Self::publish_durable`]).
    pub(super) fn step(
        &mut self,
        store: &StoreCell,
        writer: usize,
        dispatcher: &Dispatcher,
        package: WorkPackage,
        outside: &OutsideOperations,
    ) {
        let pipeline = package.pipeline;
        dispatcher.acknowledge(package);
        let (done, work, unpublished) = {
            let mut store = transaction(store);
            #[cfg(test)]
            if let Some(probe) = &dispatcher.scope_step_probe {
                probe(pipeline);
            }
            let (done, work) = store.finish_request(self, dispatcher, writer);
            (done, work, store.unpublished_through())
        };
        work.queue(dispatcher);
        if let Some(through) = unpublished {
            self.publish_durable(
                store,
                writer,
                dispatcher,
                through,
                done.is_none().then_some(pipeline),
                outside,
            );
        }
        if self.open() {
            transaction(store)
                .writer_body(writer)
                .hold_followers(dispatcher);
        }
        scope::complete_request(dispatcher, done, |pushes| {
            transaction(store).push_store(pushes)
        });
    }

    /// Wait until a durable record holds the store's decisions through `through`, which the step's
    /// borrow read, then publish them and acknowledge them to their writers. A writer whose final
    /// attempt waits for that publication ([`WriterPhase::AwaitingPublication`]) attempts again.
    /// The step blocks its worker for the wait. Where the durable run's committer has refused a
    /// write, nothing publishes, and the run fails with the refusal (`Dispatcher::fail_with`).
    ///
    /// The store states the publication to its readers outside its cycle through `push`, the
    /// writer's pipeline, where the step lands no request's pushes there. A draining writer's
    /// pipeline takes none, and the store's finish pushes what it holds.
    fn publish_durable(
        &mut self,
        store: &StoreCell,
        writer: usize,
        dispatcher: &Dispatcher,
        mut through: crate::interpreter::Position,
        push: Option<PipelineId>,
        outside: &OutsideOperations,
    ) {
        loop {
            // A refused wait ends the run with the committer's refusal: no later record can become
            // durable, so the writer would wait for good. The step's borrow has ended, and each
            // borrow below ends before the next wait.
            if let Err(refused) = store.wait_durable(outside) {
                dispatcher.fail_with(format!("the checkpoint storage refuses the run: {refused}"));
                return;
            }
            #[cfg(test)]
            DURABLE_WAITS.with(|waits| waits.set(waits.get() + 1));
            let mut transaction = transaction(store);
            if transaction.publish_through(through) {
                transaction.wake_writers();
                if let Some(pipeline) = push
                    && !matches!(self, Self::Draining)
                    && dispatcher.states[pipeline.0].phase.load() == Phase::Running
                {
                    let mut pushes = dispatcher.pushes(pipeline);
                    transaction.push_store(&mut pushes);
                    drop(transaction);
                    dispatcher.land(pushes);
                    transaction = self::transaction(store);
                }
            }
            if let Some(work) = transaction.resume_published(self, dispatcher, writer) {
                drop(transaction);
                work.queue(dispatcher);
                return;
            }
            if !matches!(self, Self::AwaitingPublication) {
                return;
            }
            // A peer committed after the borrow read `through`, and the writer's retry reads past
            // that commit.
            match transaction.unpublished_through() {
                Some(next) => through = next,
                None => return,
            }
        }
    }

    /// The guard of the open attempt's step package.
    pub(super) fn step_guard(&self) -> Option<&TileGuard> {
        match self {
            Self::Attempt { guard, .. } => Some(guard),
            _ => None,
        }
    }

    /// Whether the writer's followers wait on it: a request or a finish is open.
    pub(super) fn open(&self) -> bool {
        matches!(
            self,
            WriterPhase::Attempt { .. } | WriterPhase::AwaitingPublication | WriterPhase::Draining
        )
    }

    pub(super) fn drain(&mut self, body: &Body, dispatcher: &Dispatcher) {
        *self = Self::Draining;
        body.begin_drain(dispatcher);
    }

    pub(super) fn take_finish(
        &mut self,
        body: &Body,
        dispatcher: &Dispatcher,
    ) -> Option<PipelineId> {
        if !matches!(self, Self::Draining) {
            return None;
        }
        let pipeline = body.finished_pipeline(dispatcher)?;
        *self = Self::Inactive;
        Some(pipeline)
    }
}

pub(super) struct TransactionBorrow<'a>(StoreBorrow<'a>);
impl std::ops::Deref for TransactionBorrow<'_> {
    type Target = CommitProducer;
    fn deref(&self) -> &Self::Target {
        self.0.as_transaction_store().expect("a transaction store")
    }
}
impl std::ops::DerefMut for TransactionBorrow<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.0
            .as_transaction_store_mut()
            .expect("a transaction store")
    }
}
pub(super) fn transaction(store: &StoreCell) -> TransactionBorrow<'_> {
    TransactionBorrow(store.write())
}

impl CommitProducer {
    /// Queue writer `writer`'s final attempt again, where it waited for its store to publish
    /// ([`WriterPhase::AwaitingPublication`]) and waits for nothing now. Answers the attempt's
    /// work, or `None` where the writer waits for nothing or still waits.
    pub(super) fn resume_published(
        &mut self,
        phase: &mut WriterPhase,
        dispatcher: &Dispatcher,
        writer: usize,
    ) -> Option<RoundWork> {
        if !matches!(phase, WriterPhase::AwaitingPublication)
            || self.writer_publication(writer).must_wait()
        {
            return None;
        }
        Some(self.start_final_attempt(phase, dispatcher, writer))
    }

    /// Have every writer offer again the positions it parked on, as a peer's progress does
    /// ([`TransactionRun::settle`]): the store has published commits, which change what each
    /// writer's next attempt reads.
    pub(crate) fn wake_writers(&mut self) {
        let run = self.run.as_mut().expect("a transaction run is planned");
        run.progress += 1;
        for writer in &run.writers {
            writer.offer_waiting();
        }
    }

    pub(super) fn writer_body(&self, writer: usize) -> &Body {
        &self
            .run
            .as_ref()
            .expect("a transaction run is planned")
            .writers[writer]
    }
    pub(super) fn writer_body_mut(&mut self, writer: usize) -> &mut Body {
        &mut self
            .run
            .as_mut()
            .expect("a transaction run is planned")
            .writers[writer]
    }
    /// Publish the committed snapshot and capture its epoch for every attempt. A fresh
    /// delivery takes parked positions here; retries keep their original coverage.
    fn start_writer_attempt(
        &mut self,
        phase: &mut WriterPhase,
        dispatcher: &Dispatcher,
        writer: usize,
        input: impl FnOnce(&Body) -> (Option<WorkPackage>, TileGuard),
    ) -> RoundWork {
        self.begin_attempt();
        let run = self.run.as_mut().expect("a transaction run is planned");
        let queued_at = run.progress;
        let body = &mut run.writers[writer];
        let (request, guard) = input(body);
        let mut work = RoundWork::default();
        body.hold_followers(dispatcher);
        // The request establishes readiness of the external source. Materialize any
        // source pipelines inside this writer before advancing its driver; the
        // driver may read a breaker carrying another transaction's reply.
        for local in 0..body.members.len() {
            let pipeline = body.global(PipelineId(local));
            if local != body.driver.0 && dispatcher.is_source(pipeline) {
                body.reach(PipelineId(local), &mut |breaker, input| {
                    work.queue_round(pipeline, &breaker.input_tiling(input).universal_guard());
                });
            }
        }
        body.queue_grown(&mut work);
        work.queue_round(body.global(body.driver), &guard);
        // The first attempt after a restore re-emits rows that readers behind a holder may not
        // have taken (`Body::deliver_again`). A crash inside an attempt reaches it.
        let mut restored = false;
        body.reach(body.driver, &mut |breaker, _| {
            restored = breaker
                .as_producer()
                .and_then(|producer| producer.as_drive())
                .is_some_and(|drive| drive.emitted_before_restore());
        });
        if restored {
            body.deliver_again(None);
        }
        *phase = WriterPhase::Attempt {
            request,
            guard,
            queued_at,
        };
        work
    }

    /// Queue the requests offered to writer `writer` on its pipeline, and close the pipeline once
    /// asked, where the store is open: an attempt reads the store, which exists once every seed
    /// key's value is final ([`Body::queue_offered`]). Whether it queued or closed anything.
    pub(super) fn queue_requests(&mut self, dispatcher: &Dispatcher, writer: usize) -> bool {
        if !self.writer_body(writer).has_offers(dispatcher) {
            return false;
        }
        // The seed pipeline opens the store and releases its input. Reading a seed here can
        // reclaim a newly completed value before its producer has queued the seed package.
        let open = self.is_open();
        self.writer_body_mut(writer).queue_offered(dispatcher, open)
    }

    pub(super) fn begin_request(
        &mut self,
        phase: &mut WriterPhase,
        dispatcher: &Dispatcher,
        writer: usize,
        package: WorkPackage,
    ) -> RoundWork {
        let input = self.writer_input(writer);
        assert!(
            matches!(phase, WriterPhase::Inactive),
            "a writer completes its request before another starts"
        );
        self.begin_delivery(input);
        self.start_writer_attempt(phase, dispatcher, writer, |body| {
            let guard = match body.take_waited() {
                Some(waiting) => package.guard.union(&waiting),
                None => package.guard.clone(),
            };
            (Some(package), guard)
        })
    }
    pub(super) fn finish_request(
        &mut self,
        phase: &mut WriterPhase,
        dispatcher: &Dispatcher,
        writer: usize,
    ) -> (Option<WorkPackage>, RoundWork) {
        debug_assert!(
            !self.writer_body(writer).redelivery_waits(),
            "an attempt's step runs once every redelivered region is queued"
        );
        let progressed = self.complete_attempt(writer);
        let transaction = self.run.as_mut().expect("a transaction run is planned");
        let WriterPhase::Attempt {
            request,
            guard,
            queued_at,
        } = std::mem::take(phase)
        else {
            unreachable!("a writer's step completes an attempt it queued")
        };
        let caught_up = transaction.settle(writer, queued_at, progressed);
        let Some(package) = request else {
            // A stale decision keeps its item in flight. Retry it before closing the sources, once
            // the store has published past the commit that made it stale: a retry that reads no
            // newer frontier waits for publication below.
            let publication = self.writer_publication(writer);
            if publication.stale {
                if !caught_up {
                    let work =
                        self.start_writer_attempt(phase, dispatcher, writer, |_| (None, guard));
                    return (None, work);
                }
                assert!(
                    publication.pending,
                    "writer {writer}'s final retry made no progress on its stale item"
                );
            }
            if publication.must_wait() {
                *phase = WriterPhase::AwaitingPublication;
                return (None, RoundWork::default());
            }
            phase.drain(self.writer_body(writer), dispatcher);
            return (None, RoundWork::default());
        };
        let waiting = self.unreleased_input(self.writer_input(writer), &guard);
        if waiting.is_empty() {
            debug_assert!(
                self.stale_item(writer).is_none(),
                "writer {writer}'s request completes with no stale decision in flight: the drive \
                 releases an item from its source only once its decision commits"
            );
            self.writer_body(writer).set_waiting(None, None);
            return (Some(package), RoundWork::default());
        }
        // The writer tried the current store and its body settled. The next relevant push,
        // or progress by a peer, reoffers its undecided positions.
        if caught_up {
            #[cfg(test)]
            STALLS.with(|stalls| stalls.set(stalls.get() + 1));
            // A stale decision's item stays among the positions waiting for inputs. The store
            // releases an item of the drive's source only at its decision's commit
            // (`commit_ready`), and the request's guard holds every item its attempts decided. A
            // push that wakes those positions queues the item's retry, whichever input it reads.
            debug_assert!(
                self.stale_item(writer)
                    .is_none_or(|item| waiting.covers_path(std::slice::from_ref(item.value()))),
                "writer {writer}'s request waits for the item whose decision went stale: \
                 {:?} lies outside the positions waiting, {waiting:?}",
                self.stale_item(writer)
            );
            self.writer_body(writer)
                .set_waiting(Some(waiting), Some(&self.writer_placements[writer]));
            return (Some(package), RoundWork::default());
        }
        let work = self.start_writer_attempt(phase, dispatcher, writer, |_| (Some(package), guard));
        (None, work)
    }
    pub(super) fn begin_transaction_finish(
        &mut self,
        phase: &mut WriterPhase,
        dispatcher: &Dispatcher,
        writer: usize,
    ) -> RoundWork {
        assert!(
            matches!(phase, WriterPhase::Inactive),
            "a writer finishes after its requests settle"
        );
        if self.writer_finished_input(writer) {
            phase.drain(self.writer_body(writer), dispatcher);
            return RoundWork::default();
        }
        self.start_final_attempt(phase, dispatcher, writer)
    }

    fn start_final_attempt(
        &mut self,
        phase: &mut WriterPhase,
        dispatcher: &Dispatcher,
        writer: usize,
    ) -> RoundWork {
        let whole = self
            .input_tiling(self.writer_input(writer))
            .universal_guard();
        self.start_writer_attempt(phase, dispatcher, writer, |_| (None, whole))
    }
}
