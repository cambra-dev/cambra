//! The pipelines of a transaction writer's body and the requests for its attempts.

use super::plan::Planned;
use super::*;
use crate::interpreter::tile_operators::StoreCell;

#[derive(Clone)]
pub(super) enum Member {
    /// The shared cell owning an inner pipeline's breaker subscription.
    Chain(BreakerHandle),
    Induction(StoreCell),
}

/// Work to enqueue once the transaction writer releases its store.
#[must_use = "a round's work is queued once the scope releases its store"]
#[derive(Default)]
pub(super) struct RoundWork(Vec<(PipelineId, TileGuard)>);

impl RoundWork {
    pub(super) fn queue_round(&mut self, pipeline: PipelineId, guard: &TileGuard) {
        self.0.push((pipeline, guard.clone()));
    }

    pub(super) fn queue(self, dispatcher: &Dispatcher) {
        for (pipeline, guard) in self.0 {
            dispatcher.queue_for(pipeline, &guard);
        }
    }
}

/// What a scope's input has offered it and the scope has not queued yet: a scope queues a request
/// only where it can run ([`Body::queue_offered`](writer_body::Body::queue_offered)), and holds
/// the rest here.
#[derive(Default)]
pub struct Offered {
    pending: Option<TileGuard>,
    close: IntakeClose,
    /// Per inner pipeline, what pushes from outside the body brought it since the last round or
    /// attempt began ([`Entry::wake`]): the next round or attempt queues it there, so the pipeline
    /// reads what grew.
    pub grown: Vec<(PipelineId, TileGuard)>,
    /// Positions the next request must revisit. Fresh input stays in the intake.
    retry: Option<Retry>,
    /// A wake that the next decision to park must observe.
    woken: bool,
}

#[derive(Default, PartialEq)]
enum IntakeClose {
    #[default]
    Open,
    AfterReads,
    Requested,
    Closed,
}

struct Retry {
    guard: TileGuard,
    /// A wake made these positions eligible. The next request takes the guard when it starts.
    ready: bool,
}

impl Offered {
    pub(super) fn has_work(&self) -> bool {
        (self.pending.is_some() || self.close == IntakeClose::Requested)
            || self.ready_retry().is_some()
    }

    pub(super) fn offer(&mut self, guard: TileGuard) {
        let region = &mut self.pending;
        *region = Some(match region.take() {
            Some(before) => before.union(&guard),
            None => guard,
        });
    }

    pub(super) fn wake(&mut self) {
        if let Some(retry) = &mut self.retry
            && !retry.ready
        {
            retry.ready = true;
        } else {
            self.woken = true;
        }
    }

    fn ready_retry(&self) -> Option<&TileGuard> {
        self.retry
            .as_ref()
            .filter(|retry| retry.ready)
            .map(|retry| &retry.guard)
    }
}

/// A scope's [`Offered`], shared with the entry in front of its drive's source.
// shared-state-ok: the scope and the entry in front of its drive's source both hold it; what
// crosses it is a guard of the scope's input, never a tile.
pub type Offers = Arc<Mutex<Offered>>;

/// A transaction writer's inner pipelines. Planning numbers them locally and execution
/// places each one in the run's shared dispatcher.
pub(super) struct Body {
    layout: BodyLayout,
    pub(super) members: Vec<Member>,
    /// Each inner pipeline's entries, by local id. While the body runs, every entry is placed at
    /// its pipeline's global id except a source's, which stays unplaced so the source's pushes
    /// reach their completeness targets. Every entry is cleared once the body finishes, and when
    /// it is dropped.
    placements: Vec<Vec<Placement>>,
    /// The body planning tree, in local pipeline order.
    pub(super) planned: Vec<Planned>,
    /// The one inner pipeline whose breaker answers `TileProducer::next_position`: a loop's drive,
    /// a writer's transaction driver.
    pub(super) driver: PipelineId,
    /// What the scope's input offered and the scope has not queued yet: the pushes of the drive's
    /// source, its live arrivals and its start ([`queue_offered`](Self::queue_offered)).
    pub(super) offers: Offers,
}

enum BodyLayout {
    Planned(Box<Dispatcher>),
    /// The dispatcher has taken the local graph and is attaching its nested scopes and step.
    Attaching,
    Attached(Attached),
}

/// Where a body sits in the run's shared dispatcher.
pub(super) struct Attached {
    /// The scope's own pipeline in the dispatcher around it, whose claims are its requests.
    pub(super) pipeline: PipelineId,
    /// The global id of the first inner pipeline; the others follow it in local order.
    base: usize,
    /// The pipeline that follows every inner one, whose claim ends a round or an attempt.
    pub(super) step: PipelineId,
    /// The follower hold of the inner pipelines and the step.
    pub(super) hold: HoldGroup,
}

impl Body {
    pub(super) fn new(
        graph: Dispatcher,
        members: Vec<Member>,
        placements: Vec<Vec<Placement>>,
        planned: Vec<Planned>,
        driver: PipelineId,
    ) -> Self {
        Self {
            layout: BodyLayout::Planned(Box::new(graph)),
            members,
            placements,
            planned,
            driver,
            offers: Offers::default(),
        }
    }

    /// The planned graph, for execution to append to the run's dispatcher.
    pub(super) fn take_graph(&mut self) -> Dispatcher {
        let BodyLayout::Planned(graph) = std::mem::replace(&mut self.layout, BodyLayout::Attaching)
        else {
            panic!("a body's graph is appended once")
        };
        *graph
    }

    /// Install the body entries before a live poll can wake the scope. Source entries
    /// keep their completion targets and all entries can wake the body.
    pub(super) fn attach(
        &mut self,
        dispatcher: &Dispatcher,
        pipeline: PipelineId,
        base: usize,
        step: PipelineId,
        hold: HoldGroup,
    ) {
        debug_assert!(
            matches!(self.layout, BodyLayout::Attaching),
            "a body's graph is taken, then attached, once"
        );
        self.layout = BodyLayout::Attached(Attached {
            pipeline,
            base,
            step,
            hold,
        });
        for (local, placements) in self.placements.iter().enumerate() {
            let pipeline = self.global(PipelineId(local));
            for placement in placements {
                placement.set((!dispatcher.is_source(pipeline)).then_some(pipeline));
                placement.set_scope(Some(self.offers.clone()));
            }
        }
        dispatcher.hold_followers(hold);
    }

    /// Where the body sits in the run's dispatcher.
    ///
    /// # Panics
    ///
    /// Before [`attach`](Self::attach): a body is reached through the handlers attaching installs.
    pub(super) fn attached(&self) -> &Attached {
        self.attachment()
            .expect("a body is reached once it is attached")
    }

    fn attachment(&self) -> Option<&Attached> {
        match &self.layout {
            BodyLayout::Attached(attached) => Some(attached),
            _ => None,
        }
    }

    /// The global id of an attached body's inner pipeline.
    pub(super) fn global(&self, local: PipelineId) -> PipelineId {
        PipelineId(self.attached().base + local.0)
    }

    /// The global ids of the inner pipelines, none before the body is attached.
    pub(super) fn pipelines(&self) -> Vec<PipelineId> {
        match self.attachment() {
            Some(attached) => (attached.base..attached.base + self.members.len())
                .map(PipelineId)
                .collect(),
            None => Vec::new(),
        }
    }

    /// Hold back the pipelines that follow the inner pipelines and the step, once the body runs.
    pub(super) fn hold_followers(&self, dispatcher: &Dispatcher) {
        dispatcher.hold_followers(self.attached().hold);
    }

    /// A step reads the active round's guard. Its outstanding dispatcher claim prevents
    /// another admission until the handler settles the round and acknowledges the claim.
    pub(super) fn queue_step(&self, dispatcher: &Dispatcher, guard: &TileGuard) -> bool {
        let step = self.attached().step;
        if dispatcher.outstanding(step) != 0
            || !dispatcher.quiescent(self.pipelines().into_iter().map(|id| id.0))
            || dispatcher.followers_hold(self.attached().hold).0 & 1 == 1
        {
            return false;
        }
        dispatcher.queue_for(step, guard);
        true
    }

    /// Close the body's sources, then the step's arrivals. The step finishes after its reads drain.
    pub(super) fn begin_drain(&self, dispatcher: &Dispatcher) {
        for (local, pipeline) in self.pipelines().into_iter().enumerate() {
            if dispatcher.is_source(pipeline) {
                dispatcher.close(pipeline);
            } else {
                let state = &dispatcher.states[pipeline.0];
                state.attempts_open.store(false, Ordering::Release);
                self.reach(PipelineId(local), &mut |breaker, _| {
                    state.retire_if_complete(breaker)
                });
            }
        }
        dispatcher.close(self.attached().step);
    }

    /// The scope pipeline once its step has finished. The step reads every inner pipeline and
    /// takes arrivals its scope closes at the finish, so it finishes after all of them.
    pub(super) fn finished_pipeline(&self, dispatcher: &Dispatcher) -> Option<PipelineId> {
        let attached = self.attachment()?;
        (dispatcher.states[attached.step.0].phase.load() == Phase::Finished)
            .then_some(attached.pipeline)
    }

    /// Call `call` with the breaker of the inner pipeline `local`.
    pub(super) fn reach(&self, local: PipelineId, call: &mut Call<'_>) {
        reach_member(&self.members[local.0], call);
    }

    /// Where the driver's source records its complete pushes ([`CompletionTarget`]).
    pub(super) fn driver_target(&self) -> Option<CompletionTarget> {
        let mut target = None;
        self.reach(self.driver, &mut |breaker, _| {
            target = breaker
                .as_producer()
                .and_then(|producer| producer.completes_through());
        });
        target
    }

    /// Add `guard`, a region of the scope's input, to what is offered and not queued yet.
    pub(super) fn offer(&self, guard: &TileGuard) {
        let mut offered = self.offers.lock().unwrap_or_else(PoisonError::into_inner);
        offered.offer(guard.clone());
    }

    /// Close the scope's pipeline once every pipeline it reads has finished and everything
    /// offered to it is queued.
    pub(super) fn close_after_reads(&self) {
        let mut offered = self.offers.lock().unwrap_or_else(PoisonError::into_inner);
        if offered.close == IntakeClose::Open {
            offered.close = IntakeClose::AfterReads;
        }
    }

    /// The scope's intake, with a close after reads turned into a close once every read has
    /// landed its final pushes. Each read's finish counts down after those pushes land, so an
    /// admission that misses the last count finds it on any later admission.
    fn intake(&self, dispatcher: &Dispatcher) -> std::sync::MutexGuard<'_, Offered> {
        let mut offered = self.offers.lock().unwrap_or_else(PoisonError::into_inner);
        if offered.close == IntakeClose::AfterReads
            && dispatcher.only_arrivals_remain(self.attached().pipeline)
        {
            offered.close = IntakeClose::Requested;
        }
        offered
    }

    /// Close the scope's pipeline once everything offered to it is queued.
    pub(super) fn close_offers(&self) {
        let mut offered = self.offers.lock().unwrap_or_else(PoisonError::into_inner);
        if matches!(offered.close, IntakeClose::Open | IntakeClose::AfterReads) {
            offered.close = IntakeClose::Requested;
        }
    }

    /// Queue what was offered on the scope's pipeline, and close the pipeline once asked, where
    /// `ready` says a request can run: a writer's attempt reads its store, which must be open.
    /// Whether it queued or closed anything.
    pub(super) fn queue_offered(&mut self, dispatcher: &Dispatcher, ready: bool) -> bool {
        let Some(pipeline) = self.attachment().map(|attached| attached.pipeline) else {
            return false;
        };
        // An offer comes from a push that also queues packages to the pipelines the drive pulls
        // its source through, which a worker may still be consuming: a request begun before
        // they have consumed them finds no position and closes over positions the drive will
        // emit. So the offer waits until every pipeline the scope's pipeline reads is quiescent.
        let reads_ready = dispatcher.quiescent(dispatcher.infos[pipeline.0].reads.iter().copied());
        let mut offered = self.intake(dispatcher);
        let idle = dispatcher.outstanding(pipeline) == 0;
        let can_close = idle && offered.retry.is_none();
        if !ready || !reads_ready {
            return false;
        }
        if offered.close == IntakeClose::Requested && offered.pending.is_none() && can_close {
            offered.close = IntakeClose::Closed;
            drop(offered);
            dispatcher.close(pipeline);
            return true;
        }
        let mut region = offered.pending.take();
        // An ordinary request already queued on this ordered pipeline takes the retry when it
        // begins. Enqueueing a separate package behind it would revisit the same positions twice.
        if idle && let Some(retry) = offered.ready_retry() {
            region = Some(match region {
                Some(fresh) => fresh.union(retry),
                None => retry.clone(),
            });
        }
        drop(offered);
        if let Some(region) = region {
            dispatcher.queue_for(pipeline, &region);
            return true;
        }
        false
    }

    /// Whether anything offered is not queued yet.
    pub(super) fn has_offers(&self, dispatcher: &Dispatcher) -> bool {
        self.intake(dispatcher).has_work()
    }

    /// Clear every inner pipeline's entries.
    pub(super) fn unplace(&mut self) {
        for placement in self.placements.iter().flatten() {
            placement.set(None);
            placement.set_scope(None);
        }
    }

    /// Queue with `work` what pushes from outside the body brought its pipelines since the last
    /// round or attempt began (`Offered::grown`), so each reads what grew.
    pub(super) fn queue_grown(&self, work: &mut RoundWork) {
        let grown = std::mem::take(
            &mut self
                .offers
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .grown,
        );
        for (pipeline, guard) in grown {
            work.queue_round(pipeline, &guard);
        }
    }

    /// The positions that waited for inputs when a request begins, which it runs
    /// in addition to the fresh positions named by its package.
    pub(super) fn take_waited(&self) -> Option<TileGuard> {
        self.offers
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .retry
            .take()
            .map(|retry| retry.guard)
    }

    /// A peer changed the transaction store. Retry any parked positions. An attempt already
    /// in progress checks the store epoch when it settles.
    pub(super) fn offer_waiting(&self) {
        let mut offered = self.offers.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(retry) = &mut offered.retry {
            retry.ready = true;
        }
    }

    /// Set the positions waiting for inputs (`Offered::retry`): the first push that reaches one
    /// of the scope's entries and no pipeline there takes them and offers them again
    /// (`Entry::wake`), so `entry`, the placement of an entry the body does not place, is marked
    /// the scope's too. A push that woke the scope while nothing waited ([`Offered::woken`]) may
    /// have grown an input after the request read it, so the positions are offered once here.
    pub(super) fn set_waiting(&self, waiting: Option<TileGuard>, entry: Option<&Placement>) {
        if let Some(entry) = entry {
            entry.set_scope(Some(self.offers.clone()));
        }
        let mut offered = self.offers.lock().unwrap_or_else(PoisonError::into_inner);
        offered.retry = waiting.map(|guard| Retry {
            guard,
            ready: std::mem::take(&mut offered.woken),
        });
    }
}

pub(super) fn reach_member(member: &Member, call: &mut Call<'_>) {
    match member {
        Member::Induction(store) => call(
            store
                .write()
                .as_breaking()
                .expect("an induction store is a breaker"),
            InputId::ONLY,
        ),
        Member::Chain(handle) => call(&**handle, InputId::ONLY),
    }
}

impl Drop for Body {
    fn drop(&mut self) {
        self.unplace();
        if let Some(target) = self.driver_target() {
            *target.write().unwrap_or_else(PoisonError::into_inner) = None;
        }
    }
}
