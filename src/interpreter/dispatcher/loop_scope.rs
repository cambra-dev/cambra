//! Loop request control and body graph planning for the run's shared dispatcher.
//! See `src/interpreter/design-dispatcher.md`, "A loop in rounds".

use super::plan::{Planned, probe, pushes_of, routes_to};
use super::scope::ScopeReady;
use super::*;
use crate::interpreter::commit_operator::InductionStoreProducer;
#[cfg(test)]
use crate::interpreter::tile_operators::test_helpers::ConsumeInPipeline as _;
use crate::interpreter::tile_operators::{StoreCell, TileProducer};

/// Where a loop scope finds the breaker of one of its inner pipelines.
#[derive(Clone)]
pub(super) enum Member {
    /// The shared cell owning an inner pipeline's breaker subscription.
    Chain(BreakerHandle),
    /// The scope of a loop nested in this one, which runs the rounds of one row of its store per
    /// round, the row of the round's position.
    Scope(StoreCell),
}

/// Dispatcher metadata installed on one induction producer for one run. It retains no handle to
/// its own StoreCell; the plan's lifetime guard clears it before that run exits.
pub(crate) struct InductionRun {
    pub(super) body: Body,
    /// Body sources take the round's position directly. Nested loops with dependencies
    /// hold their row until their drive has received it.
    sources: Vec<PipelineId>,
    nested_readers: Vec<PipelineId>,
}

/// A loop's request and round state, which its request and step handlers advance one at a time
/// under the scope's own cell (`Scope::Loop` in `scope.rs`).
#[derive(Default)]
pub(super) enum LoopSchedule {
    /// No request has begun: the first opens the store.
    #[default]
    New,
    BetweenRounds {
        /// An emitted position left undecided. The next request retries it first.
        rerun: Option<TileGuard>,
    },
    InRound {
        request: Request,
        kind: Round,
    },
    /// The loop's finish has begun: the body's sources and the step's arrivals are closed.
    Draining,
    /// The step has finished, and with it the loop's pipeline.
    Finished,
}

impl LoopSchedule {
    /// Open the request `package`, a claim of the loop's own pipeline.
    pub(super) fn begin(
        &mut self,
        store: &StoreCell,
        dispatcher: &Dispatcher,
        package: WorkPackage,
    ) {
        let (done, work) = induction(store).begin_shared(self, package);
        work.queue(dispatcher);
        induction(store).hold_followers(dispatcher);
        Self::complete(store, dispatcher, done);
    }

    /// End the round whose step claimed `package`, and queue the next or complete the request.
    pub(super) fn step(
        &mut self,
        store: &StoreCell,
        dispatcher: &Dispatcher,
        package: WorkPackage,
    ) {
        let (request, outcome) = {
            let mut store = induction(store);
            #[cfg(test)]
            if let Some(probe) = &dispatcher.scope_step_probe {
                probe(package.pipeline);
            }
            store.complete_round(self)
        };
        dispatcher.acknowledge(package);
        let (done, work) = induction(store).queue_package_round(self, request, outcome);
        work.queue(dispatcher);
        induction(store).hold_followers(dispatcher);
        Self::complete(store, dispatcher, done);
    }

    fn complete(store: &StoreCell, dispatcher: &Dispatcher, done: Option<WorkPackage>) {
        scope::complete_request(dispatcher, done, |pushes| {
            let store = induction(store);
            if store.pushes_while_consuming() {
                pushes.push_final(&*store);
            }
        });
    }

    /// The guard of the open round's step package.
    pub(super) fn step_guard(&self) -> Option<&TileGuard> {
        match self {
            Self::InRound {
                kind: Round::Position(guard),
                ..
            } => Some(guard),
            Self::InRound {
                kind: Round::Closing,
                request,
            } => Some(&request.covers),
            _ => None,
        }
    }

    /// Whether the body's held output is published and its follower hold settled: from the first
    /// request until the step finishes, between requests too, so a nested loop's woken retry runs.
    pub(super) fn publishing(&self) -> bool {
        matches!(
            self,
            Self::BetweenRounds { .. } | Self::InRound { .. } | Self::Draining
        )
    }

    /// The loop's pipeline, once its finish has begun and its step has finished.
    pub(super) fn take_finish(
        &mut self,
        body: &Body,
        dispatcher: &Dispatcher,
    ) -> Option<PipelineId> {
        if !matches!(self, Self::Draining) {
            return None;
        }
        let pipeline = body.finished_pipeline(dispatcher)?;
        *self = Self::Finished;
        Some(pipeline)
    }
}

/// What a round of a loop, or an attempt of a transaction writer, queues: computed while the scope
/// holds its store, and queued once it has released it ([`RoundWork::queue`]), so a worker that
/// claims a package of the round reads the store through its own pull rather than the snapshot
/// the store published after its last step (`src/interpreter/design-dispatcher.md`, "Bodies on
/// workers").
#[must_use = "a round's work is queued once the scope releases its store"]
#[derive(Default)]
pub(super) struct RoundWork(Vec<RoundItem>);

enum RoundItem {
    /// A source pipeline notified of the round's region ([`Dispatcher::notify`]).
    Notify(PipelineId, TileGuard),
    /// A pipeline given the round's package ([`RoundWork::queue_round`]).
    Queue(PipelineId, TileGuard),
    /// A nested loop's scope given the round's row, which it queues once its drive's source has
    /// delivered the row ([`Body::hold_row`]).
    Hold(StoreCell, TileGuard),
}

impl RoundWork {
    pub(super) fn notify(&mut self, pipeline: PipelineId, guard: &TileGuard) {
        self.0.push(RoundItem::Notify(pipeline, guard.clone()));
    }

    pub(super) fn queue_round(&mut self, pipeline: PipelineId, guard: &TileGuard) {
        self.0.push(RoundItem::Queue(pipeline, guard.clone()));
    }

    pub(super) fn hold_round(&mut self, scope: &StoreCell, guard: &TileGuard) {
        self.0.push(RoundItem::Hold(scope.clone(), guard.clone()));
    }

    /// Queue the work, in the order it was gathered. The scope's store is released by now.
    pub(super) fn queue(self, dispatcher: &Dispatcher) {
        for item in self.0 {
            match item {
                // After the run's claims stop a notify queues nothing; the round ends with the run.
                RoundItem::Notify(pipeline, guard) => {
                    dispatcher.notify(pipeline, &guard);
                }
                RoundItem::Queue(pipeline, guard) => dispatcher.queue_for(pipeline, &guard),
                RoundItem::Hold(scope, guard) => {
                    let mut scope = induction(&scope);
                    let body = scope.body_mut();
                    body.hold_row(&guard);
                    body.queue_offered(dispatcher, true);
                }
            }
        }
    }
}

/// What a scope's input has offered it and the scope has not queued yet: a scope queues a request
/// only where it can run ([`Body::queue_offered`](loop_scope::Body::queue_offered)), and holds
/// the rest here.
#[derive(Default)]
pub struct Offered {
    intake: ScopeInput,
    /// Per inner pipeline, what pushes from outside the body brought it since the last round or
    /// attempt began ([`Entry::wake`]): the next round or attempt queues it there, so the pipeline
    /// reads what grew.
    pub grown: Vec<(PipelineId, TileGuard)>,
    /// Positions the next request must revisit. Fresh input stays in the intake.
    retry: Option<Retry>,
    /// The regions [`Body::deliver_again`] gave inner readers, by global pipeline, that the scope
    /// has not queued yet ([`Body::ready_redelivered`]). It is written under the scope's schedule
    /// or phase lock only.
    redelivered: Vec<(PipelineId, TileGuard)>,
    /// A wake that the next decision to park must observe.
    woken: bool,
}

/// Ordinary requests consume each offered region. A parent-fed loop retains delivery evidence
/// because the parent can give it the same row again in a closing round.
enum ScopeInput {
    Ordinary {
        pending: Option<TileGuard>,
        close: IntakeClose,
    },
    Parent(Box<ParentRows>),
}

impl Default for ScopeInput {
    fn default() -> Self {
        Self::Ordinary {
            pending: None,
            close: IntakeClose::Open,
        }
    }
}

struct ParentRows {
    input: Tiling,
    held: Option<TileGuard>,
    delivered: Option<TileGuard>,
}

impl ParentRows {
    /// The held rows the drive's source has delivered, and the rest: a row is ready where the
    /// source delivered it, and where what is left of it, closed over the scope's input, names no
    /// position, as a closing round gives a row's remainder past the positions its domain has.
    /// `None` where no row is held or the source has delivered nothing.
    fn ready(&self) -> Option<(TileGuard, TileGuard)> {
        let held = self.held.as_ref()?;
        let rest = guard_minus(held, self.delivered.as_ref()?).closed_over(&self.input);
        Some((guard_minus(held, &rest), rest))
    }
}

#[derive(Default, PartialEq, Eq)]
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
        matches!(
            self.intake,
            ScopeInput::Ordinary {
                pending: Some(_),
                ..
            } | ScopeInput::Ordinary {
                close: IntakeClose::Requested,
                ..
            }
        ) || self.ready_retry().is_some()
    }

    pub(super) fn offer(&mut self, guard: TileGuard) {
        let region = match &mut self.intake {
            ScopeInput::Ordinary { pending, .. } => pending,
            ScopeInput::Parent(rows) => &mut rows.delivered,
        };
        *region = Some(match region.take() {
            Some(before) => before.union(&guard),
            None => guard,
        });
    }

    /// Whether a region [`Body::deliver_again`] gave a reader is not queued yet.
    pub(super) fn redelivery_waits(&self) -> bool {
        !self.redelivered.is_empty()
    }

    /// Remove the redelivered regions at `queued`, the ascending indices and readers that
    /// [`Body::ready_redelivered`] answered, once they are queued. The scope's schedule or phase
    /// lock is held from that answer through this call, and every write of
    /// [`redelivered`](Self::redelivered) takes it, so the indices still name those regions.
    pub(super) fn remove_redelivered(&mut self, queued: &[(usize, PipelineId)]) {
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

/// A scope's inner pipelines: a loop's body ([`InductionRun`]), or a transaction writer's
/// ([`TransactionRun`](super::transaction_scope::TransactionRun)). Planning builds them as a graph of their
/// own, which execution appends to the run's shared dispatcher between the scope's own pipeline
/// and its step (`Execution::attach_body` in `plan.rs`).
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
    /// The inner pipelines each inner pipeline reads, by local id.
    reads: Vec<Vec<usize>>,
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
        reads: Vec<Vec<usize>>,
    ) -> Self {
        Self {
            layout: BodyLayout::Planned(Box::new(graph)),
            members,
            placements,
            planned,
            driver,
            reads,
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
    pub(super) fn queue_step(
        &self,
        dispatcher: &Dispatcher,
        guard: &TileGuard,
        ready: &Arc<ScopeReady>,
    ) -> bool {
        let step = self.attached().step;
        if dispatcher.outstanding(step) != 0
            || self.redelivery_waits()
            || !dispatcher.quiescent(self.pipelines().into_iter().map(|id| id.0))
            || dispatcher.followers_hold(self.attached().hold).0 & 1 == 1
            || self.children_have_work(dispatcher, ready)
        {
            return false;
        }
        dispatcher.queue_for(step, guard);
        true
    }

    /// Close the body's sources, then the step's arrivals. The step finishes after its reads drain.
    pub(super) fn begin_drain(&self, dispatcher: &Dispatcher) {
        for pipeline in self.pipelines() {
            if dispatcher.is_source(pipeline) {
                dispatcher.close(pipeline);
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

    /// Give each inner reader the region its holder states and the reader's input has not
    /// released, where the driver has not stepped since a restore
    /// ([`TileProducer::emitted_before_restore`]). The driver's consume of a row it emitted before
    /// the restore pushes nothing new, and a holder's consume pushes only what it newly states, so
    /// no push reaches a reader whose record took less than its holder's. The walk starts at the
    /// driver and goes on through each reader whose input has released what it reads. A reader
    /// given a region pushes on what it takes. `guard`, where given, is a region of the driver's
    /// output that its rendering may not state yet: a loop round's position. The rule is the
    /// [durability](crate::interpreter::durability) module's, on deliveries.
    ///
    /// The regions wait in [`Offered::redelivered`] until the scope queues them
    /// ([`ready_redelivered`](Self::ready_redelivered)).
    pub(super) fn deliver_again(&self, guard: Option<&TileGuard>) {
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
                            decided = guard_covers(&breaker.input_taken(input), guard)
                        });
                    }
                    if decided {
                        holders.push(reader);
                    }
                    continue;
                }
                let mut released = false;
                self.reach(reader, &mut |breaker, input| {
                    released = guard_covers(&breaker.input_taken(input), &row)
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
    /// with their indices in [`Offered::redelivered`]. A region may be queued once every pipeline
    /// its reader reads is quiescent, no other waiting region is for a pipeline upstream of the
    /// reader, and no nested loop upstream of the reader has work (`busy`, the pipelines of the
    /// nested loops that have work). The caller queues the regions once it has released the store
    /// (`src/interpreter/design-dispatcher.md`, "Bodies on workers") and then removes them
    /// ([`Offered::remove_redelivered`]), so the body's step waits until every region is queued.
    ///
    /// A redelivered reader can also read a pipeline that the same redelivery feeds. In a body
    /// where 10 reads 9, 11 reads 10, and 12 reads 9, 10 and 11, the walk from holder 9 gives
    /// regions to 10 and 12. A push reaches a reader only after the pipeline that pushed has
    /// consumed the region, so a round runs 10, 11 and 12 in that order. Packages queued together
    /// run in any order, so 12 could consume before 11 has consumed its region, read part of it
    /// from 11, and push only that part. The position would then stay undecided. A nested loop
    /// takes its region in the round ([`RoundItem::Hold`]), and its request pipeline is quiescent
    /// until its drive's source has delivered the region, so a reader behind it also waits for
    /// its work.
    pub(super) fn ready_redelivered(
        &self,
        dispatcher: &Dispatcher,
        busy: &[PipelineId],
    ) -> Vec<(usize, PipelineId, TileGuard)> {
        let offered = self.offers.lock().unwrap_or_else(PoisonError::into_inner);
        let waiting = &offered.redelivered;
        #[cfg(debug_assertions)]
        for &(reader, _) in waiting {
            self.check_redelivered_reads(dispatcher, reader);
        }
        waiting
            .iter()
            .enumerate()
            .filter(|&(_, &(reader, _))| {
                let behind = |pipeline: PipelineId| {
                    pipeline.0 != reader.0 && dispatcher.reads_through(reader, pipeline)
                };
                !waiting.iter().any(|&(other, _)| behind(other))
                    && !busy.iter().any(|&child| behind(child))
                    && dispatcher.quiescent(dispatcher.infos[reader.0].reads.iter().copied())
            })
            .map(|(at, (reader, region))| (at, *reader, region.clone()))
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

    /// Whether a redelivered region not queued yet keeps the body's followers held: its reader
    /// reads no follower of the body's hold, directly or through other pipelines. A follower takes
    /// no package while the hold stands, so a region behind one waits for the release, and
    /// holding the followers for it would wait forever.
    pub(super) fn redelivery_holds_followers(&self, dispatcher: &Dispatcher) -> bool {
        let attached = self.attached();
        let followers: Vec<PipelineId> = self
            .pipelines()
            .into_iter()
            .chain([attached.step])
            .filter(|pipeline| {
                let info = &dispatcher.infos[pipeline.0];
                !info.follows.is_empty() && info.hold.is_some_and(|hold| hold.0 == attached.hold.0)
            })
            .collect();
        self.offers
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .redelivered
            .iter()
            .any(|&(reader, _)| {
                !followers
                    .iter()
                    .any(|&follower| dispatcher.reads_through(reader, follower))
            })
    }

    /// The pipelines of the nested loops among the inner pipelines that have work
    /// ([`children_have_work`](Self::children_have_work)).
    pub(super) fn busy_children(
        &self,
        dispatcher: &Dispatcher,
        ready: &Arc<ScopeReady>,
    ) -> Vec<PipelineId> {
        self.members
            .iter()
            .enumerate()
            .filter(|(_, member)| match member {
                Member::Scope(child) => self.child_has_work(dispatcher, ready, child),
                Member::Chain(_) => false,
            })
            .map(|(local, _)| self.global(PipelineId(local)))
            .collect()
    }

    /// Whether a region [`deliver_again`](Self::deliver_again) gave a reader is not queued yet.
    pub(super) fn redelivery_waits(&self) -> bool {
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

    /// Whether a nested loop among the inner pipelines has work the round waits for: a request
    /// queued or open, a row the round gave it that its drive's source has delivered, or a retry a
    /// wake made ready. The round has not run until that loop has run it. A held row its source has
    /// not delivered waits for data from outside the round, so the round's step runs, leaves its
    /// position waiting for inputs, and the loop's publication of the row once the source delivers
    /// it brings the next request. A nested loop whose store another claimant holds counts as
    /// having work.
    fn children_have_work(&self, dispatcher: &Dispatcher, ready: &Arc<ScopeReady>) -> bool {
        self.members.iter().any(|member| match member {
            Member::Scope(child) => self.child_has_work(dispatcher, ready, child),
            Member::Chain(_) => false,
        })
    }

    /// Whether the nested loop `child` has work: a request queued or open, a ready row, or a ready
    /// retry. A child whose store another claimant holds counts as having work.
    fn child_has_work(
        &self,
        dispatcher: &Dispatcher,
        ready: &Arc<ScopeReady>,
        child: &StoreCell,
    ) -> bool {
        match ready.borrow(child) {
            Ok(mut child) => {
                let body = child
                    .as_induction_store_mut()
                    .expect("a nested loop")
                    .body_mut();
                // Admission moves a held row into the request queue under this store.
                // It may have moved since the enclosing body's quiescence check.
                dispatcher.outstanding(body.attached().pipeline) != 0
                    || body.has_ready_row_or_retry()
            }
            Err(()) => true,
        }
    }

    fn has_ready_row_or_retry(&self) -> bool {
        let offered = self.offers.lock().unwrap_or_else(PoisonError::into_inner);
        let ready_row = match &offered.intake {
            ScopeInput::Parent(rows) => rows.ready().is_some_and(|(ready, _)| !ready.is_empty()),
            ScopeInput::Ordinary { .. } => false,
        };
        ready_row || offered.ready_retry().is_some()
    }

    /// Keep a parent row until the drive's source has delivered it.
    pub(super) fn hold_row(&mut self, guard: &TileGuard) {
        let mut offered = self.offers.lock().unwrap_or_else(PoisonError::into_inner);
        let ScopeInput::Parent(rows) = &mut offered.intake else {
            unreachable!("only a nested scope accepts a parent row")
        };
        rows.held = Some(match rows.held.take() {
            Some(before) => before.union(guard),
            None => guard.clone(),
        });
    }

    fn takes_parent_rows(&self) -> bool {
        let offered = self.offers.lock().unwrap_or_else(PoisonError::into_inner);
        matches!(offered.intake, ScopeInput::Parent(_))
    }

    /// Mark this scope a nested loop's, whose rows come from the loop around it, over `input`.
    ///
    /// Each run plans a new body, whose record of what the drive's source delivered
    /// ([`ParentRows::ready`]) starts with what was offered before. It also starts with what the
    /// drive has released of its source: the source delivered that region before the drive
    /// released it, and no push delivers it again. A run restored from checkpoints
    /// (`docs/durability.md`, "Checkpoints") holds the drive's releases and no record of the pushes
    /// before them. After a crash inside a round of the loop around, that loop gives the round's
    /// row again, and this starting record, with the rows the holders state
    /// ([`offer_stated_rows`](Self::offer_stated_rows)), makes the row ready.
    pub(super) fn take_rows_from_outer(&mut self, input: Tiling) {
        let mut released = None;
        self.reach(self.driver, &mut |breaker, at| {
            released = Some(breaker.input_taken(at));
        });
        let released = released.expect("a nested loop has a drive");
        let mut offered = self.offers.lock().unwrap_or_else(PoisonError::into_inner);
        let ScopeInput::Ordinary {
            pending: delivered, ..
        } = &mut offered.intake
        else {
            unreachable!("a nested scope is attached once")
        };
        let delivered = delivered.take();
        offered.intake = ScopeInput::Parent(Box::new(ParentRows {
            input: input.clone(),
            held: None,
            delivered,
        }));
        if released.is_empty() {
            return;
        }
        let region = Projection::of(&released)
            .unwrap_or_else(|why| panic!("a drive's release names rows of its source: {why}"));
        if let Some(delivered) = pushed_guard(&region, &input) {
            offered.offer(delivered);
        }
    }

    /// Offer each nested loop among the inner pipelines the rows that the holders it reads state.
    /// A holder pushed every row it states, earlier in this run or in a run before a restore
    /// (`docs/durability.md`, "Checkpoints"), and a push to the entry in front of a nested drive's
    /// source is what tells the nested scope that its source delivered a row
    /// ([`ParentRows::ready`]). A push from before a restore reached a process that is gone, and
    /// the drive's releases ([`take_rows_from_outer`](Self::take_rows_from_outer)) name only the
    /// rows it decided, so without this offer a row the loop around gives again waits for a
    /// delivery that never comes. The offer queues no package and wakes no scope
    /// ([`Landing::offer`]).
    pub(super) fn offer_stated_rows(&self) {
        let count = self.members.len();
        let holders: Vec<PipelineId> = (0..count)
            .filter(|&scope| matches!(self.members[scope], Member::Scope(_)))
            .flat_map(|scope| self.reads[scope].iter().copied())
            .collect::<std::collections::BTreeSet<usize>>()
            .into_iter()
            .map(PipelineId)
            .collect();
        for holder in holders {
            let mut stated = None;
            self.reach(holder, &mut |breaker, _| {
                let producer = breaker
                    .as_producer()
                    .expect("a holder that pipelines read is a producer");
                let consumer = producer
                    .base()
                    .downstream
                    .clone()
                    .expect("a holder that pipelines read pushes to them");
                stated = Some((producer.complete(), consumer));
            });
            let (complete, consumer) = stated.expect("a holder reaches its breaker");
            if complete.is_empty() {
                continue;
            }
            let region = Projection::of(&complete)
                .unwrap_or_else(|why| panic!("a holder states a projection of its keys: {why}"));
            crate::interpreter::notifications::notify_shared(
                &consumer,
                &region,
                &mut Landing::offer(),
            );
        }
    }

    /// Close the scope's pipeline once every pipeline it reads has finished and everything
    /// offered to it is queued.
    pub(super) fn close_after_reads(&self) {
        let mut offered = self.offers.lock().unwrap_or_else(PoisonError::into_inner);
        if let ScopeInput::Ordinary { close, .. } = &mut offered.intake
            && *close == IntakeClose::Open
        {
            *close = IntakeClose::AfterReads;
        }
    }

    /// The scope's intake, with a close after reads turned into a close once every read has
    /// landed its final pushes. Each read's finish counts down after those pushes land, so an
    /// admission that misses the last count finds it on any later admission.
    fn intake(&self, dispatcher: &Dispatcher) -> std::sync::MutexGuard<'_, Offered> {
        let mut offered = self.offers.lock().unwrap_or_else(PoisonError::into_inner);
        if let ScopeInput::Ordinary { close, .. } = &mut offered.intake
            && *close == IntakeClose::AfterReads
            && dispatcher.only_arrivals_remain(self.attached().pipeline)
        {
            *close = IntakeClose::Requested;
        }
        offered
    }

    /// Close the scope's pipeline once everything offered to it is queued.
    pub(super) fn close_offers(&self) {
        let mut offered = self.offers.lock().unwrap_or_else(PoisonError::into_inner);
        if let ScopeInput::Ordinary { close, .. } = &mut offered.intake
            && matches!(close, IntakeClose::Open | IntakeClose::AfterReads)
        {
            *close = IntakeClose::Requested;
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
        // A parent-fed loop queues the rows its drive's source has delivered, and a ready retry
        // with them or alone. Its intake never closes the pipeline.
        let idle = dispatcher.outstanding(pipeline) == 0;
        let can_close = idle && offered.retry.is_none();
        let mut region = match &mut offered.intake {
            ScopeInput::Parent(rows) => rows.ready().and_then(|(ready, rest)| {
                if ready.is_empty() {
                    return None;
                }
                rows.held = (!rest.is_empty()).then_some(rest);
                Some(ready)
            }),
            ScopeInput::Ordinary { pending, close } => {
                if !ready || !reads_ready {
                    return false;
                }
                // A request can park positions even after its last input arrived.
                if *close == IntakeClose::Requested && pending.is_none() && can_close {
                    *close = IntakeClose::Closed;
                    drop(offered);
                    dispatcher.close(pipeline);
                    return true;
                }
                pending.take()
            }
        };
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

    /// Whether positions wait for inputs (`Offered::retry`), ready or not.
    pub(super) fn waits_for_inputs(&self) -> bool {
        self.offers
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .retry
            .is_some()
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

/// A dropped body leaves no entry placed and no completion recorded at a pipeline of its run.
impl Drop for Body {
    fn drop(&mut self) {
        self.unplace();
        if let Some(target) = self.driver_target() {
            *target.write().unwrap_or_else(PoisonError::into_inner) = None;
        }
    }
}

pub(super) struct Request {
    /// Whether the request has read the drive's source for newly delivered positions.
    read: bool,
    /// The positions the request runs: its package's, and those an earlier request left waiting
    /// for inputs.
    covers: TileGuard,
    /// Whether positions waited for inputs when the request began ([`Body::take_waited`]).
    waited: bool,
    package: WorkPackage,
}

/// The position or closing round whose body is running or whose step is queued.
pub(super) enum Round {
    Position(TileGuard),
    Closing,
}

/// Why a request is selecting another round or completing.
pub(super) enum RoundOutcome {
    Start,
    PositionComplete,
    Park,
    End,
}

impl InductionRun {
    pub(super) fn new(body: Body, reads: &[Vec<usize>]) -> Self {
        let mut sources = Vec::new();
        let mut nested_readers = Vec::new();
        for (local, deps) in reads.iter().enumerate() {
            if deps.is_empty() {
                sources.push(PipelineId(local));
            } else if matches!(body.members[local], Member::Scope(_)) {
                nested_readers.push(PipelineId(local));
            }
        }
        Self {
            body,
            sources,
            nested_readers,
        }
    }
}

pub(super) struct InductionBorrow<'a>(crate::interpreter::tile_operators::StoreBorrow<'a>);

impl std::ops::Deref for InductionBorrow<'_> {
    type Target = InductionStoreProducer;
    fn deref(&self) -> &Self::Target {
        self.0
            .as_induction_store()
            .expect("a loop store has concrete induction state")
    }
}

impl std::ops::DerefMut for InductionBorrow<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.0
            .as_induction_store_mut()
            .expect("a loop store has concrete induction state")
    }
}

pub(super) fn induction(store: &StoreCell) -> InductionBorrow<'_> {
    InductionBorrow(store.write())
}

impl InductionStoreProducer {
    fn run(&self) -> &InductionRun {
        self.run.as_ref().expect("an induction run is planned")
    }
    fn run_mut(&mut self) -> &mut InductionRun {
        self.run.as_mut().expect("an induction run is planned")
    }

    /// The run's body, for the execution that attaches and drives it.
    pub(super) fn body_mut(&mut self) -> &mut Body {
        &mut self.run_mut().body
    }

    fn pipeline(&self, local: PipelineId) -> PipelineId {
        self.run().body.global(local)
    }

    pub(super) fn hold_followers(&mut self, dispatcher: &Dispatcher) {
        self.run_mut().body.hold_followers(dispatcher);
    }

    /// Open the request `package`: the request it completes at once, and the first round's work.
    pub(super) fn begin_shared(
        &mut self,
        schedule: &mut LoopSchedule,
        package: WorkPackage,
    ) -> (Option<WorkPackage>, RoundWork) {
        let request = self.begin_package(schedule, package);
        self.queue_package_round(schedule, request, RoundOutcome::Start)
    }

    /// Begin the loop's finish: close the body's sources and the step's arrivals, so the step
    /// finishes once every inner pipeline has.
    ///
    /// # Panics
    ///
    /// Where a request is open, or a position waits for inputs: a round left undecided
    /// (`LoopSchedule::BetweenRounds::rerun`) or a parked retry (`Offered::retry`). A root loop's
    /// pipeline stays open while one of its positions waits ([`Body::queue_offered`]). A
    /// nested loop's pipeline closes in the drain of the loop around it. A row the nested loop
    /// leaves waiting leaves a position of that loop waiting, so that drain has not begun
    /// (`src/interpreter/design-dispatcher.md`, "A loop in rounds").
    pub(super) fn begin_shared_finish(
        &mut self,
        schedule: &mut LoopSchedule,
        dispatcher: &Dispatcher,
    ) {
        assert!(
            matches!(
                schedule,
                LoopSchedule::New | LoopSchedule::BetweenRounds { rerun: None }
            ),
            "a loop finishes after completing its requests, with no round left undecided"
        );
        assert!(
            !self.run().body.waits_for_inputs(),
            "a loop finishes with no position waiting for inputs: its pipeline stays open while \
             one waits"
        );
        *schedule = LoopSchedule::Draining;
        self.run().body.begin_drain(dispatcher);
    }

    fn reach_local(&self, pipeline: PipelineId, call: &mut Call<'_>) {
        self.run().body.reach(pipeline, call);
    }

    pub(super) fn clear_run(&mut self) {
        if self.run.is_none() {
            return;
        }
        for placement in self.seed_placements() {
            placement.set(None);
        }
        if let Some(entry) = self.base().placement.clone() {
            entry.set_scope(None);
        }
        self.run = None;
    }

    pub(crate) fn begin_loop_run(&mut self) {
        let Some(run) = &self.run else { return };
        let count = run.body.members.len();
        for local in 0..count {
            self.reach_local(PipelineId(local), &mut |breaker, _| breaker.begin_run());
        }
    }

    fn terminal(&self) -> bool {
        self.final_guard().is_universal()
    }

    /// The path of the position the next round runs, and whether the drive emitted it before a
    /// restore: the position the drive has emitted past the store's decided path, where there is
    /// one, as in a run recovered from copies taken between the drive's emit and the store's step;
    /// otherwise the next position the source delivers. `None` once the source delivers no more.
    fn next_round_position(&mut self) -> Option<(Vec<Value>, bool)> {
        let drive = self.drive();
        let decided = self.decided_through();
        let mut next = None;
        self.reach_local(drive, &mut |breaker, _| {
            next = breaker.as_producer().and_then(|producer| {
                match producer.emitted_undecided(decided.as_ref()) {
                    Some(emitted) => Some((emitted, true)),
                    None => producer
                        .next_position()
                        .flatten()
                        .map(|position| (position, false)),
                }
            });
        });
        next
    }

    /// The drive: the one source pipeline in the store's chain whose breaker answers
    /// The scope's pipeline whose chain holds the drive (`TileProducer::next_position`).
    fn drive(&self) -> PipelineId {
        self.run().body.driver
    }

    /// Have the entry in front of the drive's source offer the scope a push of the source's keys
    /// as positions of the store's input: the drive reads its source by pull, so no push of the
    /// source reaches the scope's entry otherwise, and the scope would wait for each round until
    /// the source is whole.
    pub(super) fn decide_through_drive(&mut self) {
        let input = self.input_tiling(InputId::ONLY);
        let target = self
            .drive_target()
            .expect("a loop's drive offers its source's pushes");
        let offers = self.run().body.offers.clone();
        *target.write().unwrap_or_else(PoisonError::into_inner) = Some((offers, input));
    }

    /// Undo [`decide_through_drive`](Self::decide_through_drive): the drive's source's pushes
    /// offer the scope nothing.
    pub(super) fn forget_through_drive(&mut self) {
        if let Some(target) = self.drive_target() {
            *target.write().unwrap_or_else(PoisonError::into_inner) = None;
        }
    }

    /// Whether the drive's source's pushes offer the scope their keys.
    pub(super) fn decides_through_drive(&mut self) -> bool {
        self.drive_target().is_some_and(|target| {
            target
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_some()
        })
    }

    /// Where the drive's source's pushes are offered ([`CompletionTarget`]).
    fn drive_target(&mut self) -> Option<CompletionTarget> {
        self.run().body.driver_target()
    }

    /// The paths the pushes `regions` from the range in front of `consumer` take to the drive's
    /// entry ([`routes_to`]).
    pub(super) fn routes(
        &mut self,
        consumer: &SharedConsumer,
        regions: &[Projection],
    ) -> Vec<Route> {
        let drive = self.drive();
        let _placed = Placed::new(&self.run().body.placements);
        routes_to(consumer, regions, drive.0)
    }

    /// Where a push of `region` from the range in front of `consumer` lands at the drive's entry,
    /// as guards of the drive's input, the drive's source: a planner probes how a live source's
    /// arrivals reach the scope's rounds.
    pub(super) fn arrivals(
        &mut self,
        consumer: &SharedConsumer,
        region: &Projection,
    ) -> Vec<Arrival> {
        let drive = self.drive();
        let _placed = Placed::new(&self.run().body.placements);
        probe(consumer, drive, region, drive.0)
    }

    /// Have the drive read what its source holds, emitting nothing: a consume at no position. A
    /// loop nested in another learns the positions of a row once the round of the loop around it
    /// has run, so the scope reads them before it runs the row's rounds.
    fn read_source(&mut self) {
        let drive = self.drive();
        self.reach_local(drive, &mut |breaker, input| {
            let none = breaker.input_tiling(input).empty_guard();
            let operation = begin_operation(breaker);
            breaker.consume_impl(input, none);
            end_operation(operation, breaker);
        });
    }

    /// Route the row to nested readers through the drive. A nested reader with no
    /// arrival takes the row itself where its input accepts it.
    fn rows_for_children(&self, guard: &TileGuard) -> Vec<(PipelineId, TileGuard)> {
        let readers = &self.run().nested_readers;
        if readers.is_empty() {
            return Vec::new();
        }
        let drive = self.drive();
        let mut consumer = None;
        self.reach_local(drive, &mut |breaker, _| {
            consumer = breaker
                .as_producer()
                .and_then(|producer| producer.base().downstream.clone());
        });
        let consumer = consumer.expect("a loop's drive pushes to the pipelines that read it");
        let region = Projection::of(guard)
            .unwrap_or_else(|why| panic!("a loop's round names a row of its store: {why}"));
        let mut landing = Landing::probe(self.pipeline(drive));
        crate::interpreter::notifications::notify_shared(&consumer, &region, &mut landing);
        let arrivals = landing.arrivals();
        readers
            .iter()
            .flat_map(|&reader| {
                let landed: Vec<(PipelineId, TileGuard)> = arrivals
                    .iter()
                    .filter(|arrival| arrival.pipeline.0 == self.pipeline(reader).0)
                    .map(|arrival| (reader, arrival.guard.clone()))
                    .collect();
                if !landed.is_empty() {
                    return landed;
                }
                let mut fits = false;
                self.reach_local(reader, &mut |breaker, input| {
                    fits = guard.check_from(&breaker.input_tiling(input))
                });
                match fits {
                    true => vec![(reader, guard.clone())],
                    false => Vec::new(),
                }
            })
            .collect()
    }

    fn begin_package(&mut self, schedule: &mut LoopSchedule, package: WorkPackage) -> Request {
        assert!(
            matches!(
                schedule,
                LoopSchedule::New | LoopSchedule::BetweenRounds { .. }
            ),
            "a loop completes one request before starting another"
        );
        let waited = self.run().body.take_waited();
        let covers = match &waited {
            Some(waited) => package.guard.union(waited),
            None => package.guard.clone(),
        };
        if matches!(schedule, LoopSchedule::New) {
            // The drive reads before the opening step, so the step emits no position outside
            // a round. Each emitted position must run the body before the next store step.
            self.read_source();
            let none = self.input_tiling(InputId::ONLY).empty_guard();
            self.consume_impl(InputId::ONLY, none);
            *schedule = LoopSchedule::BetweenRounds { rerun: None };
        }
        let rows = !matches!(self.tiling(), Tiling::Store { .. });
        if rows {
            self.read_source();
        }
        // The store takes first what the body has decided since positions began to wait, so the
        // drive emits the next position past the ones now decided.
        if let Some(waited) = &waited {
            self.step_round(waited);
        }
        Request {
            read: rows,
            covers,
            waited: waited.is_some(),
            package,
        }
    }

    /// Keep `waiting`, the positions a request leaves undecided, waiting for inputs: a push that
    /// reaches the scope's body or the entry in front of the store's body once an input grows
    /// offers them again, and the request that offer brings runs them ([`Body::queue_offered`]).
    fn wait_for_inputs(&mut self, waiting: TileGuard) {
        let entry = self.base().placement.clone();
        self.run().body.set_waiting(Some(waiting), entry.as_ref());
    }

    /// Keep a root request's undecided positions until the store is terminal. Even a root
    /// loop with one store per row needs a later input push to wake those positions. A loop
    /// that receives rows from its parent gets the row again next round, so only positions
    /// already waiting when the request began need a retry there.
    fn keep_undecided(&mut self, covers: &TileGuard, waited: bool) {
        let undecided = self.unreleased_input(InputId::ONLY, covers);
        let done = if !matches!(self.tiling(), Tiling::Store { .. })
            && self.run().body.takes_parent_rows()
        {
            !waited
        } else {
            self.terminal()
        };
        match undecided.is_empty() || done {
            true => self.run().body.set_waiting(None, None),
            false => self.wait_for_inputs(undecided),
        }
    }

    /// The next round of the open request: the request, where it has no round left, and the
    /// round's work.
    pub(super) fn queue_package_round(
        &mut self,
        schedule: &mut LoopSchedule,
        mut request: Request,
        outcome: RoundOutcome,
    ) -> (Option<WorkPackage>, RoundWork) {
        match outcome {
            RoundOutcome::Start | RoundOutcome::PositionComplete => {}
            RoundOutcome::Park => {
                let waiting = self.unreleased_input(InputId::ONLY, &request.covers);
                self.wait_for_inputs(waiting);
                return (Some(request.package), RoundWork::default());
            }
            RoundOutcome::End => {
                self.keep_undecided(&request.covers, request.waited);
                return (Some(request.package), RoundWork::default());
            }
        }
        let rows = !matches!(self.tiling(), Tiling::Store { .. });
        // A round an earlier request left undecided runs again first: what it read has grown.
        let LoopSchedule::BetweenRounds { rerun } = schedule else {
            unreachable!("a loop selects its next round between rounds");
        };
        let mut position_guard = rerun
            .take()
            .filter(|guard| !self.unreleased_input(InputId::ONLY, guard).is_empty());
        let mut emitted_before_restore = false;
        while position_guard.is_none() && !self.terminal() {
            if let Some((position, emitted)) = self.next_round_position() {
                if request.covers.covers_path(&position) {
                    position_guard = Some(
                        Projection::of_path(&position).guard(&self.input_tiling(InputId::ONLY)),
                    );
                    emitted_before_restore = emitted;
                }
                break;
            }
            // A flat scope reads newly delivered source positions at most once per request,
            // after exhausting the positions the drive buffered before this request.
            if request.read {
                break;
            }
            self.read_source();
            request.read = true;
        }
        if let Some(guard) = position_guard {
            let mut work = self.round_on(&guard);
            if emitted_before_restore {
                self.run().body.deliver_again(Some(&guard));
            }
            self.run().body.queue_grown(&mut work);
            *schedule = LoopSchedule::InRound {
                request,
                kind: Round::Position(guard),
            };
            return (None, work);
        }
        let closing = (rows || (matches!(outcome, RoundOutcome::Start) && !self.terminal()))
            && !self
                .unreleased_input(InputId::ONLY, &request.covers)
                .is_empty();
        if !closing {
            self.keep_undecided(&request.covers, request.waited);
            return (Some(request.package), RoundWork::default());
        }
        // Render the drive once more at no position so the closing round can release the
        // whole row, including an empty row. A flat request closes only un-emitted positions.
        if rows {
            self.read_source();
        }
        let mut work = self.round_on(&request.covers);
        // What grew since the last round is read in this one too: a closing round runs its rows'
        // readers, a nested loop's among them, and a reader that has not read what grew would
        // offer the nested loop none of the positions it brings.
        self.run().body.queue_grown(&mut work);
        *schedule = LoopSchedule::InRound {
            request,
            kind: Round::Closing,
        };
        (None, work)
    }

    /// Step the queued round after its body and held pushes settle.
    pub(super) fn complete_round(
        &mut self,
        schedule: &mut LoopSchedule,
    ) -> (Request, RoundOutcome) {
        let LoopSchedule::InRound { request, kind } =
            std::mem::replace(schedule, LoopSchedule::BetweenRounds { rerun: None })
        else {
            unreachable!("a loop steps one queued round");
        };
        debug_assert!(
            !self.run().body.redelivery_waits(),
            "a round's step runs once every redelivered region is queued"
        );
        let outcome = match kind {
            Round::Position(guard) => {
                self.step_round(&guard);
                if self.unreleased_input(InputId::ONLY, &guard).is_empty() {
                    RoundOutcome::PositionComplete
                } else {
                    // Retry the exact position when a later request wakes its wider coverage.
                    *schedule = LoopSchedule::BetweenRounds { rerun: Some(guard) };
                    RoundOutcome::Park
                }
            }
            Round::Closing => {
                self.step_round(&request.covers);
                RoundOutcome::End
            }
        };
        (request, outcome)
    }

    /// The body's work for one position or closing row, before the store steps it.
    fn round_on(&mut self, guard: &TileGuard) -> RoundWork {
        let mut work = RoundWork::default();
        self.read_cycle_again();
        for &source in &self.run().sources {
            work.notify(self.pipeline(source), guard);
        }
        for (reader, row) in self.rows_for_children(guard) {
            // A reader whose input has released the whole row consumed it final, its end
            // included, and reads it no more: it is no longer there to read. A row released in
            // part is read again whole, for its end.
            let mut released = false;
            self.reach_local(reader, &mut |breaker, input| {
                released = guard_covers(&breaker.input_taken(input), &row)
            });
            if released {
                continue;
            }
            let Member::Scope(child) = &self.run().body.members[reader.0] else {
                unreachable!("a nested reader is a loop")
            };
            work.hold_round(child, &row);
        }
        work
    }

    /// Step the store after the round's body and held pushes have settled. The store steps the
    /// positions of the round its input has decided; positions not decided yet stay unreleased,
    /// and the scope keeps them waiting for inputs (`Offered::retry`).
    fn step_round(&mut self, guard: &TileGuard) {
        self.consume_impl(InputId::ONLY, guard.clone());
    }
}

/// Call `call` with `member`'s breaker, the inner pipeline `pipeline`'s: in `store`'s chain, or
/// a nested loop's scope.
pub(super) fn reach_member(member: &Member, call: &mut Call<'_>) {
    match member {
        Member::Scope(store) => call(&mut *induction(store), InputId::ONLY),
        Member::Chain(handle) => call(
            &mut *handle.write().unwrap_or_else(PoisonError::into_inner),
            InputId::ONLY,
        ),
    }
}

impl InductionStoreProducer {
    /// The consumer the scope's pipeline pushes to, the store's, and whether the store pushes a
    /// region of its keys: a nested store pushes rows, and a flat store the positions its rounds
    /// decide where it pushes any before it is terminal (`pushes_complete_positions`). Any other
    /// pushes everything, once it is terminal.
    pub(super) fn pushing_end(&self) -> (SharedConsumer, bool, Vec<Projection>) {
        let keyed = matches!(self.tiling(), Tiling::DataFunction { .. })
            || crate::interpreter::commit_operator::pushes_complete_positions(self.tiling());
        let downstream = self
            .base()
            .downstream
            .clone()
            .unwrap_or_else(|| panic!("{} is read, so it pushes to a consumer", self.name()));
        (downstream, keyed, pushes_of(self.tiling()))
    }
}

/// Local entry placement for a planning probe, cleared when the probe returns.
struct Placed<'p> {
    placements: &'p [Vec<Placement>],
}

impl<'p> Placed<'p> {
    fn new(placements: &'p [Vec<Placement>]) -> Self {
        for (pipeline, placements) in placements.iter().enumerate() {
            for placement in placements {
                debug_assert!(
                    placement.get().is_none(),
                    "a loop scope's inner entries are unplaced while the scope does not run"
                );
                placement.set(Some(PipelineId(pipeline)));
            }
        }
        Self { placements }
    }
}

impl Drop for Placed<'_> {
    fn drop(&mut self) {
        for placement in self.placements.iter().flatten() {
            placement.set(None);
        }
    }
}

#[cfg(test)]
mod tests {
    use indoc::indoc;

    use super::super::plan::{Execution, Planner, ScopeRuns};
    use super::super::scope::{Scope, ScopeSteps};
    use super::*;
    use crate::ccl::context::{CompiledProgram, GlobalContext, compile_program};
    use crate::ccl::load::LoadedProgram;
    use crate::interpreter::commit_operator::store_frontier;
    use crate::interpreter::operator_conversion::OperatorMap;
    use crate::interpreter::tile_operators::TileProducer;
    use crate::interpreter::tile_operators::test_helpers::keys_between;
    use crate::interpreter::{Position, Tile};

    #[test]
    fn a_root_loop_over_rows_retries_undecided_input_on_a_later_wake() {
        let mut ctx = GlobalContext::default();
        let _sink = ctx.register_test_sink("out");
        let source = LoadedProgram::test(indoc! {"
            def exc_big(n):
                if n > 20:
                    raise n
                n
            out = test_sink()
            result = try:
                         sum([sum([exc_big(7) for q in r]) for r in [[1, 2], [3, 4]]])
                     except Int as e:
                         0 - e
            out << result
        "});
        let program = compile_program(&mut ctx, &source, Box::new(|| {})).unwrap();
        let mut runs = ScopeRuns::new();
        let scope = Planner::root_row_loop(&program, &mut runs);
        let mut dispatcher = Dispatcher::new(vec![vec![]], usize::MAX);
        let _execution = Execution::new(&[Some(scope.clone())], &mut dispatcher);
        let mut store = induction(&scope);
        store.begin_run();

        // The root request ends before the drive delivers its first position.
        let input = store.input_tiling(InputId::ONLY);
        let region = input.universal_guard();
        assert!(!store.terminal());
        assert!(store.input_taken(InputId::ONLY).is_empty());
        store.keep_undecided(&region, false);
        let (entry, placement) = Entry::unplaced(input);
        let body = store.body_mut();
        placement.set_scope(Some(body.offers.clone()));
        assert!(!body.queue_offered(&dispatcher, true));
        entry.wake(&Projection::Everything);
        assert!(body.queue_offered(&dispatcher, true));
        let retry = dispatcher
            .claim_of(PipelineId(0))
            .expect("the root retries");
        assert_eq!(retry.guard, region);
    }

    /// A redelivered reader that also reads a pipeline the same redelivery feeds is queued only
    /// once that pipeline has consumed its region ([`Body::ready_redelivered`]).
    #[test]
    fn a_redelivered_reader_waits_for_a_redelivered_pipeline_it_reads() {
        let compiled = Compiled::of(indoc! {r"
            out = test_sink()
            total := 0
            for i in [1, 2, 3, 4]:
                total += sum([sum(g) for g in groupby([1, 2, 3, 4, 5, 6], \e -> e // i)])
            out << total
        "});
        let dispatcher = &compiled.dispatcher;
        let mut scope = induction(&compiled.scope);
        let body = scope.body_mut();
        // An inner reader with two reads, one of them upstream of the other.
        let (upstream, downstream) = body
            .pipelines()
            .into_iter()
            .find_map(|reader| {
                let reads = &dispatcher.infos[reader.0].reads;
                reads
                    .iter()
                    .find(|&&read| {
                        reads.iter().any(|&other| {
                            dispatcher.reads_through(PipelineId(other), PipelineId(read))
                        })
                    })
                    .map(|&read| (PipelineId(read), reader))
            })
            .expect("the body has a reader that reads a pipeline upstream of another it reads");
        let row = keys_between(0, 0);
        body.offers.lock().unwrap().redelivered =
            vec![(downstream, row.clone()), (upstream, row.clone())];
        let queue = |body: &Body| {
            let ready = body.ready_redelivered(dispatcher, &[]);
            let queued: Vec<(usize, PipelineId)> =
                ready.iter().map(|(at, reader, _)| (*at, *reader)).collect();
            for (_, reader, row) in ready {
                dispatcher.queue_for(reader, &row);
            }
            body.offers.lock().unwrap().remove_redelivered(&queued);
            queued.len()
        };

        assert_eq!(queue(body), 1);
        assert!(
            body.redelivery_waits(),
            "the step waits for the reader's region"
        );
        assert!(
            dispatcher.claim_of(downstream).is_none(),
            "the reader waits for the pipeline it reads"
        );
        let package = dispatcher
            .claim_of(upstream)
            .expect("the upstream region is queued");
        assert_eq!(queue(body), 0, "its package is outstanding");
        dispatcher.acknowledge(package);
        assert_eq!(queue(body), 1);
        assert!(!body.redelivery_waits());
        assert_eq!(dispatcher.claim_of(downstream).map(|p| p.guard), Some(row));
    }

    /// A body's step waits while a redelivered region is not queued ([`Body::queue_step`]).
    #[test]
    fn a_step_waits_for_a_redelivered_region() {
        let compiled = Compiled::of(SUM);
        let dispatcher = &compiled.dispatcher;
        let ready = Arc::new(ScopeReady::new(Arc::default()));
        let mut scope = induction(&compiled.scope);
        let body = scope.body_mut();
        let hold = body.attached().hold;
        assert!(dispatcher.release_followers_if(hold, dispatcher.followers_hold(hold)));
        let reader = body.pipelines()[0];
        let region = keys_between(0, 0);
        body.offers.lock().unwrap().redelivered = vec![(reader, region.clone())];
        assert!(!body.queue_step(dispatcher, &region, &ready));
        body.offers
            .lock()
            .unwrap()
            .remove_redelivered(&[(0, reader)]);
        assert!(body.queue_step(dispatcher, &region, &ready));
    }

    /// A redelivered reader behind a nested loop that has work waits for it
    /// ([`Body::ready_redelivered`]).
    #[test]
    fn a_redelivered_reader_waits_for_a_busy_nested_loop_it_reads() {
        let compiled = Compiled::of(indoc! {"
            out = test_sink()
            total := 0
            for x in [1, 2, 3]:
                inner := 0
                for y in [1, 2]:
                    inner += x * y
                total += inner
            out << total
        "});
        let dispatcher = &compiled.dispatcher;
        let mut scope = induction(&compiled.scope);
        let body = scope.body_mut();
        let child = body
            .members
            .iter()
            .position(|member| matches!(member, Member::Scope(_)))
            .map(|local| body.global(PipelineId(local)))
            .expect("a nested loop");
        let reader = body
            .pipelines()
            .into_iter()
            .find(|&reader| dispatcher.reads_through(reader, child))
            .expect("a pipeline reads the nested loop");
        body.offers.lock().unwrap().redelivered = vec![(reader, keys_between(0, 0))];
        assert!(body.ready_redelivered(dispatcher, &[child]).is_empty());
        assert_eq!(body.ready_redelivered(dispatcher, &[]).len(), 1);
        // The reader reads a follower of the nested loop, which runs only once the hold is
        // released, so the waiting region does not keep the hold.
        assert!(!body.redelivery_holds_followers(dispatcher));
    }

    #[test]
    fn a_closing_round_can_take_a_delivered_parent_row_again() {
        let compiled = Compiled::of(SUM);
        let mut scope = induction(&compiled.scope);
        let input = scope.input_tiling(InputId::ONLY);
        let body = scope.body_mut();
        let row = keys_between(0, 0);
        body.offer(&row);
        body.take_rows_from_outer(input);
        body.close_offers();
        assert!(
            !body.has_offers(&compiled.dispatcher),
            "the parent owns this intake's close"
        );
        assert!(!body.queue_offered(&compiled.dispatcher, true));
        for _ in 0..2 {
            body.hold_row(&row);
            assert!(body.queue_offered(&compiled.dispatcher, true));
            assert!(!body.queue_offered(&compiled.dispatcher, true));
            let request = compiled.dispatcher.claim_of(PipelineId(0)).unwrap();
            assert_eq!(request.guard, row);
            compiled.dispatcher.acknowledge(request);
        }
    }

    #[test]
    fn a_repeated_request_for_released_child_rows_needs_no_closing_round() {
        let compiled = Compiled::of(indoc! {"
            out = test_sink()
            total := 0
            for x in [1, 2, 3]:
                for y in [1, 2]:
                    total += x * y
            out << total
        "});
        compiled.consume(keys_between(0, 0));
        let child = induction(&compiled.scope)
            .body_mut()
            .members
            .iter()
            .find_map(|member| match member {
                Member::Scope(child) => Some(child.clone()),
                Member::Chain(_) => None,
            })
            .expect("nested row loop");
        let mut store = induction(&child);
        let covers = store.input_taken(InputId::ONLY);
        assert!(
            !covers.is_empty(),
            "the first parent row has already stepped"
        );
        let mut schedule = LoopSchedule::BetweenRounds { rerun: None };
        let request = Request {
            read: true,
            waited: false,
            package: WorkPackage {
                pipeline: store.run().body.attached().pipeline,
                guard: covers.clone(),
                index: 0,
            },
            covers,
        };
        let (finished, work) =
            store.queue_package_round(&mut schedule, request, RoundOutcome::Start);
        assert!(finished.is_some());
        assert!(work.0.is_empty());
    }

    #[test]
    fn a_parent_between_requests_releases_its_hold_for_a_woken_child() {
        let compiled = Compiled::of(indoc! {"
            out = test_sink()
            total := 0
            for x in [1, 2, 3]:
                for y in [1, 2]:
                    total += x * y
            out << total
        "});
        compiled.consume(keys_between(0, 0));
        let dispatcher = &compiled.dispatcher;
        let (hold, child) = {
            let mut parent = induction(&compiled.scope);
            let body = parent.body_mut();
            let child = body
                .members
                .iter()
                .find_map(|member| match member {
                    Member::Scope(child) => Some(child.clone()),
                    Member::Chain(_) => None,
                })
                .unwrap();
            (body.attached().hold, child)
        };
        let child_request = {
            let mut child = induction(&child);
            let body = child.body_mut();
            body.set_waiting(Some(keys_between(0, 0)), None);
            body.offers.lock().unwrap().wake();
            body.attached().pipeline
        };
        dispatcher.hold_followers(hold);
        compiled.steps.wake(dispatcher, child_request);
        for _ in 0..dispatcher.infos.len() {
            compiled.steps.run_next_visit(dispatcher);
            if let Some(package) = dispatcher.claim_of(child_request) {
                assert_eq!(dispatcher.outstanding(PipelineId(0)), 0);
                dispatcher.acknowledge(package);
                return;
            }
        }
        panic!("a ready child retry runs before the parent's next request");
    }

    #[rstest_log::rstest]
    #[case::ordinary(false)]
    #[case::parent_row(true)]
    fn a_wake_before_parking_and_one_after_admission_queue_one_retry(#[case] parent_row: bool) {
        let compiled = Compiled::of(SUM);
        let mut scope = induction(&compiled.scope);
        let input = scope.input_tiling(InputId::ONLY);
        let (entry, placement) = Entry::unplaced(input.clone());
        let body = scope.body_mut();
        if parent_row {
            body.take_rows_from_outer(input);
        }
        placement.set_scope(Some(body.offers.clone()));
        let waiting = keys_between(0, 0);
        entry.wake(&Projection::Everything);
        body.set_waiting(Some(waiting.clone()), None);
        assert!(body.queue_offered(&compiled.dispatcher, true));
        entry.wake(&Projection::Everything);
        assert!(!body.queue_offered(&compiled.dispatcher, true));
        assert_eq!(compiled.dispatcher.outstanding(PipelineId(0)), 1);
        let request = compiled
            .dispatcher
            .claim_of(PipelineId(0))
            .expect("one retry");
        assert_eq!(request.guard, waiting);
        assert_eq!(body.take_waited(), Some(waiting.clone()));
        body.set_waiting(Some(waiting), None);
        compiled.dispatcher.acknowledge(request);
        assert!(body.queue_offered(&compiled.dispatcher, true));
    }

    #[test]
    fn parent_fed_retry_waits_to_claim_while_its_followed_input_is_running() {
        let request = PipelineId(0);
        let feeder = PipelineId(1);
        let mut compiled = Compiled::over(SUM, Dispatcher::new(vec![vec![1], vec![]], usize::MAX));
        compiled.dispatcher.follow(request, feeder);
        let dispatcher = &compiled.dispatcher;
        let waiting = keys_between(0, 0);
        dispatcher.queue_for(feeder, &waiting);
        let active = dispatcher
            .claim_of(feeder)
            .expect("upstream package in flight");
        let mut scope = induction(&compiled.scope);
        let input = scope.input_tiling(InputId::ONLY);
        let (entry, placement) = Entry::unplaced(input.clone());
        let body = scope.body_mut();
        body.take_rows_from_outer(input);
        body.set_waiting(Some(waiting.clone()), Some(&placement));
        entry.wake(&Projection::Everything);
        assert!(body.queue_offered(dispatcher, true));
        assert!(dispatcher.claim_of(request).is_none());
        dispatcher.acknowledge(active);
        let retry = dispatcher
            .claim_of(request)
            .expect("followed input drained");
        assert_eq!(retry.guard, waiting);
        assert_eq!(body.take_waited(), Some(waiting));
        assert!(body.take_waited().is_none());
        dispatcher.acknowledge(retry);
    }

    #[test]
    fn fresh_input_and_a_woken_retry_share_one_package() {
        let compiled = Compiled::of(SUM);
        let mut scope = induction(&compiled.scope);
        let (entry, placement) = Entry::unplaced(scope.input_tiling(InputId::ONLY));
        let body = scope.body_mut();
        let waiting = keys_between(0, 0);
        let fresh = keys_between(2, 2);
        body.set_waiting(Some(waiting.clone()), Some(&placement));
        entry.wake(&Projection::Everything);
        body.offer(&fresh);
        assert!(body.queue_offered(&compiled.dispatcher, true));
        entry.wake(&Projection::Everything);
        assert!(!body.queue_offered(&compiled.dispatcher, true));
        let request = compiled
            .dispatcher
            .claim_of(PipelineId(0))
            .expect("one request");
        assert_eq!(request.guard, fresh.union(&waiting));
        assert_eq!(body.take_waited(), Some(waiting));
        assert!(body.take_waited().is_none());
    }

    #[test]
    fn an_already_queued_ordinary_request_takes_the_woken_positions() {
        let compiled = Compiled::of(SUM);
        let mut scope = induction(&compiled.scope);
        let (entry, placement) = Entry::unplaced(scope.input_tiling(InputId::ONLY));
        let body = scope.body_mut();
        let waiting = keys_between(0, 0);
        let fresh = keys_between(1, 1);
        body.set_waiting(Some(waiting.clone()), Some(&placement));
        body.offer(&fresh);
        assert!(body.queue_offered(&compiled.dispatcher, true));
        entry.wake(&Projection::Everything);
        assert!(!body.queue_offered(&compiled.dispatcher, true));
        let request = compiled
            .dispatcher
            .claim_of(PipelineId(0))
            .expect("ordinary request");
        assert_eq!(request.guard, fresh);
        let active = scope.begin_package(&mut LoopSchedule::default(), request);
        assert!(active.waited);
        assert_eq!(active.covers, fresh.union(&waiting));
        assert_eq!(compiled.dispatcher.outstanding(PipelineId(0)), 1);
        assert!(scope.body_mut().take_waited().is_none());
    }

    /// A loop's pipeline over a source started whole stays open while a position waits, so the
    /// wake queues the retry there and the pipeline closes only after it.
    #[test]
    fn a_loop_started_whole_stays_open_while_a_position_waits() {
        let compiled = Compiled::of(SUM);
        let dispatcher = &compiled.dispatcher;
        let request = PipelineId(0);
        let input = induction(&compiled.scope).input_tiling(InputId::ONLY);
        compiled
            .execution
            .start_whole(dispatcher, request, &input, &input.empty_guard());
        let package = dispatcher.claim_of(request).expect("the whole input");
        let mut scope = induction(&compiled.scope);
        let (entry, placement) = Entry::unplaced(input);
        let body = scope.body_mut();
        let waiting = keys_between(0, 0);
        body.set_waiting(Some(waiting.clone()), Some(&placement));
        dispatcher.acknowledge(package);
        assert!(!body.queue_offered(dispatcher, true));
        assert!(
            !dispatcher.ready_to_finish(request.0),
            "a loop's pipeline stays open while a position waits"
        );
        entry.wake(&Projection::Everything);
        assert!(body.queue_offered(dispatcher, true));
        let retry = dispatcher.claim_of(request).expect("the woken retry");
        assert_eq!(retry.guard, waiting);
        assert_eq!(body.take_waited(), Some(waiting));
        body.set_waiting(None, None);
        dispatcher.acknowledge(retry);
        assert!(body.queue_offered(dispatcher, true), "the scope closes it");
        assert!(dispatcher.ready_to_finish(request.0));
    }

    #[test]
    #[should_panic(expected = "a loop finishes with no position waiting for inputs")]
    fn a_loop_does_not_begin_its_finish_while_a_position_waits() {
        let compiled = Compiled::of(SUM);
        let mut scope = induction(&compiled.scope);
        scope.body_mut().set_waiting(Some(keys_between(0, 0)), None);
        scope.begin_shared_finish(
            &mut LoopSchedule::BetweenRounds { rerun: None },
            &compiled.dispatcher,
        );
    }

    /// `total` summed over `[1, 2, 3]` and written to `out`: 6.
    const SUM: &str = indoc! {"
        out = test_sink()
        total := 0
        for x in [1, 2, 3]:
            total += x
        out << total
    "};

    /// [`SUM`] with the write guarded by `x > 1`: 5. The guard puts `Memo`s inside the cycle,
    /// between the drive's and the store's body.
    const GUARDED_SUM: &str = indoc! {"
        out = test_sink()
        total := 0
        for x in [1, 2, 3]:
            if x > 1:
                total += x
        out << total
    "};

    /// A program compiled with its sinks unpulled and no notification delivered, and the scope of
    /// its outer loop store.
    struct Compiled {
        _runs: ScopeRuns,
        steps: ScopeSteps,
        _program: CompiledProgram,
        _ctx: GlobalContext,
        operators: OperatorMap,
        scope: StoreCell,
        dispatcher: Dispatcher,
        execution: Execution,
    }

    impl Compiled {
        fn of(source: &str) -> Self {
            Self::over(source, Dispatcher::new(vec![vec![]], usize::MAX))
        }

        fn over(source: &str, mut dispatcher: Dispatcher) -> Self {
            let mut ctx = GlobalContext::default();
            let _sink = ctx.register_test_sink("out");
            let loaded = LoadedProgram::test(source);
            let program = compile_program(&mut ctx, &loaded, Box::new(|| {}))
                .unwrap_or_else(|errors| panic!("{source} compiles: {errors:?}"));
            let operators = ctx.take_operator_map();
            let mut roots = operators.operators().into_iter().filter_map(|fan| {
                let store = fan.store()?;
                let outer = matches!(store.read().tiling(), Tiling::Store { .. });
                outer.then_some(crate::interpreter::tile_operators::StoreRead {
                    fan: fan.id(),
                    store,
                })
            });
            let mut planner = Planner::default();
            planner.store_pipeline(roots.next().expect("one outer loop store"));
            assert!(roots.next().is_none(), "one outer loop store");
            let mut runs = ScopeRuns::new();
            let scope = planner.build_scope(0, usize::MAX, &mut runs);
            induction(&scope).begin_run();
            dispatcher.order(PipelineId(0));
            let mut scopes = vec![None; dispatcher.infos.len()];
            scopes[0] = Some(scope.clone());
            let execution = Execution::new(&scopes, &mut dispatcher);
            let steps = execution.scope_steps(&dispatcher);
            Self {
                steps,
                _runs: runs,
                _program: program,
                _ctx: ctx,
                operators,
                scope,
                dispatcher,
                execution,
            }
        }

        fn tick(&self) -> Option<PipelineId> {
            let mut root = |_: PipelineId, _: &mut Call<'_>| {
                panic!("the test's pipelines all belong to its induction run");
            };
            let mut reach = |pipeline: PipelineId, call: &mut Call<'_>| {
                self.execution.reach(pipeline, &mut root, call);
            };
            match self.dispatcher.try_claim(None) {
                Next::Package(package) => {
                    let pipeline = package.pipeline;
                    self.execution
                        .consume(&self.dispatcher, &mut reach, package);
                    self.steps.wake(&self.dispatcher, pipeline);
                    Some(pipeline)
                }
                Next::Finish { pipeline } => {
                    self.execution
                        .finish(&self.dispatcher, &mut reach, pipeline);
                    self.steps.wake(&self.dispatcher, pipeline);
                    Some(pipeline)
                }
                Next::Wait(_) => {
                    assert!(
                        self.steps.run_next_visit(&self.dispatcher),
                        "a pending loop has body, settlement, or step work"
                    );
                    None
                }
                Next::Done => panic!("a test ticks only while work remains"),
                Next::Failed => panic!("the test run failed"),
            }
        }

        fn drain_request(&self) {
            for _ in 0..1000 {
                if self.dispatcher.outstanding(PipelineId(0)) == 0 {
                    return;
                }
                self.tick();
            }
            panic!("a finite loop completes its request");
        }

        fn consume(&self, guard: TileGuard) {
            self.dispatcher.notify(PipelineId(0), &guard);
            self.drain_request();
        }

        fn run_one_round(&self) {
            let step = induction(&self.scope).run().body.attached().step;
            for _ in 0..1000 {
                if self.tick() == Some(step) {
                    return;
                }
            }
            panic!("a queued round reaches its store step");
        }

        /// The store as a consuming breaker answers it.
        fn snapshot(&self) -> Tile {
            let store = induction(&self.scope);
            let guard = store.tiling().universal_guard();
            store.get(guard)
        }

        /// The value the store holds for its one variable.
        fn value(&self) -> Value {
            let state = self.operators.live_state();
            assert_eq!(state.len(), 1, "one variable: {state:?}");
            state.into_values().next().expect("one variable")
        }
    }

    #[test]
    fn a_flat_request_closes_only_if_it_has_run_no_position() {
        let request = PipelineId(0);
        let fresh = Compiled::of(SUM);
        // The drive starts at 0, outside this request. It still owes one close for 2.
        fresh.dispatcher.notify(request, &keys_between(2, 2));
        assert_eq!(fresh.tick(), Some(request));
        let Scope::Loop { schedule, .. } = fresh.execution.request_scope(request) else {
            unreachable!()
        };
        assert!(matches!(
            &*schedule.lock().unwrap(),
            LoopSchedule::InRound {
                kind: Round::Closing,
                ..
            }
        ));
        fresh.run_one_round();
        assert_eq!(fresh.dispatcher.outstanding(request), 0);

        let advanced = Compiled::of(SUM);
        // After 0, the drive is at 1. Position 2 is still undecided, but this
        // request already ran a position and must finish without a closing round.
        let disjoint = keys_between(0, 0).union(&keys_between(2, 2));
        advanced.dispatcher.queue_for(request, &disjoint);
        advanced.run_one_round();
        assert_eq!(advanced.value(), Value::Int(1));
        assert_eq!(advanced.dispatcher.outstanding(request), 0);
    }

    #[test]
    fn a_woken_loop_retries_its_emitted_position_before_the_next_one() {
        let compiled = Compiled::of(GUARDED_SUM);
        let dispatcher = &compiled.dispatcher;
        let pipeline = PipelineId(0);
        let mut store = induction(&compiled.scope);
        let mut schedule = LoopSchedule::default();
        let coverage = keys_between(0, 2);
        let first = keys_between(0, 0);
        dispatcher.notify(pipeline, &coverage);
        let request = dispatcher.claim_of(pipeline).unwrap();
        let (_, work) = store.begin_shared(&mut schedule, request);
        work.queue(dispatcher);
        assert_eq!(schedule.step_guard(), Some(&first));

        // Only the drive has run. Its next position is 1, but the body's decision for 0
        // is still absent when the store steps it.
        let local_driver = store.drive();
        let driver = store.pipeline(local_driver);
        let package = dispatcher
            .claim_of(driver)
            .expect("the drive has a package");
        store.reach_local(local_driver, &mut |breaker, input| {
            breaker.consume_in_pipeline(input, package.guard.clone());
        });
        dispatcher.acknowledge(package);
        assert_eq!(
            store.next_round_position(),
            Some((vec![Value::UInt(1)], false))
        );
        let (request, outcome) = store.complete_round(&mut schedule);
        assert!(matches!(outcome, RoundOutcome::Park));
        let (done, work) = store.queue_package_round(&mut schedule, request, outcome);
        work.queue(dispatcher);
        dispatcher.acknowledge(done.unwrap());
        assert!(matches!(
            schedule,
            LoopSchedule::BetweenRounds { rerun: Some(_) }
        ));

        let body = store.body_mut();
        body.offers.lock().unwrap().wake();
        assert!(body.queue_offered(dispatcher, true));
        let retry = dispatcher.claim_of(pipeline).unwrap();
        let (_, work) = store.begin_shared(&mut schedule, retry);
        work.queue(dispatcher);
        assert_eq!(schedule.step_guard(), Some(&first));
    }

    /// A morsel of one position is one round, which decides the position; the round of the last
    /// position leaves the store terminal, holding the expected writes, and its body released.
    #[test]
    fn a_round_decides_its_position() {
        let compiled = Compiled::of(SUM);
        for position in [0, 1] {
            compiled.consume(keys_between(position, position));
            let snapshot = compiled.snapshot();
            assert_eq!(
                store_frontier(&snapshot),
                Some(Position::new(Value::UInt(position))),
                "the round of position {position} decides it"
            );
            assert!(!snapshot.is_terminal());
        }
        compiled.consume(keys_between(2, 2));
        assert!(compiled.snapshot().is_terminal());
        assert!(
            induction(&compiled.scope)
                .input_taken(InputId::ONLY)
                .is_universal(),
            "a terminal body whose every decision is stepped is released whole"
        );
        assert_eq!(compiled.value(), Value::Int(6));
    }

    #[test]
    fn a_claimed_request_stays_in_flight_until_its_last_round() {
        let compiled = Compiled::of(SUM);
        compiled
            .dispatcher
            .notify(PipelineId(0), &keys_between(0, 1));
        compiled
            .dispatcher
            .notify(PipelineId(0), &keys_between(2, 2));
        compiled.run_one_round();
        assert_eq!(
            store_frontier(&compiled.snapshot()),
            Some(Position::new(Value::UInt(0)))
        );
        assert!(
            compiled.dispatcher.claim_of(PipelineId(0)).is_none(),
            "the second request waits until the first request's last step"
        );
        assert_eq!(compiled.dispatcher.outstanding(PipelineId(0)), 2);
        compiled.run_one_round();
        assert_eq!(
            store_frontier(&compiled.snapshot()),
            Some(Position::new(Value::UInt(1)))
        );
        assert_eq!(compiled.dispatcher.outstanding(PipelineId(0)), 1);
        compiled.drain_request();
        assert!(compiled.snapshot().is_terminal());
        assert_eq!(compiled.value(), Value::Int(6));
    }

    #[rstest_log::rstest]
    #[case::flat(SUM, 6)]
    #[case::nested(indoc! {"
        out = test_sink()
        total := 0
        for x in [1, 2, 3]:
            for y in [1, 2]:
                total += x * y
        out << total
    "}, 18)]
    fn a_worker_runs_a_serial_feeder_and_finishes_its_dependent_loop(
        #[case] source: &str,
        #[case] expected: i64,
    ) {
        use crate::interpreter::{
            BaseType, ColumnValue,
            tile_operators::{MemoProducer, test_helpers::ProjectionSpy},
        };
        use std::sync::mpsc;
        use std::time::Duration;

        // A scalar feeder has one package. Its publication offers the three positions
        // of the outer loop. Only the background worker may claim, including all scope finishes.
        struct OfferRows(Offers);
        impl Consumer for OfferRows {
            fn notify(&self, _: &Projection, _: &mut Landing<'_>) {
                self.0.lock().unwrap().offer(keys_between(0, 2));
            }
        }
        let request = PipelineId(0);
        let feeder = PipelineId(1);
        let mut compiled = Compiled::over(
            source,
            Dispatcher::new(vec![vec![feeder.0], vec![]], usize::MAX),
        );
        compiled
            .execution
            .close_on_reads(&mut compiled.dispatcher, request);
        let tiling = Tiling::cells(Extent::Base(BaseType::Int));
        let (input, _, _) =
            ProjectionSpy::new(Tile::Scalar(ColumnValue::Ints(vec![1])), tiling.clone());
        let mut memo = MemoProducer::over(Box::new(input), &tiling);
        memo.base_mut().downstream = Some(Arc::new(OfferRows(
            induction(&compiled.scope).body_mut().offers.clone(),
        )));
        let handle: BreakerHandle = Arc::new(BreakerCell::new(memo));
        let workers = compiled
            .execution
            .worker_pool(&mut compiled.dispatcher, 2, |p| {
                assert_eq!(p, feeder.0);
                Some(workers::WorkerBreaker::Chain(handle.clone()))
            });
        let dispatcher = &compiled.dispatcher;
        let entries = {
            let store = induction(&compiled.scope);
            let body = &store.run().body;
            for (local, entries) in body.placements.iter().enumerate() {
                let pipeline = body.global(PipelineId(local));
                for entry in entries {
                    assert_eq!(
                        entry.get(),
                        (!dispatcher.is_source(pipeline)).then_some(pipeline)
                    );
                    assert!(Arc::ptr_eq(&entry.scope().unwrap(), &body.offers));
                }
            }
            body.placements
                .iter()
                .flatten()
                .cloned()
                .collect::<Vec<_>>()
        };
        assert!(!entries.is_empty());
        assert!(dispatcher.infos[feeder.0].ordered);
        dispatcher.notify(feeder, &tiling.universal_guard());
        dispatcher.close(feeder);
        thread::scope(|threads| {
            let handles = workers.start(threads, dispatcher);
            let (done, result) = mpsc::channel();
            threads.spawn(move || {
                workers::WorkerPool::join(handles);
                let _ = done.send(());
            });
            let completed = result.recv_timeout(Duration::from_secs(5));
            dispatcher.stop_claims();
            completed.expect("the worker drains the scope without a coordinator finish claim");
        });
        assert!(dispatcher.states[request.0].phase.load() == Phase::Finished);
        assert!(
            entries
                .iter()
                .all(|entry| entry.get().is_none() && entry.scope().is_none())
        );
        assert_eq!(compiled.value(), Value::Int(expected));
    }

    #[test]
    fn the_last_feeder_opens_the_flat_seed_before_an_idle_pass() {
        let request = PipelineId(0);
        let feeder = PipelineId(1);
        let compiled = Compiled::over(
            SUM,
            Dispatcher::new(vec![vec![feeder.0], vec![]], usize::MAX),
        );
        let dispatcher = &compiled.dispatcher;
        let scope = compiled.execution.request_scope(request);
        dispatcher.notify(feeder, &keys_between(0, 0));
        let Next::Package(package) = dispatcher.try_claim(Some(feeder)) else {
            panic!("claim the seed feeder");
        };
        assert!(!scope.try_queue_requests(dispatcher));
        dispatcher.acknowledge(package);

        // This is the scope callback used by the worker that acknowledges the feeder.
        assert!(scope.try_queue_requests(dispatcher));
        assert_eq!(compiled.value(), Value::Int(0));
        assert!(induction(&compiled.scope).final_guard().is_empty());
        assert!(!scope.try_queue_requests(dispatcher), "the seed opens once");
    }

    #[test]
    fn a_store_unlock_before_the_check_returns_keeps_one_outstanding_group() {
        use std::task::Wake;

        let compiled = Compiled::of(SUM);
        let signal = &compiled.dispatcher.signal;
        let ready = Arc::new(ScopeReady::new(signal.clone()));
        let reader = compiled.scope.read();
        ready.wake_by_ref();
        assert!(ready.claim());
        assert!(ready.borrow(&compiled.scope).is_err());
        assert_eq!(signal.scope_work.load(Ordering::SeqCst), 1);

        drop(reader); // The real store invokes the waker before the owner returns.
        assert!(!ready.claim(), "the running owner keeps the check");
        assert!(!ready.finish_check(false, false));
        assert_eq!(signal.scope_work.load(Ordering::SeqCst), 1);
        assert!(ready.claim(), "unlock queued one successor");
        drop(ready.borrow(&compiled.scope).unwrap());
        assert!(!ready.finish_check(false, false));
        assert!(!ready.claim());
        assert_eq!(signal.scope_work.load(Ordering::SeqCst), 0);
    }

    #[rstest_log::rstest]
    #[case::reader(false)]
    #[case::writer(true)]
    fn releasing_a_borrowed_store_wakes_its_flat_seed(#[case] writer: bool) {
        let mut compiled = Compiled::of(SUM);
        let request = PipelineId(0);
        let workers = compiled
            .execution
            .worker_pool(&mut compiled.dispatcher, 1, |_| None);
        let dispatcher = &compiled.dispatcher;
        let reader = (!writer).then(|| compiled.scope.read());
        let writer = writer.then(|| compiled.scope.write());
        workers.wake_scopes(dispatcher, request);
        let (Next::Wait(generation), _) = workers.next(dispatcher, None, &|_| true) else {
            panic!("the contended check stays asleep until unlock");
        };
        assert!(!workers.drained(dispatcher, &generation));
        assert_eq!(dispatcher.signal.scope_work.load(Ordering::SeqCst), 1);
        drop(reader);
        drop(writer);
        let (Next::Package(WorkerPackage::Settle(visit)), _) =
            workers.next(dispatcher, None, &|_| true)
        else {
            panic!("unlock alone must queue the missed check");
        };
        workers.run_visit(dispatcher, visit);
        assert_eq!(compiled.value(), Value::Int(0));
    }

    #[rstest_log::rstest]
    #[case::flat_seed(false, 0)]
    #[case::missed_close(true, 6)]
    fn a_worker_resumes_a_loop_while_an_unrelated_package_is_in_flight(
        #[case] finish_feeder: bool,
        #[case] expected: i64,
    ) {
        use std::sync::mpsc;
        use std::time::Duration;

        let request = PipelineId(0);
        let feeder = PipelineId(1);
        let peer = PipelineId(2);
        let mut compiled = Compiled::over(
            SUM,
            Dispatcher::new(vec![vec![feeder.0], vec![], vec![]], usize::MAX),
        );
        compiled
            .execution
            .close_on_reads(&mut compiled.dispatcher, request);
        let workers = compiled
            .execution
            .worker_pool(&mut compiled.dispatcher, 2, |_| None);
        let dispatcher = &compiled.dispatcher;

        // The coordinator holds an independent package from reservation through both
        // the worker's scope check and the observation of its result.
        dispatcher.notify(peer, &keys_between(0, 0));
        dispatcher.close(peer);
        let (Next::Package(WorkerPackage::Input(package)), (_, activity)) =
            workers.next(dispatcher, Some(peer), &|_| true)
        else {
            panic!("the coordinator takes the independent package");
        };
        assert_eq!(package.pipeline, peer);
        assert!(activity.is_some());

        if finish_feeder {
            compiled
                .execution
                .offer_request(request, &keys_between(0, 2));
            let _store = induction(&compiled.scope);
            dispatcher.close(feeder);
            dispatcher.begin_finish(feeder);
            dispatcher.finish(dispatcher.pushes(feeder));
            // Force the callback from the last read to miss the store.
            assert!(
                !compiled
                    .execution
                    .request_scope(request)
                    .try_queue_requests(dispatcher)
            );
        }

        // Leave the retry for the pool worker while the coordinator keeps its peer claim.
        let borrowed = compiled.scope.read();
        workers.start_scopes(dispatcher);
        drop(borrowed);
        let mut generation = Generation(dispatcher.changes());
        thread::scope(|threads| {
            let handles = workers.start(threads, dispatcher);
            let (done, result) = mpsc::channel();
            threads.spawn(move || {
                loop {
                    dispatcher.wait(generation);
                    generation = Generation(dispatcher.changes());
                    if dispatcher.run_state() != RunState::Running {
                        return;
                    }
                    if !finish_feeder
                        || dispatcher.states[request.0].phase.load() == Phase::Finished
                    {
                        let _ = done.send(());
                        return;
                    }
                }
            });
            let completed = result.recv_timeout(Duration::from_secs(5));
            dispatcher.stop_claims();
            workers::WorkerPool::join(handles);
            completed.expect("the worker progresses the scope before the peer returns");
        });
        // Before any positions arrive the published seed is 0. After the missed close
        // the scope must have consumed all three positions and finished with 6.
        assert_eq!(compiled.value(), Value::Int(expected));
        dispatcher.acknowledge(package);
        drop(activity);
    }

    /// A loop scope's open request is its store pipeline's claimed package, in flight until the
    /// request's last step, so a drained boundary at that point fails its check.
    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "pipeline 0, a loop's store, holds a claimed package")]
    fn an_open_request_is_in_flight() {
        let compiled = Compiled::of(SUM);
        compiled
            .dispatcher
            .notify(PipelineId(0), &keys_between(0, 2));
        compiled.run_one_round();
        compiled
            .execution
            .assert_nothing_in_flight(&compiled.dispatcher);
    }

    /// A completed request leaves nothing in flight.
    #[test]
    #[cfg(debug_assertions)]
    fn a_completed_request_leaves_nothing_in_flight() {
        let compiled = Compiled::of(SUM);
        compiled.consume(keys_between(0, 2));
        compiled
            .execution
            .assert_nothing_in_flight(&compiled.dispatcher);
    }

    #[test]
    fn requests_resume_between_rounds_independently() {
        let sum = Compiled::of(SUM);
        let guarded = Compiled::of(GUARDED_SUM);
        for compiled in [&sum, &guarded] {
            let whole = induction(&compiled.scope)
                .input_tiling(InputId::ONLY)
                .universal_guard();
            compiled.dispatcher.notify(PipelineId(0), &whole);
        }
        for position in 0..3 {
            for compiled in [&sum, &guarded] {
                compiled.run_one_round();
                assert_eq!(
                    store_frontier(&compiled.snapshot()),
                    Some(Position::new(Value::UInt(position)))
                );
                if position < 2 {
                    assert_eq!(compiled.dispatcher.outstanding(PipelineId(0)), 1);
                    assert!(!compiled.snapshot().is_terminal());
                }
            }
        }
        sum.drain_request();
        guarded.drain_request();
        assert!(sum.snapshot().is_terminal());
        assert!(guarded.snapshot().is_terminal());
        assert_eq!(sum.value(), Value::Int(6));
        assert_eq!(guarded.value(), Value::Int(5));
    }

    #[test]
    #[should_panic(expected = "a loop completes one request before starting another")]
    fn a_loop_cannot_begin_another_request_before_stepping() {
        let compiled = Compiled::of(SUM);
        let whole = induction(&compiled.scope)
            .input_tiling(InputId::ONLY)
            .universal_guard();
        compiled.dispatcher.notify(PipelineId(0), &whole);
        assert_eq!(compiled.tick(), Some(PipelineId(0)));
        let Scope::Loop { schedule, .. } = compiled.execution.request_scope(PipelineId(0)) else {
            unreachable!("the test's scope is a loop")
        };
        let _ = induction(&compiled.scope).begin_package(
            &mut schedule.lock().unwrap(),
            WorkPackage {
                pipeline: PipelineId(0),
                guard: whole,
                index: 1,
            },
        );
    }

    #[test]
    fn the_last_body_completion_queues_one_loop_step_directly() {
        let compiled = Compiled::of(SUM);
        let whole = induction(&compiled.scope)
            .input_tiling(InputId::ONLY)
            .universal_guard();
        compiled.dispatcher.notify(PipelineId(0), &whole);
        let step = induction(&compiled.scope).body_mut().attached().step;
        for _ in 0..32 {
            if compiled.dispatcher.outstanding(step) != 0 {
                break;
            }
            assert!(
                compiled.tick().is_some(),
                "a body completion queues the step directly"
            );
        }
        assert_eq!(compiled.dispatcher.outstanding(step), 1);
        compiled.steps.wake(&compiled.dispatcher, PipelineId(0));
        assert!(!compiled.steps.run_next_visit(&compiled.dispatcher));
        assert_eq!(compiled.dispatcher.outstanding(step), 1);
    }

    /// A guarded loop's `Memo`s are inner pipelines, which each round queues the position for and
    /// runs before the store steps.
    #[test]
    fn a_guarded_loop_runs_its_memos_each_round() {
        let compiled = Compiled::of(GUARDED_SUM);
        let kinds = |kind: &str| {
            induction(&compiled.scope)
                .run()
                .body
                .planned
                .iter()
                .filter(|plan| plan.name.starts_with(kind))
                .count()
        };
        assert!(
            kinds("InductionDriver") == 1 && kinds("Memo") >= 1,
            "the drive and the guard's `Memo`s: {:?}",
            induction(&compiled.scope).run().body.planned
        );
        let whole = induction(&compiled.scope)
            .input_tiling(InputId::ONLY)
            .universal_guard();
        compiled.consume(whole);
        assert!(compiled.snapshot().is_terminal());
        assert_eq!(compiled.value(), Value::Int(5));
    }

    /// The store holds the positions its rounds complete before it is terminal, and everything
    /// after.
    #[test]
    fn the_store_holds_its_complete_positions_then_everything_once_terminal() {
        let compiled = Compiled::of(SUM);
        compiled.consume(keys_between(0, 0));
        let (held, complete) = {
            let store = induction(&compiled.scope);
            (store.final_guard(), store.complete())
        };
        assert!(
            !held.is_empty() && !held.is_universal() && held == complete,
            "{held:?}, deciding {complete:?}"
        );
        compiled.consume(keys_between(1, 2));
        assert!(induction(&compiled.scope).final_guard().is_universal());
    }

    /// A call on the drive [`with_drive`] finds.
    type OnDrive<'f> = dyn FnMut(&mut dyn TileProducer) + 'f;

    /// Call `f` with the drive in `scope`'s store's chain: the producer that answers a next
    /// position.
    fn with_drive(scope: &mut InductionStoreProducer, f: impl FnOnce(&mut dyn TileProducer)) {
        fn find(producer: &mut dyn TileProducer, f: &mut Option<&mut OnDrive<'_>>) {
            if producer.next_position().is_some() {
                (f.take().expect("one drive in the store's chain"))(producer);
                return;
            }
            producer.visit_input_producers_mut(&mut |_, input| find(input, f));
        }
        let mut f = Some(f);
        let mut call = |drive: &mut dyn TileProducer| (f.take().expect("called once"))(drive);
        let mut call: Option<&mut OnDrive<'_>> = Some(&mut call);
        scope.visit_input_producers_mut(&mut |_, input| find(input, &mut call));
        assert!(call.is_none(), "the store's chain holds a drive");
    }

    /// How many pulls `drive`'s source has taken.
    fn source_pulls(drive: &dyn TileProducer) -> u64 {
        let mut pulls = 0;
        drive.visit_input_producers(&mut |role, input| {
            if role == "source" {
                pulls = input.base().reads.load(Ordering::Relaxed);
            }
        });
        pulls
    }

    /// A consume of the drive emits a position only where its package names it: not a position
    /// past the next, not for an empty package, and the next where the package names it. A
    /// consuming drive answers a pull from that consume and reads its source no more.
    #[test]
    fn a_drive_emits_only_the_position_its_package_names() {
        let compiled = Compiled::of(SUM);
        // As the scope's first consume does: the drive reads its source, then the store opens.
        induction(&compiled.scope).read_source();
        {
            let mut store = induction(&compiled.scope);
            let none = store.input_tiling(InputId::ONLY).empty_guard();
            store.consume_in_pipeline(InputId::ONLY, none);
        }
        let held = |drive: &mut dyn TileProducer| {
            drive
                .as_breaking_mut()
                .expect("the drive is a pipeline breaker")
                .complete()
        };
        with_drive(&mut induction(&compiled.scope), |drive| {
            assert_eq!(drive.next_position(), Some(Some(vec![Value::UInt(0)])));
            let breaker = drive
                .as_breaking_mut()
                .expect("the drive is a pipeline breaker");
            breaker.consume_in_pipeline(InputId::ONLY, keys_between(1, 1));
            breaker.consume_in_pipeline(
                InputId::ONLY,
                breaker.input_tiling(InputId::ONLY).empty_guard(),
            );
            assert!(
                !held(drive).covers_path(&[Value::UInt(0)]),
                "nothing emitted"
            );
            let breaker = drive
                .as_breaking_mut()
                .expect("the drive is a pipeline breaker");
            breaker.consume_in_pipeline(InputId::ONLY, keys_between(0, 0));
            assert!(
                held(drive).covers_path(&[Value::UInt(0)]),
                "position 0 emitted"
            );
            assert_eq!(drive.next_position(), Some(Some(vec![Value::UInt(1)])));
            let before = source_pulls(drive);
            let whole = drive.tiling().universal_guard();
            let pulled = drive.get(whole);
            assert!(pulled.to_guard().covers_path(&[Value::UInt(0)]));
            assert_eq!(
                drive.next_position(),
                Some(Some(vec![Value::UInt(1)])),
                "a pull emits nothing"
            );
            assert_eq!(source_pulls(drive), before, "a pull reads no source");
        });
    }

    /// A scope whose store is not terminal at its finish panics.
    #[test]
    #[should_panic(expected = "finishes the run terminal")]
    fn a_scope_short_of_terminal_at_its_finish_panics() {
        let compiled = Compiled::of(SUM);
        compiled.consume(keys_between(0, 0));
        compiled.dispatcher.close(PipelineId(0));
        for _ in 0..1000 {
            compiled.tick();
        }
        panic!("a short-of-terminal store must reject its finish");
    }
}
