//! Loop and transaction scopes: their request and step handlers, and the settlement of each
//! scope's body. See `src/interpreter/design-dispatcher.md`, "A loop in rounds".

use super::loop_scope::{Body, LoopSchedule, Member, induction};
use super::transaction_scope::{self, WriterPhase};
use super::*;
use crate::interpreter::tile_operators::{StoreBorrow, StoreCell};

/// A scope whose inner pipelines run on the run's shared dispatcher, between its request and
/// step handlers. Each scope's request and round or attempt state sits in a cell of its own,
/// which its request and step handlers advance one at a time.
pub(super) enum Scope {
    /// A loop: the store's rounds.
    Loop {
        store: StoreCell,
        // shared-state-ok: the loop's request and step handlers take turns advancing it; what
        // crosses it is the loop's request and round guards, never a tile.
        schedule: Mutex<LoopSchedule>,
    },
    /// One writer of a transaction store: its attempts.
    Writer {
        store: StoreCell,
        writer: usize,
        // shared-state-ok: the writer's request and step handlers take turns advancing it; what
        // crosses it is the writer's request and attempt guards, never a tile.
        phase: Mutex<WriterPhase>,
    },
}

fn scope_state<T>(state: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    state.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Land the scope's decision for the request `package` it completed, then acknowledge it.
pub(super) fn complete_request(
    dispatcher: &Dispatcher,
    package: Option<WorkPackage>,
    publish: impl FnOnce(&mut Pushes<'_>),
) {
    if let Some(package) = package {
        let mut pushes = dispatcher.pushes(package.pipeline);
        publish(&mut pushes);
        dispatcher.land(pushes);
        dispatcher.acknowledge(package);
    }
}

impl Scope {
    pub(super) fn reach(&self, call: &mut Call<'_>) {
        match self {
            Scope::Loop { store, .. } => call(&mut *induction(store), InputId::ONLY),
            Scope::Writer { store, writer, .. } => {
                let mut producer = transaction_scope::transaction(store);
                let input = producer.writer_input(*writer);
                call(&mut *producer, input);
            }
        }
    }

    /// Call `f` with the scope's inner pipelines.
    pub(super) fn with_body<R>(&self, f: impl FnOnce(&mut Body) -> R) -> R {
        f(self.body_in(&mut self.store().write()))
    }

    fn body_in<'a>(&self, store: &'a mut StoreBorrow<'_>) -> &'a mut Body {
        match self {
            Self::Loop { .. } => store
                .as_induction_store_mut()
                .expect("a loop store")
                .body_mut(),
            Self::Writer { writer, .. } => store
                .as_transaction_store_mut()
                .expect("a transaction store")
                .writer_body_mut(*writer),
        }
    }

    fn store(&self) -> &StoreCell {
        match self {
            Self::Loop { store, .. } | Self::Writer { store, .. } => store,
        }
    }

    /// Open the request `package`, a claim of the scope's own pipeline.
    pub(super) fn begin(&self, dispatcher: &Dispatcher, package: WorkPackage) {
        match self {
            Scope::Loop { store, schedule } => {
                scope_state(schedule).begin(store, dispatcher, package)
            }
            Scope::Writer {
                store,
                writer,
                phase,
            } => scope_state(phase).begin(store, *writer, dispatcher, package),
        }
    }

    /// End the round or attempt whose step claimed `package`, and start the next or complete
    /// the request.
    pub(super) fn step(&self, dispatcher: &Dispatcher, package: WorkPackage) {
        match self {
            Scope::Loop { store, schedule } => {
                scope_state(schedule).step(store, dispatcher, package)
            }
            Scope::Writer {
                store,
                writer,
                phase,
            } => scope_state(phase).step(store, *writer, dispatcher, package),
        }
    }

    /// Begin the finish of the scope's pipeline: it drains the body, and its step's finish ends
    /// it ([`finish_step`](Self::finish_step)).
    pub(super) fn begin_finish(&self, dispatcher: &Dispatcher) {
        match self {
            Scope::Loop { store, schedule } => {
                let mut schedule = scope_state(schedule);
                induction(store).begin_shared_finish(&mut schedule, dispatcher);
            }
            Scope::Writer {
                store,
                writer,
                phase,
            } => {
                let mut phase = scope_state(phase);
                let work = transaction_scope::transaction(store)
                    .begin_transaction_finish(&mut phase, dispatcher, *writer);
                work.queue(dispatcher);
            }
        }
    }

    /// Queue a writer's final attempt again where it waited for its store to publish and waits
    /// for nothing now (`CommitProducer::resume_published`), and answer whether it did. A loop
    /// waits for no publication. The run's poll calls this on every writer, so it takes neither
    /// the phase nor the store where another thread holds them, and the next poll looks again.
    pub(super) fn resume_published(&self, dispatcher: &Dispatcher) -> bool {
        let Scope::Writer {
            store,
            writer,
            phase,
        } = self
        else {
            return false;
        };
        let Ok(mut phase) = phase.try_lock() else {
            return false;
        };
        if !matches!(*phase, WriterPhase::AwaitingPublication { .. }) {
            return false;
        }
        let Ok(mut borrow) = store.try_write() else {
            return false;
        };
        let work = borrow
            .as_transaction_store_mut()
            .expect("a writer's store is a transaction store")
            .resume_published(&mut phase, dispatcher, *writer);
        drop(borrow);
        match work {
            Some(work) => {
                work.queue(dispatcher);
                true
            }
            None => false,
        }
    }

    /// Finish the step `step` and then the scope's own pipeline, whose finish began first. The step
    /// reads every inner pipeline, so the body has finished. Answers the scope's pipeline, or
    /// `None` where the run has failed: a failed run records no finish ([`Dispatcher::finish`]),
    /// so the step has not finished.
    pub(super) fn finish_step(
        &self,
        dispatcher: &Dispatcher,
        step: PipelineId,
    ) -> Option<PipelineId> {
        dispatcher.finish(dispatcher.pushes(step));
        let finished = match self {
            Scope::Loop { store, schedule } => {
                let mut schedule = scope_state(schedule);
                schedule.take_finish(induction(store).body_mut(), dispatcher)
            }
            Scope::Writer {
                store,
                writer,
                phase,
            } => {
                let mut phase = scope_state(phase);
                phase.take_finish(
                    transaction_scope::transaction(store).writer_body(*writer),
                    dispatcher,
                )
            }
        };
        let Some(request) = finished else {
            assert!(
                dispatcher.has_failed(),
                "a scope's step finishes once the scope drains"
            );
            return None;
        };
        finish_with(dispatcher, &mut |_, call| self.reach(call), request);
        self.with_body(|body| body.unplace());
        Some(request)
    }

    /// Queue the requests offered to the scope where they can run: a loop's at once, a writer's
    /// once its store is open. Whether it queued or closed anything. An unrelated transition can be
    /// holding the store; the intake then stays for the queued group check, including after its last
    /// read finished.
    pub(super) fn try_queue_requests(&self, dispatcher: &Dispatcher) -> bool {
        // A loop may open its seed here. Use the same schedule-then-store order
        // as a queued check, including when the last feeder calls us directly.
        let admit = || {
            self.store()
                .try_write()
                .is_ok_and(|mut store| self.admit(dispatcher, &mut store))
        };
        match self {
            Self::Loop { schedule, .. } => schedule.try_lock().is_ok_and(|_schedule| admit()),
            Self::Writer { .. } => admit(),
        }
    }

    fn admit(&self, dispatcher: &Dispatcher, store: &mut StoreBorrow<'_>) -> bool {
        match self {
            Self::Loop { .. } => {
                let induction = store.as_induction_store_mut().expect("a loop store");
                let request = induction.body_mut().attached().pipeline;
                let opened = dispatcher.states[request.0].phase.load() == Phase::Running
                    && induction.initialize_seed_if(|| {
                        dispatcher.quiescent(dispatcher.infos[request.0].reads.iter().copied())
                    });
                if opened {
                    // The seed changes the carry snapshot before the first position.
                    // Only a decided position or a close produces a downstream region.
                    dispatcher.wake_claimants();
                }
                induction.body_mut().queue_offered(dispatcher, true) || opened
            }
            Self::Writer { writer, .. } => store
                .as_transaction_store_mut()
                .expect("a transaction store")
                .queue_requests(dispatcher, *writer),
        }
    }
}

/// An ordered scope pipeline that any worker may claim.
pub(super) enum ScopePipeline {
    Request(Arc<Scope>),
    Step(Arc<Scope>),
    Seed(StoreCell, InputId),
}

impl ScopePipeline {
    /// The pipeline whose final publication landed. A request starts draining;
    /// its step makes the final publication once its body has finished.
    pub(super) fn finish(
        &self,
        dispatcher: &Dispatcher,
        pipeline: PipelineId,
        reach: &mut Reach<'_>,
    ) -> Option<PipelineId> {
        match self {
            Self::Request(scope) => {
                scope.begin_finish(dispatcher);
                None
            }
            Self::Step(scope) => scope.finish_step(dispatcher, pipeline),
            Self::Seed(..) => {
                finish_with(dispatcher, reach, pipeline);
                Some(pipeline)
            }
        }
    }

    pub(super) fn consume(
        &self,
        dispatcher: &Dispatcher,
        package: WorkPackage,
        reach: &mut Reach<'_>,
    ) {
        match self {
            Self::Request(scope) => scope.begin(dispatcher, package),
            Self::Step(scope) => scope.step(dispatcher, package),
            Self::Seed(..) => consume_with(dispatcher, reach, package),
        }
    }
}

/// A scope's settlement: its body's members, fixed when the plan attaches the body.
struct LocalSteps {
    scope: Arc<Scope>,
    /// The body's offers, read without taking its store.
    offers: Offers,
    request: PipelineId,
    step: PipelineId,
    chains: Vec<PipelineId>,
}

/// Every scope of a run, in groups of connected scopes: each group settles its scopes' bodies and
/// queues one step at a time.
#[derive(Default)]
pub(super) struct ScopeSteps {
    groups: Vec<StepGroup>,
    /// Start the next deferred claim after the last group that won one.
    next_visit: AtomicUsize,
    affected: Vec<Vec<usize>>,
}

struct StepGroup {
    ready: Arc<ScopeReady>,
    scopes: Vec<LocalSteps>,
    next: AtomicUsize,
}

impl ScopeSteps {
    /// Only scopes connected by reads, follows, containment or a shared store need to
    /// arbitrate their steps. A shared input alone does not connect its readers.
    pub(super) fn plan(dispatcher: &Dispatcher, scopes: impl Iterator<Item = Arc<Scope>>) -> Self {
        let scopes: Vec<_> = scopes
            .map(|scope| (scope.with_body(|body| body.attached().pipeline.0), scope))
            .collect();
        if scopes.is_empty() {
            return Self::default();
        }
        let mut upstream: Vec<Vec<usize>> = dispatcher
            .infos
            .iter()
            .map(|info| info.reads.iter().chain(&info.follows).copied().collect())
            .collect();
        for (p, info) in dispatcher.infos.iter().enumerate() {
            let first = info.pushes_with;
            if first != p {
                upstream[p].push(first);
                upstream[first].push(p);
            }
        }
        let mut stores = HashMap::new();
        let mut by_id = vec![None; upstream.len()];
        for (id, scope) in &scopes {
            by_id[*id] = Some(scope);
            scope.with_body(|body| {
                for p in body.pipelines().into_iter().chain([body.attached().step]) {
                    upstream[*id].push(p.0);
                    upstream[p.0].push(*id);
                }
            });
            if let Some(other) = stores.insert(Arc::as_ptr(scope.store()), *id) {
                upstream[*id].push(other);
                upstream[other].push(*id);
            }
        }
        let mut peers = vec![Vec::new(); upstream.len()];
        let mut seen = vec![usize::MAX; upstream.len()];
        for &(id, _) in &scopes {
            let mut stack = vec![id];
            while let Some(p) = stack.pop() {
                if seen[p] == id {
                    continue;
                }
                seen[p] = id;
                if p != id && by_id[p].is_some() {
                    peers[id].push(p);
                    peers[p].push(id);
                } else {
                    stack.extend(&upstream[p]);
                }
            }
        }

        let mut steps = Self {
            affected: vec![Vec::new(); upstream.len()],
            ..Self::default()
        };
        for &(first, _) in &scopes {
            if by_id[first].is_none() {
                continue;
            }
            let mut connected = Vec::new();
            let mut stack = vec![first];
            while let Some(id) = stack.pop() {
                let Some(scope) = by_id[id].take() else {
                    continue;
                };
                connected.push(scope.with_body(|body| {
                    LocalSteps {
                        scope: scope.clone(),
                        offers: body.offers.clone(),
                        request: body.attached().pipeline,
                        step: body.attached().step,
                        chains: body
                            .members
                            .iter()
                            .enumerate()
                            .filter(|(_, member)| matches!(member, Member::Chain(_)))
                            .map(|(i, _)| body.global(PipelineId(i)))
                            .collect(),
                    }
                }));
                stack.extend(&peers[id]);
            }
            // The same upstream walk includes body members, readers a seed waits for and
            // pipelines that can offer work to this group. Shared inputs can wake several groups.
            let group = steps.groups.len();
            let mut inputs: Vec<_> = connected.iter().map(|scope| scope.request.0).collect();
            while let Some(p) = inputs.pop() {
                if steps.affected[p].last() == Some(&group) {
                    continue;
                }
                steps.affected[p].push(group);
                inputs.extend(&upstream[p]);
            }
            steps.groups.push(StepGroup {
                ready: Arc::new(ScopeReady::new(dispatcher.signal.clone())),
                scopes: connected,
                next: AtomicUsize::new(0),
            });
        }
        steps
    }

    pub(super) fn claim_visit(&self, dispatcher: &Dispatcher) -> Option<ScopeVisit> {
        if dispatcher.signal.scope_work.load(Ordering::SeqCst) == 0 {
            return None;
        }
        let count = self.groups.len();
        let start = self.next_visit.load(Ordering::Relaxed);
        for group in (start..count).chain(0..start) {
            if self.groups[group].ready.claim() {
                self.next_visit
                    .store((group + 1) % count, Ordering::Relaxed);
                return Some(ScopeVisit { group });
            }
        }
        None
    }

    pub(super) fn wake(&self, dispatcher: &Dispatcher, pipeline: PipelineId) {
        if let Some(groups) = self.affected.get(pipeline.0) {
            for &group in groups {
                self.wake_group(dispatcher, group);
            }
        }
    }

    pub(super) fn start(&self, dispatcher: &Dispatcher) {
        for group in 0..self.groups.len() {
            self.wake_group(dispatcher, group);
        }
    }

    fn wake_group(&self, dispatcher: &Dispatcher, group: usize) {
        let target = &self.groups[group];
        if target.ready.notify(target.independent_loop()) {
            self.check(dispatcher, group);
        }
    }

    pub(super) fn check(&self, dispatcher: &Dispatcher, group: usize) {
        let group = &self.groups[group];
        loop {
            let advanced = group.check(dispatcher);
            if !group.ready.finish_check(advanced, group.independent_loop()) {
                break;
            }
        }
    }

    #[cfg(test)]
    pub(super) fn run_next_visit(&self, dispatcher: &Dispatcher) -> bool {
        let Some(visit) = self.claim_visit(dispatcher) else {
            return false;
        };
        self.check(dispatcher, visit.group);
        true
    }
}

/// A store unlock can request a check without retaining the run or the store.
pub(super) struct ScopeReady {
    // shared-state-ok: the group's readiness phase, including store waits and wakes during its check.
    phase: Mutex<CheckPhase>,
    signal: Arc<DispatchSignal>,
}

enum CheckPhase {
    Idle,
    Pending,
    Checking(AfterCheck),
    WaitingForStore,
}

/// A wake takes precedence over a failed borrow, in either order.
#[derive(Clone, Copy)]
enum AfterCheck {
    Idle,
    WaitForStore,
    Recheck,
}

impl ScopeReady {
    pub(super) fn new(signal: Arc<DispatchSignal>) -> Self {
        Self {
            phase: Mutex::new(CheckPhase::Idle),
            signal,
        }
    }

    fn offer(&self) {
        self.notify(false);
    }

    /// Claim the check on this thread if requested. A wake during a check belongs to its owner.
    fn notify(&self, inline: bool) -> bool {
        let mut phase = self.phase.lock().unwrap_or_else(PoisonError::into_inner);
        match &mut *phase {
            CheckPhase::Checking(after) => {
                *after = AfterCheck::Recheck;
                return false;
            }
            CheckPhase::Pending if !inline => return false,
            CheckPhase::Pending | CheckPhase::WaitingForStore => {}
            CheckPhase::Idle => {
                self.signal.scope_work.fetch_add(1, Ordering::SeqCst);
            }
        }
        if inline {
            *phase = CheckPhase::Checking(AfterCheck::Idle);
        } else {
            *phase = CheckPhase::Pending;
            drop(phase);
            self.signal.advance();
        }
        inline
    }

    pub(super) fn claim(&self) -> bool {
        let mut phase = self.phase.lock().unwrap_or_else(PoisonError::into_inner);
        if matches!(*phase, CheckPhase::Pending) {
            *phase = CheckPhase::Checking(AfterCheck::Idle);
            return true;
        }
        false
    }

    /// Hand back ownership under the same lock that records wakes. An independent loop
    /// can keep the claim for a recheck. Peer groups yield so other groups can run.
    pub(super) fn finish_check(&self, progressed: bool, inline: bool) -> bool {
        let mut phase = self.phase.lock().unwrap_or_else(PoisonError::into_inner);
        let CheckPhase::Checking(after) = *phase else {
            unreachable!("only the owner finishes a scope check")
        };
        if matches!(after, AfterCheck::Recheck) || progressed {
            if inline {
                *phase = CheckPhase::Checking(AfterCheck::Idle);
                return true;
            }
            *phase = CheckPhase::Pending;
        } else if matches!(after, AfterCheck::WaitForStore) {
            *phase = CheckPhase::WaitingForStore;
            return false;
        } else {
            *phase = CheckPhase::Idle;
            if self.signal.scope_work.fetch_sub(1, Ordering::SeqCst) != 1 {
                return false;
            }
        }
        drop(phase);
        self.signal.advance();
        false
    }
}

impl std::task::Wake for ScopeReady {
    fn wake(self: Arc<Self>) {
        self.offer();
    }
    fn wake_by_ref(self: &Arc<Self>) {
        self.offer();
    }
}

impl ScopeReady {
    pub(super) fn borrow<'a>(
        self: &Arc<Self>,
        store: &'a StoreCell,
    ) -> Result<StoreBorrow<'a>, ()> {
        store
            .try_write_or_wake(|| std::task::Waker::from(self.clone()))
            .inspect_err(|()| {
                let mut phase = self.phase.lock().unwrap_or_else(PoisonError::into_inner);
                if matches!(*phase, CheckPhase::Checking(AfterCheck::Idle)) {
                    *phase = CheckPhase::Checking(AfterCheck::WaitForStore);
                }
            })
    }
}

impl StepGroup {
    fn independent_loop(&self) -> bool {
        matches!(&self.scopes[..], [one] if matches!(&*one.scope, Scope::Loop { .. }))
    }

    fn check(&self, dispatcher: &Dispatcher) -> bool {
        let ready = &self.ready;
        if let [scope] = &self.scopes[..] {
            return scope.check_body(dispatcher, true, ready);
        }
        let next = self.next.load(Ordering::Relaxed);
        // Admit ready scope work before choosing a step. A queued or running
        // decision gets to land its input to peer scopes before the next decision.
        let mut advanced = false;
        for scope in &self.scopes {
            advanced |= scope.check_body(dispatcher, false, ready);
        }
        if advanced
            || self
                .scopes
                .iter()
                .any(|scope| !scope.ready_for_decision(dispatcher))
        {
            return advanced;
        }
        for index in (next..self.scopes.len()).chain(0..next) {
            if self.scopes[index].try_queue_step(dispatcher, ready) {
                self.next
                    .store((index + 1) % self.scopes.len(), Ordering::Relaxed);
                return true;
            }
        }
        false
    }
}

impl LocalSteps {
    fn with_schedule(&self, f: impl FnOnce(bool, Option<&TileGuard>) -> bool) -> bool {
        match self.scope.as_ref() {
            Scope::Loop { schedule, .. } => schedule
                .try_lock()
                .ok()
                .is_some_and(|state| f(state.publishing(), state.step_guard())),
            Scope::Writer { phase, .. } => phase
                .try_lock()
                .ok()
                .is_some_and(|state| f(state.open(), state.step_guard())),
        }
    }

    // A peer commit may move the snapshot used by every writer in the store. Let their
    // drivers and proposal pipelines consume the previous snapshot before advancing it.
    fn ready_for_decision(&self, dispatcher: &Dispatcher) -> bool {
        self.with_schedule(|_, _| {
            // A reader whose redelivered region is not queued yet would read the snapshot the
            // decision moves.
            if dispatcher.ready_to_finish(self.request.0)
                || dispatcher.may_start_ordered_package(self.request)
                || dispatcher.outstanding(self.step) != 0
                || self
                    .offers
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner)
                    .redelivery_waits()
            {
                return false;
            }
            self.chains_drained(dispatcher)
        })
    }

    fn chains_drained(&self, dispatcher: &Dispatcher) -> bool {
        self.chains
            .iter()
            .all(|&PipelineId(p)| dispatcher.body_chain_drained(p))
    }

    fn try_queue_step(&self, dispatcher: &Dispatcher, ready: &Arc<ScopeReady>) -> bool {
        self.with_schedule(|_, guard| {
            guard.is_some_and(|guard| self.queue_step(dispatcher, guard, ready))
        })
    }

    fn queue_step(
        &self,
        dispatcher: &Dispatcher,
        guard: &TileGuard,
        ready: &Arc<ScopeReady>,
    ) -> bool {
        ready.borrow(self.scope.store()).is_ok_and(|mut store| {
            self.scope
                .body_in(&mut store)
                .queue_step(dispatcher, guard, ready)
        })
    }

    fn check_body(&self, dispatcher: &Dispatcher, queue: bool, ready: &Arc<ScopeReady>) -> bool {
        self.with_schedule(|publishing, guard| {
            self.settle(dispatcher, publishing, guard.filter(|_| queue), ready)
        })
    }

    /// Open a ready seed, admit pending requests, and release followers once body claims drain.
    fn settle(
        &self,
        dispatcher: &Dispatcher,
        publishing: bool,
        guard: Option<&TileGuard>,
        ready: &Arc<ScopeReady>,
    ) -> bool {
        let Ok(mut store) = ready.borrow(self.scope.store()) else {
            return false;
        };
        let admitted = self.scope.admit(dispatcher, &mut store);
        let body = self.scope.body_in(&mut store);
        // Borrowing every nested loop's store only while a region waits keeps a check with nothing
        // redelivered from waiting on a child's store.
        let redelivered = match body.redelivery_waits() {
            true => body.ready_redelivered(dispatcher, &body.busy_children(dispatcher, ready)),
            false => Vec::new(),
        };
        if !redelivered.is_empty() {
            // A round's packages are queued once the scope has released its store
            // (`RoundWork::queue`), and the body's step waits until they are removed.
            drop(store);
            let queued: Vec<(usize, PipelineId)> = redelivered
                .iter()
                .map(|(at, reader, _)| (*at, *reader))
                .collect();
            for (_, reader, row) in redelivered {
                dispatcher.queue_for(reader, &row);
            }
            self.offers
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .remove_redelivered(&queued);
            return true;
        }
        if !publishing || dispatcher.outstanding(self.step) != 0 {
            return admitted;
        }
        let hold = body.attached().hold;
        let held = dispatcher.followers_hold(hold);
        // A redelivered region not queued yet is round work, which keeps the followers held,
        // unless it waits for one of them.
        if (held.0 & 1 == 0 && guard.is_none())
            || !self.chains_drained(dispatcher)
            || body.redelivery_holds_followers(dispatcher)
        {
            return admitted;
        }
        // Each claim lands its output before acknowledging. A concurrent claim
        // that re-holds the body invalidates the version we observed above.
        let released = dispatcher.release_followers_if(hold, held);
        let queued = guard.is_some_and(|g| body.queue_step(dispatcher, g, ready));
        released || queued || admitted
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_inline_check_keeps_a_concurrent_wake_until_it_rechecks() {
        let ready = ScopeReady::new(Arc::default());
        assert!(ready.notify(true));
        thread::scope(|threads| {
            threads.spawn(|| {
                assert!(!ready.notify(true));
                ready.offer(); // The store also became available during the check.
            });
        });
        assert!(!ready.claim(), "the owner still holds the check");
        assert!(
            ready.finish_check(false, true),
            "the owner must check again"
        );
        assert!(
            !ready.finish_check(false, true),
            "both wakes shared one retry"
        );
        assert!(!ready.claim(), "no separate visit was queued");
        assert_eq!(ready.signal.scope_work.load(Ordering::SeqCst), 0);
    }
}
