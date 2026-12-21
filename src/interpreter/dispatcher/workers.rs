//! Shared native breaker execution: worker threads that claim the morsels of pipelines
//! from the run's dispatcher. See `src/interpreter/design-dispatcher.md`, "Shared native pipeline
//! execution".
use super::*;
use crate::interpreter::tile_operators::{StoreBorrow, StoreCell};
#[cfg(test)]
use std::sync::atomic::AtomicU64;
use std::sync::atomic::AtomicUsize;
use std::thread::{Scope, ScopedJoinHandle};

/// The subscribed chain or sink that consumes the worker's claims.
pub(super) type WorkerBreaker = Arc<dyn Breaker + Send + Sync>;

/// A store claim owns the store through its breaker call. The borrow ends before the
/// resulting pushes land, since a reader can reach the same store.
pub(super) struct ReservedStore<'a> {
    store: StoreBorrow<'a>,
}

impl ReservedStore<'_> {
    pub(super) fn reach(self, call: &mut Call<'_>) {
        call(
            self.store
                .as_breaking()
                .expect("a planned store is a breaker"),
            InputId::ONLY,
        );
    }
}

pub(super) enum WorkerPipeline {
    Store(StoreCell),
    Breaker(WorkerBreaker),
}

/// What each pipeline's claims did on the pool, for the tests below ([`WorkerPool::report`]).
#[cfg(test)]
#[derive(Default)]
struct Stats {
    claims: AtomicUsize,
    /// One bit per worker that consumed a claim of the pipeline.
    used: AtomicU64,
    incremental: AtomicUsize,
}

/// Count the claim as active until the worker has published its output.
pub(super) struct ActiveClaim<'a> {
    busy: &'a AtomicUsize,
    dispatcher: &'a Dispatcher,
}

impl Drop for ActiveClaim<'_> {
    fn drop(&mut self) {
        // Only the coordinator tests the busy count when deciding quiescence.
        if self.busy.fetch_sub(1, Ordering::SeqCst) == 1 {
            self.dispatcher.advance();
        }
    }
}

/// The run's worker threads, and which pipelines they claim from.
pub(super) struct WorkerPool {
    /// The requested worker count, including the coordinator. A pool without targets
    /// uses the coordinator alone.
    count: usize,
    /// The worker target of each pipeline.
    pipelines: Vec<WorkerPipeline>,
    /// How many claims, morsels and finishes, workers hold and have not ended with a wake. A
    /// claim changes the dispatcher's state before it advances the generation: an
    /// acknowledgement clears its morsel from the queue first, and a finish marks its pipeline
    /// finished first. Between the two the state alone shows a coordinator no claim that can
    /// still change the run.
    busy: AtomicUsize,
    #[cfg(test)]
    stats: Vec<Stats>,
}

impl WorkerPool {
    pub(super) fn new(count: usize, pipelines: Vec<WorkerPipeline>) -> Self {
        assert!(count > 0, "a run has at least one worker");
        Self {
            count: if pipelines.is_empty() { 1 } else { count },
            #[cfg(test)]
            stats: (0..pipelines.len()).map(|_| Stats::default()).collect(),
            pipelines,
            busy: AtomicUsize::new(0),
        }
    }

    pub(super) fn start<'scope, 'env>(
        &'env self,
        scope: &'scope Scope<'scope, 'env>,
        dispatcher: &'env Dispatcher,
    ) -> Vec<ScopedJoinHandle<'scope, ()>> {
        // A thread the system refuses leaves the run with the workers it has. Panicking instead
        // would leave the workers already started asleep, and the scope waiting for them.
        let mut handles = Vec::new();
        // The coordinator claims as one of the run's workers (`WorkerPool::next`), so the run
        // starts one thread fewer than it has workers.
        for worker in 1..self.count {
            match thread::Builder::new().spawn_scoped(scope, move || self.work(dispatcher, worker))
            {
                Ok(handle) => handles.push(handle),
                Err(_) => break,
            }
        }
        handles
    }

    pub(super) fn reach(&self, id: PipelineId, call: &mut Call<'_>) {
        match &self.pipelines[id.0] {
            WorkerPipeline::Breaker(breaker) => call(&**breaker, InputId::ONLY),
            WorkerPipeline::Store(store) => call(
                store
                    .write()
                    .as_breaking()
                    .expect("a planned store is a breaker"),
                InputId::ONLY,
            ),
        }
    }

    /// Reserve a seed's store only after its morsel or finish is ready. A busy
    /// store leaves the work available and the claimant continues scanning.
    fn reserve_store(&self, id: PipelineId) -> Result<Option<ReservedStore<'_>>, ()> {
        match &self.pipelines[id.0] {
            WorkerPipeline::Store(store) => Ok(Some(ReservedStore {
                store: store.try_write()?,
            })),
            WorkerPipeline::Breaker(_) => Ok(None),
        }
    }

    pub(super) fn next<'a>(
        &'a self,
        dispatcher: &'a Dispatcher,
        preferred: Option<PipelineId>,
        background: bool,
    ) -> (Next, (Option<ReservedStore<'a>>, Option<ActiveClaim<'a>>)) {
        let activity = || background.then(|| self.active_claim(dispatcher));
        dispatcher.try_claim_with(preferred, &|p| {
            Some((self.reserve_store(p).ok()?, activity()))
        })
    }

    fn active_claim<'a>(&'a self, dispatcher: &'a Dispatcher) -> ActiveClaim<'a> {
        self.busy.fetch_add(1, Ordering::SeqCst);
        ActiveClaim {
            busy: &self.busy,
            dispatcher,
        }
    }

    /// One worker's claims: consume, publish and acknowledge each morsel of a pipeline.
    fn work(&self, dispatcher: &Dispatcher, worker: usize) {
        #[cfg(not(test))]
        let _ = worker;
        in_a_run(|| {
            // A panic fails the run, so no claimant waits for what this worker held.
            let _worker = dispatcher.worker();
            let mut preferred = None;
            let mut previous = None;
            loop {
                let (next, (mut reserved, activity)) = self.next(dispatcher, preferred, true);
                // Keep the worker busy across consecutive claims. Only an idle pool
                // needs the coordinator to check quiescence again.
                drop(previous);
                previous = activity;
                let mut reach_seed = |_: PipelineId, call: &mut Call<'_>| {
                    reserved
                        .take()
                        .expect("a seed claim reserves its store")
                        .reach(call);
                };
                match next {
                    Next::Morsel(morsel) => {
                        preferred = Some(morsel.pipeline);
                        #[cfg(test)]
                        self.count_morsel_claim(dispatcher, &morsel, worker);
                        self.consume(dispatcher, morsel, &mut reach_seed);
                    }
                    Next::Finish { pipeline } => {
                        self.finish(dispatcher, pipeline, &mut reach_seed);
                    }
                    Next::Done | Next::Failed => break,
                    Next::Wait(generation) => dispatcher.wait(generation),
                }
            }
        });
    }

    pub(super) fn drained(
        &self,
        dispatcher: &Dispatcher,
        generation: &Generation,
        threaded: bool,
    ) -> bool {
        (!threaded || !self.may_progress(dispatcher)) && !dispatcher.changed_since(generation)
    }

    /// [`consume`](Self::consume) on the coordinator, which claims as worker 0.
    pub(super) fn consume_on_coordinator(
        &self,
        dispatcher: &Dispatcher,
        morsel: Morsel,
        reach: &mut Reach<'_>,
    ) {
        #[cfg(test)]
        self.count_morsel_claim(dispatcher, &morsel, 0);
        self.consume(dispatcher, morsel, reach);
    }

    /// Consume the morsel, publish any incremental output, then acknowledge the claim.
    fn consume(&self, dispatcher: &Dispatcher, morsel: Morsel, reach: &mut Reach<'_>) {
        let pipeline = morsel.pipeline;
        let target = match &self.pipelines[pipeline.0] {
            WorkerPipeline::Store(..) => {
                #[cfg(test)]
                if let Some(probe) = &dispatcher.store_consume_probe {
                    probe(pipeline);
                }
                consume_with(dispatcher, reach, morsel);
                return;
            }
            WorkerPipeline::Breaker(target) => target,
        };
        if dispatcher.infos[pipeline.0].concurrent {
            debug_assert!(
                Projection::of(&morsel.guard).is_ok(),
                "pipeline {} runs a morsel beside others that names no projection: {:?}",
                pipeline.0,
                morsel.guard
            );
        }
        let deltas = morsel.consume(&**target, InputId::ONLY, dispatcher);
        dispatcher.deliver(morsel, deltas);
    }

    /// Finish `pipeline`, whose finish this worker claimed: release a parallel input whole, then
    /// push what the breaker completed and mark the pipeline finished (`finish_with`).
    pub(super) fn finish(
        &self,
        dispatcher: &Dispatcher,
        pipeline: PipelineId,
        reach: &mut Reach<'_>,
    ) {
        let target = match &self.pipelines[pipeline.0] {
            WorkerPipeline::Breaker(target) => target,
            WorkerPipeline::Store(..) => {
                finish_with(dispatcher, reach, pipeline);
                return;
            }
        };
        let mut reach = |reached: PipelineId, call: &mut Call<'_>| {
            debug_assert_eq!(
                reached.0, pipeline.0,
                "a worker's finish reaches its own breaker"
            );
            call(&**target, InputId::ONLY)
        };
        if dispatcher.infos[pipeline.0].concurrent {
            target.finish_parallel_input();
        }
        finish_with(dispatcher, &mut reach, pipeline);
    }

    /// Join the workers, and resume a worker's panic on this thread.
    pub(super) fn join(handles: Vec<ScopedJoinHandle<'_, ()>>) {
        let mut panicked = None;
        for handle in handles {
            if let Err(payload) = handle.join() {
                panicked.get_or_insert(payload);
            }
        }
        if let Some(payload) = panicked {
            std::panic::resume_unwind(payload);
        }
    }

    /// Whether a worker holds or can claim a morsel: the coordinator waits for the workers rather
    /// than deciding the run can make no progress.
    fn may_progress(&self, dispatcher: &Dispatcher) -> bool {
        dispatcher.may_claim_morsel_where(&|pipeline| {
            matches!(self.pipelines[pipeline.0], WorkerPipeline::Breaker(_))
        }) || dispatcher.may_finish()
            || self.busy.load(Ordering::SeqCst) > 0
    }

    #[cfg(test)]
    fn count_morsel_claim(&self, dispatcher: &Dispatcher, morsel: &Morsel, worker: usize) {
        let stats = &self.stats[morsel.pipeline.0];
        stats.claims.fetch_add(1, Ordering::Relaxed);
        stats.used.fetch_or(1 << (worker % 64), Ordering::Relaxed);
        let incremental = dispatcher.infos[morsel.pipeline.0]
            .reads
            .iter()
            .any(|p| dispatcher.states[*p].phase.load() != Phase::Finished);
        if incremental {
            stats.incremental.fetch_add(1, Ordering::Relaxed);
        }
        if let Some(probe) = &dispatcher.worker_claim_probe {
            probe(incremental);
        }
    }

    #[cfg(test)]
    pub(super) fn report(&self, observer: &mut dyn RunObserver) {
        for (id, stats) in self.stats.iter().enumerate() {
            observer.claims(
                id,
                stats.claims.load(Ordering::Relaxed),
                stats.used.load(Ordering::Relaxed).count_ones() as usize,
                stats.incremental.load(Ordering::Relaxed),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::interpreter::ColumnValue;
    use indoc::formatdoc;

    use super::super::observations::{Pipeline, Recording, observe};
    use crate::ccl::{
        context::{GlobalContext, compile_program},
        load::LoadedProgram,
    };
    use crate::interpreter::{Tile, TileGuard, Tiling};

    use crate::interpreter::tile_operators::{ProducerBase, TileProducer};
    use std::sync::{Mutex, mpsc};
    use std::time::Duration;

    #[test]
    fn the_last_busy_worker_wakes_the_coordinator_among_idle_workers() {
        use super::*;
        let d = Dispatcher::new(vec![vec![]], 1);
        let busy = AtomicUsize::new(1);
        let last = ActiveClaim {
            dispatcher: &d,
            busy: &busy,
        };
        let (send, receive) = mpsc::channel();
        let timeout = Duration::from_secs(5);
        thread::scope(|scope| {
            for _ in 0..4 {
                let generation = Generation(d.changes());
                let d = &d;
                let send = send.clone();
                let busy = &busy;
                scope.spawn(move || {
                    d.wait(generation);
                    send.send(busy.load(Ordering::SeqCst)).unwrap();
                });
            }
            let deadline = std::time::Instant::now() + timeout;
            while d.waiting() != 4 && std::time::Instant::now() < deadline {
                thread::yield_now();
            }
            let ready = d.waiting() == 4;
            if ready {
                drop(d.signal.sleep.lock().unwrap());
            }
            drop(last);
            let deadline = std::time::Instant::now() + timeout;
            let remaining = (0..4)
                .map(|_| {
                    receive
                        .recv_timeout(deadline.saturating_duration_since(std::time::Instant::now()))
                })
                .collect::<Result<Vec<_>, _>>();
            d.stop_claims();
            assert!(
                ready,
                "all four waiters register before the last worker goes idle"
            );
            assert_eq!(
                remaining.unwrap(),
                [0; 4],
                "all waiters observe the idle pool"
            );
        });
    }

    fn evaluate(source: &str, dop: usize) -> (Option<Tile>, Vec<Pipeline>) {
        let mut context = GlobalContext::default();
        let mut program = compile_program(&mut context, &LoadedProgram::test(source)).unwrap();
        observe(&mut program, 8, dop, &mut || {}).unwrap()
    }
    struct PausedInput {
        inner: Box<dyn TileProducer>,
        paused: TileGuard,
        pause_on_release: bool,
        entered: mpsc::Sender<()>,
        resume: Mutex<mpsc::Receiver<()>>,
    }
    impl PausedInput {
        fn pause(&self, guard: &TileGuard, releasing: bool) {
            if releasing == self.pause_on_release && *guard == self.paused {
                // Reclamation can forward the same release while the original caller waits.
                let Ok(resume) = self.resume.try_lock() else {
                    return;
                };
                self.entered.send(()).unwrap();
                resume.recv_timeout(Duration::from_secs(15)).unwrap();
            }
        }
    }
    impl TileProducer for PausedInput {
        fn base(&self) -> &ProducerBase {
            self.inner.base()
        }
        fn base_mut(&mut self) -> &mut ProducerBase {
            self.inner.base_mut()
        }
        fn restates(&self) -> crate::interpreter::Restates {
            self.inner.restates()
        }
        fn get_impl(&self, guard: TileGuard) -> Tile {
            self.pause(&guard, false);
            self.inner.get_impl(guard)
        }
        fn release_impl(&self, guard: crate::interpreter::NormalizedGuard) {
            self.pause(&guard, true);
            self.inner.release_impl(guard);
        }
    }

    enum TestBreaker {
        Sink,
        ScalarAggregate,
        MapAggregate,
        FlatMemo,
        NestedMemo,
        NestedMemoReleasing,
        NestedMemoClosingEmpty,
        NestedMemoClosingAncestors,
        RecordMemoReleasing,
        RecordMemoDiscarded,
    }

    #[rstest_log::rstest]
    #[case::sink(TestBreaker::Sink)]
    #[case::scalar_aggregate(TestBreaker::ScalarAggregate)]
    #[case::map_aggregate(TestBreaker::MapAggregate)]
    #[case::flat_memo(TestBreaker::FlatMemo)]
    #[case::nested_memo(TestBreaker::NestedMemo)]
    #[case::nested_memo_releasing(TestBreaker::NestedMemoReleasing)]
    #[case::close_without_payload_while_peer_releases(TestBreaker::NestedMemoClosingEmpty)]
    #[case::absent_leaf_closes_two_ancestors_before_peer_releases(
        TestBreaker::NestedMemoClosingAncestors
    )]
    #[case::record_memo_releasing(TestBreaker::RecordMemoReleasing)]
    #[case::release_output_while_input_release_is_paused(TestBreaker::RecordMemoDiscarded)]
    fn acknowledges_while_a_peer_is_still_consuming(#[case] target: TestBreaker) {
        use super::*;
        use crate::ccl::AggregateKind;
        use crate::interpreter::{
            DataSink, Tile,
            tile_operators::{
                MemoProducer, SinkConsumer,
                growing::{Input, KEYS, NestedInput, source},
                guard_covers, map_aggregate_over,
                test_helpers::{
                    ProjectionSpy, indices_between, int_entries, paths_guard, two_levels_of_ints,
                },
            },
            types::BaseType,
        };
        struct Sink(mpsc::Sender<Tile>);
        impl DataSink for Sink {
            fn process(&self, tile: &Tile) {
                self.0.send(tile.clone()).unwrap();
            }
        }

        // Both nested claims contribute to row 0 of a two-row collection. Finishing
        // the merge closes only row 0, leaving row 1 open.
        let discard_output = matches!(target, TestBreaker::RecordMemoDiscarded);
        let record = matches!(target, TestBreaker::RecordMemoReleasing) || discard_output;
        let field = |key| if key == 0 { "left" } else { "right" };
        let record_tiling = Tiling::Record(
            [
                ("left".into(), Tiling::cells(Extent::Base(BaseType::Int))),
                ("right".into(), two_levels_of_ints().1),
            ]
            .into(),
        );
        let ancestors = matches!(target, TestBreaker::NestedMemoClosingAncestors);
        let empty_close = matches!(target, TestBreaker::NestedMemoClosingEmpty) || ancestors;
        let releasing = matches!(target, TestBreaker::NestedMemoReleasing) || empty_close;
        let nested = matches!(target, TestBreaker::NestedMemo) || releasing;
        let point = |key| Predicate::point(Value::index(key));
        let claim = |key| {
            if record {
                let part = if key == 0 {
                    Projection::Everything
                } else {
                    Projection::keys_at(
                        crate::interpreter::CurryLevel::new(1),
                        Predicate::qualified(point(1), point(2)),
                    )
                };
                Projection::of_field(field(key), part).guard(&record_tiling)
            } else if nested {
                let inner = if key == 0 {
                    point(0).union(&point(1))
                } else {
                    point(2)
                };
                if ancestors {
                    crate::interpreter::CurryLevel::new(2).wrap_guard(TileGuard::Function(
                        FunctionGuard::Domain(Predicate::qualified(
                            Predicate::exactly(&[Value::index(0), Value::index(0)]),
                            inner,
                        )),
                    ))
                } else {
                    paths_guard(Predicate::qualified(point(0), inner))
                }
            } else {
                indices_between(key, key)
            }
        };
        let (entered, pulling) = mpsc::channel();
        let (release, resume) = mpsc::channel();
        let input = Box::new(PausedInput {
            inner: match target {
                TestBreaker::RecordMemoReleasing | TestBreaker::RecordMemoDiscarded => {
                    let tile = Tile::record(
                        [
                            ("left".into(), Tile::Scalar(ColumnValue::ints(vec![11]))),
                            ("right".into(), two_levels_of_ints().0),
                        ]
                        .into(),
                    );
                    Box::new(ProjectionSpy::new(tile, record_tiling.clone()).0)
                }
                TestBreaker::NestedMemoClosingAncestors => {
                    // Row 0 has one group and row 1 is still open in the memo. The
                    // second worker learns only that the group's third item is absent.
                    let (mut tile, ty) = two_levels_of_ints();
                    let Tile::DataFunction { codomain, .. } = &mut tile else {
                        unreachable!()
                    };
                    **codomain = Tile::grouped(
                        vec![0, 1],
                        Tile::from_indices(vec![0, 0]),
                        codomain.clone(),
                        Predicate::True,
                        Default::default(),
                    );
                    let ty = Tiling::data_function(
                        Extent::uint_range(2),
                        Tiling::data_function(
                            Extent::uint_range(1),
                            ty.values_at(crate::interpreter::CurryLevel::new(1)).clone(),
                        ),
                    );
                    tile.remove_guarded(claim(1));
                    tile.compact();
                    Box::new(ProjectionSpy::new(tile, ty).0)
                }
                TestBreaker::FlatMemo | TestBreaker::ScalarAggregate => {
                    Box::new(Input::over(&source(0..2)))
                }
                TestBreaker::NestedMemo
                | TestBreaker::NestedMemoReleasing
                | TestBreaker::NestedMemoClosingEmpty => {
                    let (mut tile, tiling) = two_levels_of_ints();
                    if empty_close {
                        tile.remove_guarded(claim(1));
                        tile.compact();
                    }
                    Box::new(ProjectionSpy::new(tile, tiling).0)
                }
                _ => Box::new(NestedInput::over(&source(0..2))),
            },
            paused: claim(0),
            pause_on_release: releasing || record,
            entered,
            resume: Mutex::new(resume),
        });
        let (delivered, tiles) = mpsc::channel();
        let reader = PipelineId(1);
        let mut memo = None;
        let mut aggregate_sink = None;
        let mut discarded_sink = None;
        let mut scalar = None;
        let dispatcher = Dispatcher::new(
            if !matches!(target, TestBreaker::Sink) {
                vec![vec![], vec![0]]
            } else {
                vec![vec![], vec![]]
            },
            1,
        );
        let handle: WorkerBreaker = match target {
            TestBreaker::FlatMemo
            | TestBreaker::NestedMemo
            | TestBreaker::NestedMemoReleasing
            | TestBreaker::NestedMemoClosingEmpty
            | TestBreaker::NestedMemoClosingAncestors
            | TestBreaker::RecordMemoReleasing
            | TestBreaker::RecordMemoDiscarded => {
                let tiling = input.tiling().clone();
                let mut producer = MemoProducer::over(input, &tiling);
                producer
                    .base_mut()
                    .pushing_to(Arc::new(Entry::new(reader, tiling)));
                let chain: BreakerHandle = if discard_output {
                    let subscription = crate::interpreter::tile_operators::share_breaker(producer);
                    let handle = crate::interpreter::tile_operators::test_helpers::first_breaker(
                        &*subscription,
                    )
                    .unwrap();
                    discarded_sink = Some(Arc::new(SinkConsumer::over(
                        Arc::new(RwLock::new(Some(subscription))),
                        Arc::new(Sink(delivered.clone())),
                    )));
                    handle
                } else {
                    Arc::new(producer)
                };
                memo = Some(chain.clone());
                chain
            }
            TestBreaker::ScalarAggregate => {
                let output = Tiling::Aggregation {
                    kind: AggregateKind::Sum,
                    accumulator: Box::new(Tiling::cells(Extent::Base(BaseType::Int))),
                };
                let chain =
                    crate::interpreter::tile_operators::aggregate_over(input, &output, &[reader.0]);
                scalar = Some(chain.clone());
                chain
            }
            TestBreaker::MapAggregate => {
                let output = Tiling::data_function(
                    Extent::uint_range(KEYS),
                    Tiling::Aggregation {
                        kind: AggregateKind::Sum,
                        accumulator: Box::new(Tiling::cells(Extent::Base(BaseType::Int))),
                    },
                );
                let producer = map_aggregate_over(input, &output, AggregateKind::Sum, &[reader.0]);
                let chain =
                    crate::interpreter::tile_operators::test_helpers::first_breaker(&*producer)
                        .unwrap();
                aggregate_sink = Some(SinkConsumer::over(
                    Arc::new(RwLock::new(Some(producer))),
                    Arc::new(Sink(delivered.clone())),
                ));
                chain
            }
            TestBreaker::Sink => {
                let sink = SinkConsumer::over(
                    Arc::new(RwLock::new(Some(input))),
                    Arc::new(Sink(delivered)),
                );
                Arc::new(sink)
            }
        };
        let dispatcher = dispatcher.with_source(&*handle);
        let mut pipelines = vec![WorkerPipeline::Breaker(handle)];
        if let Some(sink) = &discarded_sink {
            pipelines.push(WorkerPipeline::Breaker(sink.clone()));
        }
        let workers = WorkerPool::new(2, pipelines);
        let pipeline = PipelineId(0);
        for key in 0..2 {
            dispatcher.queue_for(pipeline, &claim(key));
        }
        dispatcher.close(pipeline);
        let consume = || {
            let Next::Morsel(morsel) = dispatcher.try_claim(None) else {
                panic!("expected a disjoint morsel");
            };
            workers.consume(&dispatcher, morsel, &mut |_, _| unreachable!());
        };
        let read_key = |memo: &BreakerHandle, key: u64| {
            let Next::Morsel(morsel) = dispatcher.try_claim(Some(reader)) else {
                panic!("the reader must receive key {key}");
            };
            assert_eq!(morsel.pipeline, reader);

            let tile = in_a_run(|| memo.get(morsel.guard.clone()));
            if record {
                assert_eq!(morsel.guard, claim(key));
                let Tile::Record { fields, .. } = tile else {
                    panic!("expected a record")
                };
                assert_eq!(
                    fields[field(key)].deepest_values(),
                    &Tile::Scalar(ColumnValue::ints(vec![if key == 0 { 11 } else { 12 }])),
                );
                assert!(fields[field(1 - key)].is_empty());
            } else if nested {
                let row = indices_between(0, 0);
                let closing_claim = if releasing { 1 } else { 0 };
                let expected = if key == closing_claim {
                    guard_minus(&row, &claim(1 - key))
                } else {
                    claim(key)
                };
                assert!(
                    guard_covers(&expected, &morsel.guard)
                        && guard_covers(&morsel.guard, &expected)
                );
                assert_eq!(guard_covers(&memo.complete(), &row), key == 0 || releasing);
                assert!(!guard_covers(&memo.complete(), &indices_between(1, 1)));
                let values = if key == 0 {
                    vec![0, 1]
                } else if empty_close {
                    vec![]
                } else {
                    vec![2]
                };
                assert_eq!(
                    tile.deepest_values(),
                    &Tile::Scalar(ColumnValue::ints(values))
                );
            } else {
                assert_eq!(morsel.guard, claim(key));
                assert_eq!(int_entries(&tile), vec![(key, key as i64 * 10)]);
            }
            dispatcher.acknowledge(morsel);
        };
        let read_sum = |key| {
            let sink = aggregate_sink.as_ref().unwrap();
            let morsel = dispatcher.claim_morsel(reader).expect("final group queued");
            assert_eq!(morsel.guard, claim(key));
            in_a_run(|| sink.consume_without_readers(InputId::ONLY, morsel.guard.clone()));
            dispatcher.acknowledge(morsel);
            let tile = tiles.try_recv().expect("the sink received the group");
            let Tile::DataFunction {
                domain, codomain, ..
            } = tile
            else {
                panic!("grouped sums")
            };
            assert_eq!(domain.index_at(0), Value::index(key));
            let Tile::Aggregation {
                accumulator,
                terminal,
                ..
            } = *codomain
            else {
                panic!("sum")
            };
            assert_eq!(terminal, vec![true]);
            assert_eq!(
                *accumulator,
                Tile::Scalar(ColumnValue::ints(vec![30 * key as i64 + 3]))
            );
        };
        let timeout = Duration::from_secs(5);
        thread::scope(|threads| {
            threads.spawn(consume);
            pulling.recv_timeout(timeout).unwrap();
            let (done, acknowledged) = mpsc::channel();
            threads.spawn(move || {
                consume();
                let _ = done.send(());
            });
            let completed = acknowledged.recv_timeout(timeout);
            if completed.is_ok()
                && let Some(memo) = &memo
            {
                read_key(memo, 1);
            }
            if completed.is_ok() && aggregate_sink.is_some() {
                read_sum(1);
            }
            let outstanding = dispatcher.outstanding(pipeline);
            let waiting = matches!(dispatcher.try_claim(None), Next::Wait(_));
            if let Some(sink) = &discarded_sink {
                let memo = memo.as_ref().unwrap();
                threads.spawn(|| {
                    let slot = sink.producer_slot().read().unwrap();
                    slot.as_ref()
                        .unwrap()
                        .release(record_tiling.universal_guard().into());
                });
                // The reader can abandon its subscription while the writer releases its
                // input. Its release promise is recorded before physical reclamation waits.
                let deadline = std::time::Instant::now() + timeout;
                while !memo.obsolete_guard().is_universal() {
                    assert!(std::time::Instant::now() < deadline);
                    thread::yield_now();
                }
            }
            release.send(()).unwrap();
            completed.expect("the second morsel can acknowledge while its peer is paused");
            assert_eq!(outstanding, 1);
            assert!(waiting, "finish still waits for the first morsel");
        });
        if discard_output {
            // A publication can race the reader's release. The reader can drain any late
            // notifications without triggering another sink callback.
            in_a_run(|| {
                loop {
                    match dispatcher.try_claim(None) {
                        Next::Morsel(morsel) => {
                            assert_eq!(morsel.pipeline, reader);
                            workers.consume(&dispatcher, morsel, &mut |_, _| unreachable!());
                        }
                        Next::Finish { pipeline } => {
                            workers.finish(&dispatcher, pipeline, &mut |_, _| unreachable!());
                        }
                        Next::Done => break,
                        _ => panic!("a discarded output drains after both workers return"),
                    }
                }
            });
            assert_eq!(
                tiles.try_iter().count(),
                0,
                "a released output delivers nothing"
            );
            return;
        }
        if let Some(memo) = &memo {
            read_key(memo, 0);
        }
        if aggregate_sink.is_some() {
            read_sum(0);
        }
        assert_eq!(dispatcher.outstanding(reader), 0, "no extra morsels");
        let Next::Finish { pipeline } = dispatcher.try_claim(None) else {
            panic!("both morsels acknowledged");
        };
        workers.finish(&dispatcher, pipeline, &mut |_, _| unreachable!());
        if let Some(scalar) = scalar {
            let morsel = dispatcher
                .claim_morsel(reader)
                .expect("the final sum was published");
            let tile = in_a_run(|| scalar.get(morsel.guard.clone()));
            let Tile::Aggregation {
                accumulator,
                terminal,
                ..
            } = tile
            else {
                panic!("expected a sum");
            };
            assert_eq!(terminal, vec![true]);
            assert_eq!(*accumulator, Tile::Scalar(ColumnValue::ints(vec![10])));
            dispatcher.acknowledge(morsel);
            assert_eq!(
                dispatcher.outstanding(reader),
                0,
                "the sum was published once"
            );
        }
        if nested {
            while let Next::Morsel(morsel) = dispatcher.try_claim(Some(reader)) {
                assert!(
                    morsel.guard.intersect(&indices_between(0, 0)).is_empty(),
                    "finish must not publish any of row 0 again: {:?}",
                    morsel.guard
                );
                dispatcher.acknowledge(morsel);
            }
        }
        if matches!(target, TestBreaker::MapAggregate) {
            while let Some(morsel) = dispatcher.claim_morsel(reader) {
                for key in 0..2 {
                    assert!(
                        morsel.guard.intersect(&claim(key)).is_empty(),
                        "finish already published group {key}"
                    );
                }
                dispatcher.acknowledge(morsel);
            }
        } else if matches!(target, TestBreaker::Sink) {
            assert_eq!(tiles.try_iter().count(), 2, "one delivery per key");
        }
    }

    /// The second ordered consume blocks inside its input. The first publication remains
    /// readable through the subscription while the writer is inside that call.
    #[test]
    fn an_ordered_breaker_serves_published_output_during_its_next_pull() {
        use super::*;
        use crate::interpreter::tile_operators::{
            MemoProducer,
            growing::{Input, source},
            share_breaker,
            test_helpers::{indices_between, int_entries},
        };

        let (source_id, reader_id) = (PipelineId(0), PipelineId(1));
        let (entered, pulling) = mpsc::channel();
        let (resume, released) = mpsc::channel();
        let input = PausedInput {
            inner: Box::new(Input::over(&source(0..2))),
            paused: indices_between(1, 1),
            pause_on_release: false,
            entered,
            resume: Mutex::new(released),
        };
        let tiling = input.tiling().clone();
        let mut memo = MemoProducer::over(Box::new(input), &tiling);
        memo.base_mut()
            .pushing_to(Arc::new(Entry::new(reader_id, tiling)));
        let reader = share_breaker(memo);
        let workers = WorkerPool::new(
            2,
            vec![WorkerPipeline::Breaker(
                reader.shared_breaker().unwrap().clone(),
            )],
        );
        let mut dispatcher = Dispatcher::new(vec![vec![], vec![0]], 1)
            .with_source(&**reader.shared_breaker().unwrap());
        dispatcher.order(source_id);
        for key in 0..2 {
            dispatcher.queue_for(source_id, &indices_between(key, key));
        }
        let consume = || {
            let claim = dispatcher.claim_morsel(source_id).unwrap();
            workers.consume(&dispatcher, claim, &mut |_, _| unreachable!());
        };
        consume();
        let published = dispatcher
            .claim_morsel(reader_id)
            .expect("first key published");
        let (sent, received) = mpsc::channel();
        let timeout = Duration::from_secs(5);
        thread::scope(|threads| {
            threads.spawn(consume);
            pulling.recv_timeout(timeout).expect("second pull started");
            threads.spawn(|| {
                let tile = in_a_run(|| reader.get(published.guard.clone()));
                sent.send(int_entries(&tile)).unwrap();
            });
            let rows = received.recv_timeout(timeout);
            resume.send(()).unwrap();
            assert_eq!(
                rows.expect("read finished while the second pull was paused"),
                vec![(0, 0)]
            );
        });
        dispatcher.acknowledge(published);
    }

    fn sibling_fields() -> (Tiling, Tile, TileGuard, TileGuard) {
        use super::*;
        use crate::interpreter::{ColumnValue, CurryLevel, Tile, types::BaseType};
        let scalar = Tiling::cells(Extent::Base(BaseType::Int));
        let tiling = Tiling::data_function(
            Extent::uint_range(16),
            Tiling::Record([("a".into(), scalar.clone()), ("b".into(), scalar)].into()),
        );
        let record = Tile::record(
            [
                ("a".into(), Tile::Scalar(ColumnValue::ints(vec![17]))),
                ("b".into(), Tile::Scalar(ColumnValue::ints(vec![29]))),
            ]
            .into(),
        );
        let row = Tile::data_function(
            Tile::from_indices(vec![7]),
            Box::new(record),
            Predicate::False,
            Default::default(),
        );
        let field = |name| {
            Projection::within(
                CurryLevel::OUTERMOST,
                Predicate::point(Value::index(7)),
                Projection::of_field(name, Projection::Everything),
            )
            .guard(&tiling)
        };
        let a = field("a");
        let b = field("b");
        (tiling, row, a, b)
    }

    #[test]
    fn a_memo_skips_a_field_released_before_its_sibling_arrives() {
        use super::*;
        let (tiling, row, a, b) = sibling_fields();
        use crate::interpreter::tile_operators::{MemoProducer, test_helpers::ProjectionSpy};
        let (spy, _, _) = ProjectionSpy::new(row, tiling.clone());
        let mut memo = MemoProducer::over(Box::new(spy), &tiling);
        let sink = PipelineId(1);
        memo.base_mut()
            .pushing_to(Arc::new(Entry::new(sink, tiling.clone())));
        let d = Dispatcher::new(vec![vec![], vec![0]], 1).with_source(&memo);
        let mut pushes = in_a_run(|| {
            memo.release(b.into());
            memo.consume(InputId::ONLY, a.clone())
        });
        d.partition(PipelineId(0), &memo, &mut pushes);
        d.land(PipelineId(0), pushes);
        let arrived = d.claim_morsel(sink).unwrap();
        assert_eq!(arrived.guard, a);
        d.acknowledge(arrived);
        assert!(d.claim_morsel(sink).is_none());
    }

    #[test]
    fn release_before_delivery_leaves_the_sibling_readable() {
        use super::*;
        use crate::interpreter::tile_operators::{MemoProducer, test_helpers::ProjectionSpy};
        let (tiling, mut row, a, b) = sibling_fields();
        let (spy, _, _) = ProjectionSpy::new(row.clone(), tiling.clone());
        let mut memo = MemoProducer::over(Box::new(spy), &tiling);
        let sink = PipelineId(1);
        memo.base_mut()
            .pushing_to(Arc::new(Entry::new(sink, tiling.clone())));
        let d = Dispatcher::new(vec![vec![], vec![0]], 1).with_source(&memo);
        d.admit(PipelineId(0), &a);
        let held = d.claim_morsel(PipelineId(0)).unwrap();
        let mut delayed = in_a_run(|| memo.consume(InputId::ONLY, a.clone()));
        in_a_run(|| memo.release(a.clone().into()));
        let mut next = in_a_run(|| memo.consume(InputId::ONLY, b.clone()));
        d.partition(PipelineId(0), &memo, &mut next);
        d.land(PipelineId(0), next);
        let sibling = d.claim_morsel(sink).unwrap();
        assert_eq!(sibling.guard, b);
        row.restrict_to(&Projection::of(&b).unwrap(), &tiling);
        assert_eq!(in_a_run(|| memo.get(b)), row);
        d.acknowledge(sibling);
        d.partition(PipelineId(0), &memo, &mut delayed);
        d.deliver(held, delayed);
        let late = d.claim_morsel(sink).unwrap();
        assert_eq!(late.guard, a);
        assert!(in_a_run(|| memo.get(a)).is_empty());
        d.acknowledge(late);
        assert!(d.claim_morsel(sink).is_none());
    }

    #[rstest_log::rstest]
    fn a_memo_releases_one_field_between_caching_and_publication_and_keeps_its_sibling(
        #[values(false, true)] already_started: bool,
    ) {
        use super::*;
        let (tiling, mut row, a, b) = sibling_fields();
        use crate::interpreter::tile_operators::{MemoProducer, test_helpers::ProjectionSpy};
        let (spy, _, _) = ProjectionSpy::new(row.clone(), tiling.clone());
        let (entered, cached) = mpsc::channel();
        let (resume, released) = mpsc::channel();
        let input = PausedInput {
            inner: Box::new(spy),
            paused: a.clone(),
            pause_on_release: true,
            entered,
            resume: Mutex::new(released),
        };
        let mut memo = MemoProducer::over(Box::new(input), &tiling);
        let sink = PipelineId(1);
        memo.base_mut()
            .pushing_to(Arc::new(Entry::new(sink, tiling.clone())));
        let d = Dispatcher::new(vec![vec![], vec![0]], 1).with_source(&memo);
        if already_started {
            let mut opening = d.deltas(PipelineId(0));
            use crate::interpreter::tile_operators::test_helpers::indices_between;
            opening.publish(0, &indices_between(6, 6));
            d.land(PipelineId(0), opening);
            d.acknowledge(d.claim_morsel(sink).unwrap());
        }
        thread::scope(|threads| {
            threads.spawn(|| {
                let mut pushes = in_a_run(|| memo.consume(InputId::ONLY, a.clone()));
                d.partition(PipelineId(0), &memo, &mut pushes);
                d.land(PipelineId(0), pushes);
            });
            cached.recv_timeout(Duration::from_secs(5)).unwrap();
            in_a_run(|| memo.release(a.clone().into()));
            assert!(memo.obsolete_guard().intersect(&b).is_empty());
            resume.send(()).unwrap();
        });
        let late = d.claim_morsel(sink);
        if let Some(stale) = late {
            assert_eq!(stale.guard, a);
            let answer = in_a_run(|| memo.get(stale.guard.clone()));
            assert!(
                answer.is_empty(),
                "a late pull returns no released cells: {answer:?}"
            );
            d.acknowledge(stale);
        }
        let mut pushes = in_a_run(|| memo.consume(InputId::ONLY, b.clone()));
        d.partition(PipelineId(0), &memo, &mut pushes);
        d.land(PipelineId(0), pushes);
        let sibling = d
            .claim_morsel(sink)
            .expect("the live sibling reaches the reader");
        assert_eq!(sibling.guard, b);
        row.restrict_to(&Projection::of(&b).unwrap(), &tiling);
        let actual = in_a_run(|| memo.get(sibling.guard.clone()));
        assert_eq!(actual, row, "the reader receives exactly the sibling value");
        in_a_run(|| memo.release(b.into()));
        d.acknowledge(sibling);
        assert!(d.claim_morsel(sink).is_none(), "no field arrives twice");
        assert!(in_a_run(|| memo.get(tiling.universal_guard())).is_empty());
    }

    /// Both morsels read row 7. Pause A during its pull or during release after its merge. B must
    /// publish, reach the sink and release just its field before A can return.
    #[rstest_log::rstest]
    #[case::during_read(false)]
    #[case::during_release(true)]
    fn cached_memo_delivers_a_sibling_field_while_the_first_worker_is_paused(
        #[case] on_release: bool,
    ) {
        let (tiling, row, a, b) = sibling_fields();
        let (mut first, second, remaining) =
            deliver_sibling_morsels(&row, &tiling, [a, b], on_release);
        first.merge(second);
        assert_eq!(first, row);
        assert!(
            remaining.is_empty(),
            "releasing both fields reclaims the row"
        );
    }

    #[rstest_log::rstest]
    #[case::during_read(false)]
    #[case::during_release(true)]
    fn cached_memo_delivers_item_four_while_item_two_is_paused(#[case] on_release: bool) {
        use super::*;
        use crate::interpreter::{ColumnValue, CurryLevel, Tile};
        let tiling = customer_tiling();
        let customers = customers_with_history();
        let field = |item| customer_history_item(&tiling, item);
        let (first, second, remaining) =
            deliver_sibling_morsels(&customers, &tiling, [field(2), field(4)], on_release);
        for (tile, item, value) in [(first, 4, 74), (second, 2, 72)] {
            assert_eq!(
                tile.paths_at(CurryLevel::OUTERMOST),
                [vec![Value::index(7)]]
            );
            let Tile::Record { fields, .. } = tile.deepest_values() else {
                panic!("expected customer record")
            };
            assert!(fields["id"].is_empty());
            assert_eq!(fields["profile"].cell_count(), 0);
            assert_eq!(
                fields["history"].paths_at(CurryLevel::new(1)),
                [vec![Value::index(3), Value::index(item)]]
            );
            assert_eq!(
                fields["history"].deepest_values(),
                &Tile::Scalar(ColumnValue::ints(vec![value]))
            );
        }
        assert!(!remaining.contains_guarded(&field(2)));
        assert!(!remaining.contains_guarded(&field(4)));
    }

    #[rstest_log::rstest]
    #[case::during_read(false)]
    #[case::during_release(true)]
    fn cached_memo_delivers_the_nested_profile_while_a_history_item_is_paused(
        #[case] on_release: bool,
    ) {
        use super::*;
        use crate::interpreter::{ColumnValue, CurryLevel, Tile};
        let tiling = customer_tiling();
        let profile = Projection::within(
            CurryLevel::OUTERMOST,
            Predicate::point(Value::index(7)),
            Projection::of_field("profile", Projection::Everything),
        )
        .guard(&tiling);
        let (first, _, _) = deliver_sibling_morsels(
            &customers_with_history(),
            &tiling,
            [customer_history_item(&tiling, 2), profile],
            on_release,
        );
        let Tile::Record { fields, .. } = first.deepest_values() else {
            panic!("customer")
        };
        let Tile::Record {
            fields: profile, ..
        } = &fields["profile"]
        else {
            panic!("profile")
        };
        assert_eq!(profile["rank"], Tile::Scalar(ColumnValue::ints(vec![1])));
        assert_eq!(
            profile["visits"].deepest_values(),
            &Tile::Scalar(ColumnValue::ints(vec![1]))
        );
        assert!(fields["history"].is_empty());
    }

    #[test]
    fn a_mixed_memo_morsel_keeps_each_customers_projection() {
        use super::*;
        use crate::interpreter::CurryLevel;
        let tiling = customer_tiling();
        let customer_eight = Projection::within(
            CurryLevel::OUTERMOST,
            Predicate::point(Value::index(8)),
            Projection::of_field(
                "profile",
                Projection::of_field("rank", Projection::Everything),
            ),
        )
        .guard(&tiling);
        let mixed = customer_eight.union(&customer_history_item(&tiling, 4));
        let (first, _, _) = deliver_sibling_morsels(
            &customers_with_history(),
            &tiling,
            [customer_history_item(&tiling, 2), mixed.clone()],
            false,
        );
        assert_eq!(first.to_guard(), mixed);
        assert_eq!(
            first.cell_count(),
            6,
            "two customer keys, a rank and one day/item/value"
        );
    }

    // Two independently seeded stores and two snapshots of running sums, one per customer.
    fn customers_with_state(finished: [bool; 2], totals: [i64; 2]) -> (Tiling, Tile) {
        use super::*;
        use crate::{
            ccl::AggregateKind,
            interpreter::{ColumnValue, StoreClosures, types::BaseType},
        };
        let int = Tiling::cells(Extent::Base(BaseType::Int));
        let store = Tiling::Store {
            domain: Extent::uint_range(16),
            codomain: Box::new(Tiling::Record([("balance".into(), int.clone())].into())),
        };
        let one = |value, terminal| {
            let mut t = store.empty_tile();
            let Tile::Store { base, closures, .. } = &mut t else {
                unreachable!()
            };
            **base = Tile::record(
                [(
                    "balance".into(),
                    Tile::Scalar(ColumnValue::ints(vec![value])),
                )]
                .into(),
            );
            *closures = StoreClosures::uniform(terminal);
            t
        };
        let mut accounts = one(13, finished[0]);
        accounts.merge_rows(one(29, finished[1]));
        let tiling = Tiling::data_function(
            Extent::uint_range(16),
            Tiling::Record(
                [
                    ("account".into(), store),
                    (
                        "total".into(),
                        Tiling::Aggregation {
                            kind: AggregateKind::Sum,
                            accumulator: Box::new(int.clone()),
                        },
                    ),
                    ("id".into(), int),
                ]
                .into(),
            ),
        );
        let rows = Tile::grouped(
            vec![0],
            Tile::from_indices(vec![7, 8]),
            Box::new(Tile::record(
                [
                    ("account".into(), accounts),
                    (
                        "total".into(),
                        Tile::Aggregation {
                            kind: AggregateKind::Sum,
                            accumulator: Box::new(Tile::Scalar(ColumnValue::ints(totals.into()))),
                            terminal: finished.into(),
                        },
                    ),
                    ("id".into(), Tile::Scalar(ColumnValue::ints(vec![7, 8]))),
                ]
                .into(),
            )),
            Predicate::False,
            Default::default(),
        );
        (tiling, rows)
    }

    fn state_field(tiling: &Tiling, row: u64, name: &str) -> TileGuard {
        use super::*;
        use crate::interpreter::CurryLevel;
        Projection::within(
            CurryLevel::OUTERMOST,
            Predicate::point(Value::index(row)),
            Projection::of_field(name, Projection::Everything),
        )
        .guard(tiling)
    }

    #[rstest_log::rstest]
    fn a_finished_store_and_sum_reach_the_sink_independently(
        #[values(false, true)] on_release: bool,
    ) {
        use crate::interpreter::ColumnValue;
        let (ty, rows) = customers_with_state([true, true], [3, 9]);
        let (first, second, _) = deliver_sibling_morsels(
            &rows,
            &ty,
            [state_field(&ty, 7, "total"), state_field(&ty, 7, "account")],
            on_release,
        );
        let Tile::Record { fields, .. } = first.deepest_values() else {
            unreachable!()
        };
        let Tile::Store { base, closures, .. } = &fields["account"] else {
            unreachable!()
        };
        assert!(closures.at(0).terminal);
        let Tile::Record { fields, .. } = &**base else {
            unreachable!()
        };
        assert_eq!(fields["balance"], Tile::Scalar(ColumnValue::ints(vec![13])));
        let Tile::Record { fields, .. } = second.deepest_values() else {
            unreachable!()
        };
        let Tile::Aggregation { accumulator, .. } = &fields["total"] else {
            unreachable!()
        };
        assert_eq!(**accumulator, Tile::Scalar(ColumnValue::ints(vec![3])));
    }

    #[test]
    fn a_memo_retains_unfinished_state_at_the_input_until_its_customer_closes() {
        use super::*;
        use crate::interpreter::{
            ColumnValue,
            tile_operators::{
                MemoProducer, TileProducer,
                test_helpers::{ConsumeInPipeline, ProjectionSpy},
            },
        };
        let (ty, rows) = customers_with_state([true, false], [3, 4]);
        let (spy, script) = ProjectionSpy::scripted(rows, ty.clone());
        let releases = spy.released.clone();
        let memo = MemoProducer::over(Box::new(spy), &ty);
        memo.consume_in_pipeline(InputId::ONLY, ty.universal_guard());
        let sum = state_field(&ty, 8, "total");
        let account = state_field(&ty, 8, "account");
        let first = releases.read().unwrap()[0].clone();
        assert!(first.subsumes(&state_field(&ty, 7, "total")));
        assert!(first.subsumes(&state_field(&ty, 7, "account")));
        assert!(first.intersect(&sum.union(&account)).is_empty());
        let absent = in_a_run(|| memo.get(sum.clone()));
        assert!(absent.to_guard().is_empty());
        *script.write().unwrap() = customers_with_state([true, true], [3, 11]).1;
        memo.consume_in_pipeline(InputId::ONLY, ty.universal_guard());
        let last = releases.read().unwrap().last().unwrap().clone();
        assert!(last.subsumes(&sum.union(&account)));
        assert!(last.intersect(&first).is_empty());
        let ready = in_a_run(|| memo.get(sum));
        let Tile::Record { fields, .. } = ready.deepest_values() else {
            unreachable!()
        };
        let Tile::Aggregation { accumulator, .. } = &fields["total"] else {
            unreachable!()
        };
        assert_eq!(**accumulator, Tile::Scalar(ColumnValue::ints(vec![11])));
        let store = in_a_run(|| memo.get(account));
        let Tile::Record { fields, .. } = store.deepest_values() else {
            unreachable!()
        };
        let Tile::Store { base, .. } = &fields["account"] else {
            unreachable!()
        };
        let Tile::Record { fields, .. } = &**base else {
            unreachable!()
        };
        assert_eq!(fields["balance"], Tile::Scalar(ColumnValue::ints(vec![29])));
    }

    fn customers_with_history() -> Tile {
        use crate::interpreter::{ColumnValue, Predicate, Tile};
        // The same item keys occur on another day and under another customer.
        let group = |starts, keys, values| {
            Tile::grouped(
                starts,
                Tile::from_indices(keys),
                Box::new(values),
                Predicate::False,
                Default::default(),
            )
        };
        let history = group(
            vec![0, 2],
            vec![3, 5, 3],
            group(
                vec![0, 2, 3],
                vec![2, 4, 4, 4],
                Tile::Scalar(ColumnValue::ints(vec![72, 74, 75, 84])),
            ),
        );
        let mut customers = group(
            vec![0],
            vec![7, 8],
            Tile::record(
                [
                    ("id".into(), Tile::Scalar(ColumnValue::ints(vec![7, 8]))),
                    (
                        "profile".into(),
                        Tile::record(
                            [
                                ("rank".into(), Tile::Scalar(ColumnValue::ints(vec![1, 2]))),
                                (
                                    "visits".into(),
                                    group(
                                        vec![0, 1],
                                        vec![0, 1],
                                        Tile::Scalar(ColumnValue::ints(vec![1, 3])),
                                    ),
                                ),
                            ]
                            .into(),
                        ),
                    ),
                    ("history".into(), history),
                ]
                .into(),
            ),
        );
        // A closed cache must only restate the requested leaf.
        if let Tile::DataFunction {
            domain_predicate, ..
        } = &mut customers
        {
            *domain_predicate = Predicate::True;
        }
        customers
    }

    fn customer_tiling() -> Tiling {
        use super::*;
        use crate::interpreter::types::BaseType;
        let collection = |values| Tiling::data_function(Extent::uint_range(16), values);
        let scalar = Tiling::cells(Extent::Base(BaseType::Int));
        collection(Tiling::Record(
            [
                ("id".into(), scalar.clone()),
                (
                    "profile".into(),
                    Tiling::Record(
                        [
                            ("rank".into(), scalar.clone()),
                            ("visits".into(), collection(scalar.clone())),
                        ]
                        .into(),
                    ),
                ),
                ("history".into(), collection(collection(scalar))),
            ]
            .into(),
        ))
    }

    fn customer_history_item(tiling: &Tiling, item: u64) -> TileGuard {
        use super::*;
        use crate::interpreter::CurryLevel;
        Projection::within(
            CurryLevel::OUTERMOST,
            Predicate::point(Value::index(7)),
            Projection::of_field(
                "history",
                Projection::of_path(&[Value::index(3), Value::index(item)]),
            ),
        )
        .guard(tiling)
    }

    #[test]
    fn a_whole_customer_read_serializes_with_each_history_item() {
        use super::*;
        let tiling = customer_tiling();
        let whole = Projection::admitting(Predicate::point(Value::index(7))).guard(&tiling);
        let two = customer_history_item(&tiling, 2);
        let four = customer_history_item(&tiling, 4);
        let queue = Queue::new(false);
        for guard in [&two, &four, &whole, &whole, &two] {
            queue.append(guard);
        }
        let claim = || {
            queue
                .claim_morsel(0, true, || Some(()))
                .map(|(morsel, ())| morsel)
        };
        let a = claim().unwrap();
        let b = claim().unwrap();
        assert_eq!((&a.guard, &b.guard), (&two, &four));
        assert!(claim().is_none());
        queue.acknowledge(&b, |_| {}).unwrap();
        assert!(claim().is_none());
        queue.acknowledge(&a, |_| {}).unwrap();
        let first_row = claim().unwrap();
        assert_eq!(first_row.guard, whole);
        assert!(claim().is_none(), "two whole-row reads must serialize");
        queue.acknowledge(&first_row, |_| {}).unwrap();
        let second_row = claim().unwrap();
        assert_eq!(second_row.guard, whole);
        assert!(
            claim().is_none(),
            "a leaf also waits behind a whole-row read"
        );
        queue.acknowledge(&second_row, |_| {}).unwrap();
        let leaf = claim().unwrap();
        assert_eq!(leaf.guard, two);
        queue.acknowledge(&leaf, |_| {}).unwrap();
    }

    fn deliver_sibling_morsels(
        row: &Tile,
        tiling: &Tiling,
        [paused_field, ready_field]: [TileGuard; 2],
        on_release: bool,
    ) -> (Tile, Tile, Tile) {
        use super::*;
        use crate::interpreter::{
            DataSink, Tile,
            tile_operators::{
                MemoProducer, ProducerBase, SinkConsumer, TileProducer, share_breaker,
                test_helpers::{ConsumeInPipeline, ProjectionSpy, first_breaker},
            },
        };
        use std::{sync::mpsc, time::Duration};

        struct PausedField {
            input: Box<dyn TileProducer>,
            field: TileGuard,
            on_release: bool,
            paused: mpsc::Sender<()>,
            resume: Mutex<Option<mpsc::Receiver<()>>>,
        }
        impl PausedField {
            fn pause(&self, guard: &TileGuard, releasing: bool) {
                if self.on_release == releasing
                    && *guard == self.field
                    && let Some(resume) = self.resume.lock().unwrap().take()
                {
                    self.paused.send(()).unwrap();
                    resume.recv_timeout(Duration::from_secs(15)).unwrap();
                }
            }
        }
        impl TileProducer for PausedField {
            fn base(&self) -> &ProducerBase {
                self.input.base()
            }
            fn base_mut(&mut self) -> &mut ProducerBase {
                self.input.base_mut()
            }
            fn get(&self, guard: TileGuard) -> Tile {
                let answer = self.input.get(guard.clone());
                self.pause(&guard, false);
                answer
            }
            fn get_impl(&self, _: TileGuard) -> Tile {
                unreachable!()
            }
            fn obsolete_guard(&self) -> crate::interpreter::NormalizedGuard {
                self.input.obsolete_guard()
            }
            fn release_impl(&self, guard: crate::interpreter::NormalizedGuard) {
                self.pause(&guard, true);
                self.input.release_impl(guard);
            }
        }
        struct Output(mpsc::Sender<Tile>);
        impl DataSink for Output {
            fn process(&self, tile: &Tile) {
                self.0.send(tile.clone()).unwrap();
            }
        }

        let (spy, _, _) = ProjectionSpy::new(row.clone(), tiling.clone());
        let cache = MemoProducer::over(Box::new(spy), tiling);
        cache.consume_in_pipeline(InputId::ONLY, tiling.universal_guard());
        let (paused, entered) = mpsc::channel();
        let (resume, resume_rx) = mpsc::channel();
        let cached_reader = share_breaker(cache);
        let original = first_breaker(&*cached_reader).unwrap();
        let input = PausedField {
            input: cached_reader,
            field: paused_field.clone(),
            on_release,
            paused,
            resume: Mutex::new(Some(resume_rx)),
        };
        let (source, sink) = (PipelineId(0), PipelineId(1));
        let mut memo = MemoProducer::over(Box::new(input), tiling);
        memo.base_mut()
            .pushing_to(Arc::new(Entry::new(sink, tiling.clone())));
        let reader = share_breaker(memo);
        let chain = first_breaker(&*reader).unwrap();
        let (sent, tiles) = mpsc::channel();
        let output = Arc::new(SinkConsumer::over(
            Arc::new(RwLock::new(Some(reader))),
            Arc::new(Output(sent)),
        ));
        let mut dispatcher = Dispatcher::new(vec![vec![], vec![0]], 16).with_source(&*chain);
        let workers = plan::worker_pool(&mut dispatcher, 2, |id| {
            WorkerPipeline::Breaker(if id == source.0 {
                chain.clone()
            } else {
                output.clone()
            })
        });
        for guard in [&paused_field, &ready_field] {
            dispatcher.queue_for(source, guard);
        }
        let consume = |pipeline, expected: TileGuard| {
            let morsel = dispatcher
                .claim_morsel(pipeline)
                .expect("independent field ready");
            assert_eq!(morsel.guard, expected);
            workers.consume(&dispatcher, morsel, &mut |_, _| unreachable!());
        };
        let timeout = Duration::from_secs(5);
        let delivered = thread::scope(|threads| {
            let worker_a = threads.spawn(|| consume(source, paused_field.clone()));
            entered.recv_timeout(timeout).expect("first worker paused");
            let worker_b = threads.spawn(|| {
                consume(source, ready_field.clone());
                consume(sink, ready_field.clone());
            });
            let first = tiles.recv_timeout(timeout);
            worker_b.join().unwrap();
            let released = chain.obsolete_guard();
            resume.send(()).unwrap();
            worker_a.join().unwrap();
            let first =
                first.expect("the ready morsel reached the sink while its sibling was paused");
            assert_eq!(released, ready_field);
            assert_eq!(first.to_guard(), ready_field);
            consume(sink, paused_field.clone());
            let second = tiles.recv_timeout(timeout).unwrap();
            assert_eq!(second.to_guard(), paused_field);
            (first, second)
        });
        assert_eq!(dispatcher.outstanding(sink), 0);
        assert!(tiles.try_recv().is_err());
        let remaining = in_a_run(|| chain.get(tiling.universal_guard()));
        // Check physical reclamation in the original memo too. The other day and
        // customer have the same item key and must retain their cells.
        let mut expected = row.clone();
        expected.remove_guarded(paused_field.union(&ready_field));
        expected.compact();
        let cached = in_a_run(|| original.get(tiling.universal_guard()));
        assert_eq!(cached, expected);
        (delivered.0, delivered.1, remaining)
    }

    #[test]
    fn a_terminal_memo_delta_waits_for_the_delayed_prefix() {
        use super::*;
        use crate::interpreter::tile_operators::{
            MemoProducer,
            growing::{Input, growing_source, ints},
            test_helpers::{indices_between, push_to},
        };
        let source = growing_source([0, 2, 4]);
        let mut memo = MemoProducer::over(Box::new(Input::over(&source)), &ints());
        push_to(&mut memo, &[1]);
        let d = Dispatcher::new(vec![vec![], vec![0]], 32).with_source(&memo);
        d.states[0]
            .queue_state()
            .progress
            .plan_readers(0, &d.infos[0].outputs);
        let reader = PipelineId(1);
        let prefix = indices_between(0, 0).union(&indices_between(2, 2));
        let all = ints().universal_guard();
        d.admit(PipelineId(0), &prefix);
        let held = d.claim_morsel(PipelineId(0)).unwrap();
        let mut delayed = memo.consume(InputId::ONLY, held.guard.clone());
        source.write().unwrap().closed = true;
        thread::scope(|threads| {
            let (d, memo) = (&d, &memo);
            for part in [
                indices_between(1, 1),
                indices_between(3, 3),
                indices_between(4, 4),
                guard_minus(&all, &indices_between(0, 4)),
            ] {
                d.admit(PipelineId(0), &part);
                let claim = d
                    .claim_morsel(PipelineId(0))
                    .expect("the suffix is disjoint from the delayed prefix");
                threads.spawn(move || {
                    let mut pushes = memo.consume(InputId::ONLY, part);
                    d.partition(PipelineId(0), memo, &mut pushes);
                    d.deliver(claim, pushes);
                });
            }
        });
        let mut seen = ints().empty_guard();
        while let Some(m) = d.claim_morsel(reader) {
            assert!(
                seen.intersect(&m.guard).is_empty(),
                "each suffix key lands once"
            );
            seen = seen.union(&m.guard);
            d.acknowledge(m);
        }
        assert_eq!(seen, guard_minus(&all, &prefix));
        assert!(
            !d.states[1].queue.is_closed(),
            "the prefix is still in flight"
        );
        d.partition(PipelineId(0), &memo, &mut delayed);
        d.deliver(held, delayed);
        let m = d.claim_morsel(reader).unwrap();
        assert_eq!(m.guard, prefix);
        d.acknowledge(m);
        assert!(
            d.ready_to_finish(1),
            "the last landing closes the memo feed"
        );
    }

    #[test]
    fn flat_memo_publishes_partial_answers_and_later_absences_once() {
        use super::*;
        use crate::interpreter::tile_operators::{
            MemoProducer,
            growing::{Input, growing_source, ints},
            test_helpers::{indices_between, push_to},
        };

        let source = growing_source([0, 2, 4]);
        let mut memo = MemoProducer::over(Box::new(Input::over(&source)), &ints());
        push_to(&mut memo, &[1]);
        let dispatcher = Dispatcher::new(vec![vec![], vec![0]], 2).with_source(&memo);
        let requested = indices_between(0, 5);
        let consume = |guard| {
            let mut pushes = memo.consume(InputId::ONLY, guard);
            dispatcher.partition(PipelineId(0), &memo, &mut pushes);
            dispatcher.land(PipelineId(0), pushes);
            let mut received = Vec::new();
            while let Next::Morsel(morsel) = dispatcher.try_claim(Some(PipelineId(1))) {
                received.push(morsel.guard.clone());
                dispatcher.acknowledge(morsel);
            }
            received
        };
        let point = |k| indices_between(k, k);
        assert_eq!(
            consume(requested.clone()),
            vec![point(0).union(&point(2)), point(4)]
        );
        assert!(consume(requested.clone()).is_empty());
        source.write().unwrap().closed = true;
        assert_eq!(
            consume(requested.clone()),
            vec![point(1).union(&point(3)), point(5)],
            "the same position target partitions absent keys exactly once"
        );
        assert!(consume(requested.clone()).is_empty());
        // Completing the remaining positions closes the whole finite collection.
        let rest = guard_minus(&ints().universal_guard(), &requested);
        assert_eq!(consume(indices_between(6, 11)), vec![rest]);
    }

    #[test]
    fn incremental_memo_cuts_count_positions_across_runs_without_held_keys() {
        use super::*;
        use crate::interpreter::tile_operators::{
            MemoProducer,
            growing::{Input, growing_source, ints},
            test_helpers::indices_between,
        };
        let source = growing_source([]);
        let memo = MemoProducer::over(Box::new(Input::over(&source)), &ints());
        let points = indices_between(0, 0).union(&indices_between(10, 10));
        assert_eq!(
            memo.change_morsels(0, &points, 2),
            vec![points.clone()],
            "holes between disjoint runs do not consume the target"
        );
        assert_eq!(
            memo.change_morsels(0, &points, 1),
            vec![indices_between(0, 0), indices_between(10, 10)],
            "a cut counts completed positions even without cached rows"
        );
        let run = indices_between(0, 11);
        let pieces = memo.change_morsels(0, &run, 1);
        assert_eq!(
            pieces,
            (0..12).map(|i| indices_between(i, i)).collect::<Vec<_>>(),
            "a one-row morsel names one position throughout the run"
        );
        assert_eq!(
            partition_gap(&run, &pieces),
            None,
            "all positions are covered exactly once"
        );
    }

    #[test]
    fn the_dispatcher_cuts_a_returned_terminal_memo_region_after_release() {
        use super::*;
        use crate::interpreter::tile_operators::{
            MemoProducer,
            growing::{Input, growing_source, ints},
            test_helpers::{indices_between, push_to},
        };
        let source = growing_source([0, 2, 4, 6]);
        source.write().unwrap().closed = true;
        let mut memo = MemoProducer::over(Box::new(Input::over(&source)), &ints());
        push_to(&mut memo, &[1]);
        let d = Dispatcher::new(vec![vec![], vec![0]], 1).with_source(&memo);
        let all = ints().universal_guard();
        let mut change = memo.consume(InputId::ONLY, all.clone());
        assert_eq!(
            change.pending.len(),
            1,
            "consume returns the entire completed region"
        );
        assert!(change.pending[0].terminal, "the input is closed");
        in_a_run(|| memo.release(indices_between(0, 1).into()));
        let mut opening = Deltas::default();
        memo.push_output(&mut opening);
        d.partition_snapshot(PipelineId(0), &memo, &mut opening);
        assert_eq!(
            opening.pending.len(),
            3,
            "an opening distributes the three retained keys"
        );
        d.partition(PipelineId(0), &memo, &mut change);
        assert_eq!(
            change.pending.len(),
            1,
            "a universal change stays whole after release"
        );
        assert!(change.pending[0].terminal, "the change closes the output");
        assert_eq!(
            change.pending[0].guard, all,
            "a change covers gaps and released positions"
        );
        let change = opening;
        assert_eq!(
            change.pending.len(),
            3,
            "the remaining three keys determine the cuts"
        );
        let mut seen = ints().empty_guard();
        for (i, piece) in change.pending.iter().enumerate() {
            assert_eq!(
                piece.terminal,
                i == 2,
                "only the last piece carries terminality"
            );
            assert!(
                seen.intersect(&piece.guard).is_empty(),
                "each position lands once"
            );
            seen = seen.union(&piece.guard);
        }
        assert_eq!(seen, all, "cuts still cover released keys and absent gaps");
    }

    /// The first handler holds its schedule and its store until a distinct worker enters the
    /// second one and advances it another round without waiting for the first.
    #[test]
    fn independent_transaction_stores_consume_concurrently() {
        use super::super::{
            Dispatcher, Ended, PipelineId, RunObserver, StoreConsumeProbe, Targets,
        };
        use std::ops::ControlFlow;
        use std::sync::{Arc, Condvar, Mutex};
        use std::time::Duration;

        struct ObserveStoreConsumes(StoreConsumeProbe);

        impl RunObserver for ObserveStoreConsumes {
            fn configure_dispatcher(&mut self, dispatcher: &mut Dispatcher) {
                dispatcher.set_store_consume_probe(self.0.clone());
            }

            fn drained(&mut self, _: bool) -> ControlFlow<()> {
                ControlFlow::Continue(())
            }
        }

        let source = indoc::indoc! {r#"
                out = test_sink()
                a: Cell(Int) := 0
                b: Cell(Int) := 0
                for x in [1, 2, 3]:
                    with begin():
                        a := a + x
                for y in [4, 5]:
                    with begin():
                        b := b + y
                out << await_final(a) + await_final(b)
            "#};
        let entered = Arc::new((Mutex::new(Vec::new()), Condvar::new()));
        let observed = entered.clone();
        let probe = Arc::new(move |pipeline: PipelineId| {
            let (entries, changed) = &*observed;
            let mut entries = entries.lock().unwrap();
            if entries.len() == 3 {
                return;
            }
            entries.push((pipeline.0, std::thread::current().id()));
            changed.notify_all();
            if entries.len() > 1 {
                return;
            }
            let (entries, _) = changed
                .wait_timeout_while(entries, Duration::from_secs(5), |e| e.len() < 3)
                .unwrap();
            assert_eq!(
                entries.len(),
                3,
                "an independent store must consume twice before this handler exits"
            );
        });
        let mut context = GlobalContext::default();
        let sink = context.register_test_sink("out");
        let program = compile_program(&mut context, &LoadedProgram::test(source)).unwrap();
        let mut targets = Targets::default();
        targets.add_sinks(&program);
        let run = targets
            .run_with_workers(8, 2, &mut ObserveStoreConsumes(probe))
            .unwrap();
        assert!(matches!(run, Ended::Done));
        let written = sink.value().unwrap();
        let [binding] = written.as_function().as_slice() else {
            panic!("expected one result, got {written:?}");
        };
        assert_eq!(binding.output, crate::interpreter::Value::int(15));
        let entries = entered.0.lock().unwrap();
        assert_eq!(entries.len(), 3);
        assert_eq!(entries[1].0, entries[2].0);
        assert_ne!(entries[0].0, entries[1].0);
        assert_ne!(entries[0].1, entries[1].1);
    }

    #[test]
    fn compiled_programs_use_shared_native_breakers_at_each_dop() {
        let values = (0..512)
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(",");
        for tail in [
            "[y + 1 for y in ys]",
            "max(ys)",
            "sum(ys)",
            "max([max(g) for g in groupby(ys, \\x -> x - (x // 8) * 8)])",
        ] {
            let source = format!("xs = [{values}]\nys = [x * 2 for x in xs]\n{tail}");
            let (inline, pipelines) = evaluate(&source, 1);
            assert!(
                pipelines.iter().all(|p| p.worker_claims == 0),
                "one worker consumes on the coordinator: {tail}"
            );
            let expected = inline.map(crate::interpreter::sort_function_by_domain);
            for dop in [2, 4] {
                let (main, pipelines) = evaluate(&source, dop);
                assert_eq!(
                    main.map(crate::interpreter::sort_function_by_domain),
                    expected,
                    "DOP {dop}: {tail}"
                );
                assert!(
                    pipelines.iter().any(|p| p.worker_claims > 0),
                    "no native worker: {tail}"
                );
            }
        }
    }
    #[test]
    fn native_pipelines_publish_before_dependencies_close() {
        use super::super::{Dispatcher, Ended, RunObserver, Targets};
        use std::ops::ControlFlow;
        use std::sync::{Arc, RwLock};

        // Hold one upstream claim until another worker takes a downstream claim.
        // Otherwise one worker can drain the entire graph before its peers start.
        struct HoldFirst;
        impl RunObserver for HoldFirst {
            fn configure_dispatcher(&mut self, dispatcher: &mut Dispatcher) {
                let (send, receive) = mpsc::channel();
                let first = Mutex::new(Some(receive));
                dispatcher.worker_claim_probe = Some(Arc::new(move |incremental| {
                    if incremental {
                        let _ = send.send(());
                    } else {
                        let wait = first.lock().unwrap().take();
                        if let Some(wait) = wait {
                            wait.recv_timeout(Duration::from_secs(15))
                                .expect("a reader claims work before its dependency closes");
                        }
                    }
                }));
            }

            fn drained(&mut self, _: bool) -> ControlFlow<()> {
                ControlFlow::Continue(())
            }
        }

        let values = (0..512)
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(",");
        let source = formatdoc! {"
            xs = [{values}]
            ys = [x * 2 for x in xs]
            [y + 1 for y in ys]
        "};
        let mut context = GlobalContext::default();
        let mut program = compile_program(&mut context, &LoadedProgram::test(&source)).unwrap();
        let producer = program.main_mut().unwrap().producer.take().unwrap();
        let mut targets = Targets::default();
        targets.add_main(
            &program,
            Arc::new(RwLock::new(Some(producer))),
            Arc::new(crate::interpreter::TestSink::default()),
        );
        let mut observer = Recording::new(HoldFirst);
        let Ended::Done = targets.run_with_workers(8, 4, &mut observer).unwrap() else {
            panic!("a finite pipeline runs to completion")
        };
        let planned = observer.pipelines;
        assert!(planned.iter().any(|p| p.workers_used > 1), "{:#?}", planned);
        assert!(
            planned.iter().any(|p| p.incremental_claims > 0),
            "{:#?}",
            planned
        );
    }
    /// A `:=` loop over a collection the workers build answers at more than one worker what it
    /// answers at one: its source can run on the workers between rounds.
    #[test]
    fn a_loop_answers_at_each_dop_what_it_answers_at_one() {
        let values = (0..512)
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(",");
        let source = formatdoc! {"
            xs = [{values}]
            ys = [x * 2 for x in xs]
            total := 0
            for y in ys:
                total += y
            total
        "};
        let (expected, _) = evaluate(&source, 1);
        for dop in [2, 4] {
            let (main, pipelines) = evaluate(&source, dop);
            assert_eq!(main, expected, "DOP {dop}");
            assert!(
                pipelines.iter().any(|p| p.worker_claims > 0),
                "DOP {dop}: the source of the loop runs on the workers"
            );
        }
    }

    /// A `:=` loop whose body holds breakers the workers run, a materialized comprehension and a
    /// `max` over it, produces the same value with one or several workers.
    #[test]
    fn a_loop_body_on_the_workers_answers_what_it_answers_at_one() {
        let values = (0..256)
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(",");
        let source = formatdoc! {"
            xs = [{values}]
            total := 0
            for x in xs:
                total += max([x * k for k in [1, 2, 3]])
            total
        "};
        let (expected, _) = evaluate(&source, 1);
        for dop in [2, 4] {
            for _ in 0..4 {
                let (main, pipelines) = evaluate(&source, dop);
                assert_eq!(main, expected, "DOP {dop}");
                // The store consumes a body decision for each of the 256 positions.
                let body: usize = pipelines
                    .iter()
                    .filter(|planned| planned.name.starts_with("InductionStore"))
                    .map(|planned| planned.worker_claims)
                    .sum();
                assert!(
                    body >= 256,
                    "DOP {dop}: the body runs on the workers: {:?}",
                    pipelines
                );
            }
        }
    }

    #[test]
    fn a_worker_seed_opens_a_transaction_after_its_input_loop_finishes() {
        use crate::interpreter::{ColumnValue, tiling::Tile};
        let source = indoc::indoc! {"
            initial := 0
            for x in [1, 2, 3, 4]:
                initial += x
            total: Cell(Int) := initial
            for r in [1, 2]:
                with begin():
                    total := total - r
            await_final(total)
        "};
        for dop in [1, 2, 4] {
            let (main, pipelines) = evaluate(source, dop);
            assert_eq!(main, Some(Tile::Scalar(ColumnValue::ints(vec![7]))));
            let seed = pipelines
                .iter()
                .find(|p| p.name.starts_with("Commit"))
                .expect("the transaction seed has its own pipeline");
            assert_eq!(seed.worker_claims > 0, dop > 1);
        }
    }

    /// A transaction writer whose body holds breakers the workers run answers at more than one
    /// worker what it answers at one.
    #[test]
    fn a_transaction_body_on_the_workers_answers_what_it_answers_at_one() {
        let values = (0..128)
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(",");
        let source = formatdoc! {"
            xs = [{values}]
            t: Cell(Int) := 0
            for x in xs:
                with begin():
                    t := t + max([x * k for k in [1, 2, 3]])
            await_final(t)
        "};
        let (expected, _) = evaluate(&source, 1);
        for dop in [2, 4] {
            for _ in 0..4 {
                let (main, pipelines) = evaluate(&source, dop);
                assert_eq!(main, expected, "DOP {dop}");
                // Each of the 128 attempts gives the body's breaker a morsel, counted under the
                // writer's pipeline.
                let body: usize = pipelines
                    .iter()
                    .filter(|planned| planned.name.starts_with("Commit"))
                    .map(|planned| planned.worker_claims)
                    .sum();
                assert!(
                    body >= 128,
                    "DOP {dop}: the body runs on the workers: {:?}",
                    pipelines
                );
            }
        }
    }

    /// A panic in a claim a worker consumes ends the run with that panic on the calling thread,
    /// and the pool it unwinds through joins its workers: a later run on the thread completes.
    #[test]
    fn a_worker_panic_ends_the_run_with_that_panic() {
        let values = (0..512)
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(",");
        let failed = std::panic::catch_unwind(|| {
            evaluate(
                &formatdoc! {"
                    xs = [{values}]
                    ys = [x // (x - x) for x in xs]
                    [y + 1 for y in ys]
                "},
                4,
            )
        })
        .expect_err("a division by zero in a worker's claim fails the run");
        assert_eq!(
            failed.downcast_ref::<&str>().copied(),
            Some("attempt to divide by zero")
        );
        let (_, pipelines) = evaluate(
            &formatdoc! {"
                xs = [{values}]
                ys = [x * 2 for x in xs]
                max(ys)
            "},
            4,
        );
        assert!(pipelines.iter().any(|p| p.worker_claims > 0));
    }
}
