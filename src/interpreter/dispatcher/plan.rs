//! The planner that runs a compiled program through the dispatcher: it reads the pipelines off
//! the program's producer chains, plans each edge between two of them, and drives the run on
//! the calling thread. See `src/interpreter/design-dispatcher.md`, "Running a compiled program".

use std::ops::ControlFlow;
use std::sync::Arc;
use std::sync::{PoisonError, RwLock};

use smol_str::SmolStr;

use super::workers::{WorkerBreaker, WorkerPipeline, WorkerPool, WorkerTarget};
use super::*;
use crate::ccl::context::CompiledProgram;
use crate::interpreter::CurryLevel;
use crate::interpreter::sinks::ProducerSlot;
use crate::interpreter::tile_operators::StoreCell;
use crate::interpreter::tile_operators::{ExternalSource, SinkOutput, Source};
use crate::interpreter::tiling::Tile;
use crate::interpreter::{BaseType, DataSink, Extent};

/// Run `program`'s pipelines through a dispatcher of `morsel_rows` on the calling thread.
/// The breakers are the producers in the chains under its sinks' producers and its `main` output's that are pipeline
/// breakers (`TileProducer::as_breaking`), each store a reader slot reaches, and each sink's
/// own and the `main` output's ([`SinkBreaker`]), whose pipeline no pipeline reads. A breaker's
/// pipeline reads the pipelines of the nearest breakers beneath it, and the consumer at the
/// breaker's input is placed in the pipeline: the [`Entry`] there for a breaker in a chain, the
/// sink's consumer for a sink, and the entry before the driver's consumer for the `main` output
/// (`CompiledOutput::main_entry`). A pipeline pulls only its breaker's input, and a sink's pipeline
/// pulls the sink's producer, so a sink receives its producer's answer one morsel at a time, and
/// the `main` output its answers merged at its finish ([`run_program_into`]). A sink is done once
/// its producer is released whole; the run ends with one pull of each sink, which signals
/// `CompiledProgram::done` once every sink is. It answers what it planned for each pipeline, in
/// pipeline order, and what the `main` output answered, merged ([`Run::main`]).
///
/// A driver, its store and its body share one graph. The store is registered before its
/// inputs so a feedback subscription refers to the same pipeline. Each transaction writer submits its proposals through its own pipeline.
///
///
/// [`SinkBreaker`]: crate::interpreter::tile_operators::SinkBreaker
///
/// After placement each leaf announces its decided region through its consumer. The first
/// poll also delivers retained output and inherited completion. Each pipeline queues the
/// unreleased rows its subscriptions name and closes its arrivals once its leaves finish.
///
/// # Errors
///
/// Where planning encounters an unsupported program shape, before execution and with no entry or
/// sink left placed: subscriptions whose arrivals cannot be routed to
/// a supported input projection; incompatible direct shared reads; a breaker with no consuming
/// mode; or a store refused by [`Planner::store_pipeline`]. Planning also refuses a second
/// sender to a batching sink. A send or flush can fail after delivery has begun. In either
/// case the run clears its placements.
///
/// # Panics
///
/// As [`run_program_into`].
pub fn run_program(program: &mut CompiledProgram, morsel_rows: usize) -> Result<Run, Refused> {
    run_program_polling(program, morsel_rows, &mut sleep_when_idle)
}

/// The number of workers a run that names none uses: `CAMBRA_LOCAL_DOP`, or one where it is unset
/// (`src/interpreter/design-dispatcher.md`, "Shared native pipeline execution").
///
/// # Panics
///
/// Where `CAMBRA_LOCAL_DOP` is set to anything but a positive count.
pub(crate) fn default_workers() -> usize {
    std::env::var("CAMBRA_LOCAL_DOP").map_or(1, |value| {
        value
            .parse()
            .ok()
            .filter(|workers| *workers > 0)
            .unwrap_or_else(|| panic!("CAMBRA_LOCAL_DOP is a positive count of workers: {value}"))
    })
}

/// [`run_program`] with `workers` workers instead of [`default_workers`].
///
/// # Errors
///
/// As [`run_program`].
///
/// # Panics
///
/// Where `workers` is zero, and as [`run_program`].
pub fn run_program_with_workers(
    program: &mut CompiledProgram,
    morsel_rows: usize,
    workers: usize,
) -> Result<Run, Refused> {
    assert!(workers > 0, "a run has at least one worker");
    collect_run(program, morsel_rows, workers, &mut sleep_when_idle)
}

/// [`run_program`] with `on_idle` called each time nothing is claimable and a live source has
/// yielded no new region since the last poll, before the next poll: [`run_program`] sleeps, and
/// a test feeds the source there. `on_idle` runs inside the run, so it notifies no consumer
/// (`dispatcher::in_a_run`).
///
/// # Errors
///
/// As [`run_program`].
///
/// # Panics
///
/// As [`run_program`].
pub fn run_program_polling(
    program: &mut CompiledProgram,
    morsel_rows: usize,
    on_idle: &mut dyn FnMut(),
) -> Result<Run, Refused> {
    collect_run(program, morsel_rows, default_workers(), on_idle)
}

/// [`run_program_polling`] with `workers` workers instead of [`default_workers`].
#[cfg(test)]
pub(crate) fn run_program_polling_with_workers(
    program: &mut CompiledProgram,
    morsel_rows: usize,
    workers: usize,
    on_idle: &mut dyn FnMut(),
) -> Result<Run, Refused> {
    collect_run(program, morsel_rows, workers, on_idle)
}

/// [`run_program_polling`] with `workers` workers.
fn collect_run(
    program: &mut CompiledProgram,
    morsel_rows: usize,
    workers: usize,
    on_idle: &mut dyn FnMut(),
) -> Result<Run, Refused> {
    let collected = Arc::new(Collected::default());
    let planned = run_into(program, morsel_rows, workers, collected.clone(), on_idle)?;
    Ok(Run {
        planned,
        main: collected.take(),
    })
}

/// [`run_program_polling`] sending `main` the answers of the `main` output (`SinkBreaker::main`):
/// with no live source, one answer at the output pipeline's finish, its morsels' answers merged
/// with what the producer states complete; over a live
/// source, each morsel's answer as it is consumed, and at the finish the answer that states the
/// output complete. The answers add up to a terminal one. The driver of a program that reads a live
/// source prints each delivery's part of the `main` output as it arrives. It answers what it
/// planned for each pipeline, in pipeline order.
///
/// # Errors
///
/// As [`run_program`].
///
/// # Panics
///
/// Where [`run`] panics. In a debug build, where a run that returns has not released the `main`
/// output's producer whole, where the pull at the output's finish answers a key or a value no
/// morsel consumed, and where the answers do not add up to a terminal one.
pub fn run_program_into(
    program: &mut CompiledProgram,
    morsel_rows: usize,
    main: Arc<dyn DataSink>,
    on_idle: &mut dyn FnMut(),
) -> Result<Vec<Planned>, Refused> {
    run_into(program, morsel_rows, default_workers(), main, on_idle)
}

/// [`run_program_into`] with `workers` workers.
fn run_into(
    program: &mut CompiledProgram,
    morsel_rows: usize,
    workers: usize,
    main: Arc<dyn DataSink>,
    on_idle: &mut dyn FnMut(),
) -> Result<Vec<Planned>, Refused> {
    run_outputs(program, main, |targets| {
        run_targets(targets, morsel_rows, workers, &mut Idle(on_idle))
    })
}

/// [`run_program_into`] as a durable run over `committer`, whose storage holds the checkpoints of
/// the program whose text digests to `text`. The run restores the graph from the storage's records,
/// goes on from there, and writes each breaker's record as its operations end
/// (`crate::interpreter::durability`). The commit thread passes on what each commit makes durable.
///
/// # Errors
///
/// Where the committer refuses the run (another program) or a write during it, and where
/// the run itself is refused.
pub(crate) fn run_program_durably(
    program: &mut CompiledProgram,
    morsel_rows: usize,
    main: Arc<dyn DataSink>,
    committer: Arc<crate::interpreter::durability::CheckpointCommitter>,
    text: u64,
    on_idle: &mut dyn FnMut(),
) -> Result<Vec<Planned>, Refused> {
    let planned = run_outputs(program, main, |targets| {
        let roots: Vec<_> = targets.iter().map(|(slot, ..)| slot.clone()).collect();
        let durable_run =
            crate::interpreter::durability::DurableRun::start(committer.clone(), text, &roots)
                .map_err(|refused| {
                    Refused(format!("the checkpoint storage refuses the run: {refused}"))
                })?;
        let mut observer = Durable {
            durable_run,
            on_idle,
        };
        run_targets(targets, morsel_rows, default_workers(), &mut observer)
    })?;
    // The run's last records, the sink's among them, are written as it ends. The process may exit
    // once this returns, so it waits for the commit thread to make them durable.
    committer
        .wait_until_committed()
        .map_err(|failed| Refused(format!("the durable run's last records failed: {failed}")))?;
    Ok(planned)
}

/// The checkpoint committer can release a waiting pipeline or report a storage error at a
/// drained boundary. The last write of a completed run is checked by `run_program_durably`.
struct Durable<'a> {
    durable_run: crate::interpreter::durability::DurableRun,
    on_idle: &'a mut dyn FnMut(),
}

impl RunObserver for Durable<'_> {
    fn drained(&mut self, changed: bool) -> ControlFlow<()> {
        if !changed {
            (self.on_idle)();
        }
        ControlFlow::Continue(())
    }

    fn failure(&self) -> Option<String> {
        self.durable_run
            .failure()
            .map(|why| format!("the durable run stopped: {why}"))
    }

    fn settling(&mut self) -> bool {
        self.durable_run.settling()
    }
}

/// Give the compiled outputs to a run that drives them to completion. The main producer returns
/// to the program when the run ends or unwinds.
fn run_outputs(
    program: &mut CompiledProgram,
    main: Arc<dyn DataSink>,
    run: impl FnOnce(&[RunTarget]) -> Result<Ended, Refused>,
) -> Result<Vec<Planned>, Refused> {
    // A `main` output's producer is the driver's to pull; the run takes it into a slot, as a
    // sink's sits in one, and hands it back after. A program has at most one.
    let mut taken = None;
    let mut targets: Vec<RunTarget> = Vec::new();
    for (at, output) in program.outputs.iter_mut().enumerate() {
        if let Some(consumer) = &output.sink_consumer {
            targets.push((
                consumer.producer_slot().clone(),
                consumer.sink(),
                TargetEntry::Sink(consumer.clone()),
            ));
        } else if let Some(producer) = output.producer.take() {
            assert!(taken.is_none(), "a program has at most one `main` output");
            let placement = output
                .main_entry
                .clone()
                .expect("a `main` output keeps the placement of the entry before its consumer");
            let slot: ProducerSlot = Arc::new(RwLock::new(Some(producer)));
            taken = Some((at, slot.clone()));
            targets.push((
                slot,
                SinkOutput::new(main.clone()),
                TargetEntry::Main(placement),
            ));
        }
    }
    let returned = MainGivenBackOnUnwind {
        outputs: &mut program.outputs,
        taken: taken.clone(),
    };
    let result = run(&targets);
    drop(returned);
    if let Some((at, slot)) = &taken {
        let producer = slot.write().unwrap_or_else(PoisonError::into_inner).take();
        debug_assert!(
            !matches!(result, Ok(Ended::Done(_)))
                || producer
                    .as_ref()
                    .is_some_and(|producer| producer.obsolete_guard().is_universal()),
            "a run that returns has released the `main` output's producer whole, so the driver \
             pulls nothing more of it"
        );
        program.outputs[*at].producer = producer;
    }
    let Ended::Done(planned) = result? else {
        unreachable!("a run to completion uses an observer that continues at every boundary")
    };
    Ok(planned)
}

/// The `main` producer [`run_program_into`] takes out of its output into the slot the run reads it
/// through, which it puts back into the output when the run unwinds, so a panic in the run loses
/// no `main`. A run that returns puts it back itself, after checking what the run left in it.
struct MainGivenBackOnUnwind<'p> {
    outputs: &'p mut [crate::ccl::context::CompiledOutput],
    taken: Option<(usize, ProducerSlot)>,
}

impl Drop for MainGivenBackOnUnwind<'_> {
    fn drop(&mut self) {
        if !thread::panicking() {
            return;
        }
        if let Some((at, slot)) = &self.taken {
            // The run's frames have dropped before this one, so nothing borrows the slot; a borrow
            // that still did would make a second panic here, which aborts.
            if let Ok(mut slot) = slot.try_write() {
                self.outputs[*at].producer = slot.take();
            }
        }
    }
}

/// Reconcile terminal output after every pipeline finishes and signal each sink's completion.
/// Producers answer from completed breakers and are released whole. Answers the first sink's
/// failure, where one fails ([`SinkConsumer::complete`]).
fn complete_sinks(targets: &[RunTarget]) -> Result<(), Refused> {
    for (_, _, entry) in targets {
        if let TargetEntry::Sink(consumer) = entry {
            consumer
                .complete()
                .map_err(|failed| Refused(failed.to_string()))?;
        }
    }
    Ok(())
}

/// What a run's driver is told at a run's boundaries, on the run's thread, inside the run
/// (`dispatcher::in_a_run`): a pass of a run over live sources polls them, then runs until nothing
/// is claimable. A run with no live source is told of each step and never drains
/// (`Execution::drive`).
pub trait RunObserver {
    /// A test configures its dispatcher before the first claim, including in finite runs.
    #[cfg(test)]
    fn configure_dispatcher(&mut self, _dispatcher: &mut Dispatcher) {}

    /// The pass has polled its live sources and notified no pipeline yet.
    fn polled(&mut self) {}
    /// No morsel or finish is claimed and incomplete, and none is claimable. `changed` says
    /// whether the pass notified a pipeline or closed one. `Break` ends the run here.
    fn drained(&mut self, changed: bool) -> ControlFlow<()>;
    /// The coordinator has released the operator after running a morsel or finish. Workers may
    /// still hold operators. A crash test can interrupt the run here.
    fn stepped(&mut self) {}
    /// A failure outside a claimed morsel that ends the run at a drained boundary.
    fn failure(&self) -> Option<String> {
        None
    }
    /// Whether the run, quiescent with no work the dispatcher hands out, may still be given some:
    /// a durable run's commit thread can pass a release on that wakes a pipeline
    /// (`DurableRun::settling`). The run then waits instead of reporting a pipeline that may
    /// finish.
    fn settling(&mut self) -> bool {
        false
    }
}

/// [`run_program_into`]'s observer: it calls `on_idle` after a pass that changed nothing and
/// never ends a run.
struct Idle<'a>(&'a mut dyn FnMut());

impl RunObserver for Idle<'_> {
    fn drained(&mut self, changed: bool) -> ControlFlow<()> {
        if !changed {
            (self.0)();
        }
        ControlFlow::Continue(())
    }
}

/// How a run ended, with what it planned for each pipeline.
pub enum Ended {
    /// Every live source yields everything and every pipeline has finished. The run has taken its
    /// last pull of each sink.
    Done(Vec<Planned>),
    /// The observer broke at a drained boundary. The run left nothing placed and pulled no sink. A
    /// sink that batches its writes made every send durable. Outside a durable run the run released
    /// what the sends state, and in a durable run each root's record holds it
    /// (`SinkBreaker::settle_at_pause`).
    Paused(Vec<Planned>),
}

/// The roots of a run over one compiled program's outputs, which `program` keeps.
#[derive(Default)]
pub struct Targets(Vec<RunTarget>);

impl Targets {
    /// Every sink output of `program`.
    pub fn add_sinks(&mut self, program: &CompiledProgram) {
        for output in &program.outputs {
            if let Some(consumer) = &output.sink_consumer {
                self.0.push((
                    consumer.producer_slot().clone(),
                    consumer.sink(),
                    TargetEntry::Sink(consumer.clone()),
                ));
            }
        }
    }

    /// `program`'s `main` output, whose producer the run pulls from `slot` and sends the answers
    /// to `sink` (`SinkBreaker::main`).
    ///
    /// # Panics
    ///
    /// Where `program` has no `main` output.
    pub fn add_main(
        &mut self,
        program: &CompiledProgram,
        slot: ProducerSlot,
        sink: Arc<dyn DataSink>,
    ) {
        self.add_main_output(program, slot, SinkOutput::new(sink));
    }

    /// A live branch keeps the output's terminal flag across the run, so it can tell
    /// whether to retry its own answer when another output fails.
    pub(crate) fn add_main_output(
        &mut self,
        program: &CompiledProgram,
        slot: ProducerSlot,
        output: SinkOutput,
    ) {
        let placement = program
            .main()
            .and_then(|output| output.main_entry.clone())
            .expect("a `main` output keeps the placement of the entry before its consumer");
        self.0.push((slot, output, TargetEntry::Main(placement)));
    }

    /// Run the pipelines under every root until `observer` breaks or every live source yields
    /// everything, and on [`Ended::Done`] take the last pull of each sink.
    ///
    /// # Errors
    ///
    /// As [`run_program`]. A refused run leaves nothing placed.
    pub fn run(
        &self,
        morsel_rows: usize,
        observer: &mut dyn RunObserver,
    ) -> Result<Ended, Refused> {
        self.run_with_workers(morsel_rows, default_workers(), observer)
    }

    /// [`run`](Self::run) with `workers` workers instead of [`default_workers`].
    ///
    /// # Errors
    ///
    /// As [`run_program`].
    pub(crate) fn run_with_workers(
        &self,
        morsel_rows: usize,
        workers: usize,
        observer: &mut dyn RunObserver,
    ) -> Result<Ended, Refused> {
        run_targets(&self.0, morsel_rows, workers, observer)
    }
}

/// [`run_program`]'s `on_idle`: a millisecond's sleep before the next poll.
fn sleep_when_idle() {
    thread::sleep(std::time::Duration::from_millis(1));
}

/// What a dispatched run planned, and what the `main` output answered.
pub struct Run {
    /// What the run planned for each pipeline, in pipeline order.
    pub planned: Vec<Planned>,
    /// The `main` output's answers, merged: terminal.
    /// `None` for a program with no `main` output.
    pub main: Option<Tile>,
}

/// A `main` output's answers, merged as a sink merges what it is sent.
#[derive(Default)]
struct Collected {
    // shared-state-ok: the I/O boundary at a `main` output, which nothing reads back into the
    // graph; `DataSink::process` takes `&self`.
    tile: Mutex<Option<Tile>>,
}

impl Collected {
    fn take(&self) -> Option<Tile> {
        self.tile
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .take()
    }
}

impl DataSink for Collected {
    fn process(&self, tile: &Tile) -> Result<(), crate::interpreter::SinkError> {
        let mut slot = self.tile.lock().unwrap_or_else(PoisonError::into_inner);
        match slot.as_mut() {
            None => *slot = Some(tile.clone()),
            Some(merged) => merged.merge(tile.clone()),
        }
        Ok(())
    }
}

/// Run the pipelines under `targets`' producers, each a root its sink breaker pulls: a sink's,
/// whose consumer is placed in the sink's pipeline, or a `main` output's, whose entry is placed in
/// the output's pipeline.
fn run_targets(
    targets: &[RunTarget],
    morsel_rows: usize,
    workers: usize,
    observer: &mut dyn RunObserver,
) -> Result<Ended, Refused> {
    let _sinks = SinksUnplacedOnUnwind(targets);
    let mut planner = Planner::default();
    let mut sink_breakers = Vec::new();
    let mut sink_pipelines = Vec::new();
    for (at, (root, sink, entry)) in targets.iter().enumerate() {
        let breaker = match entry {
            TargetEntry::Sink(_) => {
                crate::interpreter::tile_operators::SinkBreaker::new(root.clone(), sink.clone())
            }
            TargetEntry::Main(_) => {
                crate::interpreter::tile_operators::SinkBreaker::main(root.clone(), sink.clone())
            }
        };
        let breaker = breaker.map_err(|failed| {
            unplace(&planner.placements, targets);
            Refused(format!("sink {at}: {failed}"))
        })?;
        let under = {
            let root = root.read().unwrap_or_else(PoisonError::into_inner);
            let producer = root.as_ref().expect("a root holds the producer it pulls");
            planner.pipelines_under(&**producer, "sink", None)
        };
        let pipeline = planner.add(Located::Sink(at), format!("SinkBreaker#{at}"), under);
        sink_pipelines.push(pipeline);
        sink_breakers.push(Arc::new(breaker));
    }
    planner.check_direct();
    if let Some(refused) = planner.refused.take() {
        unplace(&planner.placements, targets);
        return Err(refused);
    }
    for ((_, _, entry), (pipeline, breaker)) in targets
        .iter()
        .zip(sink_pipelines.iter().zip(&sink_breakers))
    {
        let local = PipelineId(*pipeline);
        match entry {
            TargetEntry::Sink(consumer) => {
                consumer.place(local, breaker.input_tiling(InputId::ONLY))
            }
            TargetEntry::Main(placement) => placement.set(Some(local)),
        }
    }
    let mut reach = |pipeline: PipelineId, call: &mut Call<'_>| match &planner.located[pipeline.0] {
        Located::Sink(sink) => call(&*sink_breakers[*sink], InputId::ONLY),
        Located::Store { store, .. } => call(
            store
                .write()
                .as_breaking()
                .expect("a planned store is a breaker"),
            InputId::ONLY,
        ),
        Located::Chain(handle) => call(&**handle, InputId::ONLY),
    };
    let mut dispatcher = Dispatcher::new(planner.reads.clone(), morsel_rows);
    let mut planned = Vec::new();
    let mut sources: Vec<Leaf> = Vec::new();
    let mut registered = HashMap::new();
    for (id, leaves) in planner.leaves.iter_mut().enumerate() {
        let pipeline = PipelineId(id);
        if matches!(planner.located[id], Located::Store { .. }) {
            dispatcher.order(pipeline);
        }
        let held = !planner.reads[id].is_empty();
        #[cfg(test)]
        let mut external_inputs = 0;
        if held && !leaves.is_empty() {
            dispatcher.take_arrivals(pipeline);
        }
        reach(pipeline, &mut |breaker, at| {
            dispatcher.consumes_input(pipeline, breaker.input_tiling(at));
        });
        for &read in &planner.reads[id] {
            let (pusher, one) = pushing_end(&mut reach, PipelineId(read));
            let reached = !routes_to(&pusher, &one, id).is_empty();
            dispatcher.plan_route(pipeline, PipelineId(read), reached);
        }
        for (consumer, input) in leaves.drain(..) {
            // A fan-out exposes the same subscription along each of its reader paths.
            let index = *registered.entry(Arc::as_ptr(&consumer)).or_insert_with(|| {
                sources.push(Leaf {
                    consumer,
                    input,
                    notified: Projection::Nothing,
                    readers: Vec::new(),
                });
                sources.len() - 1
            });
            let leaf = &mut sources[index];
            if leaf.readers.iter().any(|(reader, _)| *reader == id) {
                continue;
            }
            #[cfg(test)]
            leaf.input.visit_sources(&mut |_| external_inputs += 1);
            let one = leaf.input.probe_region();
            let pull_only = routes_to(&leaf.consumer, std::slice::from_ref(&one), id).is_empty();
            leaf.readers.push((id, pull_only));
            if !pull_only
                && probe(&leaf.consumer, pipeline, &one, id)
                    .iter()
                    .any(|a| Projection::of(&a.guard).is_err())
            {
                unplace(&planner.placements, targets);
                return Err(Refused(format!(
                    "a source's arrivals reach {} as a region that is no projection of its keys, which no morsel names",
                    planner.names[id]
                )));
            }
        }
        planned.push(Planned {
            #[cfg(test)]
            worker_claims: 0,
            #[cfg(test)]
            opening_morsels: 0,
            #[cfg(test)]
            workers_used: 0,
            #[cfg(test)]
            incremental_claims: 0,
            name: planner.names[id].clone(),
            follows: Vec::new(),
            started: false,
            #[cfg(test)]
            external_inputs,
            held,
        });
    }
    drop(registered);
    // External inputs set the output policy for the run, including a source
    // whose first poll already decides every key.
    let external = external_sources(&sources);
    if external.iter().any(|source| {
        source
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .element_extent()
            != Extent::Base(BaseType::UInt)
    }) {
        unplace(&planner.placements, targets);
        return Err(Refused("an external source must use UInt positions".into()));
    }
    if !external.is_empty() {
        for ((_, _, entry), breaker) in targets.iter().zip(&sink_breakers) {
            if let TargetEntry::Main(_) = entry {
                breaker.send_each_morsel();
            }
        }
    }
    order_inputs_of_ordered_breakers(&mut dispatcher, &mut reach);
    let workers = worker_pool(&mut dispatcher, workers, |p| match &planner.located[p] {
        Located::Chain(handle) => worker_breaker(handle.clone()),
        Located::Sink(sink) => worker_breaker(sink_breakers[*sink].clone()),
        Located::Store { store, .. } => WorkerPipeline::Store(store.clone(), InputId::ONLY),
    });
    #[cfg(test)]
    observer.configure_dispatcher(&mut dispatcher);
    // Finish the first poll before a worker can release any of the opening snapshots.
    let changed = in_a_run(|| {
        poll_sources(
            &dispatcher,
            &mut reach,
            &mut sources,
            observer,
            Some(&mut planned),
            &planner.inherited,
        )
    });
    let done = thread::scope(|scope| {
        let threads = workers.start(scope, &dispatcher);
        // Caught so a worker's panic, which failed the run first, is the one resumed: the
        // coordinator can go on to panic over the state the worker left.
        let coordinator = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            // A panic here fails the run, so the workers stop rather than wait for the coordinator.
            let _coordinator = dispatcher.worker();
            in_a_run(|| {
                drive(
                    &dispatcher,
                    &mut reach,
                    &workers,
                    &mut sources,
                    observer,
                    changed,
                )
            })
        }));
        // A run that ends at a drained boundary has no claim in flight and none a worker can take,
        // so its workers sleep: their claims end, and they return.
        dispatcher.stop_claims();
        WorkerPool::join(threads);
        let done = coordinator.unwrap_or_else(|payload| std::panic::resume_unwind(payload));
        assert!(
            !dispatcher.has_failed() || dispatcher.failure().is_some(),
            "a failed run records the operator's error or resumes the panic that stopped it"
        );
        done
    });
    if let Some(failed) = dispatcher.failure() {
        unplace(&planner.placements, targets);
        return Err(Refused(failed));
    }
    #[cfg(test)]
    workers.hand_over_counters();
    #[cfg(test)]
    workers.report(&mut planned);
    drop(workers);
    Ok(match done {
        true => {
            // Terminal sends still use the same counters. Keep the sender claims until
            // every sink has flushed its terminal tile.
            complete_sinks(targets).inspect_err(|_| unplace(&planner.placements, targets))?;
            Ended::Done(planned)
        }
        false => {
            // The next run plans the graph afresh and places what it reaches.
            unplace(&planner.placements, targets);
            // The next run builds new sink breakers, so each flushes its sink here and releases or
            // records the sends the flush makes durable.
            for breaker in &sink_breakers {
                breaker
                    .settle_at_pause()
                    .map_err(|failed| Refused(failed.to_string()))?;
            }
            Ended::Paused(planned)
        }
    })
}

pub(super) fn worker_breaker(handle: WorkerBreaker) -> WorkerPipeline {
    let concurrent = consumes_at_once(&*handle);
    WorkerPipeline::Breaker(WorkerTarget { handle, concurrent })
}
pub(super) fn worker_pool(
    dispatcher: &mut Dispatcher,
    count: usize,
    target: impl Fn(usize) -> WorkerPipeline,
) -> WorkerPool {
    let pipelines = (0..dispatcher.infos.len())
        .map(|id| Some(target(id)))
        .collect();
    let workers = WorkerPool::new(count, pipelines);
    for pipeline in workers.serial() {
        dispatcher.order(pipeline);
    }
    workers
}

/// Consume and finish what the dispatcher hands out, on the coordinator or through the
/// `workers`, until every pipeline has finished, the run has failed, or the run is
/// quiescent. A quiet pass has no claimable work, active handlers or pending publication, and
/// its generation still matches the claim.
fn claim_until_quiescent(
    dispatcher: &Dispatcher,
    reach: &mut Reach<'_>,
    workers: &WorkerPool,
    observer: &mut dyn RunObserver,
) -> Claimed {
    let was_settling = observer.settling();
    loop {
        let (next, (mut reserved, _activity)) = workers.next(dispatcher, None, &|_| true);
        let mut claim_reach = |id: PipelineId, call: &mut Call<'_>| {
            if let Some(seed) = reserved.take() {
                seed.reach(call);
            } else {
                reach(id, call);
            }
        };
        match next {
            Next::Morsel(morsel) => {
                workers.consume_on_coordinator(dispatcher, morsel, reach, reserved);
                observer.stepped();
            }
            Next::Finish { pipeline } => {
                if workers.admits(pipeline) {
                    workers.finish(dispatcher, pipeline, &mut claim_reach);
                } else {
                    workers.finishing(pipeline, &mut claim_reach);
                    finish_with(dispatcher, &mut claim_reach, pipeline);
                }
                observer.stepped();
            }
            Next::Wait(generation) => {
                // A release after this check wakes the generation sampled by the claim.
                workers.admit_ready_inputs(dispatcher);
                if workers.drained(dispatcher, &generation) {
                    let settling = was_settling || observer.settling();
                    if let Some(reason) = observer.failure() {
                        dispatcher.fail_with(reason);
                        return Claimed::Failed;
                    }
                    return Claimed::Quiescent {
                        generation,
                        settling,
                    };
                }
                dispatcher.wait(generation);
            }
            Next::Done => break Claimed::Done,
            Next::Failed => break Claimed::Failed,
        }
    }
}

/// How [`claim_until_quiescent`] ended.
enum Claimed {
    /// Every pipeline has finished.
    Done,
    /// The run failed.
    Failed,
    /// Nothing is claimable and nothing has changed since the last claim.
    Quiescent {
        generation: Generation,
        settling: bool,
    },
}

/// The sink consumers of a run's `targets`, which it unplaces when the run unwinds, as
/// [`Planner`]'s `Drop` unplaces the entries: a run that panics leaves no consumer claiming a
/// pipeline of a dispatcher that is gone. A run that returns keeps its placements.
struct SinksUnplacedOnUnwind<'t>(&'t [RunTarget]);

impl Drop for SinksUnplacedOnUnwind<'_> {
    fn drop(&mut self) {
        if thread::panicking() {
            unplace(&[], self.0);
        }
    }
}

/// Unplace every entry `placements` holds and every sink consumer of `targets`: a refused run
/// runs nothing and leaves nothing placed. An entry left placed takes a delivery as a morsel of a
/// pipeline that no dispatcher holds instead of passing it to its inline reader
/// (`Entry::notify`).
fn unplace(placements: &[Vec<Placement>], targets: &[RunTarget]) {
    for placement in placements.iter().flatten() {
        placement.set(None);
    }
    for (_, _, entry) in targets {
        match entry {
            TargetEntry::Sink(consumer) => consumer.unplace(),
            TargetEntry::Main(placement) => placement.set(None),
        }
    }
}

/// Why planning refused the program or an operator stopped the run.
#[derive(Debug)]
pub struct Refused(String);

impl std::fmt::Display for Refused {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for Refused {}

/// Order every pipeline a breaker that requires ordered input reads, directly or through the
/// pipelines it reads ([`Breaker::requires_ordered_input`]): checked arithmetic and
/// order-sensitive control consume their input in dependency order, whatever the number of workers.
///
fn order_inputs_of_ordered_breakers(dispatcher: &mut Dispatcher, reach: &mut Reach<'_>) {
    use std::collections::HashSet;
    let mut ordered = Vec::new();
    for pipeline in 0..dispatcher.infos.len() {
        reach(PipelineId(pipeline), &mut |breaker, _| {
            if breaker.requires_ordered_input() {
                ordered.push(pipeline);
            }
        });
    }
    let mut seen = HashSet::new();
    while let Some(pipeline) = ordered.pop() {
        if seen.insert(pipeline) {
            dispatcher.order(PipelineId(pipeline));
            ordered.extend(dispatcher.infos[pipeline].reads.iter().copied());
        }
    }
}

/// A sink output's consumer, which the planner places in the sink's pipeline. The consumer keeps
/// its placement behind its own lock, so placing it takes no lock a notification waits on.
type SinkTarget = Arc<crate::interpreter::sinks::SinkConsumer>;

/// A root of the run: the slot of the producer its sink breaker pulls, the `DataSink` the breaker
/// hands each answer to, and what the planner places in the root's pipeline.
type RunTarget = (ProducerSlot, SinkOutput, TargetEntry);

/// What the planner places in a root's pipeline, so a push that climbs to the root queues there.
enum TargetEntry {
    /// A sink output's consumer.
    Sink(SinkTarget),
    /// The placement of the entry before a `main` output's consumer
    /// (`CompiledOutput::main_entry`).
    Main(Placement),
}

/// What [`run_program`] planned for one pipeline.
#[cfg_attr(test, derive(Debug, Default))]
pub struct Planned {
    /// Claims the worker pool consumed, for the pool's tests.
    #[cfg(test)]
    pub worker_claims: usize,
    /// Source morsels still owed at startup after subtracting the restored release.
    #[cfg(test)]
    pub opening_morsels: usize,
    /// Pool threads that consumed at least one claim, for the pool's tests.
    #[cfg(test)]
    pub workers_used: usize,
    /// Claims submitted before a producing dependency finished, for the pool's tests.
    #[cfg(test)]
    pub incremental_claims: usize,
    /// Its breaker's name.
    pub name: String,
    /// Pipelines whose completion this pipeline follows ([`Dispatcher::follow`]).
    pub follows: Vec<usize>,
    /// Whether a leaf delivered a region to this pipeline on the first poll.
    pub started: bool,
    /// External inputs reached directly by the pipeline's subscriptions.
    #[cfg(test)]
    pub external_inputs: usize,
    /// Whether it takes its rows from the pushes of the pipelines it reads.
    pub held: bool,
}

/// A breaker's downstream consumer and representative regions for walking its routes.
fn pushing_end(reach: &mut Reach<'_>, pipeline: PipelineId) -> (SharedConsumer, Vec<Projection>) {
    let mut end = None;
    reach(pipeline, &mut |breaker, _| {
        let producer = breaker.as_producer().unwrap_or_else(|| {
            panic!(
                "pipeline {} is read, so its breaker is a producer",
                pipeline.0
            )
        });
        end = Some((
            producer.base().downstream.clone(),
            pushes_of(producer.tiling()),
        ));
    });
    let (downstream, pushed) = end.expect("a reach calls the breaker it reaches");
    let downstream = downstream.unwrap_or_else(|| {
        panic!(
            "pipeline {} is read, so its breaker pushes to a consumer",
            pipeline.0
        )
    });
    (downstream, pushed)
}

/// The pushes a route walk of `output`, a breaker's output, stands for ([`routes_to`]), since a
/// breaker pushes regions of its keys at any level: at each collection level the path of one key
/// per level down to it, and beneath the outermost level also one key of that level under every
/// key above it, each once per arm where a level's keys are a union. The walk ends at a level whose
/// keys are functions, which no key stands for, and a tiling with no level before such a one stands
/// for one push of `Everything`. A record of values stands for a push of all of it and, per field,
/// the pushes of that field as that part of the record ([`Projection::of_field`]).
pub(super) fn pushes_of(output: &Tiling) -> Vec<Projection> {
    if let Tiling::Record(fields) = output {
        let mut pushes = vec![Projection::Everything];
        for (name, field) in fields {
            pushes.extend(
                pushes_of(field)
                    .into_iter()
                    .map(|push| Projection::of_field(name, push)),
            );
        }
        return pushes;
    }
    /// A key of each arm of `extent`, `None` where no key stands for its values.
    fn keys(extent: &Extent) -> Option<Vec<Value>> {
        Some(match extent {
            Extent::Base(base) => vec![match base {
                BaseType::Int => Value::Int(0),
                BaseType::UInt => Value::UInt(0),
                BaseType::String => Value::String(SmolStr::default()),
                BaseType::Bool => Value::Bool(false),
                BaseType::Unit => Value::Unit,
            }],
            Extent::UIntRange(_) | Extent::DataSourceDomain(_) => vec![Value::UInt(0)],
            Extent::Record(fields) => {
                let mut record = HashMap::new();
                for (name, extent) in fields {
                    record.insert(name.clone(), keys(extent)?.swap_remove(0));
                }
                vec![Value::Record(record)]
            }
            Extent::Union(arms) => {
                let mut tagged = Vec::new();
                for (tag, extent) in arms.iter() {
                    tagged.extend(keys(extent)?.into_iter().map(|inner| Value::Union {
                        tag: tag.clone(),
                        inner: Box::new(inner),
                    }));
                }
                tagged
            }
            Extent::Restricted { base, .. } => keys(base)?,
            Extent::Function { .. } => return None,
        })
        .filter(|keys| !keys.is_empty())
    }
    let mut pushes = Vec::new();
    let mut paths: Vec<Vec<Value>> = vec![Vec::new()];
    let mut at = output;
    loop {
        let (domain, beneath) = match at {
            Tiling::DataFunction { domain, codomain } => (domain, Some(codomain.as_ref())),
            Tiling::Store { domain, .. } => (domain, None),
            _ => break,
        };
        let Some(keys) = keys(domain) else { break };
        paths = paths
            .iter()
            .flat_map(|path| {
                keys.iter().map(move |key| {
                    let mut path = path.clone();
                    path.push(key.clone());
                    path
                })
            })
            .collect();
        pushes.extend(paths.iter().map(|path| Projection::of_path(path)));
        // A push of a key beneath every key above it, as a breaker pushes a row of each group.
        let level = paths[0].len() - 1;
        if level > 0 {
            pushes.extend(keys.iter().map(|key| {
                Projection::keys_at(CurryLevel::new(level), Predicate::point(key.clone()))
            }));
        }
        match beneath {
            Some(beneath) => at = beneath,
            None => break,
        }
    }
    if pushes.is_empty() {
        pushes.push(Projection::Everything);
    }
    pushes
}

/// The paths the pushes `regions` through `consumer` take to the entry of `reader`: the consumers
/// on the way pass each on as they pass a push on, into a routing landing ([`Landing::route`]).
/// `regions` are the pushes the routes stand for, a path at each level of the pusher's output
/// ([`pushes_of`]).
pub(super) fn routes_to(
    consumer: &SharedConsumer,
    regions: &[Projection],
    reader: usize,
) -> Vec<Route> {
    let mut landing = Landing::route();
    for region in regions {
        crate::interpreter::notifications::notify_shared(consumer, region, &mut landing);
    }
    landing
        .routes()
        .into_iter()
        .filter(|route| route.pipeline.0 == reader)
        .collect()
}

/// What a push of `region` through `consumer`, as `from`'s, brings to the entry of `reader`.
pub(super) fn probe(
    consumer: &SharedConsumer,
    from: PipelineId,
    region: &Projection,
    reader: usize,
) -> Vec<Arrival> {
    let mut landing = Landing::probe(from);
    crate::interpreter::notifications::notify_shared(consumer, region, &mut landing);
    landing
        .arrivals()
        .into_iter()
        .filter(|arrival| arrival.pipeline.0 == reader)
        .collect()
}

/// Where [`run_program`] finds a pipeline's breaker.
enum Located {
    /// The shared cell owning a breaker subscription.
    Chain(BreakerHandle),
    /// The breaker of the sink, or the `main` output, of this index among the run's targets
    /// ([`SinkBreaker`]).
    ///
    /// [`SinkBreaker`]: crate::interpreter::tile_operators::SinkBreaker
    Sink(usize),
    /// The store that publishes the feedback snapshot for this fan-out.
    Store { fan: usize, store: StoreCell },
}

/// Pipelines discovered beneath the outputs. Their indices are dispatcher pipeline IDs.
#[derive(Default)]
pub(super) struct Planner {
    /// Outstanding reader statements from a previous version, taken before any worker starts.
    inherited: Vec<(SharedConsumer, Projection)>,
    /// Per discovered pipeline, its dependencies in the dispatcher graph.
    reads: Vec<Vec<usize>>,
    located: Vec<Located>,
    names: Vec<String>,
    /// Each leaf subscription and the source that supplies its projections.
    leaves: Vec<Vec<(SharedConsumer, Arc<dyn Source>)>>,
    /// Per pipeline, the placement of its breaker's entry, where the breaker is in a chain.
    placements: Vec<Vec<Placement>>,
    /// The edges `(read, reader)` whose reader's breaker reads the breaker of `read` directly.
    direct: Vec<(usize, usize)>,

    /// The first refusal the walk met, after which it plans nothing more.
    refused: Option<Refused>,
}

/// A run that unwinds, in planning or execution, leaves no entry claiming a pipeline of a
/// dispatcher that is gone; a run that returns leaves its placements as `run_targets` does. See
/// `src/interpreter/design-dispatcher.md`, "Running a compiled program".
impl Drop for Planner {
    fn drop(&mut self) {
        if thread::panicking() {
            for placement in self.placements.iter().flatten() {
                placement.set(None);
            }
        }
    }
}

/// What a chain holds beneath a producer, up to the nearest breakers.
#[derive(Default)]
struct Beneath {
    /// The pipelines of the nearest breakers, each once, and whether that breaker is the producer
    /// itself rather than beneath it.
    pipelines: Vec<(usize, bool)>,
    /// The leaves above those breakers (`ProducerBase::leaf`).
    leaves: Vec<(SharedConsumer, Arc<dyn Source>)>,
    /// The constant collections above those breakers that are no function operand: producers
    /// with no input and keys of their own that keep no consumer, so no probe names their keys.
    unprobed: Vec<String>,
}

/// A leaf subscription. Only a domain backed by external sources can advance after opening.
struct Leaf {
    consumer: SharedConsumer,
    input: Arc<dyn Source>,
    notified: Projection,
    /// Reader pipeline and whether it can only pull this leaf.
    readers: Vec<(usize, bool)>,
}

impl Beneath {
    /// Add `pipelines` to the pipelines beneath, each once: a reader that reaches a pipeline
    /// along two paths, as a filter reads its input for the values and the predicate, reads it
    /// once.
    fn read_once(&mut self, pipelines: Vec<(usize, bool)>) {
        for (pipeline, direct) in pipelines {
            if !self.pipelines.iter().any(|(seen, _)| *seen == pipeline) {
                self.pipelines.push((pipeline, direct));
            }
        }
    }
}

impl Planner {
    /// Refuse the program for `why`, where nothing refused it before.
    fn refuse(&mut self, why: String) {
        self.refused.get_or_insert(Refused(why));
    }

    fn remember_inherited(
        &mut self,
        producer: &dyn crate::interpreter::tile_operators::TileProducer,
    ) {
        if let Some((reader, region)) = producer.inherited_completion() {
            if let Some((_, known)) = self
                .inherited
                .iter_mut()
                .find(|(seen, _)| Arc::ptr_eq(seen, &reader))
            {
                *known = known.union(&region);
            } else {
                self.inherited.push((reader, region));
            }
        }
    }

    /// Discover the nearest breakers. A shared breaker keeps its first pipeline ID.
    fn pipelines_under(
        &mut self,
        producer: &dyn crate::interpreter::tile_operators::TileProducer,
        role: &str,
        handle: Option<&BreakerHandle>,
    ) -> Beneath {
        if let Some(fan) = producer.recurrence_of() {
            let pipeline = self.located.iter().position(
                |located| matches!(located, Located::Store { fan: id, .. } if *id == fan),
            );
            return Beneath {
                pipelines: pipeline.into_iter().map(|p| (p, false)).collect(),
                ..Beneath::default()
            };
        }
        if self.refused.is_some() {
            return Beneath::default();
        }
        self.remember_inherited(producer);
        if let Some(read) = producer.store_read() {
            return Beneath {
                pipelines: self
                    .store_pipeline(read)
                    .into_iter()
                    .map(|at| (at, false))
                    .collect(),
                ..Beneath::default()
            };
        }
        if let Some(handle) = handle
            && let Some(pipeline) = self
                .located
                .iter()
                .position(|at| matches!(at, Located::Chain(seen) if Arc::ptr_eq(seen, handle)))
        {
            return Beneath {
                pipelines: vec![(pipeline, true)],
                ..Beneath::default()
            };
        }
        let mut below = Beneath::default();
        let mut inputs = 0;
        producer.visit_chain_inputs(&mut |role, input| {
            inputs += 1;
            let under = self.pipelines_under(input, role, producer.shared_breaker());
            below.read_once(under.pipelines);
            below.leaves.extend(under.leaves);
            below.unprobed.extend(under.unprobed);
        });
        let leaf = (inputs == 0)
            .then(|| producer.base().downstream.clone())
            .flatten();
        let placement = producer.base().placement.clone();
        // A function operand is a table its consumer looks values up in, and widens, so its keys
        // are no keys of the reader's input.
        if inputs == 0 && leaf.is_none() && role != "fn" && producer.tiling().is_data_function() {
            below.unprobed.push(producer.name());
        }
        let Some(_) = producer.as_breaking() else {
            if let Some(consumer) = leaf {
                below.leaves.push((consumer, producer.source()));
            }
            for (_, direct) in &mut below.pipelines {
                *direct = false;
            }
            return below;
        };
        let name = producer.name();
        let placement =
            placement.unwrap_or_else(|| panic!("{name} is placed in a pipeline by its entry"));
        let pipeline = self.add(
            Located::Chain(handle.expect("a subscribed breaker has a reader").clone()),
            name,
            below,
        );
        placement.set(Some(PipelineId(pipeline)));
        self.placements[pipeline] = vec![placement];
        Beneath {
            pipelines: vec![(pipeline, true)],
            ..Beneath::default()
        }
    }

    /// Register the store before following its feedback edges back to its readers.
    pub(super) fn store_pipeline(
        &mut self,
        read: crate::interpreter::tile_operators::StoreRead,
    ) -> Vec<usize> {
        let planned: Vec<usize> = (0..self.located.len())
            .filter(|&pipeline| {
                matches!(
                    &self.located[pipeline],
                    Located::Store { fan, .. } if *fan == read.fan
                )
            })
            .collect();
        if !planned.is_empty() {
            return planned;
        }
        if read.store.read().as_transaction_store().is_some()
            && !matches!(read.store.read().tiling(), Tiling::Store { .. })
        {
            self.refuse(format!(
                "a nested transaction store has a separate frontier per enclosing row: {}",
                read.store.read().tiling()
            ));
            return Vec::new();
        }
        let store = read.store.write();
        let id = self.add(
            Located::Store {
                fan: read.fan,
                store: read.store.clone(),
            },
            store.name(),
            Beneath::default(),
        );
        let mut below = Beneath::default();
        store.visit_chain_inputs(&mut |role, input| {
            let found = self.pipelines_under(input, role, None);
            below.read_once(found.pipelines);
            below.leaves.extend(found.leaves);
        });
        for &(dep, direct) in &below.pipelines {
            if direct {
                self.direct.push((dep, id));
            }
        }
        self.reads[id] = below.pipelines.into_iter().map(|(dep, _)| dep).collect();
        self.leaves[id] = below.leaves;
        let breaker = store
            .as_breaking()
            .expect("a planned store consumes decisions");
        let mut placements = breaker.entry_placements(InputId::ONLY);
        placements.extend(breaker.seed_placements());
        for place in &placements {
            place.set(Some(PipelineId(id)));
        }
        self.placements[id] = placements;
        vec![id]
    }

    /// Add the pipeline and record its input edges.
    fn add(&mut self, located: Located, name: String, below: Beneath) -> usize {
        let pipeline = self.located.len();
        // A source reads its input whole, so it consumes whatever keys a constant brings. A
        // reader of pushes takes only what the pushes and the ranges' probes name.
        debug_assert!(
            below.pipelines.is_empty() || below.unprobed.is_empty(),
            "{name} reads pushes, and {:?} beneath it bring keys no push or probe names: a \
             constant collection beneath a reader of pushes is a function operand",
            below.unprobed
        );
        for &(read, direct) in &below.pipelines {
            if direct {
                self.direct.push((read, pipeline));
            }
        }
        self.located.push(located);
        self.names.push(name);
        self.placements.push(Vec::new());
        self.reads
            .push(below.pipelines.iter().map(|(read, _)| *read).collect());
        self.leaves.push(below.leaves);
        pipeline
    }

    /// Direct readers need exclusive access because releasing their input removes its rows.
    fn check_direct(&mut self) {
        if self.refused.is_some() {
            return;
        }
        for &(read, reader) in &self.direct {
            if self
                .reads
                .iter()
                .filter(|deps| deps.contains(&read))
                .count()
                != 1
            {
                self.refused.get_or_insert(Refused(format!(
                    "{} reads {} directly, which another pipeline reads too; only a fan-out slot \
                     keeps one reader's release from removing what another still reads",
                    self.names[reader], self.names[read]
                )));
            }
        }
    }
}

fn lands_as_morsels(
    consumer: &SharedConsumer,
    pipeline: PipelineId,
    pieces: &[Projection],
) -> bool {
    let landed = |piece: &Projection| -> Option<TileGuard> {
        let mut landing = Landing::probe(pipeline);
        crate::interpreter::notifications::notify_shared(consumer, piece, &mut landing);
        let guards: Vec<TileGuard> = landing
            .arrivals()
            .into_iter()
            .filter(|arrival| arrival.pipeline.0 == pipeline.0)
            .map(|arrival| arrival.guard)
            .collect();
        if guards.is_empty() {
            return None;
        }
        let guard = TileGuard::flatten_or(guards);
        (!guard.is_empty()).then_some(guard)
    };
    let [first, second, ..] = pieces else {
        return true;
    };
    match (landed(first), landed(second)) {
        // Disjoint inner keys can still read and release the same enclosing
        // group. Only forward separate morsels for independent outer rows.
        (Some(first), Some(second)) => first
            .touched_keys()
            .intersect(&second.touched_keys())
            .is_false(),
        _ => false,
    }
}

/// Whether morsels of `breaker`'s pipeline run beside each other: the breaker consumes
/// concurrently ([`Breaker::consumes_concurrently`]) and its input is keyed by ordered keys. A
/// morsel names keys at any level of the input, since every producer answers a projection at every
/// level, widening a pull at keys it does not restate and cutting the answer after
/// (`TileProducer::get`).
fn consumes_at_once(breaker: &dyn Breaker) -> bool {
    // A push is cut into morsels in key order, which a function value has none of.
    breaker.consumes_concurrently()
        && breaker
            .input_tiling(InputId::ONLY)
            .domain_extent()
            .is_some_and(|keys| crate::interpreter::tile_operators::keys_have_order(&keys))
}

impl Leaf {
    /// Each source partitions just the part it has decided since its last push.
    fn poll(&mut self, rows: usize) -> Vec<Projection> {
        if self.notified == Projection::Everything {
            return Vec::new();
        }
        let available = self.input.available();
        debug_assert_eq!(self.notified.minus(&available), Projection::Nothing);
        let fresh = available.minus(&self.notified);
        if fresh == Projection::Nothing {
            return Vec::new();
        }
        let pieces = self.input.morsels(&fresh, rows);
        #[cfg(debug_assertions)]
        if pieces.as_slice() != std::slice::from_ref(&fresh) {
            let cuts: Vec<_> = pieces.iter().map(Projection::collection_guard).collect();
            if let Some(gap) = partition_gap(&fresh.collection_guard(), &cuts) {
                panic!("source morsels must partition the new region: {gap}");
            }
        }
        self.notified = available;
        if self
            .readers
            .iter()
            .all(|&(id, _)| lands_as_morsels(&self.consumer, PipelineId(id), &pieces))
        {
            pieces
        } else {
            vec![fresh]
        }
    }

    fn deliver(&self, piece: &Projection, dispatcher: &Dispatcher, arrivals: &mut [Deliveries]) {
        let mut landing = Landing::subscription(dispatcher);
        crate::interpreter::notifications::notify_shared(&self.consumer, piece, &mut landing);
        let mut landed = std::collections::BTreeMap::<usize, TileGuard>::new();
        for arrival in landing.arrivals() {
            let id = arrival.pipeline.0;
            let rows = dispatcher.rows_named(id, &arrival.guard);
            landed
                .entry(id)
                .and_modify(|g| *g = g.union(&rows))
                .or_insert(rows);
        }
        for (id, rows) in landed {
            if !rows.is_empty() {
                arrivals[id].morsels.push(rows);
            }
        }
    }
}

/// An aligned reader waits for every operand. Deliver whole operands first so
/// even a range already complete at opening can pass through one cut at a time.
fn announce(leaves: &mut [Leaf], dispatcher: &Dispatcher, arrivals: &mut [Deliveries]) -> bool {
    let mut pending = Vec::new();
    let mut changed = false;
    for leaf in leaves {
        let pieces = leaf.poll(dispatcher.morsel_rows);
        if pieces.is_empty() {
            continue;
        }
        changed = true;
        if let [Projection::Everything] = pieces.as_slice() {
            leaf.deliver(&Projection::Everything, dispatcher, arrivals);
        } else {
            pending.push((leaf, pieces));
        }
    }
    for (leaf, pieces) in pending {
        for piece in pieces {
            leaf.deliver(&piece, dispatcher, arrivals);
        }
    }
    changed
}

/// What reached one reader during this poll. Several paths can name the same rows.
#[derive(Default)]
struct Deliveries {
    morsels: Vec<TileGuard>,
    inherited: Option<TileGuard>,
    has_leaf: bool,
    open: bool,
    pull_only: bool,
}

impl Deliveries {
    fn inherit(&mut self, rows: TileGuard) {
        self.inherited = Some(match self.inherited.take() {
            Some(known) => known.union(&rows),
            None => rows,
        });
    }

    /// Preserve each producer's cuts, excluding overlaps and work already released.
    /// Inherited completion covers reclaimed keys, even when the input released those keys.
    fn pending_morsels(
        &self,
        input: &Tiling,
        released: &TileGuard,
    ) -> (Vec<TileGuard>, Option<TileGuard>) {
        let mut queued = input.empty_guard();
        let mut morsels = Vec::new();
        for region in &self.morsels {
            let fresh = guard_minus(region, &queued);
            if let Some(pending) = unreleased(&fresh, released, input) {
                queued = queued.union(&pending);
                morsels.push(pending);
            }
        }
        let inherited = self
            .inherited
            .as_ref()
            .and_then(|g| nonempty(guard_minus(g, &queued)));
        (morsels, inherited)
    }
}

/// A fan-out or a product may reach one external handle along several paths.
fn external_sources(leaves: &[Leaf]) -> Vec<ExternalSource> {
    let mut sources: Vec<ExternalSource> = Vec::new();
    for leaf in leaves
        .iter()
        .filter(|leaf| leaf.notified != Projection::Everything)
    {
        leaf.input.visit_sources(&mut |source| {
            if !sources.iter().any(|seen| Arc::ptr_eq(seen, source)) {
                sources.push(source.clone());
            }
        });
    }
    sources
}

/// Poll each external source once, then deliver through the placed subscriptions.
fn poll_sources(
    dispatcher: &Dispatcher,
    reach: &mut Reach<'_>,
    leaves: &mut Vec<Leaf>,
    observer: &mut dyn RunObserver,
    mut opening: Option<&mut [Planned]>,
    pending: &[(SharedConsumer, Projection)],
) -> bool {
    let sources = external_sources(leaves);
    for source in &sources {
        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .check_for_new_data();
    }
    if !sources.is_empty() {
        observer.polled();
    }
    // A resumed pairing must see what its breaker already holds before a fresh leaf
    // can complete a pair. Publish while preparing the readers, before polling leaves.
    let mut arrivals = Vec::with_capacity(dispatcher.infos.len());
    for (id, info) in dispatcher.infos.iter().enumerate() {
        arrivals.push(Deliveries::default());
        let pipeline = PipelineId(id);
        if opening.is_some() && !info.readers.is_empty() {
            let mut pushes = dispatcher.pushes(pipeline);
            reach(pipeline, &mut |breaker, _| {
                if let Some(producer) = breaker.as_producer() {
                    producer.push_output(&mut pushes);
                    dispatcher.states[id].retire_if_complete(breaker);
                }
            });
            dispatcher.land(pushes);
        }
    }
    let mut changed = announce(leaves, dispatcher, &mut arrivals);
    for leaf in leaves.iter() {
        for &(id, pull_only) in &leaf.readers {
            let at = &mut arrivals[id];
            at.has_leaf = true;
            at.open |= leaf.notified != Projection::Everything;
            at.pull_only |= pull_only;
        }
    }
    // An inherited region can reach an aligned reader only once its other inputs have
    // arrived. It still needs acknowledgement even if a leaf released the same keys.
    for arrival in Landing::inherited_arrivals(dispatcher, pending) {
        let id = arrival.pipeline.0;
        arrivals[id].inherit(dispatcher.rows_named(id, &arrival.guard));
    }
    // A pull-only input is read once all the reader's ranges have closed.
    leaves.retain_mut(|leaf| {
        if leaf.notified == Projection::Everything {
            leaf.readers
                .retain(|&(id, pull_only)| pull_only && arrivals[id].open);
        }
        !leaf.readers.is_empty()
    });
    for (id, mut at) in arrivals.into_iter().enumerate() {
        let pipeline = PipelineId(id);
        let info = &dispatcher.infos[id];
        if !at.has_leaf && opening.is_none() {
            continue;
        }
        let input = info.input.as_ref().expect("a placed pipeline has an input");
        if !at.open && at.pull_only {
            at.morsels.push(input.universal_guard());
        }
        if let Some(plans) = &mut opening {
            plans[id].started = !at.morsels.is_empty();
        }
        if !at.morsels.is_empty() || at.inherited.is_some() {
            let mut released = None;
            reach(pipeline, &mut |breaker, input| {
                released = Some(breaker.input_released(input))
            });
            let (pending, inherited) = at.pending_morsels(input, &released.unwrap());
            #[cfg(test)]
            if let Some(plans) = &mut opening {
                plans[id].opening_morsels = pending.len();
            }
            if let Some(guard) = inherited {
                dispatcher.queue_for(pipeline, &guard);
            }
            for piece in pending {
                dispatcher.admit(pipeline, &piece);
            }
        }
        if !at.open && dispatcher.takes_arrivals(id) {
            dispatcher.close(pipeline);
            changed = true;
        }
    }
    changed
}

fn drive(
    dispatcher: &Dispatcher,
    reach: &mut Reach<'_>,
    workers: &WorkerPool,
    leaves: &mut Vec<Leaf>,
    observer: &mut dyn RunObserver,
    mut changed: bool,
) -> bool {
    loop {
        match claim_until_quiescent(dispatcher, reach, workers, observer) {
            Claimed::Done => return true,
            Claimed::Failed => return false,
            Claimed::Quiescent {
                generation,
                settling,
            } if leaves.is_empty() => {
                assert!(
                    settling || dispatcher.changed_since(&generation),
                    "a finite run can drain only after every pipeline finishes"
                );
                thread::sleep(std::time::Duration::from_millis(1));
                continue;
            }
            Claimed::Quiescent { .. } => {}
        }
        #[cfg(debug_assertions)]
        assert!(
            dispatcher.in_flight().is_empty(),
            "a drained boundary holds no claims"
        );
        #[cfg(test)]
        workers.hand_over_counters();
        if observer.drained(changed).is_break() {
            return false;
        }
        changed = poll_sources(dispatcher, reach, leaves, observer, None, &[]);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn a_failed_terminal_flush_unplaces_the_other_outputs() {
        use crate::interpreter::sinks::{DoneNotifier, SinkConsumer};
        use crate::interpreter::tile_operators::{Constant, TileOperator};
        use crate::interpreter::{DataSink, SinkError, SubscribeContext};

        struct Failing;
        impl DataSink for Failing {
            fn process(&self, _: &Tile) -> Result<(), SinkError> {
                Ok(())
            }
            fn flush(&self) -> Result<(), SinkError> {
                Err(SinkError("terminal flush".into()))
            }
        }

        let int = Extent::Base(BaseType::Int);
        let source = Arc::new(Constant::collection(
            Tile::data_function(
                Tile::from_ints(vec![1]),
                Box::new(Tile::from_ints(vec![2])),
                Predicate::True,
                Default::default(),
            ),
            Tiling::data_function(int.clone(), Tiling::cells(int)),
        ));
        let mut cx = SubscribeContext::new();
        let (entry, placement) = Entry::unplaced(source.tiling().clone());
        let mut subscribe = |entry| {
            source
                .clone()
                .subscribe(source.tiling().universal_guard(), entry, &mut cx)
        };
        let main: RunTarget = (
            Arc::new(RwLock::new(Some(subscribe(Box::new(entry))))),
            Arc::new(Collected::default()).into(),
            TargetEntry::Main(placement.clone()),
        );
        let (mut done, _) = DoneNotifier::create(1);
        let (consumer, slot) = SinkConsumer::new(Arc::new(Failing), done.pop().unwrap());
        let consumer = Arc::new(consumer);
        *slot.write().unwrap() = Some(subscribe(Box::new(|| {})));
        let sink = (slot, consumer.sink(), TargetEntry::Sink(consumer));
        let result = run_targets(&[main, sink], 1, 1, &mut Idle(&mut || {}));
        assert!(
            matches!(result, Err(Refused(message)) if message.contains("terminal flush")),
            "the terminal flush fails the run"
        );
        assert_eq!(
            placement.get(),
            None,
            "a failed terminal flush leaves no main entry placed"
        );
    }

    #[test]
    fn a_completed_finite_source_seeds_no_morsels_on_recovery() {
        use crate::ccl::{
            context::{GlobalContext, compile_program},
            load::LoadedProgram,
        };
        use crate::interpreter::durability::{CheckpointCommitter, RedbStorage, TempDirectory};

        let file = TempDirectory::new();
        let run = || {
            let mut ctx = GlobalContext::default();
            let loaded = LoadedProgram::test("[x * 2 for x in [1, 2, 3, 4]]");
            let mut program = compile_program(&mut ctx, &loaded, Box::new(|| {})).unwrap();
            let storage = RedbStorage::create(&file.0).unwrap();
            let committer = Arc::new(CheckpointCommitter::new(Arc::new(storage)));
            run_program_durably(
                &mut program,
                1,
                Arc::new(Collected::default()),
                committer,
                0,
                &mut || {},
            )
            .unwrap()
            .iter()
            .map(|plan| plan.opening_morsels)
            .sum::<usize>()
        };
        assert!(
            run() >= 4,
            "the fresh run cuts a morsel for each of the four source keys"
        );
        assert_eq!(
            run(),
            0,
            "a completed source seeds no morsels for the keys it released"
        );
    }

    #[rstest::rstest]
    #[case(1)]
    #[case(4)]
    fn a_reopened_fanout_skips_a_released_operand_and_finishes(#[case] workers: usize) {
        use crate::interpreter::tile_operators::{
            Constant, FanOut, MapResult, TileOperator, test_helpers::ReadInPipeline,
        };
        use crate::interpreter::{ArithmeticKind, BinOpKind, FunctionDef, SubscribeContext};

        let int = Extent::Base(BaseType::Int);
        let pair = Tiling::tuple(&[Tiling::cells(int.clone()), Tiling::cells(int.clone())]);
        let tiling = Tiling::data_function(Extent::Base(BaseType::UInt), pair.clone());
        let data = Tile::data_function(
            Tile::from_uints(vec![7, 8]),
            Box::new(Tile::tuple(vec![
                Tile::from_ints(vec![2, 20]),
                Tile::from_ints(vec![3, 30]),
            ])),
            Predicate::True,
            Default::default(),
        );
        let fan = FanOut::new(Arc::new(Constant::collection(data, tiling.clone())));
        let mut cx = SubscribeContext::new();
        let mut first = fan
            .slot()
            .subscribe(tiling.universal_guard(), Box::new(|| {}), &mut cx);
        first.read_in_pipeline(tiling.universal_guard());
        let left_at_seven = Projection::within(
            CurryLevel::OUTERMOST,
            Predicate::point(Value::UInt(7)),
            Projection::of_field("_0", Projection::Everything),
        );
        first.release(
            &crate::interpreter::durability::Issued::test(),
            left_at_seven.guard(&tiling),
        );
        drop(first);
        fan.reopen();

        let add = Arc::new(Constant::new(
            Value::ComputableFunction(FunctionDef::BinOp(BinOpKind::Arithmetic(
                ArithmeticKind::Add,
            ))),
            Extent::Function {
                domain: Box::new(pair.extent()),
                codomain: Box::new(int),
            },
        ));
        let sum = Arc::new(MapResult::new_at(fan.slot(), add, CurryLevel::new(1)));
        let (entry, placement) = Entry::unplaced(sum.tiling().clone());
        let guard = sum.tiling().universal_guard();
        let producer = sum.subscribe(guard, Box::new(entry), &mut cx);
        fan.settle_handover();

        let sink = Arc::new(Collected::default());
        let target: RunTarget = (
            Arc::new(RwLock::new(Some(producer))),
            sink.clone().into(),
            TargetEntry::Main(placement),
        );
        assert!(matches!(
            run_targets(&[target], 65536, workers, &mut Idle(&mut || {})).unwrap(),
            Ended::Done(_)
        ));
        let Tile::DataFunction {
            domain,
            codomain,
            domain_predicate,
            ..
        } = sink.take().unwrap()
        else {
            panic!("expected a keyed sum")
        };
        assert_eq!(*domain, Tile::from_uints(vec![8]));
        assert_eq!(*codomain, Tile::from_ints(vec![50]));
        assert!(domain_predicate.is_true());
    }

    #[test]
    fn static_subscriptions_announce_everything_once_after_placement() {
        use crate::interpreter::{
            SubscribeContext,
            tile_operators::{Constant, IterateExtent, TileOperator, test_helpers::RegionLog},
        };
        let int = Extent::Base(BaseType::Int);
        let empty = Tiling::data_function(Extent::uint_range(0), Tiling::cells(int.clone()));
        let operators: [Arc<dyn TileOperator>; 3] = [
            Arc::new(Constant::new(Value::Int(42), int)),
            Arc::new(Constant::collection(
                Tile::data_function(
                    Tile::from_uints(vec![]),
                    Box::new(Tile::from_ints(vec![])),
                    Predicate::True,
                    Default::default(),
                ),
                empty,
            )),
            Arc::new(IterateExtent::new(Extent::uint_range(1))),
        ];
        for op in operators {
            let (consumer, log) = RegionLog::new();
            let guard = op.tiling().universal_guard();
            let producer = op.subscribe(guard, Box::new(consumer), &mut SubscribeContext::new());
            assert!(log.read().unwrap().is_empty());
            let mut planner = Planner::default();
            let mut under = planner.pipelines_under(&*producer, "sink", None);
            let (consumer, input) = under
                .leaves
                .pop()
                .expect("a static leaf keeps its consumer");
            let mut leaf = Leaf {
                consumer,
                input,
                notified: Projection::Nothing,
                readers: vec![(0, false)],
            };
            let dispatcher = Dispatcher::new(vec![vec![]], 1);
            let mut arrivals = [Deliveries::default()];
            assert!(announce(
                std::slice::from_mut(&mut leaf),
                &dispatcher,
                &mut arrivals
            ));
            assert!(!announce(
                std::slice::from_mut(&mut leaf),
                &dispatcher,
                &mut arrivals
            ));
            assert_eq!(log.read().unwrap().as_slice(), &[Projection::Everything]);
        }
    }

    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "source morsels must partition the new region")]
    fn a_source_cannot_close_without_delivering_its_decided_region() {
        struct Missing;
        impl Source for Missing {
            fn morsels(&self, _: &Projection, _: usize) -> Vec<Projection> {
                Vec::new()
            }
        }
        let mut leaf = Leaf {
            consumer: Arc::new(Entry::new(
                PipelineId(0),
                Tiling::cells(Extent::Base(BaseType::Int)),
            )),
            input: Arc::new(Missing),
            notified: Projection::Nothing,
            readers: Vec::new(),
        };
        leaf.poll(1);
    }

    #[test]
    fn a_whole_operand_precedes_a_partitioned_range_in_either_order() {
        use crate::interpreter::tile_operators::test_helpers::RegionLog;
        let dispatcher = Dispatcher::new(vec![], 1);
        for reverse in [false, true] {
            let (consumer, log) = RegionLog::new();
            let consumer: SharedConsumer = Arc::new(consumer);
            let mut leaves =
                [Extent::uint_range(3), Extent::Base(BaseType::Int)].map(|input| Leaf {
                    consumer: consumer.clone(),
                    input: Arc::new(input),
                    notified: Projection::Nothing,
                    readers: Vec::new(),
                });
            if reverse {
                leaves.reverse();
            }
            assert!(announce(&mut leaves, &dispatcher, &mut []));
            assert!(!announce(&mut leaves, &dispatcher, &mut []));
            let regions = log.read().unwrap();
            assert_eq!(regions.len(), 4);
            assert_eq!(regions[0], Projection::Everything);
        }
    }

    #[test]
    fn static_producers_cut_before_delivery_and_widen_only_once() {
        use crate::interpreter::{
            SubscribeContext,
            notifications::widening,
            tile_operators::{Constant, IterateExtent, TileOperator},
        };
        let sparse = Arc::new(Constant::collection(
            Tile::data_function(
                Tile::from_uints(vec![1, 2, 20, 21, 60]),
                Box::new(Tile::from_ints(vec![1, 2, 3, 4, 5])),
                Predicate::True,
                Default::default(),
            ),
            Tiling::data_function(
                Extent::uint_range(100),
                Tiling::cells(Extent::Base(BaseType::Int)),
            ),
        ));
        let range = Arc::new(IterateExtent::new(Extent::uint_range(5)));
        let cases: [(Arc<dyn TileOperator>, [u64; 2]); 2] = [(sparse, [20, 60]), (range, [2, 4])];
        for (op, cuts) in cases {
            for widen in [false, true] {
                let input = op.tiling().clone();
                let id = PipelineId(0);
                let entry = Box::new(Entry::new(id, input.clone()));
                let producer = op.clone().subscribe(
                    input.universal_guard(),
                    if widen { widening(entry) } else { entry },
                    &mut SubscribeContext::new(),
                );
                let mut planner = Planner::default();
                let (consumer, source) = planner
                    .pipelines_under(&*producer, "sink", None)
                    .leaves
                    .pop()
                    .unwrap();
                let mut leaf = Leaf {
                    consumer,
                    input: source,
                    notified: Projection::Nothing,
                    readers: vec![(0, false)],
                };
                let mut dispatcher = Dispatcher::new(vec![vec![]], 2);
                dispatcher.consumes_input(id, input.clone());
                let mut arrivals = [Deliveries::default()];
                assert!(announce(
                    std::slice::from_mut(&mut leaf),
                    &dispatcher,
                    &mut arrivals
                ));
                let expected = if widen {
                    vec![input.universal_guard()]
                } else {
                    crate::interpreter::tile_operators::cut_before(
                        &Predicate::True,
                        &cuts.map(Value::UInt),
                        &input.domain_extent().unwrap(),
                    )
                };
                assert_eq!(arrivals[0].morsels, expected);
                let (morsels, _) = arrivals[0].pending_morsels(&input, &input.empty_guard());
                for piece in morsels {
                    dispatcher.admit(id, &piece);
                }
                assert_eq!(dispatcher.outstanding(id), expected.len());
            }
        }
    }

    #[test]
    fn cuts_inside_the_same_group_land_together() {
        let input = Tiling::data_function(
            Extent::Base(BaseType::Bool),
            Tiling::data_function(
                Extent::uint_range(2),
                Tiling::cells(Extent::Base(BaseType::Int)),
            ),
        );
        let id = PipelineId(0);
        let consumer: SharedConsumer = Arc::new(Entry::new(id, input));
        let pieces = [0, 1]
            .map(|key| Projection::keys_at(CurryLevel::new(1), Predicate::point(Value::UInt(key))));
        assert!(!lands_as_morsels(&consumer, id, &pieces));
    }

    #[test]
    fn a_constant_announces_its_nested_field_once() {
        let scalar = Tiling::Scalar(Extent::Base(BaseType::Int));
        let inner = Tiling::Record(
            [("x".into(), scalar.clone()), ("y".into(), scalar.clone())]
                .into_iter()
                .collect(),
        );
        let input = Tiling::Record(
            [("a".into(), inner), ("b".into(), scalar)]
                .into_iter()
                .collect(),
        );
        let mut dispatcher = Dispatcher::new(vec![vec![]], 1);
        dispatcher.consumes_input(PipelineId(0), input.clone());
        let mut arrivals = [Deliveries::default()];
        let expected = Projection::of_field("a", Projection::of_field("x", Projection::Everything));
        let consumer = crate::interpreter::notifications::restating(
            Box::new(|r| Projection::of_field("a", Projection::of_field("x", r.clone()))),
            Box::new(Entry::new(PipelineId(0), input.clone())),
        );
        let mut leaf = Leaf {
            consumer: Arc::from(consumer),
            input: Arc::new(Extent::Base(BaseType::Int)),
            notified: Projection::Nothing,
            readers: vec![(0, false)],
        };
        assert!(announce(
            std::slice::from_mut(&mut leaf),
            &dispatcher,
            &mut arrivals
        ));
        assert!(!announce(
            std::slice::from_mut(&mut leaf),
            &dispatcher,
            &mut arrivals
        ));
        assert_eq!(arrivals[0].morsels, [expected.guard(&input)]);
    }

    #[test]
    fn overlapping_startup_arrivals_preserve_each_readers_regular_morsels() {
        use intervalsets::{Interval, IntervalSet};

        let input = Tiling::data_function(
            Extent::UIntRange(IntervalSet::from(Interval::closed(0, 6))),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let keys = |values: &[u64]| {
            TileGuard::Function(FunctionGuard::Domain(
                values.iter().fold(Predicate::False, |keys, &value| {
                    keys.union(&Predicate::point(Value::UInt(value)))
                }),
            ))
        };
        let mut first = Deliveries::default();
        first.morsels.push(keys(&[1, 2]));
        first.morsels.push(keys(&[2, 3, 4]));
        first.inherit(keys(&[0, 2, 5]));
        first.inherit(keys(&[3, 5, 6]));
        let mut second = Deliveries::default();
        second.morsels.push(keys(&[5]));
        second.inherit(keys(&[5]));
        let mut morsels = Vec::new();
        for (reader, delivery) in [(1, first), (2, second)] {
            let (regular, inherited) = delivery.pending_morsels(&input, &input.empty_guard());
            morsels.extend(inherited.into_iter().chain(regular).map(|g| (reader, g)));
        }
        assert_eq!(
            morsels,
            [
                (1, keys(&[0, 5, 6])),
                (1, keys(&[1, 2])),
                (1, keys(&[3, 4])),
                (2, keys(&[5]))
            ]
        );
    }

    fn two_writer_fan() -> Arc<crate::interpreter::tile_operators::FanOut> {
        use crate::ccl::context::{GlobalContext, compile_program};
        use crate::ccl::load::LoadedProgram;

        let source = indoc::indoc! {"
            out = test_sink()
            pool: Cell(Int) := 100
            for x in [1]:
                with begin():
                    pool := pool - x
            for y in [2]:
                with begin():
                    pool := pool - y
            out << await_final(pool)
        "};
        let mut ctx = GlobalContext::default();
        let _sink = ctx.register_test_sink("out");
        let _program =
            compile_program(&mut ctx, &LoadedProgram::test(source), Box::new(|| {})).unwrap();
        let operators = ctx.take_operator_map();
        operators
            .operators()
            .into_iter()
            .find(|fan| fan.cached_tile().is_some())
            .unwrap()
    }

    #[rstest_log::rstest]
    fn startup_replays_retained_output_once_before_source_close(#[values(1, 4)] dop: usize) {
        use crate::interpreter::{
            ColumnValue,
            tile_operators::{
                MemoProducer, SinkBreaker, TileProducer, share_breaker,
                test_helpers::{ConsumeInPipeline, ProjectionSpy, first_breaker},
            },
        };
        use std::sync::mpsc;

        struct SendTile(mpsc::Sender<Tile>);
        impl DataSink for SendTile {
            fn process(&self, tile: &Tile) -> Result<(), crate::interpreter::SinkError> {
                self.0.send(tile.clone()).unwrap();
                Ok(())
            }
        }

        let source = PipelineId(0);
        let sink = PipelineId(1);
        let tiling = Tiling::cells(Extent::Base(BaseType::Int));
        let tile = Tile::Scalar(ColumnValue::Ints(vec![42]));
        let (input, _, _) = ProjectionSpy::new(tile.clone(), tiling.clone());
        let mut memo = MemoProducer::over(Box::new(input), &tiling);
        memo.base_mut()
            .pushing_to(Arc::new(Entry::new(sink, tiling.clone())));
        memo.consume_in_pipeline(InputId::ONLY, tiling.universal_guard());
        let reader = share_breaker(memo);
        let chain = first_breaker(&*reader).unwrap();
        let (sent, received) = mpsc::channel();
        let output = Arc::new(
            SinkBreaker::new(
                Arc::new(RwLock::new(Some(reader))),
                Arc::new(SendTile(sent)),
            )
            .unwrap(),
        );
        let mut dispatcher = Dispatcher::new(vec![vec![], vec![source.0]], 1);
        let workers = worker_pool(&mut dispatcher, dop, |id| {
            worker_breaker(if id == source.0 {
                chain.clone()
            } else {
                output.clone()
            })
        });
        let mut reach = |id: PipelineId, call: &mut Call<'_>| {
            if id == source {
                call(&*chain, InputId::ONLY);
            } else {
                assert_eq!(id, sink);
                call(&*output, InputId::ONLY);
            }
        };
        // An exhausted input brings no new regions and closes on the first poll.
        dispatcher.consumes_input(source, tiling.clone());
        dispatcher.consumes_input(sink, tiling);
        let mut leaves = vec![];
        let mut plans: Vec<_> = (0..2).map(|_| Planned::default()).collect();
        let mut observer = Idle(&mut || panic!("an exhausted source finishes on its first poll"));
        let changed = in_a_run(|| {
            poll_sources(
                &dispatcher,
                &mut reach,
                &mut leaves,
                &mut observer,
                Some(&mut plans),
                &[],
            )
        });
        assert_eq!(
            dispatcher.states[sink.0].queue.reserved(),
            1,
            "retained output is queued before workers start"
        );
        thread::scope(|threads| {
            let handles = workers.start(threads, &dispatcher);
            let _coordinator = dispatcher.worker();
            assert!(in_a_run(|| drive(
                &dispatcher,
                &mut reach,
                &workers,
                &mut leaves,
                &mut observer,
                changed
            )));
            WorkerPool::join(handles);
        });
        assert!(leaves.is_empty());
        assert_eq!(received.try_recv().unwrap(), tile);
        assert!(dispatcher.states[sink.0].phase.load() == Phase::Finished);
        assert!(
            received.try_recv().is_err(),
            "one delivery including the final drain"
        );
    }

    #[test]
    fn an_idle_drain_does_not_revisit_a_store_with_readers() {
        use std::sync::mpsc;
        use std::time::Duration;

        let store = two_writer_fan().store().unwrap();
        let dispatcher = Dispatcher::new(vec![vec![], vec![0]], 1);
        let workers = WorkerPool::new(
            1,
            vec![
                Some(WorkerPipeline::Store(store.clone(), InputId::ONLY)),
                None,
            ],
        );
        let held = store.write();
        thread::scope(|threads| {
            let (sent, received) = mpsc::channel();
            let workers = &workers;
            let dispatcher = &dispatcher;
            threads.spawn(move || {
                let quiet = workers.drained(dispatcher, &Generation(dispatcher.changes()));
                sent.send(quiet).unwrap();
            });
            let quiet = received.recv_timeout(Duration::from_secs(5));
            drop(held);
            assert!(quiet.expect("an idle pass only checks dispatcher readiness"));
        });
    }

    #[test]
    fn a_worker_skips_a_busy_seed_and_reserves_it_for_each_claim() {
        let store = two_writer_fan().store().unwrap();
        let peer_store = two_writer_fan().store().unwrap();
        let dispatcher = Dispatcher::new(vec![vec![], vec![]], 1);
        let workers = WorkerPool::new(
            2,
            vec![
                Some(WorkerPipeline::Store(store.clone(), InputId::ONLY)),
                Some(WorkerPipeline::Store(peer_store, InputId::ONLY)),
            ],
        );
        let seed = PipelineId(0);
        let peer = PipelineId(1);
        dispatcher.queue_for(
            seed,
            &store
                .write()
                .as_transaction_store()
                .unwrap()
                .input_tiling(InputId::ONLY)
                .universal_guard(),
        );
        dispatcher.close(seed);
        dispatcher.close(peer);

        let next = || {
            let (next, (seed, _activity)) = workers.next(&dispatcher, None, &|p| workers.admits(p));
            (next, seed)
        };
        let transition = store.write();
        let (Next::Finish { pipeline }, Some(peer_claim)) = next() else {
            panic!("a busy seed morsel leaves the peer finish claimable");
        };
        assert_eq!(pipeline, peer);
        drop(peer_claim);
        dispatcher.finish(dispatcher.pushes(peer));
        drop(transition);

        let (Next::Morsel(morsel), Some(claim)) = next() else {
            panic!("the seed morsel becomes eligible")
        };
        assert_eq!(morsel.pipeline, seed);
        assert!(store.try_write().is_err());
        drop(claim);
        dispatcher.acknowledge(morsel);

        let transition = store.write();
        assert!(
            matches!(next(), (Next::Wait(_), None)),
            "a busy seed finish stays in the dispatcher"
        );
        drop(transition);
        let (Next::Finish { pipeline }, Some(_claim)) = next() else {
            panic!("the seed finish becomes eligible");
        };
        assert_eq!(pipeline, seed);
        assert!(store.try_write().is_err());
    }

    #[test]
    fn a_ready_store_morsel_survives_a_foreign_borrow() {
        for threads in [1, 4] {
            let store = two_writer_fan().store().unwrap();
            let dispatcher = Dispatcher::new(vec![vec![]], 1);
            let workers = WorkerPool::new(
                threads,
                vec![Some(WorkerPipeline::Store(store.clone(), InputId::ONLY))],
            );
            let pipeline = PipelineId(0);
            let guard = store
                .read()
                .as_breaking()
                .unwrap()
                .input_tiling(InputId::ONLY)
                .universal_guard();
            dispatcher.queue_for(pipeline, &guard);
            let foreign = store.write();
            let next = || workers.next(&dispatcher, None, &|_| true);
            let (Next::Wait(generation), (None, None)) = next() else {
                panic!("a claimant waits while the store is borrowed");
            };
            assert!(
                !workers.drained(&dispatcher, &generation),
                "a queued store morsel keeps the run active"
            );
            drop(foreign);
            assert!(
                dispatcher.changed_since(&generation),
                "the foreign unlock wakes the claimant"
            );
            let (Next::Morsel(morsel), (Some(claim), _activity)) = next() else {
                panic!("the queued store morsel can be claimed after the unlock");
            };
            assert_eq!(morsel.pipeline, pipeline);
            drop(claim);
            dispatcher.acknowledge(morsel);
        }
    }

    #[test]
    fn a_foreign_store_unwind_wakes_the_waiting_claimant() {
        for write in [false, true] {
            let store = two_writer_fan().store().unwrap();
            let dispatcher = Dispatcher::new(vec![vec![]], 1);
            let workers = WorkerPool::new(
                1,
                vec![Some(WorkerPipeline::Store(store.clone(), InputId::ONLY))],
            );
            let guard = store
                .read()
                .as_breaking()
                .unwrap()
                .input_tiling(InputId::ONLY)
                .universal_guard();
            dispatcher.queue_for(PipelineId(0), &guard);
            thread::scope(|scope| {
                let (ready, held) = std::sync::mpsc::sync_channel(0);
                let (go, unwind) = std::sync::mpsc::sync_channel(0);
                let foreign = scope.spawn(move || {
                    let _write = write.then(|| store.write());
                    let _read = (!write).then(|| store.read());
                    ready.send(()).unwrap();
                    unwind.recv().unwrap();
                    panic!("injected checkpoint thread failure");
                });
                held.recv().unwrap();
                let (Next::Wait(generation), _) = workers.next(&dispatcher, None, &|_| true) else {
                    panic!("a claimant waits for a borrowed store");
                };
                go.send(()).unwrap();
                assert!(foreign.join().is_err(), "the foreign borrow unwound");
                assert!(
                    dispatcher.changed_since(&generation),
                    "a foreign unwind wakes the dispatcher after unlocking the store"
                );
            });
        }
    }

    /// A claimant that finds a seed's finish ready and its store borrowed waits, and is not
    /// drained: the finish may still run. A borrow outside every claim, such as a durable run's
    /// after-commit pass on the commit thread, ends with no acknowledgement or finish to advance
    /// the generation, so the store's unlock advances it.
    #[test]
    fn a_seed_finish_refused_for_a_busy_store_is_claimable_once_the_store_frees() {
        let store = two_writer_fan().store().unwrap();
        let dispatcher = Dispatcher::new(vec![vec![]], 1);
        let workers = WorkerPool::new(
            2,
            vec![Some(WorkerPipeline::Store(store.clone(), InputId::ONLY))],
        );
        let seed = PipelineId(0);
        dispatcher.close(seed);

        let foreign = store.write();
        let (Next::Wait(generation), (None, None)) =
            workers.next(&dispatcher, None, &|p| workers.admits(p))
        else {
            panic!("a busy seed finish stays in the dispatcher");
        };
        assert!(
            !workers.drained(&dispatcher, &generation),
            "a seed finish that is ready keeps the run from draining"
        );
        drop(foreign);
        assert!(
            dispatcher.changed_since(&generation),
            "the store's unlock wakes a claimant that its borrow turned away"
        );
    }

    #[test]
    fn a_run_that_unwinds_gives_the_main_producer_back() {
        use crate::ccl::context::{GlobalContext, compile_program};
        use crate::ccl::load::LoadedProgram;
        use crate::interpreter::{BaseType, Extent, TestDataSource};

        struct Ignored;
        impl DataSink for Ignored {
            fn process(&self, _tile: &Tile) -> Result<(), crate::interpreter::SinkError> {
                Ok(())
            }
        }

        let mut ctx = GlobalContext::default();
        ctx.register_source(TestDataSource::new(
            "nums",
            crate::ccl::Type::Base(BaseType::Int),
            Extent::Base(BaseType::Int),
        ));
        let mut program = compile_program(
            &mut ctx,
            &LoadedProgram::test("[x * 2 for x in nums()]"),
            Box::new(|| {}),
        )
        .expect("the program compiles");
        let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _ = run_program_into(&mut program, usize::MAX, Arc::new(Ignored), &mut || {
                panic!("the idle callback panics")
            });
        }));
        assert!(unwound.is_err(), "the idle callback panics");
        assert!(
            program.main().is_some_and(|main| main.producer.is_some()),
            "the run gave the `main` producer back"
        );
    }

    /// A run whose sink fails ends with the sink's error rather than a panic, and gives the
    /// `main` producer back.
    #[test]
    fn a_run_whose_sink_fails_answers_the_failure() {
        use crate::ccl::context::{GlobalContext, compile_program};
        use crate::ccl::load::LoadedProgram;
        use crate::interpreter::{DataSink, Tile};

        struct Failing;
        impl DataSink for Failing {
            fn process(&self, _tile: &Tile) -> Result<(), crate::interpreter::SinkError> {
                Err(crate::interpreter::SinkError("the disk is full".to_owned()))
            }
        }

        let mut ctx = GlobalContext::default();
        let mut program = compile_program(
            &mut ctx,
            &LoadedProgram::test("[x * 2 for x in [1, 2, 3]]"),
            Box::new(|| {}),
        )
        .expect("the program compiles");
        let refused = run_program_into(&mut program, usize::MAX, Arc::new(Failing), &mut || {})
            .expect_err("the sink fails the run");
        assert!(
            refused.to_string().contains("the disk is full"),
            "the run answers the sink's failure: {refused}"
        );
        assert!(
            program.main().is_some_and(|main| main.producer.is_some()),
            "the run gave the `main` producer back"
        );
    }

    /// A run that an operator ends with an error leaves no entry placed, as a paused run does. The
    /// graph outlives the run, so the `main` output's entry passes a later delivery to its inline
    /// reader (`Entry::notify`) rather than queueing it for the stopped dispatcher.
    #[test]
    fn a_run_an_operator_fails_leaves_nothing_placed() {
        use crate::ccl::context::{GlobalContext, compile_program};
        use crate::ccl::load::LoadedProgram;
        use crate::interpreter::{DataSink, Tile};

        struct Failing;
        impl DataSink for Failing {
            fn process(&self, _tile: &Tile) -> Result<(), crate::interpreter::SinkError> {
                Err(crate::interpreter::SinkError("the disk is full".to_owned()))
            }
        }

        let mut ctx = GlobalContext::default();
        let mut program = compile_program(
            &mut ctx,
            &LoadedProgram::test("[x * 2 for x in [1, 2, 3]]"),
            Box::new(|| {}),
        )
        .expect("the program compiles");
        let placement = program
            .main()
            .and_then(|output| output.main_entry.clone())
            .expect("a `main` output's entry");
        run_program_into(&mut program, usize::MAX, Arc::new(Failing), &mut || {})
            .expect_err("the sink fails the run");
        assert_eq!(
            placement.get(),
            None,
            "a failed run leaves the `main` output's entry unplaced"
        );
    }

    /// A run that unwinds leaves no entry its planner placed: the planner clears them when it
    /// drops while the thread panics, and a planner that returns keeps them.
    #[test]
    fn a_planner_that_unwinds_unplaces_its_entries() {
        let placed = || {
            let placement = Placement::default();
            placement.set(Some(PipelineId(0)));
            placement
        };
        let (kept, cleared) = (placed(), placed());
        let mut planner = Planner::default();
        planner.placements.push(vec![kept.clone()]);
        drop(planner);
        assert_eq!(
            kept.get(),
            Some(PipelineId(0)),
            "a planner that returns keeps them"
        );
        let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut planner = Planner::default();
            planner
                .placements
                .extend([vec![cleared.clone()], Vec::new()]);
            panic!("a probe panics");
        }));
        assert!(unwound.is_err());
        assert_eq!(cleared.get(), None);
    }

    #[test]
    fn planning_induction_places_its_seeds_without_a_scope() {
        use crate::ccl::context::{GlobalContext, compile_program};
        use crate::ccl::load::LoadedProgram;
        use indoc::indoc;
        let mut ctx = GlobalContext::default();
        let _sink = ctx.register_test_sink("out");
        let program = compile_program(
            &mut ctx,
            &LoadedProgram::test(indoc! {"
            out = test_sink()
            total := 0
            for x in [1, 2, 3]:
                total += x
            out << total
        "}),
            Box::new(|| {}),
        )
        .expect("the loop compiles");
        let map = ctx.take_operator_map();
        let fan = map
            .operators()
            .into_iter()
            .find(|fan| fan.cached_tile().is_some())
            .expect("one store");
        let store = fan.store().expect("one subscribed store");
        {
            let mut planner = Planner::default();
            let ids = planner.store_pipeline(crate::interpreter::tile_operators::StoreRead {
                fan: fan.id(),
                store: store.clone(),
            });
            assert_eq!(ids.len(), 1);
            let places = store.read().as_breaking().unwrap().seed_placements();
            assert!(!places.is_empty());
            assert!(places.iter().all(|p| p.get() == Some(PipelineId(ids[0]))));
        }
        drop(program);
    }
}
