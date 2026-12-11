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
use crate::interpreter::tile_operators::SinkOutput;
use crate::interpreter::tile_operators::StoreCell;
use crate::interpreter::tiling::Tile;
use crate::interpreter::{BaseType, DataSink, DataSourceDomainExtentImpl, Extent};

/// Run `program`'s pipelines through a dispatcher of `morsel_rows` on the calling thread.
/// The breakers are the producers in the chains under its sinks' producers and its `main` output's that are pipeline
/// breakers (`TileProducer::as_breaking`), each store a reader slot reaches, and each sink's
/// own and the `main` output's ([`SinkBreaker`]), whose pipeline no pipeline reads. A breaker's
/// pipeline reads the pipelines of the nearest breakers beneath it, and the consumer at the
/// breaker's input is placed in the pipeline: the [`Entry`] there for a breaker in a chain, the
/// sink's consumer for a sink, and the entry before the driver's consumer for the `main` output
/// (`CompiledOutput::main_entry`). A pipeline pulls only its breaker's input, and a sink's pipeline
/// pulls the sink's producer, so a sink receives its producer's answer one package at a time, and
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
/// Every pipeline that reads another takes the rows its pushes and its start bring, and reads each
/// row once. A push
/// brings the rows it names at the reader's entry, restated by the consumers between the two, a
/// widening one's as every row. The
/// region a push names comes from a probe: the pushing breaker pushes `Everything` through its
/// consumer, as a push in the run would climb it, and the planner looks at what reaches the
/// reader's entry ([`Landing::probe`]). So is each range under a reader of pushes (an
/// `IterateExtent`) probed, such as a literal's positions, the one producer with no input that
/// keeps its consumer (`ProducerBase::leaf`). What the ranges bring that no push can name is
/// queued for the reader at the start of the run as one region.
///
/// # Errors
///
/// Where planning encounters an unsupported program shape, before execution and with no entry or
/// sink left placed: live ranges whose arrivals cannot be routed to
/// a supported input projection; incompatible direct shared reads; a breaker with no consuming
/// mode; or a store refused by [`Planner::store_pipeline`].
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
/// with no live source, one answer at the output pipeline's finish, its packages' answers merged
/// with what the producer states complete; over a live
/// source, each package's answer as it is consumed, and at the finish the answer that states the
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
/// package consumed, and where the answers do not add up to a terminal one.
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
    complete_sinks(&targets)?;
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
    /// The pass has polled its live sources and notified no pipeline yet.
    fn polled(&mut self) {}
    /// No package or finish is claimed and incomplete, and none is claimable. `changed` says
    /// whether the pass notified a pipeline or closed one. `Break` ends the run here.
    fn drained(&mut self, changed: bool) -> ControlFlow<()>;
    /// The coordinator has released the operator after running a package or finish. Workers may
    /// still hold operators. A crash test can interrupt the run here.
    fn stepped(&mut self) {}
    /// A failure outside a claimed package that ends the run at a drained boundary.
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
    /// sink that batches its writes made every send durable, and the run released what they state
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
        let placement = program
            .main()
            .and_then(|output| output.main_entry.clone())
            .expect("a `main` output keeps the placement of the entry before its consumer");
        self.0
            .push((slot, SinkOutput::new(sink), TargetEntry::Main(placement)));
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
        let ended = run_targets(&self.0, morsel_rows, workers, observer)?;
        if let Ended::Done(_) = ended {
            complete_sinks(&self.0)?;
        }
        Ok(ended)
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
    let kinds: Vec<_> = planner
        .located
        .iter()
        .map(|located| match located {
            Located::Store { .. } => Consumes::InOrder,
            _ => Consumes::Pushes,
        })
        .collect();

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
    let arrivals: Vec<_> = planner
        .live
        .iter()
        .zip(&planner.reads)
        .map(|(live, reads)| !live.is_empty() && !reads.is_empty())
        .collect();
    let (mut dispatcher, mut planned, mut start_regions) = plan_edges(
        &planner.reads,
        &planner.names,
        &planner.leaves,
        &arrivals,
        &kinds,
        morsel_rows,
        &mut reach,
    );
    let mut live = Vec::new();
    for (pipeline, leaves) in planner.live.iter().enumerate() {
        if leaves.is_empty() {
            continue;
        }
        let mut input = None;
        reach(PipelineId(pipeline), &mut |breaker, at| {
            input = Some(breaker.input_tiling(at))
        });
        let input = input.expect("a reach calls the breaker it reaches");
        let mut starts: Vec<TileGuard> = Vec::new();
        let mut at_close: Vec<TileGuard> = Vec::new();
        let mut constants: Vec<SharedConsumer> = Vec::new();
        for leaf in leaves {
            let one = leaf.probe_region();
            let routes = routes_to(&leaf.consumer, std::slice::from_ref(&one), pipeline);
            // A source whose arrivals reach no entry of the pipeline, as a loop's drive
            // reads a source nested in its own, brings it no row as it arrives, so the
            // pipeline is queued every row of its input once every source yields
            // everything.
            if routes.is_empty() {
                at_close.push(input.universal_guard());
                continue;
            }
            let arrived = probe(&leaf.consumer, PipelineId(pipeline), &one, pipeline);
            if !arrived
                .iter()
                .all(|arrival| Projection::of(&arrival.guard).is_ok())
            {
                unplace(&planner.placements, targets);
                return Err(Refused(format!(
                    "a live source's arrivals reach {} as a region that is no \
                             projection of its keys, which no package names",
                    planner.names[pipeline]
                )));
            }
        }
        // An IterateExtent of the pipeline's own over a domain no source holds pushes its
        // whole domain with the first poll ([`LivePipeline::poll`]).
        for (leaf, _) in &planner.leaves[pipeline] {
            constants.push(leaf.clone());
        }
        // A pipeline notified of arrivals takes no package but theirs and its ranges', so
        // a pipeline it reads whose pushes arrive as its own keys brings rows no arrival
        // names.
        {
            let everything = Projection::Everything;
            // The region of the pipeline's input its live ranges bring.
            let arrived_region = leaves
                .iter()
                .flat_map(|leaf| probe(&leaf.consumer, PipelineId(pipeline), &everything, pipeline))
                .fold(input.empty_guard(), |region, arrival| {
                    region.union(&rows_named_in(&input, &arrival.guard))
                });
            // What the arrivals, the pushes of the pipelines it reads and its constant
            // domains name.
            let mut named = constants
                .iter()
                .flat_map(|leaf| probe(leaf, PipelineId(pipeline), &everything, pipeline))
                .fold(arrived_region.clone(), |named, arrival| {
                    named.union(&rows_named_in(&input, &arrival.guard))
                });
            for &read in &planner.reads[pipeline] {
                let (pusher, _, _) = pushing_end(&mut reach, PipelineId(read));
                named = probe(&pusher, PipelineId(read), &everything, pipeline)
                    .into_iter()
                    .fold(named, |named, arrival| {
                        named.union(&rows_named_in(&input, &arrival.guard))
                    });
            }
            // A record of values is read field by field, so a field nothing above names,
            // whose values its own chain computes as a constant's are, is read once at the
            // start.
            let named = starts.iter().fold(named, |named, start| named.union(start));
            let unnamed = unnamed_fields(&input, named);
            if !unnamed.is_empty() {
                starts.push(unnamed);
            }
        }
        planned[pipeline].live = true;
        live.push(LivePipeline::new(
            PipelineId(pipeline),
            leaves.clone(),
            constants,
            input,
            starts,
            at_close,
        ));
    }
    // Over a live source a `main` output sends each package's answer as it consumes it, since
    // the run finishes it only once every source yields everything. A run with no live source
    // finishes it once its input is whole, so it merges its packages' answers until then and
    // sends one terminal answer.
    if !live.is_empty() {
        for ((_, _, entry), breaker) in targets.iter().zip(&sink_breakers) {
            if let TargetEntry::Main(_) = entry {
                breaker.send_each_package();
            }
        }
    }
    // Initialize every planned breaker before any package executes.
    for pipeline in 0..planner.names.len() {
        reach(PipelineId(pipeline), &mut |breaker, _| breaker.begin_run());
    }
    for (id, plan) in planned.iter_mut().enumerate() {
        reach(PipelineId(id), &mut |breaker, at| {
            if breaker.poll_at_start() {
                plan.started = true;
                start_regions.remove(&id);
                dispatcher.queue_for(PipelineId(id), &breaker.input_tiling(at).universal_guard());
            }
        });
    }
    let inherited = Landing::inherited_arrivals(&dispatcher, &planner.inherited)
        .into_iter()
        // A finite source starts with its whole input when the dispatcher starts it.
        .filter(|a| !dispatcher.is_source(a.pipeline) || planned[a.pipeline.0].live);
    for (pipeline, guard) in startup_packages(&dispatcher, &start_regions, inherited) {
        dispatcher.queue_for(pipeline, &guard);
    }
    order_inputs_of_ordered_breakers(&mut dispatcher, &mut reach);
    let workers = worker_pool(&mut dispatcher, workers, |p| match &planner.located[p] {
        Located::Chain(handle) => worker_breaker(handle.clone()),
        Located::Sink(sink) => worker_breaker(sink_breakers[*sink].clone()),
        Located::Store { store, .. } => WorkerPipeline::Store(store.clone(), InputId::ONLY),
    });
    in_a_run(|| replay_retained(&dispatcher, &mut reach));
    let done = thread::scope(|scope| {
        let threads = workers.start(scope, &dispatcher);
        // Caught so a worker's panic, which failed the run first, is the one resumed: the
        // coordinator can go on to panic over the state the worker left.
        let coordinator = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            // A panic here fails the run, so the workers stop rather than wait for the coordinator.
            let _coordinator = dispatcher.worker();
            in_a_run(|| match live.is_empty() {
                true => {
                    drive(&dispatcher, &mut reach, &workers, observer);
                    true
                }
                false => drive_live(&dispatcher, &mut reach, &workers, &mut live, observer),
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
        true => Ended::Done(planned),
        false => {
            // The next run plans the graph afresh and places what it reaches.
            unplace(&planner.placements, targets);
            // The next run builds new sink breakers, so each releases its sends here.
            for breaker in &sink_breakers {
                breaker
                    .settle_at_pause()
                    .map_err(|failed| Refused(failed.to_string()))?;
            }
            Ended::Paused(planned)
        }
    })
}

/// Publish retained output to the new plan's readers before any pipeline can claim work.
fn replay_retained(dispatcher: &Dispatcher, reach: &mut Reach<'_>) {
    for id in 0..dispatcher.infos.len() {
        if dispatcher.infos[id].readers.is_empty() {
            continue;
        }
        let pipeline = PipelineId(id);
        let mut pushes = dispatcher.pushes(pipeline);
        reach(pipeline, &mut |breaker, _| {
            if let Some(producer) = breaker.as_producer() {
                pushes.push_final(producer);
            }
        });
        dispatcher.land(pushes);
    }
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

/// Start a finite source with the part of its input that its breaker still reads after recovery.
fn start_finite_source(dispatcher: &Dispatcher, reach: &mut Reach<'_>, pipeline: PipelineId) {
    let mut input = None;
    reach(pipeline, &mut |breaker, at| {
        input = Some((breaker.input_tiling(at), breaker.input_released(at)));
    });
    let (input, released) = input.expect("a planned source has a breaker input");
    dispatcher.start_source(pipeline, &input, &released);
}

fn drive(
    dispatcher: &Dispatcher,
    reach: &mut Reach<'_>,
    workers: &WorkerPool,
    observer: &mut dyn RunObserver,
) {
    for pipeline in 0..dispatcher.infos.len() {
        if dispatcher.is_source(PipelineId(pipeline)) {
            start_finite_source(dispatcher, reach, PipelineId(pipeline));
        }
    }
    loop {
        match claim_until_quiescent(dispatcher, reach, workers, observer) {
            Claimed::Done | Claimed::Failed => return,
            Claimed::Quiescent {
                generation,
                settling,
            } if settling || dispatcher.changed_since(&generation) => {
                thread::sleep(std::time::Duration::from_millis(1));
            }
            Claimed::Quiescent { .. } => {
                panic!("a finite run reached quiescence with unfinished pipelines")
            }
        }
    }
}

/// Consume and finish what the dispatcher hands out, on the coordinator or through the
/// `workers`, until every pipeline has finished, the run has failed, or the run is
/// quiescent. A quiet pass has no claimable work, active handlers or pending publication, and
/// its generation still matches the claim. [`drive`] runs this once for a batch
/// and [`drive_live`] runs it between polls.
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
            Next::Package(package) => {
                workers.consume_on_coordinator(dispatcher, package, &mut claim_reach);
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
/// runs nothing and leaves nothing placed. An entry left placed takes a delivery as a package of a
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

/// How a pipeline takes its packages, which [`plan_edges`] plans its edges by.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Consumes {
    /// What the pipelines it reads push, as its edges' probes plan.
    Pushes,
    /// What the pipelines it reads push, as for [`Pushes`](Self::Pushes), one package at a time in
    /// queue order. Stores decide their positions in order.
    InOrder,
}

/// The dispatcher over the pipelines `reads` describes, with every pipeline that reads another
/// queued for the rows its pushes bring, reading its input whole where a pipeline it reads reaches
/// it along no route, and the regions no push names,
/// which the caller queues at the start ([`startup_packages`]) once no pipeline is still to take
/// arrivals: [`Dispatcher::take_arrivals`] requires that no queue holds a package
/// ([`run_program`] says how). `arrivals` says whether a
/// pipeline takes a live source's arrivals beside the pipelines it reads
/// ([`Dispatcher::take_arrivals`]). `kinds` describes how each pipeline consumes packages.
pub(super) fn plan_edges(
    reads: &[Vec<usize>],
    names: &[String],
    leaves: &[Vec<RangeLeaf>],
    arrivals: &[bool],
    kinds: &[Consumes],
    morsel_rows: usize,
    reach: &mut Reach<'_>,
) -> (Dispatcher, Vec<Planned>, Starts) {
    let mut dispatcher = Dispatcher::new(reads.to_vec(), morsel_rows);
    // A store decides its positions in order; its commits are serial.
    for (pipeline, kind) in kinds.iter().enumerate() {
        if matches!(kind, Consumes::InOrder) {
            dispatcher.order(PipelineId(pipeline));
        }
    }
    let mut planned: Vec<Planned> = names
        .iter()
        .map(|name| Planned {
            #[cfg(test)]
            worker_claims: 0,
            #[cfg(test)]
            workers_used: 0,
            #[cfg(test)]
            incremental_claims: 0,
            name: name.clone(),
            follows: Vec::new(),
            started: false,
            live: false,
            held: false,
        })
        .collect();
    let mut starts = Starts::new();
    for (reader, read) in reads.iter().enumerate() {
        if read.is_empty() {
            continue;
        }
        if arrivals[reader] {
            dispatcher.take_arrivals(PipelineId(reader));
            planned[reader].held = true;
        }
        let mut input = None;
        reach(PipelineId(reader), &mut |breaker, at| {
            input = Some(breaker.input_tiling(at))
        });
        let input = input.expect("a reach calls the breaker it reaches");
        dispatcher.consumes_input(PipelineId(reader), input.clone());
        // An arrival is a region of the entry it reaches, which may stand for another of the
        // breaker's inputs, as a loop's seed does, or beneath a chain that reshapes this one; it
        // names these rows (`rows_named_in`).
        let changed = |arrival: Arrival| Some(rows_named_in(&input, &arrival.guard));
        // What the pushes of the pipelines it reads name of its input, `None` before any.
        let mut pushed: Option<TileGuard> = None;
        // Whether a pipeline it reads pushes along no route to it, so it reads that one by pull.
        let mut unreached = false;
        for &read in read {
            let (pusher, _, one) = pushing_end(reach, PipelineId(read));
            let reached = !routes_to(&pusher, &one, reader).is_empty();

            dispatcher.plan_route(PipelineId(reader), PipelineId(read), reached);
            if !reached {
                unreached = true;
                continue;
            }
            let named = probe(&pusher, PipelineId(read), &Projection::Everything, reader)
                .into_iter()
                .filter_map(changed)
                .fold(input.empty_guard(), |names, rows| names.union(&rows));
            pushed = Some(match pushed {
                Some(before) => before.union(&named),
                None => named,
            });
        }
        // What the ranges beneath it bring that no push names, which the run queues it at the
        // start.
        let left = leaves[reader]
            .iter()
            .flat_map(|(leaf, _)| probe(leaf, PipelineId(read[0]), &Projection::Everything, reader))
            .filter_map(changed)
            .fold(input.empty_guard(), |left, rows| {
                left.union(&match &pushed {
                    Some(pushed) => guard_minus(&rows, pushed),
                    None => rows,
                })
            });
        // A record of values is read field by field, so a field no push and no range names, whose
        // values its own chain computes as a constant's are, is read once at the start.
        let left = left.union(&unnamed_fields(
            &input,
            leaves[reader]
                .iter()
                .flat_map(|(leaf, _)| {
                    probe(leaf, PipelineId(read[0]), &Projection::Everything, reader)
                })
                .filter_map(changed)
                .fold(
                    pushed.clone().unwrap_or_else(|| input.empty_guard()),
                    |named, rows| named.union(&rows),
                ),
        ));
        // A pipeline it reads by pull brings no row of its own, and neither does a reader nothing
        // pushes to and no range reaches, so such a reader is queued every row of its input at
        // the start.
        let left = match !arrivals[reader] && (unreached || (pushed.is_none() && left.is_empty())) {
            true => input.universal_guard(),
            false => left,
        };
        // Every reader takes the rows its pushes and its start bring, and reads each row once. A
        // pipeline that takes arrivals is queued its rows as its sources yield them, and any other
        // is queued at the start the rows no push brings, one package per morsel as a source's
        // input is ([`seed_within`]): a breaker that steps once per package, as a transaction's
        // drive emits one item per step, takes one step per morsel.
        if !planned[reader].held {
            planned[reader].held = true;
        }
        if !arrivals[reader] && !left.is_empty() {
            planned[reader].started = true;
            starts.insert(reader, left);
        }
    }
    (dispatcher, planned, starts)
}

/// The fields of a record of values that no push, arrival or range names. Recurse through nested
/// products: an arrival naming one subfield does not supply the constant-valued siblings.
/// Within a collection, the named region determines which positions arrive; this rule adds
/// no positions to it.
fn unnamed_fields(input: &Tiling, named: TileGuard) -> TileGuard {
    fn remaining(tiling: &Tiling, named: &Projection) -> Projection {
        let Tiling::Record(fields) = tiling else {
            return Projection::Nothing;
        };
        let fields = fields
            .iter()
            .map(|(name, field)| {
                let named = named.field(name);
                let projection = if named == Projection::Nothing {
                    Projection::Everything
                } else {
                    remaining(field, &named)
                };
                (name.clone(), projection)
            })
            .collect();
        Projection::fields(fields, Projection::Nothing)
    }
    if !matches!(input, Tiling::Record(_)) {
        return input.empty_guard();
    }
    let named = Projection::of(&named)
        .unwrap_or_else(|why| panic!("what reaches a record's entry is a projection: {why}"));
    remaining(input, &named).guard(input)
}

/// The regular start region of each reader, before cutting it into morsels.
type Starts = std::collections::BTreeMap<usize, TileGuard>;

/// Each root reader takes its inherited completion once, followed by its regular start morsels.
/// Scope bodies supply only regular starts here. Their external arrivals go through their intake.
fn startup_packages<'a>(
    dispatcher: &'a Dispatcher,
    starts: &'a Starts,
    arrivals: impl IntoIterator<Item = Arrival>,
) -> impl Iterator<Item = (PipelineId, TileGuard)> + 'a {
    let mut inherited = Starts::new();
    for Arrival { pipeline, guard } in arrivals {
        let rows = dispatcher.rows_named(pipeline.0, &guard);
        inherited
            .entry(pipeline.0)
            .and_modify(|g| *g = g.union(&rows))
            .or_insert(rows);
    }
    let uncovered = inherited.into_iter().filter_map(|(id, rows)| {
        let rows = match starts.get(&id) {
            Some(start) => guard_minus(&rows, start),
            None => rows,
        };
        (!rows.is_empty()).then_some((PipelineId(id), rows))
    });
    uncovered.chain(starts.iter().flat_map(|(&id, start)| {
        let input = dispatcher.infos[id]
            .input
            .as_ref()
            .expect("a planned start has a breaker input");
        seed_within(input, start, dispatcher.morsel_rows)
            .into_iter()
            .map(move |guard| (PipelineId(id), guard))
    }))
}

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
#[cfg_attr(test, derive(Debug))]
pub struct Planned {
    /// Claims the worker pool consumed, for the pool's tests.
    #[cfg(test)]
    pub worker_claims: usize,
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
    /// Whether the run queued it a region at the start: what the ranges under it (`IterateExtent`)
    /// bring, less what the pushes of the pipelines it reads name.
    pub started: bool,
    /// Whether the run notifies it of what a live source yields.
    pub live: bool,
    /// Whether it takes its rows from the pushes of the pipelines it reads.
    pub held: bool,
}

/// The consumer `pipeline`'s breaker pushes to, and whether its output has keys of its own, which
/// an operator on a path to a reader can widen: a push of one value is `Everything`.
fn pushing_end(
    reach: &mut Reach<'_>,
    pipeline: PipelineId,
) -> (SharedConsumer, bool, Vec<Projection>) {
    let mut end = None;
    reach(pipeline, &mut |breaker, _| {
        let producer = breaker.as_producer().unwrap_or_else(|| {
            panic!(
                "pipeline {} is read, so its breaker is a producer",
                pipeline.0
            )
        });
        // A store is keyed by its positions, which a transaction store pushes as it decides them.
        let keyed = matches!(
            producer.tiling(),
            Tiling::DataFunction { .. } | Tiling::Store { .. }
        );
        end = Some((
            producer.base().downstream.clone(),
            keyed,
            pushes_of(producer.tiling()),
        ));
    });
    let (downstream, keyed, pushed) = end.expect("a reach calls the breaker it reaches");
    let downstream = downstream.unwrap_or_else(|| {
        panic!(
            "pipeline {} is read, so its breaker pushes to a consumer",
            pipeline.0
        )
    });
    (downstream, keyed, pushed)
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

/// Push `region` of an IterateExtent's domain, held in `pipeline`'s chain, through `consumer`, the
/// IterateExtent's consumer ([`Landing::push`]), and return the region of `pipeline`'s own input
/// it reaches.
fn push_region(
    dispatcher: &Dispatcher,
    consumer: &SharedConsumer,
    pipeline: PipelineId,
    region: &Projection,
) -> Vec<TileGuard> {
    let mut landing = Landing::push(dispatcher, pipeline);
    crate::interpreter::notifications::notify_shared(consumer, region, &mut landing);
    landing.own_arrivals()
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
    /// Per pipeline, the ranges in its chain (`ProducerBase::leaf`), above every breaker beneath
    /// it.
    leaves: Vec<Vec<RangeLeaf>>,
    /// Per pipeline, the ranges over a live source in its chain, above every breaker beneath it.
    live: Vec<Vec<LiveLeaf>>,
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
    /// The ranges above those breakers (`ProducerBase::leaf`).
    leaves: Vec<RangeLeaf>,
    /// The constant collections above those breakers that are no function operand: producers
    /// with no input and keys of their own that keep no consumer, so no probe names their keys.
    unprobed: Vec<String>,
    /// The ranges over a live source above those breakers.
    live: Vec<LiveLeaf>,
}

/// A range over a static extent (`ProducerBase::leaf`): its consumer, and the pushes a route walk
/// of it stands for ([`pushes_of`] of its output), so a widening on its way reads as one.
pub(super) type RangeLeaf = (SharedConsumer, Vec<Projection>);

/// A live iteration range: its consumer and the full extent whose complete region is announced.
#[derive(Clone)]
pub(super) struct LiveLeaf {
    pub(super) consumer: SharedConsumer,
    pub(super) extent: Extent,
}

impl LiveLeaf {
    /// One position of this range for tracing its notification route during planning.
    fn probe_region(&self) -> Projection {
        fn probe(extent: &Extent) -> Predicate {
            match extent {
                Extent::Record(fields) => Predicate::record(
                    fields
                        .iter()
                        .map(|(name, extent)| (name.clone(), probe(extent)))
                        .collect(),
                ),
                Extent::Union(arms) => {
                    Predicate::over_every_tag(arms.map(|_, extent| probe(extent)))
                }
                Extent::DataSourceDomain(_) => Predicate::point(Value::UInt(0)),
                _ => Predicate::True,
            }
        }
        Projection::admitting(probe(&self.extent))
    }
}

pub(super) type LiveSource = Arc<RwLock<dyn DataSourceDomainExtentImpl>>;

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
            below.live.extend(under.live);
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
        let sources = producer.data_sources();
        let extent = producer.tiling().domain_extent();
        if sources.iter().any(|source| {
            source
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .element_extent()
                != Extent::Base(BaseType::UInt)
        }) {
            self.refuse(format!(
                "{} ranges over a live source without UInt positions",
                producer.name()
            ));
            return Beneath::default();
        }
        let (leaf, live) = match (leaf, extent) {
            (Some(consumer), Some(extent)) if !sources.is_empty() => {
                (None, Some(LiveLeaf { consumer, extent }))
            }
            (leaf, _) => (leaf, None),
        };
        below.live.extend(live);
        let Some(_) = producer.as_breaking() else {
            below
                .leaves
                .extend(leaf.map(|consumer| (consumer, pushes_of(producer.tiling()))));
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
            below.live.extend(found.live);
        });
        for &(dep, direct) in &below.pipelines {
            if direct {
                self.direct.push((dep, id));
            }
        }
        self.reads[id] = below.pipelines.into_iter().map(|(dep, _)| dep).collect();
        self.leaves[id] = below.leaves;
        self.live[id] = below.live;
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
        self.live.push(below.live);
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

fn lands_as_morsels(consumer: &SharedConsumer, pipeline: PipelineId, pieces: &[Predicate]) -> bool {
    let landed = |piece: &Predicate| -> Option<TileGuard> {
        let mut landing = Landing::probe(pipeline);
        crate::interpreter::notifications::notify_shared(
            consumer,
            &Projection::admitting(piece.clone()),
            &mut landing,
        );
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
        (Some(first), Some(second)) => first.intersect(&second).is_empty(),
        _ => false,
    }
}

/// Whether packages of `breaker`'s pipeline run beside each other: the breaker consumes
/// concurrently ([`Breaker::consumes_concurrently`]) and its input is keyed by ordered keys. A
/// package names keys at any level of the input, since every producer answers a projection at every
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

/// Arrivals delivered to one pipeline between dispatcher drains.
struct LivePipeline {
    pipeline: PipelineId,
    /// Each range and the keys it has already delivered.
    leaves: Vec<(LiveLeaf, Predicate)>,
    /// The consumers of the pipeline's own IterateExtents over domains no source holds, each of
    /// which pushes its whole domain with the first poll, and none after.
    constants: Vec<SharedConsumer>,

    /// The pipeline's breaker's input, which a notification is a guard of.
    input: Tiling,
    /// The regions the pipeline's own ranges bring, which no live source yields and no arrival
    /// names: notified with the first poll, and empty after.
    starts: Vec<TileGuard>,
    /// The regions a source brings whose arrivals reach no entry of the pipeline, as a loop's
    /// drive reads a source nested in its own: nothing tells the pipeline of them as they arrive,
    /// so they are notified once every source yields everything.
    at_close: Vec<TileGuard>,
    closed: bool,
}

impl LivePipeline {
    fn new(
        pipeline: PipelineId,
        leaves: Vec<LiveLeaf>,
        constants: Vec<SharedConsumer>,

        input: Tiling,
        starts: Vec<TileGuard>,
        at_close: Vec<TileGuard>,
    ) -> Self {
        Self {
            at_close,
            pipeline,
            leaves: leaves
                .into_iter()
                .map(|leaf| (leaf, Predicate::False))
                .collect(),
            constants,

            input,
            starts,
            closed: false,
        }
    }

    /// Notify `dispatcher`'s pipeline of what each range's sources yield beyond what it was
    /// notified of, as [`Notifies`] says, and close it once every source yields everything.
    /// `reach` reaches the pipeline's breaker. Answers whether a source yielded more or the
    /// pipeline closed.
    fn poll(&mut self, dispatcher: &Dispatcher, reach: &mut Reach<'_>) -> bool {
        if self.closed {
            return false;
        }
        let mut changed = !self.starts.is_empty() || !self.constants.is_empty();
        let mut arrivals = self.input.empty_guard();
        for start in std::mem::take(&mut self.starts) {
            arrivals = arrivals.union(&start);
        }
        for constant in std::mem::take(&mut self.constants) {
            for guard in push_region(
                dispatcher,
                &constant,
                self.pipeline,
                &Projection::Everything,
            ) {
                arrivals = arrivals.union(&guard.closed_over(&self.input));
            }
        }
        let mut complete = true;
        // What the pipeline's own ranges newly yielded, one guard per morsel its source cut.
        let mut morsels: Vec<TileGuard> = Vec::new();
        for (leaf, notified) in &mut self.leaves {
            let yielded = leaf.extent.complete_region();
            debug_assert!(
                notified.minus(&yielded).is_false(),
                "a source's yield only grows: it yields {yielded:?}, short of {notified:?}"
            );
            complete &= yielded.is_true();
            let fresh = yielded.minus(notified);
            if fresh.is_false() {
                continue;
            }
            changed = true;
            // The pipeline's own range takes the fresh keys in the morsels its source cuts them
            // into, each pushed on its own, so the pipeline's packages are those morsels.
            let pieces = leaf.extent.morsels(&fresh, dispatcher.morsel_rows);
            // Pieces that land on one region of the pipeline's input would run one at a time, each
            // releasing what the others still read, so such a range's keys are pushed whole.
            let pieces = match !lands_as_morsels(&leaf.consumer, self.pipeline, &pieces) {
                true => vec![fresh.clone()],
                false => pieces,
            };
            // The fresh keys are pushed through the range's consumer whatever the pipeline takes of
            // them, so an operator that pairs them with another input's rows records them.
            // Only the pipeline's own entry lands guards of its input, so only those are collected.
            let delivered: Vec<TileGuard> = pieces
                .iter()
                .map(|piece| {
                    let landed = push_region(
                        dispatcher,
                        &leaf.consumer,
                        self.pipeline,
                        &Projection::admitting(piece.clone()),
                    );
                    landed
                        .iter()
                        .fold(self.input.empty_guard(), |morsel, guard| {
                            morsel.union(guard)
                        })
                })
                .collect();
            morsels.extend(delivered.into_iter().filter(|morsel| !morsel.is_empty()));
            *notified = yielded;
        }
        if complete {
            for region in std::mem::take(&mut self.at_close) {
                arrivals = arrivals.union(&region);
            }
        }
        // Each poll announces what its ranges newly yielded, morsel by morsel, and the first poll
        // also what its constants and starts bring.
        if !arrivals.is_empty() {
            notify_unreleased(dispatcher, reach, self.pipeline, &arrivals);
        }
        // Two ranges of one pipeline, as the two sides of a join are, can deliver the same rows,
        // and two packages naming a row read it twice when they run at once. Each morsel is
        // queued less what the poll queued before it.
        let mut queued = arrivals;
        let morsels: Vec<TileGuard> = morsels
            .into_iter()
            .filter_map(|morsel| {
                let fresh = guard_minus(&morsel, &queued);
                queued = queued.union(&morsel);
                (!fresh.is_empty()).then_some(fresh)
            })
            .collect();
        for morsel in &morsels {
            notify_unreleased(dispatcher, reach, self.pipeline, morsel);
        }
        if complete {
            dispatcher.close(self.pipeline);
            self.closed = true;
            changed = true;
        }
        changed
    }
}

/// Queue the part of the announced region the pipeline still reads.
fn notify_unreleased(
    dispatcher: &Dispatcher,
    reach: &mut Reach<'_>,
    pipeline: PipelineId,
    announced: &TileGuard,
) {
    let mut pending = None;
    reach(pipeline, &mut |breaker, input| {
        pending = unreleased(
            announced,
            &breaker.input_released(input),
            &breaker.input_tiling(input),
        );
    });
    if let Some(pending) = pending {
        dispatcher.notify(pipeline, &pending);
    }
}

/// [`drive`] over a run with source pipelines over live sources (`live`). The other sources
/// start whole. Each pass polls the live sources
/// (`DataSourceDomainExtentImpl::check_for_new_data`), notifies each live pipeline of what they
/// yield ([`LivePipeline::poll`]), and runs until nothing is claimable, then tells `observer`
/// (`RunObserver::drained`). Answers `false` where the observer ended the run, and `true` once
/// every pipeline has finished.
fn drive_live(
    dispatcher: &Dispatcher,
    reach: &mut Reach<'_>,
    workers: &WorkerPool,
    live: &mut [LivePipeline],
    observer: &mut dyn RunObserver,
) -> bool {
    for (pipeline, info) in dispatcher.infos.iter().enumerate() {
        if info.reads.is_empty() && !live.iter().any(|at| at.pipeline.0 == pipeline) {
            start_finite_source(dispatcher, reach, PipelineId(pipeline));
        }
    }
    loop {
        let mut sources: Vec<LiveSource> = Vec::new();
        for (leaf, _) in live.iter().flat_map(|at| &at.leaves) {
            leaf.extent.for_each_source(&mut |source| {
                if !sources.iter().any(|seen| Arc::ptr_eq(seen, source)) {
                    sources.push(source.clone());
                }
            });
        }
        for source in &sources {
            source
                .write()
                .unwrap_or_else(PoisonError::into_inner)
                .check_for_new_data();
        }
        observer.polled();
        let mut changed = false;
        for at in live.iter_mut() {
            if at.poll(dispatcher, reach) {
                changed = true;
            }
        }
        match claim_until_quiescent(dispatcher, reach, workers, observer) {
            Claimed::Done => return true,
            Claimed::Failed => return false,
            Claimed::Quiescent {
                generation,
                settling,
            } => assert!(
                live.iter().any(|at| !at.closed)
                    || settling
                    || dispatcher.changed_since(&generation),
                "a run whose live pipelines have all closed has a pipeline that may finish"
            ),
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
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
            let before = MORSELS_SEEDED.with(Cell::get);
            run_program_durably(
                &mut program,
                1,
                Arc::new(Collected::default()),
                committer,
                0,
                &mut || {},
            )
            .unwrap();
            MORSELS_SEEDED.with(Cell::get) - before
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
        first.release(left_at_seven.guard(&tiling));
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
    fn startup_names_the_unreached_fields_inside_a_nested_product() {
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
        let pushed = Projection::of_field("a", Projection::of_field("y", Projection::Everything))
            .union(&Projection::of_field("b", Projection::Everything));
        let expected = Projection::of_field("a", Projection::of_field("x", Projection::Everything));
        assert_eq!(
            unnamed_fields(&input, pushed.guard(&input)),
            expected.guard(&input)
        );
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
        let mut dispatcher = Dispatcher::new(vec![vec![], vec![0], vec![0]], 2);
        dispatcher.consumes_input(PipelineId(1), input.clone());
        dispatcher.consumes_input(PipelineId(2), input);
        let starts = Starts::from([(1, keys(&[1, 2, 3, 4])), (2, keys(&[5]))]);
        let arrival = |id, values: &[u64]| Arrival {
            pipeline: PipelineId(id),
            guard: keys(values),
        };
        let arrivals = [
            arrival(1, &[0, 2, 5]),
            arrival(2, &[5]),
            arrival(1, &[3, 5, 6]),
        ];
        let packages: Vec<_> = startup_packages(&dispatcher, &starts, arrivals)
            .map(|(reader, guard)| (reader.0, guard))
            .collect();
        assert_eq!(
            packages,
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
        let output = Arc::new(SinkBreaker::new(
            Arc::new(RwLock::new(Some(reader))),
            Arc::new(SendTile(sent)),
        ));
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
        let mut live = [LivePipeline::new(
            source,
            vec![],
            vec![],
            tiling,
            vec![],
            vec![],
        )];
        in_a_run(|| replay_retained(&dispatcher, &mut reach));
        assert_eq!(
            dispatcher.states[sink.0].queue.reserved(),
            1,
            "retained output is queued before workers start"
        );
        thread::scope(|threads| {
            let handles = workers.start(threads, &dispatcher);
            let _coordinator = dispatcher.worker();
            assert!(in_a_run(|| drive_live(
                &dispatcher,
                &mut reach,
                &workers,
                &mut live,
                &mut Idle(&mut || panic!("an exhausted source finishes on its first poll"))
            )));
            WorkerPool::join(handles);
        });
        assert!(live[0].closed);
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
            panic!("a busy seed package leaves the peer finish claimable");
        };
        assert_eq!(pipeline, peer);
        drop(peer_claim);
        dispatcher.finish(dispatcher.pushes(peer));
        drop(transition);

        let (Next::Package(package), Some(claim)) = next() else {
            panic!("the seed package becomes eligible")
        };
        assert_eq!(package.pipeline, seed);
        assert!(store.try_write().is_err());
        drop(claim);
        dispatcher.acknowledge(package);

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
    fn a_ready_store_package_survives_a_foreign_borrow() {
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
                "a queued store package keeps the run active"
            );
            drop(foreign);
            assert!(
                dispatcher.changed_since(&generation),
                "the foreign unlock wakes the claimant"
            );
            let (Next::Package(package), (Some(claim), _activity)) = next() else {
                panic!("the queued store package can be claimed after the unlock");
            };
            assert_eq!(package.pipeline, pipeline);
            drop(claim);
            dispatcher.acknowledge(package);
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
