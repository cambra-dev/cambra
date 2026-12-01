//! The planner that runs a compiled program through the dispatcher: it reads the pipelines off
//! the program's producer chains, plans each edge between two of them, and drives the run on
//! the calling thread. See `src/interpreter/design-dispatcher.md`, "Running a compiled program".

use std::ops::ControlFlow;
use std::sync::Arc;
use std::sync::{PoisonError, RwLock};

use smol_str::SmolStr;

use super::loop_scope::{self, Body, Member, induction};
use super::scope::{Scope, ScopePipeline, ScopeSteps};
use super::transaction_scope::WriterPhase;
use super::workers::{WorkerBreaker, WorkerPipeline, WorkerPool, WorkerTarget};
use super::*;
use crate::ccl::context::CompiledProgram;
use crate::interpreter::CurryLevel;
use crate::interpreter::sinks::ProducerSlot;
use crate::interpreter::tile_operators::StoreCell;
use crate::interpreter::tiling::Tile;
use crate::interpreter::{BaseType, DataSink, DataSourceDomainExtentImpl, Extent};

/// Run `program`'s pipelines through a dispatcher of `morsel_rows` on the calling thread.
/// The breakers are the producers in the chains under its sinks' producers and its `main` output's that are pipeline
/// breakers (`TileProducer::as_breaking_mut`), each store a reader slot reaches, and each sink's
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
/// An induction store exposes concrete run control (`TileProducer::as_induction_store_mut`).
/// Request and ordered store-step pipelines target that same producer, whose body pipelines
/// share the run's dispatcher. The planner first configures each scoped body with local indices,
/// then appends those graph configurations with global pipeline IDs. Cross-scope dependencies are
/// represented by scope request pipelines; body entries accept pushes only from their own body.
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

/// [`run_program_polling`] handing `main` the answers of the `main` output (`SinkBreaker::main`):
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
    run_observed(program, morsel_rows, workers, main, |_, _| {
        Ok(Box::new(Idle(on_idle)))
    })
}

/// [`run_program_into`] as a durable run over `store`, which holds the checkpoints of the program
/// whose text digests to `text`: the run restores the graph from the store's records and goes on
/// from there, and writes each breaker's record as its operations end
/// (`crate::interpreter::durability`). The run steps after each package or finish the coordinator
/// runs and at each drained boundary (`DurableRun::step`).
///
/// # Errors
///
/// Where the store refuses the run (another program, a fence) or a write during it, and where the
/// run itself is refused.
pub(crate) fn run_program_durably(
    program: &mut CompiledProgram,
    morsel_rows: usize,
    main: Arc<dyn DataSink>,
    store: Arc<dyn crate::interpreter::durability::CheckpointStore>,
    text: u64,
    on_idle: &mut dyn FnMut(),
) -> Result<Vec<Planned>, Refused> {
    let failed = std::rc::Rc::new(std::cell::RefCell::new(None));
    let result = run_observed(
        program,
        morsel_rows,
        default_workers(),
        main,
        |roots, handed| {
            let durable_run =
                crate::interpreter::durability::DurableRun::start(store, text, roots, handed)
                    .map_err(|refused| {
                        Refused(format!("the checkpoint store refuses the run: {refused}"))
                    })?;
            Ok(Box::new(Durable {
                durable_run,
                roots: roots.to_vec(),
                on_idle,
                failed: failed.clone(),
            }))
        },
    );
    if let Some(failed) = failed.borrow_mut().take() {
        return Err(Refused(format!("the durable run stopped: {failed}")));
    }
    result
}

/// [`run_program_durably`]'s observer: it steps the durability after each step and at each drained
/// boundary, and ends the run at the first drained boundary after the store refuses a write. The
/// gates hold every release from that refusal on, so the run makes nothing durable it should not.
struct Durable<'a> {
    durable_run: crate::interpreter::durability::DurableRun,
    roots: Vec<ProducerSlot>,
    on_idle: &'a mut dyn FnMut(),
    failed: std::rc::Rc<std::cell::RefCell<Option<crate::interpreter::durability::StoreError>>>,
}

impl Durable<'_> {
    fn step(&mut self) {
        if self.failed.borrow().is_some() {
            return;
        }
        if let Err(refused) = self.durable_run.step(&self.roots) {
            *self.failed.borrow_mut() = Some(refused);
        }
    }
}

impl RunObserver for Durable<'_> {
    fn drained(&mut self, changed: bool) -> ControlFlow<()> {
        self.step();
        if self.failed.borrow().is_some() {
            return ControlFlow::Break(());
        }
        if !changed {
            (self.on_idle)();
        }
        ControlFlow::Continue(())
    }

    fn stepped(&mut self) {
        self.step();
    }
}

/// Run the outputs of `program` with `workers` workers, observed by what `observe` makes of the
/// run's roots and of each root's handed flag
/// ([`DurableRun::start`](crate::interpreter::durability::DurableRun::start) takes both).
fn run_observed<'o>(
    program: &mut CompiledProgram,
    morsel_rows: usize,
    workers: usize,
    main: Arc<dyn DataSink>,
    observe: impl FnOnce(
        &[ProducerSlot],
        Vec<Option<Arc<AtomicBool>>>,
    ) -> Result<Box<dyn RunObserver + 'o>, Refused>,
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
                main.clone(),
                TargetEntry::Main(placement, Arc::default()),
            ));
        }
    }
    let returned = MainGivenBackOnUnwind {
        outputs: &mut program.outputs,
        taken: taken.clone(),
    };
    let roots: Vec<ProducerSlot> = targets.iter().map(|(slot, ..)| slot.clone()).collect();
    let handed = targets
        .iter()
        .map(|(.., entry)| match entry {
            TargetEntry::Main(_, handed) => Some(handed.clone()),
            TargetEntry::Sink(consumer) => Some(consumer.handed_terminal()),
        })
        .collect();
    let result = observe(&roots, handed).and_then(|mut observer| {
        run_targets(&targets, morsel_rows, workers, &mut *observer).and_then(|ended| match ended {
            Ended::Done(planned) => Ok(planned),
            Ended::Paused(_) => Err(Refused("the run stopped at a drained boundary".to_owned())),
        })
    });
    drop(returned);
    if let Some((at, slot)) = &taken {
        let producer = slot.write().unwrap_or_else(PoisonError::into_inner).take();
        debug_assert!(
            result.is_err()
                || producer
                    .as_ref()
                    .is_some_and(|producer| producer.obsolete_guard().is_universal()),
            "a run that returns has released the `main` output's producer whole, so the driver \
             pulls nothing more of it"
        );
        program.outputs[*at].producer = producer;
    }
    let planned = result?;
    complete_sinks(&targets);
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
/// Producers answer from completed breakers and are released whole.
fn complete_sinks(targets: &[RunTarget]) {
    for (_, _, entry) in targets {
        if let TargetEntry::Sink(consumer) = entry {
            consumer.complete();
        }
    }
}

/// What a run's driver is told at a run's boundaries, on the run's thread, inside the run
/// (`dispatcher::in_a_run`): a pass of a run over live sources polls them, then runs until nothing
/// is claimable. A run with no live source is told of each step, and drains only where a durable
/// run's transaction store waits for a durable batch (`Execution::drive`).
pub trait RunObserver {
    /// The pass has polled its live sources and notified no pipeline yet.
    fn polled(&mut self) {}
    /// No package or finish is claimed and incomplete, and none is claimable. `changed` says
    /// whether the pass notified a pipeline or closed one. `Break` ends the run here.
    ///
    /// A durable run's observer steps here (`DurableRun::step`). A run whose transaction stores
    /// wait for a durable batch can drain with every live source closed, and only a step tells the
    /// stores that a batch has become durable (`Execution::publish_durable_commits`).
    fn drained(&mut self, changed: bool) -> ControlFlow<()>;
    /// The coordinator has run a top-level package or finish. It holds no operator, though a
    /// worker may, and a loop's or a transaction's open request may be open. A durable run
    /// checkpoints here (`DurableRun::step`), and a test that simulates a crash panics here.
    fn stepped(&mut self) {}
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
    /// The observer broke at a drained boundary. The run left nothing placed and pulled no sink.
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

    /// `program`'s `main` output, whose producer the run pulls from `slot` and hands the answers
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
            .push((slot, sink, TargetEntry::Main(placement, Arc::default())));
    }

    /// Whether a run over these targets has handed the `main` output its terminal answer: sink
    /// state a checkpoint keeps beside the sink's release.
    #[cfg(test)]
    pub(crate) fn main_handed_terminal(&self) -> Arc<AtomicBool> {
        self.0
            .iter()
            .find_map(|(_, _, entry)| match entry {
                TargetEntry::Main(_, handed) => Some(handed.clone()),
                TargetEntry::Sink(_) => None,
            })
            .expect("a `main` output")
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
            complete_sinks(&self.0);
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

/// A `main` output's answers, merged as a sink merges what it is handed.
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
    fn process(&self, tile: &Tile) {
        let mut slot = self.tile.lock().unwrap_or_else(PoisonError::into_inner);
        match slot.as_mut() {
            None => *slot = Some(tile.clone()),
            Some(merged) => merged.merge(tile.clone()),
        }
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
    let mut runs = ScopeRuns::new();
    let _sinks = SinksUnplacedOnUnwind(targets);
    let mut planner = Planner::default();
    let mut sink_breakers = Vec::new();
    let mut sink_pipelines = Vec::new();
    for (at, (root, sink, entry)) in targets.iter().enumerate() {
        let breaker = match entry {
            TargetEntry::Sink(_) => {
                crate::interpreter::tile_operators::SinkBreaker::new(root.clone(), sink.clone())
            }
            TargetEntry::Main(_, handed_terminal) => {
                crate::interpreter::tile_operators::SinkBreaker::main(
                    root.clone(),
                    sink.clone(),
                    handed_terminal.clone(),
                )
            }
        };
        let under = {
            let mut root = root.write().unwrap_or_else(PoisonError::into_inner);
            let producer = root.as_mut().expect("a root holds the producer it pulls");
            planner.pipelines_under(&mut **producer, "sink")
        };
        let pipeline = planner.add(Located::Sink(at), format!("SinkBreaker#{at}"), None, under);
        sink_pipelines.push(pipeline);
        sink_breakers.push(Arc::new(RwLock::new(breaker)));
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
        let local = PipelineId(planner.local[*pipeline]);
        match entry {
            TargetEntry::Sink(consumer) => consumer.place(
                local,
                breaker
                    .read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .input_tiling(InputId::ONLY),
            ),
            TargetEntry::Main(placement, _) => placement.set(Some(local)),
        }
    }
    let transactions: Vec<(StoreCell, usize, Body)> = planner
        .scopes
        .iter()
        .enumerate()
        .filter_map(|(scope, planned)| {
            planned
                .writer
                .map(|writer| (scope, writer, planned.store.clone()))
        })
        .map(|(scope, writer, store)| {
            (
                store,
                writer,
                planner.build_transaction(scope, morsel_rows, &mut runs),
            )
        })
        .collect();
    for (store, writer, body) in transactions {
        runs.install_transaction(&store, writer, body);
    }
    let members = planner.members(None);
    let scopes: Vec<Option<StoreCell>> = members
        .located
        .iter()
        .map(|located| match located {
            Located::Scope { scope, .. } => {
                Some(planner.build_scope(*scope, morsel_rows, &mut runs))
            }
            _ => None,
        })
        .collect();
    let scope_at = |pipeline: PipelineId| {
        scopes[pipeline.0]
            .as_ref()
            .expect("a scope's pipeline holds its scope")
    };
    for scope in scopes.iter().flatten() {
        {
            induction(scope).decide_through_drive();
        }
    }
    let mut reach = |pipeline: PipelineId, call: &mut Call<'_>| match &members.located[pipeline.0] {
        Located::Sink(sink) => call(
            &mut *sink_breakers[*sink]
                .write()
                .unwrap_or_else(PoisonError::into_inner),
            InputId::ONLY,
        ),
        Located::Store { store, input, .. } => {
            let mut store = store.write();
            call(
                store
                    .as_breaking_mut()
                    .expect("a planned store is a pipeline breaker"),
                InputId(*input),
            )
        }
        Located::Scope { .. } => call(&mut *induction(scope_at(pipeline)), InputId::ONLY),
        Located::Chain(handle) => call(
            &mut *handle.write().unwrap_or_else(PoisonError::into_inner),
            InputId::ONLY,
        ),
    };
    // Induction request and step roles target the same store producer.
    let mut end_of = |pipeline: PipelineId| match &members.located[pipeline.0] {
        Located::Scope { .. } => Some(induction(scope_at(pipeline)).pushing_end()),
        _ => None,
    };
    // A scope or transaction writer with no live range of its own inherits ranges from pipelines
    // whose pushes preserve its source keys. Seed-opening dependencies supply no source keys.
    // A loop's scope, which reads only pipelines that
    // range over one, as a loop over a let-bound source reads the source's memo, takes those
    // ranges as its own where each read's pushes reach its drive as the drive's positions: the
    // scope is then notified of each delivery as rounds, as over the source itself.
    let one = Projection::admitting(Predicate::point(Value::UInt(0)));
    // Each inherited range with the pipeline whose chain holds it, which its keys are pushed as.
    let inherited: Vec<Vec<(PipelineId, LiveLeaf)>> = (0..members.live.len())
        .map(|pipeline| {
            let scope = scopes[pipeline].as_ref();
            let store = matches!(members.located[pipeline], Located::Store { .. });
            if scope.is_none() && !store {
                return Vec::new();
            }
            let mut input = None;
            reach(PipelineId(pipeline), &mut |breaker, at| {
                input = breaker.input_tiling(at).domain_extent();
            });
            if !members.live[pipeline].is_empty() || members.reads[pipeline].is_empty() {
                return Vec::new();
            }
            let mut leaves = Vec::new();
            for &read in &members.reads[pipeline] {
                if store && members.opens_before[read] {
                    continue;
                }
                if members.live[read].is_empty() || !members.reads[read].is_empty() {
                    return Vec::new();
                }
                if store {
                    let (pusher, _, pushed) = end_of(PipelineId(read))
                        .unwrap_or_else(|| pushing_end(&mut reach, PipelineId(read)));
                    let routes = routes_to(&pusher, &pushed, pipeline);
                    if members.live[read].iter().any(|leaf| {
                        let one = leaf.probe_region();
                        let arrived = probe(&pusher, PipelineId(read), &one, pipeline);
                        input.as_ref() != Some(&leaf.extent)
                            || !keys_arrive_as_themselves(&routes, &arrived, &one)
                    }) {
                        return Vec::new();
                    }
                    leaves.extend(
                        members.live[read]
                            .iter()
                            .map(|leaf| (PipelineId(read), leaf.clone())),
                    );
                    continue;
                }
                let (pusher, _, pushed) = end_of(PipelineId(read))
                    .unwrap_or_else(|| pushing_end(&mut reach, PipelineId(read)));
                let mut scope = induction(scope.expect("a non-store inherits through its scope"));
                let routes = scope.routes(&pusher, &pushed);
                let arrived = scope.arrivals(&pusher, &one);
                if !keys_arrive_as_themselves(&routes, &arrived, &one) {
                    return Vec::new();
                }
                leaves.extend(
                    members.live[read]
                        .iter()
                        .map(|leaf| (PipelineId(read), leaf.clone())),
                );
            }
            leaves
        })
        .collect();
    // A loop's scope that reads pipelines whose pushes all reach its drive as the drive's
    // positions is offered its positions by those pushes ([`decide_through_drive`](loop_scope::InductionStoreProducer::decide_through_drive)), so it
    // takes no start and closes its pipeline itself once what was offered is queued.
    let offered_by_reads: Vec<bool> = (0..members.live.len())
        .map(|pipeline| {
            let Some(scope) = scopes[pipeline].as_ref() else {
                return false;
            };
            if members.reads[pipeline].is_empty()
                || !members.live[pipeline].is_empty()
                || !inherited[pipeline].is_empty()
            {
                return false;
            }
            members.reads[pipeline].iter().all(|&read| {
                let (pusher, _, pushed) = end_of(PipelineId(read))
                    .unwrap_or_else(|| pushing_end(&mut reach, PipelineId(read)));
                let mut scope = induction(scope);
                let routes = scope.routes(&pusher, &pushed);
                let arrived = scope.arrivals(&pusher, &one);
                keys_arrive_as_themselves(&routes, &arrived, &one)
            })
        })
        .collect();
    let arrivals: Vec<bool> = members
        .live
        .iter()
        .zip(&inherited)
        .zip(&members.reads)
        .map(|((leaves, inherited), reads)| {
            (!leaves.is_empty() || !inherited.is_empty()) && !reads.is_empty()
        })
        .collect();
    let (mut dispatcher, mut planned, mut start_regions) = plan_edges(
        &members.reads,
        &members.names,
        &members.leaves,
        &arrivals,
        true,
        &members.kinds,
        &members.pushes_with,
        morsel_rows,
        &mut reach,
        &mut end_of,
    );
    // A `main` output merges its packages' answers under its own lock, so its pipeline consumes
    // them in any order.
    for ((_, _, entry), (pipeline, breaker)) in targets
        .iter()
        .zip(sink_pipelines.iter().zip(&sink_breakers))
    {
        if let TargetEntry::Main(..) = entry {
            let local = planner.local[*pipeline];
            if reads_a_scope(&members.located, &members.reads, local) {
                breaker
                    .write()
                    .unwrap_or_else(PoisonError::into_inner)
                    .reads_a_loop();
            }
        }
    }
    let mut live = Vec::new();
    for (pipeline, (own, inherited)) in members.live.iter().zip(&inherited).enumerate() {
        let inherits = own.is_empty() && !inherited.is_empty();
        let held: Vec<(PipelineId, LiveLeaf)> = match inherits {
            true => inherited.clone(),
            false => own
                .iter()
                .map(|leaf| (PipelineId(pipeline), leaf.clone()))
                .collect(),
        };
        let leaves: &Vec<LiveLeaf> = &held.iter().map(|(_, leaf)| leaf.clone()).collect();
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
        let special = match (&members.located[pipeline], scopes[pipeline].as_ref()) {
            // Inherited ranges reach the drive as its positions. Nonprefix ranges wait for
            // completion; otherwise the scope holds each delivery on the pipelines it reads.
            (Located::Store { .. }, _) if inherits => Some(Notifies::Items { arms: None }),
            _ if inherits => leaves
                .iter()
                .all(|leaf| leaf.ordering_path().is_some())
                .then_some(Notifies::Rounds),
            // A transaction store places the entry before its writer's source, so its items are a
            // delivery's keys as its writer's source holds them: the source's own positions where
            // that source is the live source, and over a concatenation those positions under each
            // arm that reads the source. The arms that read no source come with the first
            // notification. The items are read off the extents (`store_items`), since a writer
            // may read its source through requests no push climbs. Any other shape takes the
            // arrivals the source's ranges bring, as any other pipeline does.
            (Located::Store { .. }, _) => store_items(&input, leaves).map(|items| {
                starts.extend(items.statics);
                Notifies::Items { arms: items.arms }
            }),
            // A loop's scope runs a round per position the drive emits. Its drive's positions are
            // a delivery's keys where one key reaches the drive's entry as itself, over the
            // source's domain. A source read otherwise, inside a loop nested in this one among
            // them, brings the arrivals its ranges bring, as for any other pipeline.
            (_, Some(scope)) => {
                let keys_are_positions = leaves.iter().all(|leaf| {
                    if leaf.ordering_path().is_none() {
                        return false;
                    }
                    let one = leaf.probe_region();
                    let mut scope = induction(scope);
                    let routes = scope.routes(&leaf.consumer, &[leaf.probe_region()]);
                    let arrived = scope.arrivals(&leaf.consumer, &one);
                    input.domain_extent().as_ref() == Some(&leaf.extent)
                        && keys_arrive_as_themselves(&routes, &arrived, &one)
                });
                keys_are_positions.then_some(Notifies::Rounds)
            }
            _ => None,
        };
        let notifies = match special {
            Some(notifies) => notifies,
            // Any other pipeline: the range's route to the pipeline's entry is read, as a stream
            // edge's is. A path that keeps the range's keys brings an arrival restated as a
            // projection of the input's keys at any level, and a path that widens them every key
            // of the input; either is notified as it arrives.
            None => {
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
                            members.names[pipeline]
                        )));
                    }
                }
                // An IterateExtent of the pipeline's own over a domain no source holds pushes its
                // whole domain with the first poll ([`LivePipeline::poll`]).
                for (leaf, _) in &members.leaves[pipeline] {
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
                        .flat_map(|leaf| {
                            probe(&leaf.consumer, PipelineId(pipeline), &everything, pipeline)
                        })
                        .fold(input.empty_guard(), |region, arrival| {
                            region.union(&arrival.guard)
                        });
                    // What the arrivals, the pushes of the pipelines it reads and its constant
                    // domains name.
                    let mut named = constants
                        .iter()
                        .flat_map(|leaf| probe(leaf, PipelineId(pipeline), &everything, pipeline))
                        .fold(arrived_region.clone(), |named, arrival| {
                            named.union(&arrival.guard)
                        });
                    for &read in &members.reads[pipeline] {
                        let (pusher, _, _) = end_of(PipelineId(read))
                            .unwrap_or_else(|| pushing_end(&mut reach, PipelineId(read)));
                        named = probe(&pusher, PipelineId(read), &everything, pipeline)
                            .into_iter()
                            .fold(named, |named, arrival| named.union(&arrival.guard));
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
                Notifies::Arrivals
            }
        };
        planned[pipeline].live = true;
        // A store or a loop's scope that reads pipelines takes its rows from their pushes.
        if matches!(
            members.located[pipeline],
            Located::Store { .. } | Located::Scope { .. }
        ) && !members.reads[pipeline].is_empty()
        {
            planned[pipeline].held = true;
        }
        live.push(LivePipeline::new(
            PipelineId(pipeline),
            held,
            constants,
            notifies,
            input,
            starts,
            at_close,
        ));
    }
    // Over a live source a `main` output hands each package's answer as it consumes it, since
    // the run finishes it only once every source yields everything. A run with no live source
    // finishes it once its input is whole, so it merges its packages' answers until then and
    // hands one terminal answer.
    if !live.is_empty() {
        for ((_, _, entry), breaker) in targets.iter().zip(&sink_breakers) {
            if let TargetEntry::Main(..) = entry {
                breaker
                    .write()
                    .unwrap_or_else(PoisonError::into_inner)
                    .hand_each_package();
            }
        }
    }
    // Initialize every planned breaker before any package executes.
    for pipeline in 0..members.names.len() {
        reach(PipelineId(pipeline), &mut |breaker, _| breaker.begin_run());
    }
    let mut execution = Execution::new(&scopes, &mut dispatcher);
    for (pipeline, located) in members.located.iter().enumerate() {
        if let Located::Store { store, input, .. } = located {
            let writer = transaction_scope::transaction(store).writer_of(InputId(*input));
            if let Some(writer) = writer {
                execution.attach_transaction(store, writer, PipelineId(pipeline), &mut dispatcher);
            } else {
                execution.handlers[pipeline] = Handler::Seed(store.clone(), InputId(*input));
            }
        }
    }
    // `Dispatcher::take_arrivals` requires that no queue holds a package, and attaching a writer
    // calls it for the writer's step, so the start regions are queued after every writer attaches.
    // A scope's pipeline that reads pipelines and no live source, a loop's or a writer's, is closed
    // by its scope once those reads have finished and no position waits for inputs
    // (`Execution::close_on_reads`).
    for pipeline in 0..members.reads.len() {
        if offered_by_reads[pipeline] {
            induction(
                scopes[pipeline]
                    .as_ref()
                    .expect("a scope offered by its reads"),
            )
            .decide_through_drive();
        }
        let writer = matches!(
            &members.located[pipeline],
            Located::Store { store, input, .. }
                if transaction_scope::transaction(store).writer_of(InputId(*input)).is_some()
        );
        if (scopes[pipeline].is_some() || writer)
            && !members.reads[pipeline].is_empty()
            && !arrivals[pipeline]
        {
            execution.close_on_reads(&mut dispatcher, PipelineId(pipeline));
        }
    }
    start_regions.retain(|reader, _| !offered_by_reads[*reader]);
    let inherited = Landing::inherited_arrivals(&dispatcher, &planner.inherited)
        .into_iter()
        // A finite source starts with its whole input when the dispatcher starts it.
        .filter(|a| !dispatcher.is_source(a.pipeline) || planned[a.pipeline.0].live);
    for (pipeline, guard) in startup_packages(&dispatcher, &start_regions, inherited) {
        if !execution.offer_request(pipeline, &guard) {
            dispatcher.queue_for(pipeline, &guard);
        }
    }
    let mut root_reach = reach;
    let mut reach = |pipeline: PipelineId, call: &mut Call<'_>| {
        execution.reach(pipeline, &mut root_reach, call);
    };
    order_inputs_of_ordered_breakers(&mut dispatcher, &mut reach, &execution.steps());
    let workers = execution.worker_pool(&mut dispatcher, workers, |p| match &members.located[p] {
        Located::Chain(handle) => Some(WorkerBreaker::Chain(handle.clone())),
        Located::Sink(sink) => Some(WorkerBreaker::Sink(sink_breakers[*sink].clone())),
        _ => None,
    });
    if !live.is_empty() {
        in_a_run(|| execution.replay_retained(&dispatcher, &mut reach));
    }
    let done = thread::scope(|scope| {
        let threads = workers.start(scope, &dispatcher);
        // Caught so a worker's panic, which failed the run first, is the one resumed: the
        // coordinator can go on to panic over the state the worker left.
        let coordinator = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            // A panic here fails the run, so the workers stop rather than wait for the coordinator.
            let _coordinator = dispatcher.worker();
            in_a_run(|| match live.is_empty() {
                true => execution.drive(&dispatcher, &mut reach, &workers, observer),
                false => drive_live(
                    &dispatcher,
                    &mut reach,
                    &execution,
                    &workers,
                    &mut live,
                    observer,
                ),
            })
        }));
        // A run that ends at a drained boundary has no claim in flight and none a worker can take,
        // so its workers sleep: their claims end, and they return.
        dispatcher.stop_claims();
        WorkerPool::join(threads);
        let done = coordinator.unwrap_or_else(|payload| std::panic::resume_unwind(payload));
        assert!(
            !dispatcher.has_failed(),
            "a run fails only by a panic, which the coordinator or a worker resumes"
        );
        done
    });
    #[cfg(test)]
    workers.hand_over_counters();
    #[cfg(test)]
    workers.report(&mut planned, &execution.owners());
    drop(workers);
    for (plan, scope) in planned.iter_mut().zip(&scopes) {
        if let Some(scope) = scope {
            plan.rounds = std::mem::take(&mut induction(scope).body_mut().planned);
        }
    }
    for (pipeline, located) in members.located.iter().enumerate() {
        if let Located::Store { store, input, .. } = located {
            let mut producer = transaction_scope::transaction(store);
            if let Some(writer) = producer.writer_of(InputId(*input)) {
                planned[pipeline].rounds =
                    std::mem::take(&mut producer.writer_body_mut(writer).planned);
            }
        }
    }
    Ok(match done {
        true => Ended::Done(planned),
        false => {
            // The next run plans the graph afresh and places what it reaches.
            unplace(&planner.placements, targets);
            Ended::Paused(planned)
        }
    })
}

/// Owns installed scheduling metadata from planning through every run exit, including unwinding.
pub(super) struct ScopeRuns {
    stores: Vec<StoreCell>,
    transactions: Vec<StoreCell>,
}

impl ScopeRuns {
    pub(super) fn new() -> Self {
        Self {
            stores: Vec::new(),
            transactions: Vec::new(),
        }
    }

    fn install_transaction(&mut self, store: &StoreCell, writer: usize, body: Body) {
        // A nested loop is the recurrence of a mutable write. Lowering refuses a `for` in a
        // `with begin():` block (`src/ccl/lower/transactions.rs`), and the transaction phase
        // refuses a write a call in the block reaches where the block cannot order it, such as in
        // a called function's loop (`src/ccl/transact_phase.rs`). `Body::deliver_again` relies on
        // it: an attempt names no position, so it cannot tell whether a nested loop in the
        // writer's body has decided the attempt's row.
        debug_assert!(
            !body
                .members
                .iter()
                .any(|member| matches!(member, Member::Scope(_))),
            "a transaction writer's body holds no nested loop"
        );
        let mut producer = transaction_scope::transaction(store);
        if producer.run.is_none() {
            self.transactions.push(store.clone());
            producer.run = Some(transaction_scope::TransactionRun {
                writers: Vec::new(),
                progress: 0,
            });
        }
        let writers = &mut producer.run.as_mut().expect("a transaction run").writers;
        assert_eq!(
            writers.len(),
            writer,
            "writer bodies are installed in order"
        );
        writers.push(body);
    }
    fn install(&mut self, store: &StoreCell, run: loop_scope::InductionRun) {
        assert!(
            induction(store).run.is_none(),
            "a store has one run owner at a time"
        );
        self.stores.push(store.clone());
        induction(store).run = Some(run);
    }
}

impl Drop for ScopeRuns {
    fn drop(&mut self) {
        for store in &self.transactions {
            let mut store = transaction_scope::transaction(store);
            for placement in &store.writer_placements {
                placement.set_scope(None);
            }
            store.run = None;
        }
        for store in &self.stores {
            induction(store).clear_run();
        }
    }
}

// Body owners belong to the execution table, outside producer run metadata; a store retains
// no handle to itself through its handlers.
enum Handler {
    Root,
    Seed(StoreCell, InputId),
    Body(BreakerHandle),
    /// A scope's own pipeline, whose claims are the scope's requests.
    Request(Arc<Scope>),
    /// A scope's step, whose claim ends a round or an attempt: the step of the scope whose own
    /// pipeline is the one named.
    Step(PipelineId),
}

pub(super) struct Execution {
    handlers: Vec<Handler>,
    roots: usize,
    /// Map inner pipelines and steps to their program pipeline in the test worker report.
    #[cfg(test)]
    bodies: Vec<(std::ops::Range<usize>, PipelineId, PipelineId)>,
}

impl Execution {
    pub(super) fn new(scopes: &[Option<StoreCell>], dispatcher: &mut Dispatcher) -> Self {
        let mut execution = Self {
            handlers: (0..scopes.len()).map(|_| Handler::Root).collect(),
            roots: scopes.len(),
            #[cfg(test)]
            bodies: Vec::new(),
        };
        for (pipeline, scope) in scopes.iter().enumerate() {
            if let Some(store) = scope {
                execution.attach_store(store, dispatcher, PipelineId(pipeline));
            }
        }
        execution
    }

    /// The handlers of a scope's inner pipelines: a chain's breaker, or a placeholder for a nested
    /// loop, whose attachment installs its request handler.
    fn member_handlers(members: &[Member]) -> impl Iterator<Item = Handler> + '_ {
        members.iter().map(|member| match member {
            Member::Chain(handle) => Handler::Body(handle.clone()),
            Member::Scope(_) => Handler::Root,
        })
    }

    /// Append `scope`'s body graph to `dispatcher` after the scope's own pipeline `pipeline`, with
    /// a step pipeline, and install their handlers. Answers the step. Nothing in the body is
    /// claimable before the scope's first request: the graph is appended with nothing queued, and
    /// the scope queues every round's or attempt's work, and its step, itself.
    fn attach_body(
        &mut self,
        scope: Scope,
        pipeline: PipelineId,
        dispatcher: &mut Dispatcher,
    ) -> PipelineId {
        let (graph, members) = scope.with_body(|body| (body.take_graph(), body.members.clone()));
        let base = dispatcher.append_graph(graph);
        assert_eq!(
            base,
            self.handlers.len(),
            "each global pipeline has one handler"
        );
        self.handlers.extend(Self::member_handlers(&members));
        let body: Vec<PipelineId> = (base..base + members.len()).map(PipelineId).collect();
        for (member, &inner) in members.iter().zip(&body) {
            dispatcher.restrict_ingress(inner, base..base + members.len());
            if let Member::Scope(child) = member {
                self.attach_store(child, dispatcher, inner);
                // A nested loop's drive offers its source's pushes to the nested scope, which
                // releases the rows the loop around it gives it.
                let mut child = induction(child);
                child.decide_through_drive();
                let input = child.input_tiling(InputId::ONLY);
                child.body_mut().take_rows_from_outer(input);
            }
        }
        scope.with_body(|body| body.offer_stated_rows());
        let step = dispatcher.add_pipeline(body.clone());
        // A scope runs one request at a time, and its step one round or attempt at a time.
        dispatcher.order(pipeline);
        dispatcher.order(step);
        assert_eq!(step.0, self.handlers.len(), "each step has one handler");
        let hold = dispatcher.add_hold_group(body.iter().copied().chain([step]));
        scope.with_body(|body| body.attach(dispatcher, pipeline, base, step, hold));
        #[cfg(test)]
        self.bodies
            .push((base..base + members.len(), step, pipeline));
        self.handlers[pipeline.0] = Handler::Request(Arc::new(scope));
        self.handlers.push(Handler::Step(pipeline));
        step
    }

    fn attach_transaction(
        &mut self,
        store: &StoreCell,
        writer: usize,
        request: PipelineId,
        dispatcher: &mut Dispatcher,
    ) {
        let scope = Scope::Writer {
            store: store.clone(),
            writer,
            phase: Mutex::default(),
        };
        let step = self.attach_body(scope, request, dispatcher);
        // An attempt's step is closed once the finish's attempt has run (`WriterPhase::drain`).
        dispatcher.take_arrivals(step);
    }

    fn attach_store(
        &mut self,
        store: &StoreCell,
        dispatcher: &mut Dispatcher,
        pipeline: PipelineId,
    ) {
        let step = self.attach_body(
            Scope::Loop {
                store: store.clone(),
                schedule: Mutex::default(),
            },
            pipeline,
            dispatcher,
        );
        // The loop closes its step's arrivals once its finish begins. The step reads every inner
        // pipeline, so its queue closes after their final pushes have landed.
        dispatcher.take_arrivals(step);
        // A drive's source offers its pushes only to a scope that takes its positions from them,
        // which the run sets once its scopes are attached.
        induction(store).forget_through_drive();
    }

    /// The scope whose own pipeline is `pipeline`.
    pub(super) fn request_scope(&self, pipeline: PipelineId) -> &Scope {
        let Handler::Request(scope) = &self.handlers[pipeline.0] else {
            unreachable!("pipeline {} is a scope's own", pipeline.0)
        };
        scope
    }

    pub(super) fn reach(&self, pipeline: PipelineId, root: &mut Reach<'_>, call: &mut Call<'_>) {
        match &self.handlers[pipeline.0] {
            Handler::Root | Handler::Seed(..) => root(pipeline, call),
            Handler::Body(handle) => call(
                &mut *handle.write().unwrap_or_else(PoisonError::into_inner),
                InputId::ONLY,
            ),
            Handler::Request(scope) => scope.reach(call),
            Handler::Step(id) => self.request_scope(*id).reach(call),
        }
    }

    /// Publish retained output to a live run's readers before any pipeline can claim work.
    fn replay_retained(&self, dispatcher: &Dispatcher, reach: &mut Reach<'_>) {
        for (id, handler) in self.handlers.iter().enumerate() {
            // The request and step reach the same store. Its request publishes the output.
            if matches!(handler, Handler::Step(_)) || dispatcher.infos[id].readers.is_empty() {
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

    /// Per pipeline, whether it is a scope's step.
    fn steps(&self) -> Vec<bool> {
        self.handlers
            .iter()
            .map(|handler| matches!(handler, Handler::Step(_)))
            .collect()
    }

    /// Per pipeline, the pipeline of the program it runs for: itself, or for a pipeline of a
    /// scope's body or a step, the program's pipeline the scope, or the scope around it, sits in.
    #[cfg(test)]
    fn owners(&self) -> Vec<usize> {
        let scope_of = |pipeline: usize| {
            self.bodies
                .iter()
                .find(|(body, step, _)| body.contains(&pipeline) || step.0 == pipeline)
                .map(|(_, _, scope)| scope.0)
        };
        (0..self.handlers.len())
            .map(|pipeline| {
                let mut owner = pipeline;
                while owner >= self.roots {
                    owner = scope_of(owner).expect("a pipeline past the roots is a scope's");
                }
                owner
            })
            .collect()
    }

    pub(super) fn worker_pool(
        &self,
        dispatcher: &mut Dispatcher,
        count: usize,
        root: impl Fn(usize) -> Option<WorkerBreaker>,
    ) -> WorkerPool {
        let breaker = |handle: WorkerBreaker| {
            let concurrent = match &handle {
                WorkerBreaker::Chain(handle) => {
                    let chain = handle.read().unwrap_or_else(PoisonError::into_inner);
                    chain.as_producer().is_some() && consumes_at_once(&*chain)
                }
                WorkerBreaker::Sink(handle) => {
                    consumes_at_once(&*handle.read().unwrap_or_else(PoisonError::into_inner))
                }
            };
            WorkerPipeline::Breaker(WorkerTarget { handle, concurrent })
        };
        let pipelines = self
            .handlers
            .iter()
            .enumerate()
            .map(|(p, handler)| {
                Some(match handler {
                    Handler::Root => breaker(root(p)?),
                    Handler::Body(handle) => breaker(WorkerBreaker::Chain(handle.clone())),
                    Handler::Request(scope) => {
                        WorkerPipeline::Scope(ScopePipeline::Request(scope.clone()))
                    }
                    Handler::Step(owner) => {
                        let Handler::Request(scope) = &self.handlers[owner.0] else {
                            unreachable!("a scope owner")
                        };
                        WorkerPipeline::Scope(ScopePipeline::Step(scope.clone()))
                    }
                    Handler::Seed(store, input) => {
                        WorkerPipeline::Scope(ScopePipeline::Seed(store.clone(), *input))
                    }
                })
            })
            .collect();
        let steps = self.scope_steps(dispatcher);
        let workers = WorkerPool::new(count, pipelines, steps);
        for pipeline in workers.serial() {
            dispatcher.order(pipeline);
        }
        workers
    }

    /// Plan which groups a pipeline completion can make ready.
    pub(super) fn scope_steps(&self, dispatcher: &Dispatcher) -> ScopeSteps {
        ScopeSteps::plan(
            dispatcher,
            self.handlers.iter().filter_map(|handler| match handler {
                Handler::Request(scope) => Some(scope.clone()),
                _ => None,
            }),
        )
    }

    pub(super) fn consume(
        &self,
        dispatcher: &Dispatcher,
        reach: &mut Reach<'_>,
        package: WorkPackage,
    ) {
        let pipeline = package.pipeline;
        match &self.handlers[pipeline.0] {
            Handler::Request(scope) => scope.begin(dispatcher, package),
            Handler::Step(id) => self.request_scope(*id).step(dispatcher, package),
            Handler::Root | Handler::Body(_) | Handler::Seed(..) => {
                consume_with(dispatcher, reach, package);
                self.queue_scope_requests(dispatcher, pipeline);
            }
        }
    }

    /// Publish what durable batches have come to cover in each transaction store, as a live
    /// source's arrival is polled, and answer whether any store published more or any writer
    /// resumed. A store that publishes wakes its writers, pushes what it now states complete to its
    /// readers outside its cycle, and has every scope queue the requests that wakes. A store a
    /// worker holds is skipped, and the next poll publishes it.
    fn publish_durable_commits(&self, dispatcher: &Dispatcher) -> bool {
        let mut seen: Vec<*const ()> = Vec::new();
        let mut published = false;
        for handler in &self.handlers {
            let Handler::Request(scope) = handler else {
                continue;
            };
            let Scope::Writer { store, .. } = &**scope else {
                continue;
            };
            let address = Arc::as_ptr(store).cast::<()>();
            if seen.contains(&address) {
                continue;
            }
            seen.push(address);
            let Ok(mut borrow) = store.try_write() else {
                continue;
            };
            let transaction = borrow
                .as_transaction_store_mut()
                .expect("a writer's store is a transaction store");
            if transaction.publish_durable() {
                transaction.wake_writers();
                // The pushes land on the pipeline of a writer of this store that is neither
                // draining nor finished, under that writer's phase lock: a writer's pipeline
                // finishes only from `Draining` (`take_finish`), which its step sets under the same
                // lock, so it cannot finish while the pushes land. A finished writer's phase is
                // `Inactive` again, so its pipeline's phase tells it apart. A store none of whose
                // writers can take them is finishing, and its finish pushes what it holds.
                for (pipeline, phase) in self.writer_phases(store) {
                    let Ok(phase) = phase.try_lock() else {
                        continue;
                    };
                    if matches!(*phase, WriterPhase::Draining)
                        || dispatcher.states[pipeline.0].phase.load() != Phase::Running
                    {
                        continue;
                    }
                    let mut pushes = dispatcher.pushes(pipeline);
                    transaction.push_store(&mut pushes);
                    dispatcher.land(pushes);
                    break;
                }
                published = true;
            }
        }
        // A store acknowledges commits in its writers' attempts too, so a writer that waited for
        // one may be ready although this poll published nothing: its peer's progress marked its
        // waiting positions ready (`TransactionRun::settle`), or its final attempt can resume.
        let mut resumed = false;
        for handler in &self.handlers {
            if let Handler::Request(scope) = handler {
                resumed |= scope.try_queue_requests(dispatcher);
                resumed |= scope.resume_published(dispatcher);
            }
        }
        published || resumed
    }

    /// The pipeline and the phase of each writer of `store`, each pipeline the request pipeline of
    /// one writer's scope.
    fn writer_phases<'a>(
        &'a self,
        store: &'a StoreCell,
    ) -> impl Iterator<Item = (PipelineId, &'a Mutex<WriterPhase>)> + 'a {
        self.handlers
            .iter()
            .enumerate()
            .filter_map(move |(at, handler)| match handler {
                Handler::Request(scope) => match &**scope {
                    Scope::Writer {
                        store: own, phase, ..
                    } if Arc::ptr_eq(own, store) => Some((PipelineId(at), phase)),
                    _ => None,
                },
                _ => None,
            })
    }

    /// Whether a transaction store holds a commit it has not published: a durable run's store waits
    /// for a durable batch to cover it, so the run can wait with every live source closed. A store
    /// a worker holds counts as pending.
    fn publication_pending(&self) -> bool {
        self.handlers.iter().any(|handler| {
            let Handler::Request(scope) = handler else {
                return false;
            };
            let Scope::Writer { store, .. } = &**scope else {
                return false;
            };
            store.try_write().map_or(true, |borrow| {
                borrow.as_transaction_store().is_some_and(
                    crate::interpreter::commit_operator::CommitProducer::publication_pending,
                )
            })
        })
    }

    /// Have each scope queue the requests offered to it where they can run. A push that offers
    /// them lands in a consume, and a store opens on the consume of its seed, both before the
    /// pushing pipeline finishes and closes the queue of the scope's pipeline that reads it.
    fn queue_scope_requests(&self, dispatcher: &Dispatcher, pipeline: PipelineId) {
        for &reader in &dispatcher.infos[pipeline.0].readers {
            if let Handler::Request(scope) = &self.handlers[reader] {
                scope.try_queue_requests(dispatcher);
            }
        }
    }

    pub(super) fn finish(
        &self,
        dispatcher: &Dispatcher,
        reach: &mut Reach<'_>,
        pipeline: PipelineId,
    ) {
        match &self.handlers[pipeline.0] {
            Handler::Request(scope) => scope.begin_finish(dispatcher),
            Handler::Step(owner) => {
                self.request_scope(*owner).finish_step(dispatcher, pipeline);
            }
            Handler::Root | Handler::Body(_) | Handler::Seed(..) => {
                finish_with(dispatcher, reach, pipeline);
                self.queue_scope_requests(dispatcher, pipeline);
            }
        }
    }

    /// Assert what [`RunObserver::drained`] promises: no claim is in flight. A pause discards what
    /// one would leave (`src/interpreter/design-dispatcher.md`, "Pause and reload").
    #[cfg(debug_assertions)]
    pub(super) fn assert_nothing_in_flight(&self, dispatcher: &Dispatcher) {
        let in_flight: Vec<String> = dispatcher
            .in_flight()
            .into_iter()
            .map(|(pipeline, claim)| {
                let kind = match &self.handlers[pipeline] {
                    Handler::Root | Handler::Seed(..) => "a pipeline of the program",
                    Handler::Body(_) => "a loop body",
                    Handler::Request(scope) => match scope.as_ref() {
                        Scope::Loop { .. } => "a loop's store",
                        Scope::Writer { .. } => "a transaction request",
                    },
                    Handler::Step(id) => match self.request_scope(*id) {
                        Scope::Loop { .. } => "a loop's step",
                        Scope::Writer { .. } => "a transaction attempt",
                    },
                };
                format!("pipeline {pipeline}, {kind}, holds {claim}")
            })
            .collect();
        assert!(
            in_flight.is_empty(),
            "a drained boundary has no claim in flight: {}",
            in_flight.join("; ")
        );
    }

    /// Offer `guard`, requests of a scope's pipeline `pipeline`, to that scope, which queues each
    /// request once it can run ([`Body::queue_offered`]). Whether `pipeline` is a scope's.
    pub(super) fn offer_request(&self, pipeline: PipelineId, guard: &TileGuard) -> bool {
        let Some(Handler::Request(scope)) = self.handlers.get(pipeline.0) else {
            return false;
        };
        scope.with_body(|body| body.offer(guard));
        true
    }

    /// Have the scope's pipeline `pipeline`, which reads pipelines and no live source, close once
    /// those reads have finished and the scope has queued what was offered
    /// ([`Body::close_after_reads`](loop_scope::Body::close_after_reads)). The pipeline takes
    /// arrivals beside its reads, so its queue stays open until the scope closes it.
    pub(super) fn close_on_reads(&self, dispatcher: &mut Dispatcher, pipeline: PipelineId) {
        if !dispatcher.takes_arrivals(pipeline.0) {
            dispatcher.take_arrivals(pipeline);
        }
        self.request_scope(pipeline)
            .with_body(|body| body.close_after_reads());
    }

    /// Start the source pipeline `pipeline` with its whole input less `released`. A loop scope's
    /// pipeline stays open until no position waits for inputs, and its scope then closes it
    /// ([`Body::queue_offered`](loop_scope::Body::queue_offered)): a wake queues a waiting
    /// position's retry on that pipeline. Every other source closes at once
    /// ([`Dispatcher::start_source`]).
    pub(super) fn start_whole(
        &self,
        dispatcher: &Dispatcher,
        pipeline: PipelineId,
        input: &Tiling,
        released: &TileGuard,
    ) {
        match self.handlers.get(pipeline.0) {
            Some(Handler::Request(scope)) if matches!(**scope, Scope::Loop { .. }) => {
                dispatcher.queue_whole(pipeline, input, released);
                self.close_requests(pipeline);
            }
            _ => dispatcher.start_source(pipeline, input, released),
        }
    }

    /// The pipeline ids of the loops whose positions wait for inputs (`Offered::retry`).
    fn waiting_loops(&self) -> Vec<usize> {
        self.handlers
            .iter()
            .enumerate()
            .filter_map(|(at, handler)| match handler {
                Handler::Request(scope) if matches!(**scope, Scope::Loop { .. }) => scope
                    .with_body(|body| body.waits_for_inputs())
                    .then_some(at),
                _ => None,
            })
            .collect()
    }

    /// Close the scope's pipeline `pipeline` once its scope has queued every request offered to
    /// it. Whether `pipeline` is a scope's.
    pub(super) fn close_requests(&self, pipeline: PipelineId) -> bool {
        let Some(Handler::Request(scope)) = self.handlers.get(pipeline.0) else {
            return false;
        };
        scope.with_body(|body| body.close_offers());
        true
    }

    /// Run a batch with no live source to its end. Answers whether it ended, or `false` where
    /// `observer` stopped it at a drained boundary.
    ///
    /// The observer is told of each step and each drained boundary, as over live sources
    /// ([`drive_live`]): a durable run's transaction stores publish a commit only once a durable
    /// batch covers it, so such a run drains while it waits for one, and steps make it durable.
    fn drive(
        &self,
        dispatcher: &Dispatcher,
        reach: &mut Reach<'_>,
        workers: &WorkerPool,
        observer: &mut dyn RunObserver,
    ) -> bool {
        for pipeline in 0..self.roots {
            if dispatcher.is_source(PipelineId(pipeline)) {
                let mut input = None;
                reach(PipelineId(pipeline), &mut |breaker, at| {
                    input = Some(breaker.input_tiling(at))
                });
                let input = input.expect("a planned source has a breaker input");
                self.start_whole(
                    dispatcher,
                    PipelineId(pipeline),
                    &input,
                    &input.empty_guard(),
                );
            }
        }
        workers.start_scopes(dispatcher);
        loop {
            match self.claim_until_quiescent(dispatcher, reach, workers, &mut || observer.stepped())
            {
                Claimed::Done => return true,
                Claimed::Failed => return true,
                Claimed::Quiescent => {
                    if self.publish_durable_commits(dispatcher) {
                        continue;
                    }
                    assert!(
                        self.publication_pending(),
                        "an acyclic run with no pending loop has a pipeline that may finish; \
                         the pipelines of loops whose positions wait for inputs, which a run with \
                         no live source never wakes: {:?}",
                        self.waiting_loops()
                    );
                    if observer.drained(false).is_break() {
                        return false;
                    }
                    self.publish_durable_commits(dispatcher);
                }
            }
        }
    }

    /// Consume and finish what the dispatcher hands out, on the coordinator or through the
    /// `workers`, until every pipeline has finished, the run has failed, or the run is
    /// quiescent. A quiet pass has no claimable work, active handlers or pending publication, and
    /// its generation still matches the claim. [`drive`](Self::drive) runs this once for a batch
    /// and [`drive_live`] runs it between polls. It calls `stepped` after each package or finish
    /// the coordinator runs.
    fn claim_until_quiescent(
        &self,
        dispatcher: &Dispatcher,
        reach: &mut Reach<'_>,
        workers: &WorkerPool,
        stepped: &mut dyn FnMut(),
    ) -> Claimed {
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
                Next::Package(WorkerPackage::Settle(visit)) => workers.run_visit(dispatcher, visit),
                Next::Package(WorkerPackage::Input(package)) => {
                    let pipeline = package.pipeline;
                    if workers.admits(pipeline) {
                        workers.consume_on_coordinator(dispatcher, package, &mut claim_reach);
                    } else {
                        self.consume(dispatcher, &mut claim_reach, package);
                    }
                    workers.wake_scopes(dispatcher, pipeline);
                    stepped();
                }
                Next::Finish { pipeline } => {
                    if workers.admits(pipeline) {
                        workers.finish(dispatcher, pipeline, &mut claim_reach);
                    } else {
                        workers.finishing(pipeline, &mut claim_reach);
                        self.finish(dispatcher, &mut claim_reach, pipeline);
                    }
                    workers.wake_scopes(dispatcher, pipeline);
                    stepped();
                }
                Next::Wait(generation) => {
                    if workers.drained(dispatcher, &generation) {
                        return Claimed::Quiescent;
                    }
                    dispatcher.wait(generation);
                }
                Next::Done => break Claimed::Done,
                Next::Failed => break Claimed::Failed,
            }
        }
    }
}

/// How [`Execution::claim_until_quiescent`] ended.
enum Claimed {
    /// Every pipeline has finished.
    Done,
    /// The run failed.
    Failed,
    /// Nothing is claimable and nothing has changed since the last claim.
    Quiescent,
}

/// Whether `pipeline` reads a loop's scope, directly or through the pipelines it reads.
fn reads_a_scope(located: &[&Located], reads: &[Vec<usize>], pipeline: usize) -> bool {
    let mut seen = vec![false; reads.len()];
    let mut stack = vec![pipeline];
    while let Some(at) = stack.pop() {
        if std::mem::replace(&mut seen[at], true) {
            continue;
        }
        if matches!(located[at], Located::Scope { .. }) {
            return true;
        }
        stack.extend(reads[at].iter().copied());
    }
    false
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
            TargetEntry::Main(placement, _) => placement.set(None),
        }
    }
}

/// Why the planner refuses a program before any pipeline runs.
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
    /// queue order: a store that steps itself decides its positions in order, and a loop's scope
    /// steps its store in order.
    InOrder,
    /// One row per round of the scope it runs in, which queues it the row, once every pipeline it
    /// reads is quiescent: the scope of a loop nested in the scope's loop.
    Rounds,
}

/// The dispatcher over the pipelines `reads` describes, with every pipeline that reads another
/// queued for the rows its pushes bring, reading its input whole where a pipeline it reads reaches
/// it along no route, and the regions no push names,
/// which the caller queues at the start ([`queue_starts`]) once no pipeline is still to take
/// arrivals: [`Dispatcher::take_arrivals`] requires that no queue holds a package
/// ([`run_program`] says how). `arrivals` says whether a
/// pipeline takes a live source's arrivals beside the pipelines it reads
/// ([`Dispatcher::take_arrivals`]). `opens` says the
/// dispatcher is the run's, where a store or a loop's scope holds its deliveries; in a loop's
/// scope it follows the pipelines it reads, round by round. `kinds` says how each
/// pipeline takes its packages; `pushes_with` names, for each pipeline, the first pipeline of its
/// breaker, whose record of what the breaker pushed it shares ([`Dispatcher::share_pushes`]);
/// `end_of` answers the consumer a pipeline pushes to where its breaker is no producer that
/// answers it.
#[allow(clippy::too_many_arguments)]
pub(super) fn plan_edges(
    reads: &[Vec<usize>],
    names: &[String],
    leaves: &[Vec<RangeLeaf>],
    arrivals: &[bool],
    opens: bool,
    kinds: &[Consumes],
    pushes_with: &[usize],
    morsel_rows: usize,
    reach: &mut Reach<'_>,
    end_of: &mut dyn FnMut(PipelineId) -> Option<(SharedConsumer, bool, Vec<Projection>)>,
) -> (Dispatcher, Vec<Planned>, Starts) {
    let mut dispatcher = Dispatcher::new(reads.to_vec(), morsel_rows);
    // A store decides its positions in order; a scope steps its store in order.
    for (pipeline, kind) in kinds.iter().enumerate() {
        if matches!(kind, Consumes::InOrder | Consumes::Rounds) {
            dispatcher.order(PipelineId(pipeline));
        }
    }
    for first in 0..pushes_with.len() {
        let shared: Vec<PipelineId> = (0..pushes_with.len())
            .filter(|&pipeline| pushes_with[pipeline] == first)
            .map(PipelineId)
            .collect();
        if shared.len() > 1 {
            debug_assert_eq!(
                shared[0].0, first,
                "the pipelines of one breaker share the first one's record of its pushes"
            );
            dispatcher.share_pushes(&shared);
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
            rounds: Vec::new(),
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
            match kinds[reader] {
                // A pipeline that pushes takes each delivery as it arrives.
                Consumes::Pushes | Consumes::InOrder => {
                    dispatcher.take_arrivals(PipelineId(reader));
                    planned[reader].held = true;
                }
                // A store or a loop's scope over a live source takes each delivery as positions;
                // the positions a request leaves undecided wait for inputs (`Offered::retry`),
                // so it reads no row again.
                Consumes::Rounds => dispatcher.take_arrivals(PipelineId(reader)),
            }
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
        match kinds[reader] {
            // A nested loop's scope takes the row the scope around it queues it once the pipelines
            // it reads have finished the round, since its rounds pull them, and a store or a
            // loop's scope over a live source takes each delivery so.
            // In the run's dispatcher a store or a loop's scope over a live source holds each
            // delivery on what the pipelines it reads have completed instead (`run_targets`).
            Consumes::Rounds if opens => continue,
            Consumes::Rounds => {
                for &follow in read {
                    dispatcher.follow(PipelineId(reader), PipelineId(follow));
                    planned[reader].follows.push(follow);
                }
                continue;
            }
            Consumes::Pushes | Consumes::InOrder => {}
        }
        // What the pushes of the pipelines it reads name of its input, `None` before any.
        let mut pushed: Option<TileGuard> = None;
        // Whether a pipeline it reads pushes along no route to it, so it reads that one by pull.
        let mut unreached = false;
        // The breakers whose routes were read, by the record of pushes their pipelines share
        // (`pushes_with`), each with whether a route reached the reader.
        let mut seen: Vec<(usize, bool)> = Vec::new();
        for &read in read {
            // The pipelines of one breaker push one region once between them, through the same
            // consumer, so they reach and name the same region.
            if let Some(&(_, reached)) = seen.iter().find(|(with, _)| *with == pushes_with[read]) {
                dispatcher.plan_route(PipelineId(reader), PipelineId(read), reached);
                continue;
            }
            let (pusher, _, one) =
                end_of(PipelineId(read)).unwrap_or_else(|| pushing_end(reach, PipelineId(read)));
            let reached = !routes_to(&pusher, &one, reader).is_empty();
            seen.push((pushes_with[read], reached));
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

/// The fields of `input`, a record of values, that `named` names none of, as a guard of `input`:
/// empty for any other tiling. `named` unions the regions arrivals, pushes and ranges bring, each a
/// projection's guard ([`probe`]).
///
/// # Panics
///
/// Where `input` is a record and `named` names no projection, which the guard algebra's union of
/// projections of fields never makes.
fn unnamed_fields(input: &Tiling, named: TileGuard) -> TileGuard {
    let Tiling::Record(fields) = input else {
        return input.empty_guard();
    };
    let named = Projection::of(&named)
        .unwrap_or_else(|why| panic!("what reaches a record's entry is a projection: {why}"));
    let unnamed: std::collections::BTreeMap<_, _> = fields
        .keys()
        .filter(|name| named.field(name) == Projection::Nothing)
        .map(|name| (name.clone(), Projection::Everything))
        .collect();
    Projection::fields(unnamed, Projection::Nothing).guard(input)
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

fn queue_starts(dispatcher: &Dispatcher, starts: &Starts) {
    for (reader, guard) in startup_packages(dispatcher, starts, []) {
        dispatcher.queue_for(reader, &guard);
    }
}

/// Order every pipeline a breaker that requires ordered input reads, directly or through the
/// pipelines it reads ([`Breaker::requires_ordered_input`]): checked arithmetic and
/// order-sensitive control consume their input in dependency order, whatever the number of workers.
///
/// A scope's step reaches the scope's store too, and reads the scope's body. It is ordered
/// already and seeds nothing: the store's input arrives at its request pipeline, and the body
/// stays free to consume several packages at once.
fn order_inputs_of_ordered_breakers(
    dispatcher: &mut Dispatcher,
    reach: &mut Reach<'_>,
    steps: &[bool],
) {
    use std::collections::HashSet;
    debug_assert_eq!(
        steps.len(),
        dispatcher.infos.len(),
        "`steps` holds one entry per pipeline of the dispatcher"
    );
    let mut ordered = Vec::new();
    for pipeline in (0..dispatcher.infos.len()).filter(|&pipeline| !steps[pipeline]) {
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
type RunTarget = (ProducerSlot, Arc<dyn DataSink>, TargetEntry);

/// What the planner places in a root's pipeline, so a push that climbs to the root queues there.
enum TargetEntry {
    /// A sink output's consumer.
    Sink(SinkTarget),
    /// The placement of the entry before a `main` output's consumer
    /// (`CompiledOutput::main_entry`).
    ///
    /// Beside it, whether a run over the output has handed the terminal answer, which every run
    /// over these targets shares (`SinkBreaker::main`).
    Main(Placement, Arc<AtomicBool>),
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
    /// The sibling indices this pipeline follows in the reporting tree, taking no push of theirs
    /// ([`Dispatcher::follow`]). The reporting tree retains planning-local indices; execution uses
    /// remapped global pipeline IDs.
    pub follows: Vec<usize>,
    /// Whether the run queued it a region at the start: what the ranges under it (`IterateExtent`)
    /// bring, less what the pushes of the pipelines it reads name.
    pub started: bool,
    /// The loop body's planning tree, and nothing for an ordinary pipeline. Indices inside this
    /// list, including `follows`, refer to its siblings rather than runtime pipeline IDs.
    pub rounds: Vec<Planned>,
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

/// Whether a range's keys reach an entry as themselves, given the `routes` its push takes there
/// and what the push of one key `one` brings there (`arrived`): some route reaches the entry,
/// at least one arrival comes, and each is `one` again. A drive's
/// positions or a store's items are then a delivery's keys as they are.
fn keys_arrive_as_themselves(routes: &[Route], arrived: &[Arrival], one: &Projection) -> bool {
    !routes.is_empty()
        && !arrived.is_empty()
        && arrived
            .iter()
            .all(|arrival| Projection::of(&arrival.guard).as_ref() == Ok(one))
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
    /// The store of the cyclic fan-out `fan`, which steps itself, consuming its input `input`:
    /// a transaction store is the breaker of one pipeline per writer.
    Store {
        fan: usize,
        store: StoreCell,
        input: usize,
    },
    /// The scope of the store of the cyclic fan-out `fan`, which runs in rounds: the planner's
    /// scope of index `scope`.
    Scope { fan: usize, scope: usize },
}

/// A loop's scope as the planner walks it.
pub(super) struct PlannedScope {
    writer: Option<usize>,
    store: StoreCell,
    /// The id of the store's cyclic fan-out, which the breakers inside its cycle read through a
    /// recurrence slot.
    fan: usize,
    /// The request pipeline in the enclosing scoped planning graph, or the root graph for an
    /// outermost loop; `None` until the walk has planned its dependencies.
    pipeline: Option<usize>,
    /// How many pipelines its body graph has before global composition.
    count: usize,
}

/// One scoped planning graph, with local indices and the inputs [`plan_edges`] configures.
pub(super) struct Members<'p> {
    located: Vec<&'p Located>,
    pub(super) reads: Vec<Vec<usize>>,
    pub(super) names: Vec<String>,
    pub(super) leaves: Vec<Vec<RangeLeaf>>,
    pub(super) kinds: Vec<Consumes>,
    /// Per pipeline, the first pipeline of its breaker, whose record of the breaker's pushes it
    /// shares ([`plan_edges`]): itself, but for a store's later pipelines.
    pub(super) pushes_with: Vec<usize>,
    /// The placements of the entries of the breakers in chains: per pipeline, each entry it
    /// queues through.
    pub(super) placements: Vec<Vec<Placement>>,
    /// The ranges over a live source in each pipeline's chain.
    live: Vec<Vec<LiveLeaf>>,
    /// Per pipeline, whether it is a store's seed input, which the store's other pipelines read,
    /// and which brings no source keys to a store that inherits ranges.
    pub(super) opens_before: Vec<bool>,
}

/// Pipelines discovered beneath a program's outputs, grouped by lexical loop scope during planning.
/// Indices in these arrays identify discovered pipelines. `local` indexes the root or body graph
/// configured for each group; attachment later remaps those groups into the shared dispatcher.
#[derive(Default)]
pub(super) struct Planner {
    /// Outstanding reader statements from a previous version, taken before any worker starts.
    inherited: Vec<(SharedConsumer, Projection)>,
    /// Per discovered pipeline, its dependencies before scoped graph projection.
    reads: Vec<Vec<usize>>,
    located: Vec<Located>,
    names: Vec<String>,
    /// Per pipeline, the ranges in its chain (`ProducerBase::leaf`), above every breaker beneath
    /// it.
    leaves: Vec<Vec<RangeLeaf>>,
    /// Per pipeline, the ranges over a live source in its chain, above every breaker beneath it.
    live: Vec<Vec<LiveLeaf>>,
    /// Per pipeline, its body planning scope; `None` for the root graph.
    within: Vec<Option<usize>>,
    /// Per pipeline, its index within that scoped planning graph.
    local: Vec<usize>,
    /// Per pipeline, the placement of its breaker's entry, where the breaker is in a chain.
    placements: Vec<Vec<Placement>>,
    /// The pipelines of stores' seed inputs, which the store's other pipelines read.
    opens_before: Vec<usize>,
    /// The edges `(read, reader)` whose reader's breaker reads the breaker of `read` directly.
    direct: Vec<(usize, usize)>,
    pub(super) scopes: Vec<PlannedScope>,
    /// How many pipelines the root graph has before appending body graphs and store steps.
    count: usize,
    /// The scopes whose store's chain the walk is in, outermost first.
    walking: Vec<usize>,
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
    /// The path, through nested records, to the field whose positions order this range's
    /// positions, or `None` where the range need not yield a prefix of them.
    ///
    /// A record's positions are ordered by its first field in name order, as `Value::Record`
    /// compares them, so they yield a prefix where that field does and no later field reads a
    /// source. A range that reads no source yields all its positions at once. A round request must
    /// not include a later position while an earlier one can still arrive, so only a range with an
    /// ordering path is read in rounds.
    fn ordering_path(&self) -> Option<Vec<SmolStr>> {
        fn path(extent: &Extent) -> Option<Vec<SmolStr>> {
            match extent {
                Extent::DataSourceDomain(_) => Some(Vec::new()),
                Extent::Record(fields) => {
                    let mut fields: Vec<_> = fields.iter().collect();
                    fields.sort_by_key(|(name, _)| *name);
                    let Some(((first, extent), rest)) = fields.split_first() else {
                        return Some(Vec::new());
                    };
                    if rest.iter().any(|(_, extent)| extent.reads_a_source()) {
                        return None;
                    }
                    let mut path = path(extent)?;
                    path.insert(0, (*first).clone());
                    Some(path)
                }
                _ => (!extent.reads_a_source()).then(Vec::new),
            }
        }
        path(&self.extent)
    }

    fn probe_region(&self) -> Projection {
        fn probe(extent: &Extent) -> Predicate {
            match extent {
                Extent::Record(fields) => Predicate::Record(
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

/// Whether `yielded`, the region a range has yielded, names a prefix of the positions of the field
/// at `path` ([`LiveLeaf::ordering_path`]): every position or none, or every position at or below
/// one. The other fields read no source, so their part of the region does not order rounds.
#[cfg(debug_assertions)]
fn yields_a_prefix(path: &[SmolStr], yielded: &Predicate) -> bool {
    let mut at = yielded;
    for field in path {
        at = match at {
            Predicate::Record(fields) => fields.get(field).unwrap_or_else(|| {
                panic!("a record range's yield names its field {field}: {yielded:?}")
            }),
            Predicate::True | Predicate::False => break,
            other => panic!(
                "a record range's yield is a record of its fields' yields, not {other:?}, so the \
                 prefix of field {field} has no spelling here"
            ),
        };
    }
    at.as_prefix_in(None).is_some()
}

/// A live source, as a range over its domain reads it.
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

    /// Plan a row-shaped root loop from a compiled sink graph with its inputs still undelivered.
    #[cfg(test)]
    pub(super) fn root_row_loop(program: &CompiledProgram, runs: &mut ScopeRuns) -> StoreCell {
        let mut targets = Targets::default();
        targets.add_sinks(program);
        let mut planner = Self::default();
        for (root, _, _) in &targets.0 {
            let mut slot = root.write().unwrap();
            planner.pipelines_under(&mut **slot.as_mut().unwrap(), "sink");
        }
        let root = planner
            .scopes
            .iter()
            .position(|scope| {
                scope
                    .pipeline
                    .is_some_and(|pipeline| planner.within[pipeline].is_none())
                    && !matches!(scope.store.read().tiling(), Tiling::Store { .. })
            })
            .expect("a row-shaped root loop");
        planner.build_scope(root, usize::MAX, runs)
    }

    /// Discover the nearest breakers beneath `producer`, assigning each to its body planning
    /// scope ([`scope_of`](Self::scope_of)). A pipeline is numbered after its dependencies, and
    /// a shared breaker keeps its first index. A recurrence slot ends the walk: its reader pulls
    /// the store.
    fn pipelines_under(
        &mut self,
        producer: &mut dyn crate::interpreter::tile_operators::TileProducer,
        role: &str,
    ) -> Beneath {
        if self.refused.is_some() || producer.recurrence_of().is_some() {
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
        let handle = producer
            .base()
            .breaker_handle
            .as_ref()
            .and_then(std::sync::Weak::upgrade);
        if let Some(pipeline) = self
            .located
            .iter()
            .position(|at| matches!((at, &handle), (Located::Chain(seen), Some(handle)) if Arc::ptr_eq(seen, handle)))
        {
            return Beneath {
                pipelines: vec![(pipeline, true)],
                ..Beneath::default()
            };
        }
        let mut below = Beneath::default();
        let inputs = visit_inputs_checked(producer, &mut |role, input| {
            let under = self.pipelines_under(input, role);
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
        let Some(_) = producer.as_breaking_mut() else {
            below
                .leaves
                .extend(leaf.map(|consumer| (consumer, pushes_of(producer.tiling()))));
            for (_, direct) in &mut below.pipelines {
                *direct = false;
            }
            return below;
        };
        let within = self.scope_of(&*producer);
        let name = producer.name();
        let placement =
            placement.unwrap_or_else(|| panic!("{name} is placed in a pipeline by its entry"));
        let pipeline = self.add(
            Located::Chain(handle.expect("a subscribed breaker owns a handle")),
            name,
            within,
            below,
        );
        placement.set(Some(PipelineId(self.local[pipeline])));
        self.placements[pipeline] = vec![placement];
        Beneath {
            pipelines: vec![(pipeline, true)],
            ..Beneath::default()
        }
    }

    /// The innermost planning scope whose cycle contains `producer`, or `None` for the root
    /// graph when it belongs to no enclosing cycle.
    fn scope_of(
        &self,
        producer: &dyn crate::interpreter::tile_operators::TileProducer,
    ) -> Option<usize> {
        self.walking
            .iter()
            .rev()
            .copied()
            .find(|&scope| reaches_recurrence(producer, self.scopes[scope].fan))
    }

    /// The pipelines of the store `read` names, planning them the first time a reader reaches
    /// it: the scope's of a store that runs in rounds ([`scope_pipeline`](Self::scope_pipeline)),
    /// and otherwise the store's own, one per input (`Breaker::inputs`), a transaction store's
    /// writers each the input of one. The store's pipeline of an input reads the pipelines
    /// beneath the store's cycle under that input; the operators inside the cycle, its own
    /// breakers among them, read their inputs within that pipeline.
    ///
    /// Empty where the planner refuses the store ([`refuse`](Self::refuse)): a nested
    /// transaction store reached outside the scope of the loop around it; a store with no
    /// breaker implementation; and a store inside the cycle of a store that steps itself.
    pub(super) fn store_pipeline(
        &mut self,
        read: crate::interpreter::tile_operators::StoreRead,
    ) -> Vec<usize> {
        let planned: Vec<usize> = (0..self.located.len())
            .filter(|&pipeline| {
                matches!(
                    &self.located[pipeline],
                    Located::Store { fan, .. } | Located::Scope { fan, .. } if *fan == read.fan
                )
            })
            .collect();
        if !planned.is_empty() {
            return planned;
        }
        let within = self.scope_of(&**read.store.read());
        let is_induction = read.store.write().as_induction_store_mut().is_some();
        if is_induction {
            return vec![self.scope_pipeline(read, within)];
        }
        // A nested transaction store runs in the scope of the loop around it, a row of its store
        // per round of that loop.
        if within.is_none() && !matches!(read.store.read().tiling(), Tiling::Store { .. }) {
            self.refuse(format!(
                "a nested transaction store, one per enclosing row, runs in no pipeline outside \
                 its loop's scope: its frontier is per row: {}",
                read.store.read().tiling()
            ));
            return Vec::new();
        }
        let cell = read.store.clone();
        let mut store = cell.write();
        let name = store.name();
        assert!(
            within.is_none(),
            "{name} steps itself and runs in no loop's scope: only an induction store, which runs \
             in rounds, sits inside one"
        );
        let breaker = store
            .as_breaking_mut()
            .unwrap_or_else(|| panic!("{name} is a pipeline breaker"));
        let inputs = breaker.inputs();
        // What each input holds beneath the store's cycle. A store with seeds reads them as its
        // input 0, and its writers' sources as the inputs after, in the order it visits them; one
        // without reads its writers' sources from input 0.
        let mut writers = Vec::new();
        let mut seeds = Beneath::default();
        let mut seeded = false;
        visit_inputs_checked(
            &mut *store,
            &mut |role, producer| match role.starts_with("seed") {
                true => {
                    let under = self.pipelines_under(producer, role);
                    seeds.read_once(under.pipelines);
                    seeds.live.extend(under.live);
                    seeded = true;
                }
                false => writers.push(self.beneath_cycle(producer, read.fan)),
            },
        );
        let mut writer_scopes = Vec::new();
        let mut writer = 0;
        visit_inputs_checked(&mut *store, &mut |role, producer| {
            if role.starts_with("seed") {
                return;
            }
            let scope = self.scopes.len();
            self.scopes.push(PlannedScope {
                writer: Some(writer),
                store: read.store.clone(),
                fan: read.fan,
                pipeline: None,
                count: 0,
            });
            self.walking.push(scope);
            let body = self.pipelines_under(producer, role);
            self.walking.pop();
            writers[writer].pipelines = body.pipelines;
            writer_scopes.push(scope);
            writer += 1;
        });
        assert!(
            !writers.is_empty(),
            "a dispatched transaction store has a writer: its keys are the footprints of its \
             `with begin():` blocks"
        );
        assert_eq!(
            writers.len() + usize::from(seeded),
            inputs,
            "{name} reads its seeds as one input and each writer's source as one"
        );
        let below: Vec<Beneath> = match seeded {
            true => std::iter::once(seeds).chain(writers).collect(),
            false => writers,
        };
        if self.refused.is_some() {
            return Vec::new();
        }
        let breaker = store
            .as_breaking_mut()
            .unwrap_or_else(|| panic!("{name} is a pipeline breaker"));
        let placements: Vec<Vec<Placement>> = (0..inputs)
            .map(|input| {
                if seeded && input == 0 {
                    breaker.entry_placements(InputId(input))
                } else {
                    Vec::new()
                }
            })
            .collect();
        // A store reads each input whole once the pipelines beneath it have finished, so neither
        // ranges nor constants beneath it bring a key no push names. A live source beneath it is
        // read as the run notifies the store's pipeline of what the source yields. A writer's
        // pipeline reads the seed input's, its sibling: the store opens before it steps, so a
        // writer's pipeline reads the seed's.
        let mut seed_pipeline = None;
        below
            .into_iter()
            .zip(placements)
            .enumerate()
            .map(|(input, (mut below, placements))| {
                if let Some(seed) = seed_pipeline {
                    below.read_once(vec![(seed, false)]);
                }
                let pipeline = self.add(
                    Located::Store {
                        fan: read.fan,
                        store: read.store.clone(),
                        input,
                    },
                    name.clone(),
                    within,
                    Beneath {
                        pipelines: below.pipelines,
                        live: below.live,
                        ..Beneath::default()
                    },
                );
                if !(seeded && input == 0) {
                    self.scopes[writer_scopes[input - usize::from(seeded)]].pipeline =
                        Some(pipeline);
                }
                for placement in &placements {
                    placement.set(Some(PipelineId(self.local[pipeline])));
                }
                self.placements[pipeline] = placements;
                if seeded && input == 0 {
                    seed_pipeline = Some(pipeline);
                    self.opens_before.push(pipeline);
                }
                pipeline
            })
            .collect()
    }

    /// Add the store's request pipeline to the enclosing scoped planning graph (`within`),
    /// or the root graph when `within` is `None`. The walk of the store's chain
    /// plans the breakers inside its cycle as a body graph for the run's dispatcher. The
    /// store is in none, and its entry stays unplaced, so a push to it queues nothing. The
    /// scope's pipeline reads the pipelines beneath the cycle.
    fn scope_pipeline(
        &mut self,
        read: crate::interpreter::tile_operators::StoreRead,
        within: Option<usize>,
    ) -> usize {
        let scope = self.scopes.len();
        self.scopes.push(PlannedScope {
            writer: None,
            store: read.store.clone(),
            fan: read.fan,
            pipeline: None,
            count: 0,
        });
        self.walking.push(scope);
        let mut below = Beneath::default();
        let name = {
            let mut store = read.store.write();
            visit_inputs_checked(&mut *store, &mut |role, input| {
                below.read_once(self.pipelines_under(input, role).pipelines);
            });
            store.name()
        };
        self.walking.pop();
        let pipeline = self.add(
            Located::Scope {
                fan: read.fan,
                scope,
            },
            format!("InductionRequest({name})"),
            within,
            Beneath {
                pipelines: below.pipelines,
                ..Beneath::default()
            },
        );
        self.scopes[scope].pipeline = Some(pipeline);
        // The store's seeds reach the scope's pipeline through their entries, which record what
        // each seed has completed; the scope takes no push of them.
        let seeds = read
            .store
            .write()
            .as_breaking_mut()
            .map(|store| store.seed_placements())
            .unwrap_or_default();
        for placement in &seeds {
            placement.set(Some(PipelineId(self.local[pipeline])));
        }
        self.placements[pipeline].extend(seeds);
        pipeline
    }

    /// What a store's input `producer`, inside the cycle of the fan-out `fan`, holds beneath it:
    /// the pipelines beneath the cycle. A subtree that reaches no recurrence slot of `fan` is
    /// outside the cycle and planned as any chain is; inside it, a breaker is no pipeline.
    ///
    /// # Panics
    ///
    /// Where another store's fan-out is read inside the cycle.
    fn beneath_cycle(
        &mut self,
        producer: &mut dyn crate::interpreter::tile_operators::TileProducer,
        fan: usize,
    ) -> Beneath {
        if !reaches_recurrence(producer, fan) {
            return self.pipelines_under(producer, "input");
        }
        self.remember_inherited(producer);
        if producer.store_read().is_some() {
            self.refuse(format!(
                "a store is read inside another store's cycle, one that steps itself, which no \
                 round reaches: a store there runs in no pipeline ({} reads it)",
                producer.name()
            ));
            return Beneath::default();
        }
        let mut below = Beneath::default();
        visit_inputs_checked(producer, &mut |_, input| {
            let under = self.beneath_cycle(input, fan);
            below.read_once(under.pipelines);
            below.live.extend(under.live);
        });
        below
    }

    /// Plan a pipeline at `located`, named `name`, in the dispatcher of the scope `within`
    /// (`None` for the run's), reading what `below` holds, and answer its id in the planner. Its
    /// id in its dispatcher is the count of the pipelines planned there before it.
    fn add(
        &mut self,
        located: Located,
        name: String,
        within: Option<usize>,
        below: Beneath,
    ) -> usize {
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
        let count = match within {
            None => &mut self.count,
            Some(scope) => &mut self.scopes[scope].count,
        };
        self.local.push(*count);
        *count += 1;
        self.located.push(located);
        self.names.push(name);
        self.within.push(within);
        self.placements.push(Vec::new());
        self.reads
            .push(below.pipelines.iter().map(|(read, _)| *read).collect());
        self.leaves.push(below.leaves);
        self.live.push(below.live);
        pipeline
    }

    /// Refuse a pipeline that two breakers read where one reads it directly: only a fan-out slot
    /// keeps one reader's release from removing what another still reads. The pipelines of one
    /// store's inputs are one reader, since they share the store as their breaker: every one of
    /// them reads a seed's pipelines, and the store pulls and releases the seed once, when it
    /// opens.
    fn check_direct(&mut self) {
        if self.refused.is_some() {
            return;
        }
        let breaker_of = |pipeline: usize| match &self.located[pipeline] {
            Located::Store { input, .. } => pipeline - input,
            _ => pipeline,
        };
        for &(read, reader) in &self.direct {
            let mut readers: Vec<usize> = (0..self.reads.len())
                .filter(|&pipeline| self.reads[pipeline].contains(&read))
                .map(breaker_of)
                .collect();
            readers.sort_unstable();
            readers.dedup();
            if readers.len() != 1 {
                self.refused.get_or_insert(Refused(format!(
                    "{} reads {} directly, which another pipeline reads too; only a fan-out slot \
                     keeps one reader's release from removing what another still reads",
                    self.names[reader], self.names[read]
                )));
            }
        }
    }

    /// The pipeline of the planner's scope `scope`.
    fn scope_pipeline_of(&self, scope: usize) -> usize {
        self.scopes[scope]
            .pipeline
            .expect("a scope's pipeline is planned once the walk of its store's chain returns")
    }

    /// The body planning scope containing `pipeline`, then its ancestors through the root graph.
    fn scopes_around(&self, pipeline: usize) -> Vec<Option<usize>> {
        let mut around = vec![self.within[pipeline]];
        while let Some(Some(scope)) = around.last() {
            around.push(self.within[self.scope_pipeline_of(*scope)]);
        }
        around
    }

    /// Project a discovered pipeline into an ancestor planning scope: the pipeline itself,
    /// or the request pipeline representing its enclosing body in that ancestor.
    fn stand_in(&self, mut pipeline: usize, within: Option<usize>) -> usize {
        while self.within[pipeline] != within {
            let scope = self.within[pipeline].unwrap_or_else(|| {
                panic!(
                    "{} is planned inside scope {within:?}",
                    self.names[pipeline]
                )
            });
            pipeline = self.scope_pipeline_of(scope);
        }
        pipeline
    }

    /// Build a scoped planning graph with local indices (`None` selects the root graph).
    /// Cross-scope reads are projected into their nearest common ancestor through the request
    /// pipelines representing each body. A request pipeline never depends on its own body.
    fn members(&self, within: Option<usize>) -> Members<'_> {
        let ids: Vec<usize> = (0..self.located.len())
            .filter(|pipeline| self.within[*pipeline] == within)
            .collect();
        debug_assert!(
            ids.iter()
                .enumerate()
                .all(|(local, pipeline)| self.local[*pipeline] == local),
            "a scoped graph numbers pipelines in discovery order"
        );
        let mut reads = vec![Vec::new(); ids.len()];
        for (reader, pipeline_reads) in self.reads.iter().enumerate() {
            for &read in pipeline_reads {
                let around = self.scopes_around(read);
                let common = self
                    .scopes_around(reader)
                    .into_iter()
                    .find(|dispatcher| around.contains(dispatcher))
                    .expect("every planning scope has the root graph as an ancestor");
                if common != within {
                    continue;
                }
                let (reader, read) = (self.stand_in(reader, common), self.stand_in(read, common));
                let at = &mut reads[self.local[reader]];
                if reader != read && !at.contains(&self.local[read]) {
                    at.push(self.local[read]);
                }
            }
        }
        Members {
            located: ids
                .iter()
                .map(|pipeline| &self.located[*pipeline])
                .collect(),
            reads,
            names: ids
                .iter()
                .map(|pipeline| self.names[*pipeline].clone())
                .collect(),
            leaves: ids
                .iter()
                .map(|pipeline| self.leaves[*pipeline].clone())
                .collect(),
            kinds: ids
                .iter()
                .map(|pipeline| match &self.located[*pipeline] {
                    Located::Store { .. } => {
                        debug_assert!(
                            within.is_none(),
                            "a store that steps itself runs in the run's dispatcher; an induction \
                             store inside a loop's scope is a nested loop's scope"
                        );
                        Consumes::InOrder
                    }
                    Located::Scope { .. } if within.is_none() => Consumes::InOrder,
                    Located::Scope { .. } => Consumes::Rounds,
                    Located::Chain(_) | Located::Sink(_) => Consumes::Pushes,
                })
                .collect(),
            // A store's pipelines stand in `located` one after another, from its input 0
            // (`store_pipeline` adds them in one pass), so the pipeline of input `input` is
            // `input` places after the store's first.
            pushes_with: ids
                .iter()
                .map(|&pipeline| match &self.located[pipeline] {
                    Located::Store { fan, input, .. } => {
                        let first = pipeline - input;
                        debug_assert!(
                            matches!(
                                &self.located[first],
                                Located::Store { fan: f, input: 0, .. } if f == fan
                            ),
                            "a store's pipelines are planned one after another, its first \
                             input's first"
                        );
                        self.local[first]
                    }
                    _ => self.local[pipeline],
                })
                .collect(),
            placements: ids
                .iter()
                .map(|pipeline| self.placements[*pipeline].clone())
                .collect(),
            opens_before: ids
                .iter()
                .map(|pipeline| self.opens_before.contains(pipeline))
                .collect(),
            // A live source read inside a scope is read by the scope's pipeline, which stands
            // for the pipelines inside it.
            live: ids
                .iter()
                .map(|&pipeline| {
                    (0..self.located.len())
                        .filter(|&inside| {
                            self.scopes_around(inside).contains(&within)
                                && self.stand_in(inside, within) == pipeline
                        })
                        .flat_map(|inside| self.live[inside].clone())
                        .collect()
                })
                .collect(),
        }
    }

    /// The inner pipelines of a scope's body, `pipelines`, as members: a chain's breaker, or the
    /// scope of a nested loop, which this builds.
    fn body_members(
        &self,
        pipelines: &Members<'_>,
        morsel_rows: usize,
        runs: &mut ScopeRuns,
    ) -> Vec<Member> {
        pipelines
            .located
            .iter()
            .map(|located| match located {
                Located::Chain(handle) => Member::Chain(handle.clone()),
                Located::Scope { scope, .. } => {
                    Member::Scope(self.build_scope(*scope, morsel_rows, runs))
                }
                Located::Store { .. } | Located::Sink(_) => {
                    unreachable!("a scope's body has chains and nested loops")
                }
            })
            .collect()
    }

    /// The loop scope of the planner's scope `scope`.
    pub(super) fn build_scope(
        &self,
        scope: usize,
        morsel_rows: usize,
        runs: &mut ScopeRuns,
    ) -> StoreCell {
        let pipelines = self.members(Some(scope));
        let members = self.body_members(&pipelines, morsel_rows, runs);
        let store = self.scopes[scope].store.clone();
        let (inner, planned) = {
            // Each pipeline's entries name its local index while the body is planned, so a probe
            // takes a push for an arrival at the pipeline it reaches. `ClearsPlacements` unplaces
            // them once planning is done; execution places them again at their global ids.
            let placed = ClearsPlacements(&pipelines.placements);
            for (local, placements) in pipelines.placements.iter().enumerate() {
                for placement in placements {
                    placement.set(Some(PipelineId(local)));
                }
            }
            let mut reach = |pipeline: PipelineId, call: &mut Call<'_>| {
                loop_scope::reach_member(&members[pipeline.0], call)
            };
            // A nested loop's drive records its source's complete pushes at the loop's pipeline,
            // which execution sets once the body is attached (`Execution::attach_store`). The
            // body's route walks pass that record, so it names the loop's pipeline here while they
            // run.
            let nested: Vec<&StoreCell> = members
                .iter()
                .filter_map(|member| match member {
                    Member::Scope(scope) => Some(scope),
                    Member::Chain(_) => None,
                })
                .collect();
            for scope in &nested {
                let mut scope = induction(scope);
                debug_assert!(
                    !scope.decides_through_drive(),
                    "a nested loop's drive records at no pipeline between its own planning and its \
                     enclosing body's"
                );
                scope.decide_through_drive();
            }
            // A live source read inside a scope is read by the scope's pipeline in the run's
            // dispatcher, so no inner pipeline is live.
            // A store inside a scope is a nested loop's, whose scope is one pipeline, so no two
            // inner pipelines share a breaker's pushes.
            let (inner, planned, starts) = plan_edges(
                &pipelines.reads,
                &pipelines.names,
                &pipelines.leaves,
                &vec![false; members.len()],
                false,
                &pipelines.kinds,
                &(0..members.len()).collect::<Vec<_>>(),
                morsel_rows,
                &mut reach,
                &mut |pipeline| match &members[pipeline.0] {
                    Member::Scope(scope) => Some(induction(scope).pushing_end()),
                    Member::Chain(_) => None,
                },
            );
            queue_starts(&inner, &starts);
            for scope in &nested {
                induction(scope).forget_through_drive();
            }
            drop(placed);
            (inner, planned)
        };
        let reads = &pipelines.reads;
        assert!(
            reads.iter().any(Vec::is_empty),
            "{} has a pipeline inside its cycle that reads none, the drive's",
            store.read().name()
        );
        // Reporting preserves the scope hierarchy; execution later remaps every body graph.
        let mut planned = planned;
        for (plan, member) in planned.iter_mut().zip(&members) {
            if let Member::Scope(scope) = member {
                plan.rounds = std::mem::take(&mut induction(scope).body_mut().planned);
            }
        }
        let placements = pipelines.placements.clone();
        let drive = driver_of(&members);
        debug_assert!(
            inner.is_source(drive),
            "a loop's drive is a source of its body, whose entries stay unplaced while the body \
             runs (`Body::attach`)"
        );
        assert!(
            members.iter().all(|member| match member {
                Member::Scope(child) => !Arc::ptr_eq(&store, child),
                Member::Chain(_) => true,
            }),
            "run metadata does not retain its own store cell"
        );
        let body = Body::new(inner, members, placements, planned, drive, reads.clone());
        let run = loop_scope::InductionRun::new(body, reads);
        runs.install(&store, run);
        store
    }

    fn build_transaction(&self, scope: usize, morsel_rows: usize, runs: &mut ScopeRuns) -> Body {
        let pipelines = self.members(Some(scope));
        let members = self.body_members(&pipelines, morsel_rows, runs);
        let placed = ClearsPlacements(&pipelines.placements);
        for (local, placements) in pipelines.placements.iter().enumerate() {
            for placement in placements {
                placement.set(Some(PipelineId(local)));
            }
        }
        for member in members.iter() {
            if let Member::Scope(store) = member {
                induction(store).decide_through_drive();
            }
        }
        let mut reach = |pipeline: PipelineId, call: &mut Call<'_>| {
            loop_scope::reach_member(&members[pipeline.0], call)
        };
        let (graph, planned, starts) = plan_edges(
            &pipelines.reads,
            &pipelines.names,
            &pipelines.leaves,
            &vec![false; members.len()],
            false,
            &pipelines.kinds,
            &(0..members.len()).collect::<Vec<_>>(),
            morsel_rows,
            &mut reach,
            &mut |pipeline| match &members[pipeline.0] {
                Member::Scope(store) => Some(induction(store).pushing_end()),
                _ => None,
            },
        );
        queue_starts(&graph, &starts);
        let driver = driver_of(&members);
        for member in &members {
            if let Member::Scope(store) = member {
                induction(store).forget_through_drive();
            }
        }
        drop(placed);
        Body::new(
            graph,
            members,
            pipelines.placements.clone(),
            planned,
            driver,
            pipelines.reads.clone(),
        )
    }
}

/// The body's driver: the one chain among `members` whose breaker answers
/// `TileProducer::next_position`, a loop's drive or a writer's transaction driver.
///
/// # Panics
///
/// Where no chain answers a next position, or more than one does.
fn driver_of(members: &[Member]) -> PipelineId {
    let drivers: Vec<usize> = (0..members.len())
        .filter(|&local| {
            let mut driver = false;
            if let Member::Chain(_) = members[local] {
                loop_scope::reach_member(&members[local], &mut |breaker, _| {
                    driver = breaker
                        .as_producer()
                        .is_some_and(|producer| producer.next_position().is_some());
                });
            }
            driver
        })
        .collect();
    let [driver] = drivers.as_slice() else {
        panic!("a scope's body has one driver, not {drivers:?}")
    };
    PipelineId(*driver)
}

/// Whether `pieces`, keys a range in `pipeline`'s chain yielded, reach `pipeline`'s own entry as
/// disjoint regions of its input, at whatever level they land. A range beneath the pipeline's
/// outermost keys, as a nest's inner range is, lands each piece beneath the rows it reaches: the
/// pieces are disjoint where they name different inner keys, and they run alone or beside each
/// other as their pipeline admits ([`consumes_at_once`]). Pieces that land on the same
/// region, as a range re-keyed onto values its pieces share would, are pushed whole.
///
/// The first two pieces decide for all of them: every piece is a region of the same range pushed
/// through the same consumers, so the chain maps each piece's keys to the pipeline's keys the same
/// way. They are pushed through a probe landing, which records where they arrive and queues and
/// records nothing else ([`Landing::probe`]).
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

/// Whether the chain under `producer` reads the fan-out `fan` through a recurrence slot: whether
/// it is inside that fan-out's store's cycle. The walk stops at every recurrence slot, the one
/// edge that closes a cycle.
fn reaches_recurrence(
    producer: &dyn crate::interpreter::tile_operators::TileProducer,
    fan: usize,
) -> bool {
    if let Some(through) = producer.recurrence_of() {
        return through == fan;
    }
    let mut reaches = false;
    producer.visit_input_producers(&mut |_, input| {
        reaches = reaches || reaches_recurrence(input, fan);
    });
    reaches
}

/// The placements a planning pass sets for its probes, which it clears when it drops: when the
/// pass returns, and when a probe unwinds, so no entry is left claiming a pipeline of a pass that
/// did not finish.
pub(super) struct ClearsPlacements<'p>(pub(super) &'p [Vec<Placement>]);

impl Drop for ClearsPlacements<'_> {
    fn drop(&mut self) {
        for placement in self.0.iter().flatten() {
            placement.set(None);
        }
    }
}

/// Visit `producer`'s inputs mutably, and answer how many it has. The planner finds the pipelines
/// beneath a producer by walking its inputs mutably, and reads the role each input has there, so
/// this checks that `visit_input_producers_mut` visits what `visit_input_producers` lists: the
/// same producers, by address, in the same order and under the same roles.
///
/// # Panics
///
/// Where the two walks differ, naming the first input at which they do.
pub(super) fn visit_inputs_checked(
    producer: &mut dyn crate::interpreter::tile_operators::TileProducer,
    visit: &mut dyn FnMut(&str, &mut dyn crate::interpreter::tile_operators::TileProducer),
) -> usize {
    fn address(input: &dyn crate::interpreter::tile_operators::TileProducer) -> usize {
        std::ptr::from_ref(input).cast::<()>() as usize
    }
    let mut listed = Vec::new();
    producer.visit_input_producers(&mut |role, input| {
        listed.push((role.to_owned(), address(input)));
    });
    // The producer is borrowed mutably while it walks, so its name is read before.
    let name = producer.name();
    let mut at = 0;
    producer.visit_input_producers_mut(&mut |role, input| {
        let expected = listed.get(at);
        if !expected.is_some_and(|(listed, address_listed)| {
            listed == role && *address_listed == address(&*input)
        }) {
            panic!(
                "{name} visits {} under `{role}` mutably as its input {at}, where it lists {:?}",
                input.name(),
                expected.map(|(role, _)| role)
            );
        }
        at += 1;
        visit(role, input);
    });
    assert_eq!(
        at,
        listed.len(),
        "{name} visits {at} inputs mutably and lists {}",
        listed.len()
    );
    at
}

/// Per live range of a transaction store, in order, the tags of a concatenation's arms its
/// positions stand under ([`store_items`]).
type ArmTags = Vec<Vec<crate::ccl::FieldKey>>;

/// How a transaction store's live ranges bring its items ([`store_items`]).
struct StoreItems {
    /// Per live range, the tags of the concatenation's arms its positions stand under; `None`
    /// where the input's domain is each range's own and its positions are the items as they are.
    arms: Option<ArmTags>,
    /// The items no live range brings, queued with the first notification.
    statics: Option<TileGuard>,
}

/// How a transaction store's live ranges `leaves` bring its items, read off its input's tiling
/// `input`, and `None` where no exact spelling exists: the store then takes the arrivals its
/// sources' ranges bring, as any pipeline does. Over a union, a leaf's positions stand under every
/// arm whose extent is the leaf's, and an arm whose extent reads no source is brought whole at the
/// start, as a concatenation's list arm. An arm of any other extent, such as one over a source no
/// live range reads, a union nested under a tag, or a map that rekeys the source, has no exact
/// spelling.
fn store_items(input: &Tiling, leaves: &[LiveLeaf]) -> Option<StoreItems> {
    let domain = input.domain_extent()?;
    if leaves.iter().all(|leaf| leaf.extent == domain) {
        return Some(StoreItems {
            arms: None,
            statics: None,
        });
    }
    let Extent::Union(tags) = &domain else {
        return None;
    };
    let arms: ArmTags = leaves
        .iter()
        .map(|leaf| {
            tags.iter()
                .filter(|(_, arm)| **arm == leaf.extent)
                .map(|(tag, _)| tag.clone())
                .collect()
        })
        .collect();
    if arms.iter().any(Vec::is_empty) {
        return None;
    }
    let mut statics = Vec::new();
    for (tag, arm) in tags.iter() {
        if arms.iter().any(|reached| reached.contains(tag)) {
            continue;
        }
        let mut reads_a_source = false;
        arm.for_each_source(&mut |_| reads_a_source = true);
        if reads_a_source {
            return None;
        }
        statics.push((tag.clone(), Predicate::True));
    }
    let statics = (!statics.is_empty()).then(|| {
        Projection::admitting(Predicate::tagged(
            crate::ccl::TagMap::from_arms(statics),
            false,
        ))
        .guard(input)
    });
    Some(StoreItems {
        arms: Some(arms),
        statics,
    })
}

/// Add each source `extent` reads to `sources`, once.
fn note_sources(extent: &Extent, sources: &mut Vec<LiveSource>) {
    extent.for_each_source(&mut |source| {
        if !sources.iter().any(|seen| Arc::ptr_eq(seen, source)) {
            sources.push(source.clone());
        }
    });
}

/// How the run notifies a live pipeline of what its sources deliver ([`LivePipeline::poll`]).
enum Notifies {
    /// Of the region a push of a delivery's keys through the range's consumer brings the
    /// pipeline's entry.
    Arrivals,
    /// A loop's scope: of a delivery's keys as the positions of its rounds.
    Rounds,
    /// A transaction store: of a delivery's keys as its items. The store has the writer's drive
    /// read its source again ([`Breaker::read_source_again`]): the drive reads its source only
    /// once told it gained items. `arms` names, per live range in order, the tags of a
    /// concatenation's arms its positions stand under ([`store_items`]); `None` where the
    /// positions are the items as they are, as an inherited range's are.
    Items { arms: Option<ArmTags> },
}

/// A source pipeline of the run's dispatcher over live sources, and the region of each range's
/// keys it has been notified of.
struct LivePipeline {
    pipeline: PipelineId,
    /// Each range the pipeline polls, with the pipeline whose chain holds it and the keys it has
    /// yielded so far. A scope that inherits the ranges of a pipeline it reads polls them, but
    /// their keys are that pipeline's push.
    leaves: Vec<(PipelineId, LiveLeaf, Predicate)>,
    /// The consumers of the pipeline's own IterateExtents over domains no source holds, each of
    /// which pushes its whole domain with the first poll, and none after.
    constants: Vec<SharedConsumer>,
    notifies: Notifies,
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
        leaves: Vec<(PipelineId, LiveLeaf)>,
        constants: Vec<SharedConsumer>,
        notifies: Notifies,
        input: Tiling,
        starts: Vec<TileGuard>,
        at_close: Vec<TileGuard>,
    ) -> Self {
        Self {
            at_close,
            pipeline,
            leaves: leaves
                .into_iter()
                .map(|(holder, leaf)| (holder, leaf, Predicate::False))
                .collect(),
            constants,
            notifies,
            input,
            starts,
            closed: false,
        }
    }

    /// Notify `dispatcher`'s pipeline of what each range's sources yield beyond what it was
    /// notified of, as [`Notifies`] says, and close it once every source yields everything.
    /// `reach` reaches the pipeline's breaker. Answers whether a source yielded more or the
    /// pipeline closed.
    fn poll(
        &mut self,
        dispatcher: &Dispatcher,
        execution: &Execution,
        reach: &mut Reach<'_>,
    ) -> bool {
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
        // Several ranges can read one source, so a scope or a store is notified of the positions
        // they gained together, once.
        let mut positions = Predicate::False;
        let mut fresh_sources: Vec<LiveSource> = Vec::new();
        for (index, (holder, leaf, notified)) in self.leaves.iter_mut().enumerate() {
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
            let own = matches!(self.notifies, Notifies::Arrivals) && holder.0 == self.pipeline.0;
            let pieces = match own {
                true => leaf.extent.morsels(&fresh, dispatcher.morsel_rows),
                false => vec![fresh.clone()],
            };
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
                        *holder,
                        &Projection::admitting(piece.clone()),
                    );
                    match own {
                        true => landed
                            .iter()
                            .fold(self.input.empty_guard(), |morsel, guard| {
                                morsel.union(guard)
                            }),
                        false => self.input.empty_guard(),
                    }
                })
                .collect();
            match self.notifies {
                // What reaches another pipeline's entry is that pipeline's: a scope that inherits
                // a read pipeline's ranges takes their keys through its rounds.
                Notifies::Arrivals if own => {
                    morsels.extend(delivered.into_iter().filter(|morsel| !morsel.is_empty()));
                }
                Notifies::Items {
                    arms: Some(ref arms),
                } => {
                    let under: Vec<(crate::ccl::FieldKey, Predicate)> = arms[index]
                        .iter()
                        .map(|tag| (tag.clone(), fresh.clone()))
                        .collect();
                    arrivals = arrivals.union(
                        &Projection::admitting(Predicate::tagged(
                            crate::ccl::TagMap::from_arms(under),
                            false,
                        ))
                        .guard(&self.input),
                    );
                    note_sources(&leaf.extent, &mut fresh_sources);
                }
                Notifies::Arrivals => {}
                Notifies::Rounds | Notifies::Items { arms: None } => {
                    // A round runs once every position before it is complete, so a range read in
                    // rounds must yield a prefix of the positions of the field that orders it. A
                    // transaction store releases each item by its exact key and its drive attempts
                    // the lowest item delivered, so its items need no order.
                    #[cfg(debug_assertions)]
                    if matches!(self.notifies, Notifies::Rounds) {
                        let path = leaf.ordering_path().expect(
                            "a scope is read in rounds only from ranges with an ordering path",
                        );
                        assert!(
                            yields_a_prefix(&path, &yielded),
                            "a range read in rounds yields a prefix of the positions of its \
                             ordering field {path:?}: {yielded:?}"
                        );
                    }
                    note_sources(&leaf.extent, &mut fresh_sources);
                    positions = positions.union(&fresh);
                }
            }
            *notified = yielded;
        }
        // A store's writer drive reads its source only once told it gained items, before the
        // notification that has the store step over them.
        if matches!(self.notifies, Notifies::Items { .. }) {
            for source in &fresh_sources {
                reach(self.pipeline, &mut |breaker, _| {
                    breaker.read_source_again(source)
                });
            }
        }
        if complete {
            for region in std::mem::take(&mut self.at_close) {
                arrivals = arrivals.union(&region);
            }
        }
        // Each poll announces what its ranges newly yielded, morsel by morsel, and the first poll
        // also what its constants and starts bring.
        if !arrivals.is_empty() {
            notify_unreleased(dispatcher, execution, reach, self.pipeline, &arrivals);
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
            notify_unreleased(dispatcher, execution, reach, self.pipeline, morsel);
        }
        if !positions.is_false() {
            notify_unreleased(
                dispatcher,
                execution,
                reach,
                self.pipeline,
                &Projection::admitting(positions).guard(&self.input),
            );
        }
        if complete {
            if !execution.close_requests(self.pipeline) {
                dispatcher.close(self.pipeline);
            }
            self.closed = true;
            changed = true;
        }
        changed
    }
}

/// Queue the announced region that the pipeline's input has not released, or offer it to the
/// transaction scope whose requests the pipeline takes ([`Execution::offer_request`]).
fn notify_unreleased(
    dispatcher: &Dispatcher,
    execution: &Execution,
    reach: &mut Reach<'_>,
    pipeline: PipelineId,
    announced: &TileGuard,
) {
    let mut pending = None;
    reach(pipeline, &mut |breaker, input| {
        pending = unreleased(
            announced,
            &breaker.input_taken(input),
            &breaker.input_tiling(input),
        );
    });
    if let Some(pending) = pending
        && !execution.offer_request(pipeline, &pending)
    {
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
    execution: &Execution,
    workers: &WorkerPool,
    live: &mut [LivePipeline],
    observer: &mut dyn RunObserver,
) -> bool {
    for (pipeline, info) in dispatcher.infos.iter().take(execution.roots).enumerate() {
        if info.reads.is_empty() && !live.iter().any(|at| at.pipeline.0 == pipeline) {
            let mut input = None;
            reach(PipelineId(pipeline), &mut |breaker, at| {
                input = Some((breaker.input_tiling(at), breaker.input_taken(at)));
            });
            let (input, released) = input.expect("a reach calls the breaker it reaches");
            execution.start_whole(dispatcher, PipelineId(pipeline), &input, &released);
        }
    }
    let mut starting = true;
    loop {
        let mut sources: Vec<LiveSource> = Vec::new();
        for (_, leaf, _) in live.iter().flat_map(|at| &at.leaves) {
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
        let mut changed = execution.publish_durable_commits(dispatcher);
        for at in live.iter_mut() {
            if at.poll(dispatcher, execution, reach) {
                changed = true;
                workers.wake_scopes(dispatcher, at.pipeline);
            }
        }
        if starting {
            starting = false;
            workers.start_scopes(dispatcher);
        }
        match execution
            .claim_until_quiescent(dispatcher, reach, workers, &mut || observer.stepped())
        {
            Claimed::Done => return true,
            Claimed::Failed => return false,
            Claimed::Quiescent => {
                // A writer can wait for acknowledgements a peer's attempt delivered after the
                // poll, so the run polls again before it calls itself stuck.
                if execution.publish_durable_commits(dispatcher) {
                    continue;
                }
                assert!(
                    live.iter().any(|at| !at.closed) || execution.publication_pending(),
                    "a run whose live pipelines have all closed, and whose stores have published \
                     every commit, has a pipeline that may finish"
                );
            }
        }
        #[cfg(debug_assertions)]
        execution.assert_nothing_in_flight(dispatcher);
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
            sink.clone(),
            TargetEntry::Main(placement, Arc::default()),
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

    /// A record range over a source field yields a prefix where that field's yield is every
    /// position at or below one, whatever its other fields hold.
    #[test]
    #[cfg(debug_assertions)]
    fn a_record_range_yields_a_prefix_of_its_ordering_field() {
        let source: LiveSource = crate::interpreter::TestDataSource::new(
            "s",
            crate::ccl::Type::Base(BaseType::Int),
            Extent::Base(BaseType::Int),
        )
        .runtime();
        let extent = Extent::Record(
            [
                (SmolStr::new("a"), Extent::DataSourceDomain(source)),
                (SmolStr::new("b"), Extent::Base(BaseType::Int)),
            ]
            .into_iter()
            .collect(),
        );
        let path = ordering_path_of(&extent);
        assert_eq!(path, Some(vec![SmolStr::new("a")]));
        let path = path.expect("ordered by `a`");
        let yielded = |a: Predicate| {
            Predicate::Record(
                [(SmolStr::new("a"), a), (SmolStr::new("b"), Predicate::True)]
                    .into_iter()
                    .collect(),
            )
        };
        let upto = |last: u64| Predicate::at_or_below(Value::UInt(last));
        assert!(yields_a_prefix(&path, &yielded(upto(2))));
        assert!(!yields_a_prefix(
            &path,
            &yielded(upto(0).union(&Predicate::point(Value::UInt(2))))
        ));
        // A source whose only progress is its completion yields nothing, then everything.
        assert!(yields_a_prefix(&path, &yielded(Predicate::False)));
        assert!(yields_a_prefix(&path, &yielded(Predicate::True)));
    }

    fn two_writer_fan() -> Arc<crate::interpreter::tile_operators::FanOut> {
        use crate::ccl::context::{GlobalContext, compile_program};
        use crate::ccl::load::LoadedProgram;

        let source = indoc::indoc! {"
            out = test_sink()
            pool: Mut(Int, Txn) := 100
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

    fn two_writer_run() -> (StoreCell, transaction_scope::TransactionRun) {
        use crate::interpreter::tile_operators::StoreRead;
        let fan = two_writer_fan();
        let mut planner = Planner::default();
        planner.store_pipeline(StoreRead {
            fan: fan.id(),
            store: fan.store().unwrap(),
        });
        let mut runs = ScopeRuns::new();
        let run = transaction_scope::TransactionRun {
            writers: (0..2)
                .map(|i| planner.build_transaction(i, 1, &mut runs))
                .collect(),
            progress: 0,
        };
        (fan.store().unwrap(), run)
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
            fn process(&self, tile: &Tile) {
                self.0.send(tile.clone()).unwrap();
            }
        }

        let source = PipelineId(0);
        let sink = PipelineId(1);
        let tiling = Tiling::cells(Extent::Base(BaseType::Int));
        let tile = Tile::Scalar(ColumnValue::Ints(vec![42]));
        let (input, _, _) = ProjectionSpy::new(tile.clone(), tiling.clone());
        let mut memo = MemoProducer::over(Box::new(input), &tiling);
        memo.base_mut().downstream = Some(Arc::new(Entry::new(sink, tiling.clone())));
        memo.consume_in_pipeline(InputId::ONLY, tiling.universal_guard());
        let reader = share_breaker(memo);
        let chain = first_breaker(&*reader).unwrap();
        let (sent, received) = mpsc::channel();
        let output = Arc::new(RwLock::new(SinkBreaker::new(
            Arc::new(RwLock::new(Some(reader))),
            Arc::new(SendTile(sent)),
        )));
        let mut dispatcher = Dispatcher::new(vec![vec![], vec![source.0]], 1);
        let execution = Execution::new(&[None, None], &mut dispatcher);
        let workers = execution.worker_pool(&mut dispatcher, dop, |id| {
            Some(if id == source.0 {
                WorkerBreaker::Chain(chain.clone())
            } else {
                WorkerBreaker::Sink(output.clone())
            })
        });
        let mut reach = |id: PipelineId, call: &mut Call<'_>| {
            if id == source {
                call(&mut *chain.write().unwrap(), InputId::ONLY);
            } else {
                assert_eq!(id, sink);
                call(&mut *output.write().unwrap(), InputId::ONLY);
            }
        };
        // An exhausted input brings no new regions and closes on the first poll.
        let mut live = [LivePipeline::new(
            source,
            vec![],
            vec![],
            Notifies::Arrivals,
            tiling,
            vec![],
            vec![],
        )];
        in_a_run(|| execution.replay_retained(&dispatcher, &mut reach));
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
                &execution,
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
                Some(WorkerPipeline::Scope(ScopePipeline::Seed(
                    store.clone(),
                    InputId::ONLY,
                ))),
                None,
            ],
            ScopeSteps::default(),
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
            assert!(quiet.expect("an idle pass only checks dispatcher and scope readiness"));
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
                Some(WorkerPipeline::Scope(ScopePipeline::Seed(
                    store.clone(),
                    InputId::ONLY,
                ))),
                Some(WorkerPipeline::Scope(ScopePipeline::Seed(
                    peer_store,
                    InputId::ONLY,
                ))),
            ],
            ScopeSteps::default(),
        );
        let seed = PipelineId(0);
        let peer = PipelineId(1);
        dispatcher.queue_for(
            seed,
            &transaction_scope::transaction(&store)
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

        let (Next::Package(WorkerPackage::Input(package)), Some(claim)) = next() else {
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
    fn a_background_worker_consumes_and_finishes_a_seed_without_coordinator_claims() {
        use std::sync::mpsc;
        use std::time::Duration;
        let fan = two_writer_fan();
        let store = fan.store().unwrap();
        let input = InputId::ONLY;
        let guard = {
            let mut txn = transaction_scope::transaction(&store);
            assert!(txn.writer_of(input).is_none());
            txn.begin_run();
            txn.input_tiling(input).universal_guard()
        };
        let dispatcher = Dispatcher::new(vec![vec![]], 1);
        let seed = PipelineId(0);
        let workers = WorkerPool::new(
            2,
            vec![Some(WorkerPipeline::Scope(ScopePipeline::Seed(
                store.clone(),
                input,
            )))],
            ScopeSteps::default(),
        );
        dispatcher.queue_for(seed, &guard);
        dispatcher.close(seed);
        thread::scope(|threads| {
            let handles = workers.start(threads, &dispatcher);
            let (done, result) = mpsc::channel();
            threads.spawn(move || {
                WorkerPool::join(handles);
                let _ = done.send(());
            });
            let completed = result.recv_timeout(Duration::from_secs(5));
            dispatcher.stop_claims();
            completed.expect("the worker can consume the seed and finish its pipeline");
        });
        assert!(dispatcher.states[seed.0].phase.load() == Phase::Finished);
        assert!(
            transaction_scope::transaction(&store)
                .input_taken(input)
                .is_universal()
        );
    }

    #[test]
    fn wakes_during_a_claim_queue_exactly_one_more_visit() {
        let mut dispatcher = Dispatcher::new(vec![vec![], vec![]], 1);
        let mut execution = Execution::new(&[None, None], &mut dispatcher);
        let mut runs = ScopeRuns::new();
        for p in 0..2 {
            let (store, run) = two_writer_run();
            runs.install_transaction(&store, 0, run.writers.into_iter().next().unwrap());
            execution.attach_transaction(&store, 0, PipelineId(p), &mut dispatcher);
        }
        let workers = execution.worker_pool(&mut dispatcher, 2, |_| None);
        let next = || workers.next(&dispatcher, None, &|_| true);
        let claim_visit = || {
            let (Next::Package(WorkerPackage::Settle(visit)), activity) = next() else {
                panic!("expected a dispatcher settlement claim");
            };
            (visit, activity)
        };
        let wake = |p| workers.wake_scopes(&dispatcher, PipelineId(p));
        wake(0);
        let (first, first_activity) = claim_visit();
        let group = first.group;

        // Another worker finishes while the owner still holds its readiness claim.
        thread::scope(|threads| {
            threads.spawn(|| {
                wake(0);
                wake(0);
                wake(1);
            });
        });
        let (peer, peer_activity) = claim_visit();
        assert_ne!(peer.group, group);
        workers.run_visit(&dispatcher, peer);
        drop(peer_activity);
        assert!(
            matches!(next().0, Next::Wait(_)),
            "the successor cannot run beside its owner"
        );
        workers.run_visit(&dispatcher, first);
        drop(first_activity);

        wake(0); // This wake coalesces with the successor already queued.
        let (retry, retry_activity) = claim_visit();
        assert_eq!(retry.group, group);
        workers.run_visit(&dispatcher, retry);
        drop(retry_activity);
        assert!(
            matches!(next().0, Next::Wait(_)),
            "a quiet acknowledgement schedules nothing"
        );
    }

    #[test]
    fn the_last_body_acknowledgement_allows_a_step_while_a_reader_holds_the_breaker() {
        use crate::interpreter::tile_operators::test_helpers::keys_between;
        use std::sync::mpsc;
        use std::time::Duration;

        let request = PipelineId(0);
        let mut dispatcher = Dispatcher::new(vec![vec![]], 1);
        let mut execution = Execution::new(&[None], &mut dispatcher);
        let (store, run) = two_writer_run();
        let mut runs = ScopeRuns::new();
        runs.install_transaction(&store, 0, run.writers.into_iter().next().unwrap());
        execution.attach_transaction(&store, 0, request, &mut dispatcher);
        let steps = execution.scope_steps(&dispatcher);
        let scope = execution.request_scope(request);
        let Scope::Writer { phase, .. } = scope else {
            unreachable!()
        };
        let guard = keys_between(0, 0);
        *phase.lock().unwrap() = WriterPhase::Attempt {
            request: None,
            guard: guard.clone(),
            queued_at: 0,
        };
        let (pipeline, member, hold, step) = scope.with_body(|body| {
            let Member::Chain(member) = &body.members[0] else {
                unreachable!()
            };
            (
                body.global(PipelineId(0)),
                member.clone(),
                body.attached().hold,
                body.attached().step,
            )
        });
        dispatcher.queue_for(pipeline, &guard);
        let Next::Package(package) = dispatcher.try_claim(Some(pipeline)) else {
            panic!("claim the last body package");
        };
        assert_eq!(package.pipeline, pipeline);
        let (locked, ready) = mpsc::channel();
        let (release, released) = mpsc::channel();
        thread::scope(|threads| {
            threads.spawn(move || {
                let _reader = member.read().unwrap();
                locked.send(()).unwrap();
                released
                    .recv_timeout(Duration::from_secs(5))
                    .expect("settlement waited for the busy member");
            });
            ready.recv().unwrap();
            steps.wake(&dispatcher, pipeline);
            while steps.run_next_visit(&dispatcher) {}
            assert_ne!(dispatcher.followers_hold(hold).0 & 1, 0);
            assert_eq!(dispatcher.outstanding(step), 0);
            dispatcher.acknowledge(package);
            steps.wake(&dispatcher, pipeline);
            while steps.run_next_visit(&dispatcher) {}
            assert_eq!(dispatcher.followers_hold(hold).0 & 1, 0);
            assert_eq!(dispatcher.outstanding(step), 1);
            release.send(()).unwrap();
        });
        assert!(
            !steps.run_next_visit(&dispatcher),
            "the group has gone idle"
        );
    }

    #[test]
    fn workers_rotate_connected_scopes_while_an_independent_scope_advances() {
        let mut dispatcher = Dispatcher::new(vec![vec![], vec![], vec![], vec![0, 2], vec![]], 1);
        let mut execution = Execution::new(&[None, None, None, None, None], &mut dispatcher);
        let mut runs = ScopeRuns::new();
        for roots in [&[0, 1][..], &[2], &[3], &[4]] {
            let (store, run) = two_writer_run();
            for (writer, (root, body)) in roots.iter().zip(run.writers).enumerate() {
                runs.install_transaction(&store, writer, body);
                execution.attach_transaction(&store, writer, PipelineId(*root), &mut dispatcher);
            }
        }
        let steps = execution.scope_steps(&dispatcher);
        let guard = crate::interpreter::tile_operators::test_helpers::keys_between(0, 0);
        let controls: Vec<_> = (0..5)
            .map(|id| {
                let scope = execution.request_scope(PipelineId(id));
                let Scope::Writer { phase, store, .. } = scope else {
                    unreachable!()
                };
                *phase.lock().unwrap() = WriterPhase::Attempt {
                    request: None,
                    guard: guard.clone(),
                    queued_at: 0,
                };
                (store.clone(), scope.with_body(|body| body.attached().step))
            })
            .collect();
        // The connected writer has claimed a driver package against the current snapshot.
        let driver = execution
            .request_scope(PipelineId(1))
            .with_body(|body| body.global(body.driver));
        dispatcher.queue_for(driver, &guard);
        let package = dispatcher.claim_of(driver).expect("the writer's driver");
        steps.wake(&dispatcher, driver);
        while steps.run_next_visit(&dispatcher) {}
        assert_eq!(
            dispatcher.outstanding(controls[4].1),
            0,
            "an unrelated group's state was never inspected"
        );
        let running = controls[0].0.write();
        steps.start(&dispatcher);
        while steps.run_next_visit(&dispatcher) {}
        assert_eq!(dispatcher.outstanding(controls[4].1), 1);
        drop(running);
        while steps.run_next_visit(&dispatcher) {}
        assert!(
            controls[..4]
                .iter()
                .all(|(_, step)| dispatcher.outstanding(*step) == 0),
            "a connected decision would advance the driver's snapshot"
        );
        dispatcher.acknowledge(package);
        steps.wake(&dispatcher, driver);
        // Keep every writer eligible. Each connected writer gets a turn before any repeats.
        let mut winners = Vec::new();
        for _ in 0..4 {
            while steps.run_next_visit(&dispatcher) {}
            let eligible: Vec<_> = (0..4)
                .filter(|&id| dispatcher.outstanding(controls[id].1) != 0)
                .collect();
            assert_eq!(eligible.len(), 1);
            let id = eligible[0];
            assert!(
                !winners.contains(&id),
                "a ready writer repeated before a peer ran"
            );
            winners.push(id);
            let step = dispatcher
                .claim_of(controls[id].1)
                .expect("the admitted step");
            dispatcher.acknowledge(step);
            steps.wake(&dispatcher, controls[id].1);
        }
    }

    #[test]
    fn a_parked_writer_wakes_on_peer_progress_and_an_older_attempt_retries() {
        use crate::interpreter::tile_operators::test_helpers::keys_between;

        let (_, mut run) = two_writer_run();
        let waiting = keys_between(0, 0);
        let queued_at = run.progress;
        assert!(
            run.settle(0, queued_at, false),
            "writer zero can park at the current epoch"
        );
        run.writers[0].set_waiting(Some(waiting.clone()), None);
        assert!(run.settle(1, queued_at, false));
        assert!(!run.writers[0].offers.lock().unwrap().has_work());
        assert!(!run.settle(1, queued_at, true));
        assert!(run.writers[0].offers.lock().unwrap().has_work());
        assert_eq!(run.writers[0].take_waited(), Some(waiting));
        assert!(
            !run.settle(0, queued_at, false),
            "an attempt queued before the progress must retry"
        );
    }

    #[test]
    fn a_draining_writer_finishes_once_after_its_step() {
        let (_, mut run) = two_writer_run();
        let body = &mut run.writers[0];
        let scope = PipelineId(0);
        let mut dispatcher = Dispatcher::new(vec![vec![]], 1);
        let base = dispatcher.append_graph(body.take_graph());
        let inner = (base..base + body.members.len()).map(PipelineId);
        let step = dispatcher.add_pipeline(inner.clone().collect());
        dispatcher.take_arrivals(step);
        let hold = dispatcher.add_hold_group(inner.chain([step]));
        body.attach(&dispatcher, scope, base, step, hold);
        let mut phase = WriterPhase::Inactive;
        assert_eq!(phase.take_finish(body, &dispatcher), None);
        phase.drain(body, &dispatcher);
        loop {
            assert_eq!(phase.take_finish(body, &dispatcher), None);
            let Next::Finish { pipeline } = dispatcher.try_claim(None) else {
                panic!("closing the writer must let the body and step finish");
            };
            dispatcher.finish(dispatcher.pushes(pipeline));
            if pipeline == step {
                break;
            }
        }
        assert_eq!(phase.take_finish(body, &dispatcher), Some(scope));
        assert_eq!(phase.take_finish(body, &dispatcher), None);
    }

    /// A record with a source in a field after its first is ordered by no field.
    #[test]
    fn a_record_with_a_later_source_field_has_no_ordering_path() {
        let source: LiveSource = crate::interpreter::TestDataSource::new(
            "s",
            crate::ccl::Type::Base(BaseType::Int),
            Extent::Base(BaseType::Int),
        )
        .runtime();
        let extent = Extent::Record(
            [
                (SmolStr::new("a"), Extent::Base(BaseType::Int)),
                (SmolStr::new("b"), Extent::DataSourceDomain(source)),
            ]
            .into_iter()
            .collect(),
        );
        assert_eq!(ordering_path_of(&extent), None);
    }

    fn ordering_path_of(extent: &Extent) -> Option<Vec<SmolStr>> {
        LiveLeaf {
            consumer: Arc::new(|| {}),
            extent: extent.clone(),
        }
        .ordering_path()
    }

    /// A run that unwinds hands the `main` output's producer back to the program: here the run's
    /// first pass drains with a live source that has yielded nothing, and its idle callback panics.
    #[test]
    fn a_run_that_unwinds_gives_the_main_producer_back() {
        use crate::ccl::context::{GlobalContext, compile_program};
        use crate::ccl::load::LoadedProgram;
        use crate::interpreter::{BaseType, Extent, TestDataSource};

        struct Ignored;
        impl DataSink for Ignored {
            fn process(&self, _tile: &Tile) {}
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
    fn a_late_planning_error_clears_installed_induction_control() {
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
        let result: Result<(), &str> = {
            let mut runs = ScopeRuns::new();
            let mut planner = Planner::default();
            planner.store_pipeline(crate::interpreter::tile_operators::StoreRead {
                fan: fan.id(),
                store: store.clone(),
            });
            planner.build_scope(0, usize::MAX, &mut runs);
            assert!(induction(&store).run.is_some());
            Err("a later live-source check refuses the plan")
        };
        assert!(result.is_err());
        assert!(induction(&store).run.is_none());
        assert!(
            induction(&store)
                .seed_placements()
                .iter()
                .all(|placement| placement.get().is_none())
        );
        drop(program);
    }
}
