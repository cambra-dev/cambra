//! The planner that runs a compiled program through the dispatcher: it reads the pipelines off
//! the program's producer chains, plans each edge between two of them, and drives the run on
//! the calling thread. See `src/interpreter/design-dispatcher.md`, "Running a compiled program".

use std::ops::ControlFlow;
use std::sync::{Arc, OnceLock};
use std::sync::{PoisonError, RwLock};

use smol_str::SmolStr;

use super::workers::{WorkerPipeline, WorkerPool};
use super::*;
use crate::ccl::context::CompiledProgram;
use crate::int::Int;
use crate::interpreter::CurryLevel;
use crate::interpreter::sinks::ProducerSlot;
use crate::interpreter::tile_operators::StoreCell;
use crate::interpreter::tile_operators::{ExternalSource, SinkOutput, SourceSubscription};
use crate::interpreter::tiling::Tile;
use crate::interpreter::{BaseType, DataSink, Extent};

/// Run `program`'s pipelines through a dispatcher of `morsel_rows` on the calling thread.
/// The breakers are the producers in the chains under its sinks' producers and its `main` output's that are pipeline
/// breakers (`TileProducer::as_breaking`), each store a reader slot reaches, and each sink's
/// own and the `main` output's ([`SinkConsumer`]), whose pipeline no pipeline reads. A breaker's
/// pipeline reads the pipelines of the nearest breakers beneath it, and the consumer at the
/// breaker's input is placed in the pipeline: the [`Entry`] there for a breaker in a chain, the
/// sink's consumer for a sink, and the entry before the driver's consumer for the `main` output
/// (`CompiledOutput::main_entry`). A pipeline pulls only its breaker's input, and a sink's pipeline
/// pulls the sink's producer, so a sink receives its producer's answer one morsel at a time, and
/// the `main` output its answers merged at its finish ([`run_program_into`]). A sink is done once
/// its producer is released whole; the run ends with one pull of each sink, which signals
/// `CompiledProgram::done` once every sink is. The result is the merged tile for
/// `main`, or `None` if the program has no `main` output.
///
/// A driver, its store and its body share one graph. The store is registered before its
/// inputs so a feedback subscription refers to the same pipeline. Each transaction writer submits its proposals through its own pipeline.
///
///
/// [`SinkConsumer`]: crate::interpreter::tile_operators::SinkConsumer
///
/// After placement each leaf announces its decided region through its consumer. The first
/// poll also delivers retained output and inherited completion. Each pipeline queues the
/// unreleased rows its subscriptions name and closes its arrivals once its leaves finish.
///
/// # Errors
///
/// Planning refuses an unsupported source projection, an external source whose positions
/// are not `UInt`, a direct read shared with another pipeline, or a nested transaction store.
/// A refusal clears the placements before execution.
/// A subscription can also fail after the run has delivered output. Recovery then
/// starts from durable storage with a fresh graph.
///
/// # Panics
///
/// A dependency without a notification route violates the planner's graph invariant.
/// The panic conditions of [`run_program_into`] also apply.
pub fn run_program(
    program: &mut CompiledProgram,
    morsel_rows: usize,
) -> Result<Option<Tile>, Refused> {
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
) -> Result<Option<Tile>, Refused> {
    assert!(workers > 0, "a run has at least one worker");
    collect_run(
        program,
        morsel_rows,
        workers,
        &mut Idle(&mut sleep_when_idle),
    )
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
) -> Result<Option<Tile>, Refused> {
    collect_run(program, morsel_rows, default_workers(), &mut Idle(on_idle))
}

/// [`run_program_polling`] with `workers` workers instead of [`default_workers`].
#[cfg(test)]
pub(crate) fn run_program_polling_with_workers(
    program: &mut CompiledProgram,
    morsel_rows: usize,
    workers: usize,
    on_idle: &mut dyn FnMut(),
) -> Result<Option<Tile>, Refused> {
    collect_run(program, morsel_rows, workers, &mut Idle(on_idle))
}

/// [`run_program_polling`] with `workers` workers.
fn collect_run(
    program: &mut CompiledProgram,
    morsel_rows: usize,
    workers: usize,
    observer: &mut dyn RunObserver,
) -> Result<Option<Tile>, Refused> {
    let collected = Arc::new(Collected::default());
    run_into(program, morsel_rows, workers, collected.clone(), observer)?;
    Ok(collected.take())
}

/// [`run_program_polling`] handing `main` the answers of the `main` output (`SinkConsumer::main`):
/// with no live source, one answer at the output pipeline's finish, its morsels' answers merged
/// with what the producer states complete; over a live
/// source, each morsel's answer as it is consumed, and at the finish the answer that states the
/// output complete. The answers add up to a terminal one. The driver of a program that reads a live
/// source prints each delivery's part of the `main` output as it arrives.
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
) -> Result<(), Refused> {
    run_into(
        program,
        morsel_rows,
        default_workers(),
        main,
        &mut Idle(on_idle),
    )
}

/// Run `program`'s sink outputs, as the `cambra` executable runs a program, until every live
/// source yields everything, with [`default_workers`] workers. A `main` output, which only a
/// program compiled for its value has, is not a root. `on_idle` runs as
/// [`run_program_polling`]'s does.
///
/// # Errors
///
/// As [`run_program`]. A refused run leaves nothing placed.
///
/// # Panics
///
/// As [`run_program`].
pub(crate) fn run_program_sinks(
    program: &CompiledProgram,
    morsel_rows: usize,
    on_idle: &mut dyn FnMut(),
) -> Result<(), Refused> {
    let mut targets = Targets::default();
    targets.add_sinks(program);
    targets.run(morsel_rows, &mut Idle(on_idle)).map(|_| ())
}

/// The CLI owns its graph until exit. Every output uses the ordinary sink subscription.
pub(crate) fn run_durable_cli(
    program: &CompiledProgram,
    rows: usize,
    directory: &std::path::Path,
    identity: u64,
) -> Result<(), Refused> {
    let mut targets = Targets::default();
    targets.add_sinks(program);
    use crate::interpreter::durability::{
        committer::CheckpointCommitter, redb_storage::directory::Directory,
    };
    let storage = Directory::create(directory).map_err(|e| Refused::Subscription(e.to_string()))?;
    let mut run = targets.bind(
        Arc::new(CheckpointCommitter::new(Arc::new(storage))),
        identity,
    )?;
    run.run(rows, default_workers(), &mut Idle(&mut sleep_when_idle))
        .map(drop)
}

/// [`run_program_into`] with `workers` workers.
fn run_into(
    program: &mut CompiledProgram,
    morsel_rows: usize,
    workers: usize,
    main: Arc<dyn DataSink>,
    observer: &mut dyn RunObserver,
) -> Result<(), Refused> {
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
                TargetEntry::Main(placement, Default::default()),
            ));
        }
    }
    let returned = MainGivenBackOnUnwind {
        outputs: &mut program.outputs,
        taken: taken.clone(),
    };
    let result = run_targets(&targets, morsel_rows, workers, observer).map(|ended| match ended {
        Ended::Done => (),
        Ended::Paused => unreachable!("an observer that never breaks pauses no run"),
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
    result?;
    complete_sinks(&targets)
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
fn complete_sinks(targets: &[RunTarget]) -> Result<(), Refused> {
    for (_, _, entry) in targets {
        if let TargetEntry::Sink(consumer) = entry {
            consumer
                .try_complete()
                .map_err(|e| Refused::Subscription(e.to_string()))?;
        }
    }
    Ok(())
}

/// The coordinator reports each poll of live sources and each drained boundary inside
/// the run. Tests can also observe planning, opening deliveries and final worker counts
/// for both live and finite runs.
pub trait RunObserver {
    /// A test configures its dispatcher before the first claim, including in finite runs.
    #[cfg(test)]
    fn configure_dispatcher(&mut self, _dispatcher: &mut Dispatcher) {}

    /// The planner visits pipelines in index order before the first poll.
    #[cfg(test)]
    fn pipeline(&mut self, _name: &str, _held: bool, _external_inputs: usize) {}

    /// A leaf delivered a region to this pipeline on the opening poll.
    #[cfg(test)]
    fn started(&mut self, _pipeline: usize) {}

    /// The worker pool has joined and its claim counts are final.
    #[cfg(test)]
    fn claims(&mut self, _pipeline: usize, _count: usize, _workers: usize, _incremental: usize) {}

    /// The pass has polled its live sources and notified no pipeline yet.
    fn polled(&mut self) {}
    /// No morsel or finish is claimed and incomplete, and none is claimable. `changed` says
    /// whether the pass notified a pipeline or closed one. `Break` ends the run here.
    fn drained(&mut self, changed: bool) -> ControlFlow<()>;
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

/// How a run ended.
pub enum Ended {
    /// Every live source yields everything and every pipeline has finished. The run has taken its
    /// last pull of each sink.
    Done,
    /// The observer broke at a drained boundary. The run left nothing placed and pulled no sink.
    Paused,
}

/// The roots of a run over one compiled program's outputs, which `program` keeps.
#[derive(Default)]
pub struct Targets(Vec<RunTarget>);

/// A fixed set of subscriptions bound to one checkpoint file. Rebuild the graph
/// on failure. A resumed run must have the same executable, program and input positions.
pub struct DurableTargets {
    targets: Targets,
    storage: Binding,
    failed: bool,
}
struct Binding {
    writer: Arc<crate::interpreter::durability::committer::CheckpointCommitter>,
    records: Option<HashMap<crate::interpreter::durability::records::CheckpointKey, Vec<u8>>>,
    session: Option<Arc<crate::interpreter::durability::session::Session>>,
}
impl Targets {
    /// Use a fresh graph for a single checkpoint file. The caller supplies a stable
    /// program identity. Stdin and HTTP persist their numbered input before publication.
    /// Other sources must reproduce the same values at the same positions.
    ///
    /// # Errors
    /// Returns the storage error or a mismatched program identity.
    pub fn checkpointed(
        self,
        path: impl AsRef<std::path::Path>,
        program: u64,
    ) -> Result<DurableTargets, Refused> {
        use crate::interpreter::durability::{
            committer::CheckpointCommitter, redb_storage::RedbStorage,
        };
        let backend =
            RedbStorage::create(path).map_err(|e| Refused::Subscription(e.to_string()))?;
        self.bind(
            Arc::new(CheckpointCommitter::new(Arc::new(backend))),
            program,
        )
    }
    pub(crate) fn bind(
        self,
        writer: Arc<crate::interpreter::durability::committer::CheckpointCommitter>,
        program: u64,
    ) -> Result<DurableTargets, Refused> {
        let records = writer
            .open(program)
            .map_err(|e| Refused::Subscription(e.to_string()))?;
        Ok(DurableTargets {
            targets: self,
            storage: Binding {
                writer,
                records: Some(records),
                session: None,
            },
            failed: false,
        })
    }
}
impl DurableTargets {
    /// Run until completion or pause. Reuse this handle after a pause.
    ///
    /// # Errors
    /// A failed subscription, storage error or incompatible graph ends the run.
    pub fn run(
        &mut self,
        rows: usize,
        workers: usize,
        observer: &mut dyn RunObserver,
    ) -> Result<Ended, Refused> {
        if self.failed {
            return Err(Refused::Subscription(
                "a failed durable run requires a fresh graph".into(),
            ));
        }
        self.failed = true;
        let targets = &self.targets.0;
        let ended = run_bound(targets, rows, workers, observer, Some(&mut self.storage))?;
        if matches!(ended, Ended::Done) {
            complete_sinks(targets)?;
        }
        // A pause flushes held deliveries after the last claim. A completed
        // run has already covered the terminal records under finish claims.
        if matches!(ended, Ended::Paused) {
            self.storage
                .writer
                .wait_for_releases()
                .map_err(|e| Refused::Subscription(e.to_string()))?;
        }
        self.failed = false;
        Ok(ended)
    }
}

impl Planner {
    /// A transaction owns the chains leading back to it without crossing another store.
    fn transaction_cycle(&self, id: usize) -> Vec<bool> {
        let mut up = vec![false; self.pipelines.len()];
        let mut work = vec![id];
        while let Some(i) = work.pop() {
            if up[i] || (i != id && !matches!(self.pipelines[i].location, Located::Chain(_))) {
                continue;
            }
            up[i] = true;
            work.extend(self.pipelines[i].reads.iter().copied());
        }
        let mut cycle = vec![false; self.pipelines.len()];
        cycle[id] = true;
        loop {
            let mut changed = false;
            for (i, deps) in self.pipelines.iter().map(|plan| &plan.reads).enumerate() {
                if up[i] && !cycle[i] && deps.iter().any(|d| cycle[*d]) {
                    cycle[i] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        cycle
    }

    fn checkpoint_groups(&self) -> Vec<crate::interpreter::durability::session::CheckpointGroup> {
        use crate::interpreter::durability::session::CheckpointGroup;
        // A nested loop can separate an outer driver from its own store.
        // For each induction store, walk from the sinks without crossing it.
        // A chain that disappears on this walk is enclosed on every path.
        // Stores are registered before their inputs, so the last enclosing
        // store is the innermost. The driver's own recurrence takes precedence.
        let mut enclosing = vec![None; self.pipelines.len()];
        let mut induction = HashMap::new();
        for (id, location) in self.pipelines.iter().map(|plan| &plan.location).enumerate() {
            let Located::Store { fan, store } = location else {
                continue;
            };
            if store.read().as_induction_store().is_none() {
                continue;
            }
            let mut bypass = vec![false; self.pipelines.len()];
            let mut stack: Vec<_> = self
                .pipelines
                .iter()
                .map(|plan| &plan.location)
                .enumerate()
                .filter_map(|(i, l)| matches!(l, Located::Sink(_)).then_some(i))
                .collect();
            while let Some(i) = stack.pop() {
                if i == id || std::mem::replace(&mut bypass[i], true) {
                    continue;
                }
                stack.extend(self.pipelines[i].reads.iter().copied());
            }
            for (i, &skip) in bypass.iter().enumerate() {
                if !skip {
                    enclosing[i] = Some(id);
                }
            }
            assert!(
                induction.insert(*fan, bypass).is_none(),
                "one recurrence fan identifies exactly one induction store"
            );
        }
        let drivers: Vec<_> = self
            .pipelines
            .iter()
            .map(|plan| &plan.location)
            .map(|l| match l {
                Located::Chain(h) => h.induction_recurrence(),
                _ => None,
            })
            .collect();
        let mut assigned = vec![false; self.pipelines.len()];
        let mut groups = Vec::new();
        // A transaction result can seed a loop. Bind each transaction
        // cycle before assigning chains enclosed by the consuming loop.
        let mut stores: Vec<_> = self
            .pipelines
            .iter()
            .map(|plan| &plan.location)
            .enumerate()
            .filter_map(|(id, l)| match l {
                Located::Store { fan, store } => Some((id, *fan, store)),
                _ => None,
            })
            .collect();
        stores.sort_by_key(|(_, fan, _)| induction.contains_key(fan));
        for (id, fan, store) in stores {
            let cycle = (!induction.contains_key(&fan)).then(|| self.transaction_cycle(id));
            let mut group = CheckpointGroup {
                fan: Some(fan),
                store: Some(store.clone()),
                members: vec![],
                pipelines: vec![id],
                settle: induction.get(&fan).is_some_and(|bypass| {
                    let mut found = false;
                    for (i, reader) in drivers.iter().enumerate() {
                        if *reader == Some(fan) {
                            if bypass[i] {
                                return false;
                            }
                            found = true;
                        }
                    }
                    found
                }),
            };
            for (i, driver) in drivers.iter().enumerate() {
                let belongs = match (driver, &cycle) {
                    (Some(own), _) => *own == fan,
                    (None, Some(members)) => members[i],
                    (None, None) => enclosing[i] == Some(id),
                };
                if belongs
                    && !assigned[i]
                    && let Located::Chain(member) = &self.pipelines[i].location
                {
                    group.members.push(member.clone());
                    group.pipelines.push(i);
                    assigned[i] = true;
                }
            }
            groups.push(group);
        }
        for (i, l) in self.pipelines.iter().map(|plan| &plan.location).enumerate() {
            if !assigned[i]
                && let Located::Chain(member) = l
            {
                assert!(
                    drivers[i].is_none(),
                    "each induction driver checkpoints with its own recurrence store"
                );
                groups.push(CheckpointGroup {
                    fan: None,
                    store: None,
                    settle: false,
                    members: vec![member.clone()],
                    pipelines: vec![i],
                });
            }
        }
        groups
    }
}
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
    /// to `sink` (`SinkConsumer::main`).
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
        self.0.push((
            slot,
            SinkOutput::new(sink),
            TargetEntry::Main(placement, Default::default()),
        ));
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
    pub(crate) fn run_with_workers(
        &self,
        morsel_rows: usize,
        workers: usize,
        observer: &mut dyn RunObserver,
    ) -> Result<Ended, Refused> {
        let ended = run_targets(&self.0, morsel_rows, workers, observer)?;
        if let Ended::Done = ended {
            complete_sinks(&self.0)?;
        }
        Ok(ended)
    }
}

/// [`run_program`]'s `on_idle`: a millisecond's sleep before the next poll.
fn sleep_when_idle() {
    thread::sleep(std::time::Duration::from_millis(1));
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
    run_bound(targets, morsel_rows, workers, observer, None)
}

fn run_bound(
    targets: &[RunTarget],
    morsel_rows: usize,
    workers: usize,
    observer: &mut dyn RunObserver,
    storage: Option<&mut Binding>,
) -> Result<Ended, Refused> {
    let _sinks = SinksUnplacedOnUnwind(targets);
    let mut planner = Planner::default();
    let mut sink_pipelines = Vec::new();
    for (at, (root, _, _)) in targets.iter().enumerate() {
        let under = {
            let root = root.read().unwrap_or_else(PoisonError::into_inner);
            let producer = root.as_ref().expect("a root holds the producer it pulls");
            planner.pipelines_under(&**producer, "sink", None)
        };
        let pipeline = planner.add(Located::Sink(at), format!("SinkConsumer#{at}"), under);
        sink_pipelines.push(pipeline);
    }
    planner.check_direct();
    if let Some(refused) = planner.refused.take() {
        unplace(&planner.placements, targets);
        return Err(refused);
    }
    for plan in &planner.pipelines {
        if let Located::Store { store, .. } = &plan.location
            && let Some(reason) = store
                .read()
                .as_transaction_store()
                .and_then(|tx| tx.checkpoint_failure())
        {
            unplace(&planner.placements, targets);
            return Err(Refused::Subscription(reason));
        }
    }
    // Choose the main sink before any delivery. Reuse it across pauses so
    // an already delivered terminal morsel is remembered on the next pass.
    let inputs: Vec<_> = planner
        .pipelines
        .iter()
        .flat_map(|plan| &plan.leaves)
        .filter_map(|(_, input)| input.external.as_ref())
        .flat_map(|external| external.handles.iter().cloned())
        .collect();
    let live = !inputs.is_empty();
    let output_subscriptions: Vec<_> = targets
        .iter()
        .map(|(root, sink, entry)| match entry {
            TargetEntry::Sink(consumer) => consumer.clone(),
            TargetEntry::Main(_, subscription) => subscription
                .get_or_init(|| {
                    Arc::new(crate::interpreter::sinks::SinkConsumer::main(
                        root.clone(),
                        sink.clone(),
                        live,
                    ))
                })
                .clone(),
        })
        .collect();
    let mut checkpoints = None;
    if let Some(storage) = storage {
        if storage.session.is_none() {
            let prepared = crate::interpreter::durability::session::Session::install(
                storage.writer.clone(),
                storage.records.take().expect("a run restores once"),
                planner.checkpoint_groups(),
                &output_subscriptions,
                &inputs,
                planner.pipelines.len(),
            );
            match prepared {
                Ok(session) => storage.session = Some(session),
                Err(e) => {
                    unplace(&planner.placements, targets);
                    return Err(Refused::Subscription(e.to_string()));
                }
            }
        }
        checkpoints = storage.session.clone();
    }
    for ((_, _, entry), (pipeline, breaker)) in targets
        .iter()
        .zip(sink_pipelines.iter().zip(&output_subscriptions))
    {
        let local = PipelineId(*pipeline);
        match entry {
            TargetEntry::Sink(consumer) => {
                consumer.place(local, breaker.input_tiling(InputId::ONLY))
            }
            TargetEntry::Main(placement, _) => placement.set(Some(local)),
        }
    }
    let reads = planner
        .pipelines
        .iter_mut()
        .map(|plan| std::mem::take(&mut plan.reads))
        .collect();
    let mut dispatcher = Dispatcher::new(reads, morsel_rows);
    let workers = worker_pool(&mut dispatcher, workers, |p| {
        match &planner.pipelines[p].location {
            Located::Chain(handle) => WorkerPipeline::Breaker(handle.clone()),
            Located::Sink(sink) => WorkerPipeline::Breaker(output_subscriptions[*sink].clone()),
            Located::Store { store, .. } => WorkerPipeline::Store(store.clone()),
        }
    });
    let mut reach = |pipeline: PipelineId, call: &mut Call<'_>| workers.reach(pipeline, call);
    dispatcher.plan_outputs(&mut reach);
    dispatcher.checkpoints = checkpoints;
    let mut subscriptions = Vec::new();
    let mut sources: Vec<Leaf> = Vec::new();
    let mut registered = HashMap::new();
    for (id, plan) in std::mem::take(&mut planner.pipelines)
        .into_iter()
        .enumerate()
    {
        let leaves = plan.leaves;
        let pipeline = PipelineId(id);
        let held = !dispatcher.infos[id].reads.is_empty();
        // The arrival feed keeps the queue open until the poller has delivered both source
        // and inherited regions, even if a retained breaker output closes its feed first.
        if held && (!leaves.is_empty() || !planner.inherited.is_empty()) {
            dispatcher.take_arrivals(pipeline);
        }
        if let Located::Store { store, .. } = &plan.location
            && let Some(input) = store
                .read()
                .as_transaction_store()
                .and_then(|tx| tx.checkpoint_input())
        {
            dispatcher.states[id]
                .unfinished
                .fetch_add(1, Ordering::AcqRel);
            dispatcher.subscriptions.push(input.pending.clone());
            subscriptions.push((PipelineId(id), input));
        }
        reach(pipeline, &mut |breaker, at| {
            dispatcher.consumes_input(pipeline, breaker.input_tiling(at));
        });
        for (consumer, input) in leaves {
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
            if leaf.readers.contains(&id) {
                continue;
            }
            let one = leaf
                .input
                .external
                .as_ref()
                .map_or(&Projection::Everything, |input| &input.probe);
            leaf.readers.push(id);
            if source_arrivals(&leaf.consumer, pipeline, one)
                .iter()
                .any(|a| Projection::of(&a.guard).is_err())
            {
                unplace(&planner.placements, targets);
                return Err(Refused::Plan(format!(
                    "a source's arrivals reach {} as a region that is no projection of its keys, which no morsel names",
                    plan.name
                )));
            }
        }
        #[cfg(test)]
        observer.pipeline(
            &plan.name,
            held,
            external_sources(sources.iter().filter(|leaf| leaf.readers.contains(&id))).len(),
        );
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
            != Extent::UInt
    }) {
        unplace(&planner.placements, targets);
        return Err(Refused::Plan(
            "an external source must use UInt positions".into(),
        ));
    }
    #[cfg(test)]
    observer.configure_dispatcher(&mut dispatcher);
    let dispatcher = Arc::new(dispatcher);
    for (id, input) in subscriptions {
        let entry = Entry::new(id, input.tiling.clone());
        let target = Arc::downgrade(&dispatcher);
        input.subscribe(Box::new(move |event| {
            let Some(dispatcher) = target.upgrade() else {
                return;
            };
            match event {
                Err(reason) => {
                    let _ = dispatcher.subscription_failure.set(reason);
                    dispatcher.fail();
                }
                Ok(None) => dispatcher.count_toward_close(id.0),
                Ok(Some(region)) => {
                    let mut landing = Landing::subscription(&dispatcher);
                    entry.notify(&region, &mut landing);
                    for arrival in landing.arrivals() {
                        dispatcher.queue_for(arrival.pipeline, &arrival.guard);
                    }
                }
            }
        }));
    }
    let _run_subscription = dispatcher.checkpoints.as_ref().map(|session| {
        let target = Arc::downgrade(&dispatcher);
        session.writer.subscribe_run(Box::new(move |event| {
            let Some(dispatcher) = target.upgrade() else {
                return;
            };
            match event {
                Err(reason) => {
                    let _ = dispatcher.subscription_failure.set(reason);
                    dispatcher.fail();
                }
                Ok(true) => {
                    dispatcher.unfinished.fetch_add(1, Ordering::AcqRel);
                    assert!(
                        !dispatcher.pending_write.swap(true, Ordering::AcqRel),
                        "a run input opens once per busy interval"
                    );
                }
                Ok(false) => {
                    let before = dispatcher.unfinished.fetch_sub(1, Ordering::AcqRel);
                    assert!(
                        before > 0 && dispatcher.pending_write.swap(false, Ordering::AcqRel),
                        "only an outstanding run input can finish"
                    );
                    dispatcher.advance();
                }
            }
        }))
    });
    // Finish the first poll before a worker can release any of the opening snapshots.
    let changed = in_a_run(|| {
        poll_sources(
            &dispatcher,
            &mut reach,
            &mut sources,
            observer,
            Some(&planner.inherited),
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
                    !threads.is_empty(),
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
            !dispatcher.has_failed() || dispatcher.subscription_failure.get().is_some(),
            "a run fails only by a panic, which the coordinator or a worker resumes"
        );
        done
    });
    #[cfg(test)]
    workers.report(observer);
    drop(workers);
    if let Some(reason) = dispatcher.subscription_failure.get() {
        unplace(&planner.placements, targets);
        return Err(Refused::Subscription(reason.clone()));
    }
    Ok(match done {
        true => Ended::Done,
        false => {
            // The next run plans the graph afresh and places what it reaches.
            unplace(&planner.placements, targets);
            for sink in &output_subscriptions {
                sink.settle_at_pause()
                    .map_err(|e| Refused::Subscription(e.to_string()))?;
            }
            Ended::Paused
        }
    })
}

pub(super) fn worker_pool(
    dispatcher: &mut Dispatcher,
    count: usize,
    target: impl Fn(usize) -> WorkerPipeline,
) -> WorkerPool {
    let pipelines = dispatcher
        .infos
        .iter_mut()
        .enumerate()
        .map(|(id, info)| {
            let pipeline = target(id);
            info.concurrent = match &pipeline {
                WorkerPipeline::Breaker(handle) => consumes_at_once(&**handle),
                WorkerPipeline::Store(..) => false,
            };
            pipeline
        })
        .collect();
    WorkerPool::new(count, pipelines)
}

/// Consume and finish what the dispatcher hands out, on the coordinator or through the
/// `workers`, until every pipeline has finished, the run has failed, or the run is
/// quiescent. A quiet pass has no claimable work, active handlers or pending publication, and
/// its generation still matches the claim.
fn claim_until_quiescent(
    dispatcher: &Dispatcher,
    reach: &mut Reach<'_>,
    workers: &WorkerPool,
    threaded: bool,
    sources_closed: bool,
) -> Claimed {
    loop {
        let (next, (mut reserved, _activity)) = workers.next(dispatcher, None, false);
        let mut claim_reach = |id: PipelineId, call: &mut Call<'_>| {
            if let Some(seed) = reserved.take() {
                seed.reach(call);
            } else {
                reach(id, call);
            }
        };
        match next {
            Next::Morsel(morsel) => {
                if threaded {
                    workers.consume_on_coordinator(dispatcher, morsel, &mut claim_reach);
                } else {
                    consume_with(dispatcher, &mut claim_reach, morsel);
                }
            }
            Next::Finish { pipeline } => workers.finish(dispatcher, pipeline, &mut claim_reach),
            Next::Wait(generation) => {
                if !dispatcher
                    .subscriptions
                    .iter()
                    .any(|p| p.load(Ordering::Acquire))
                    && !(sources_closed && dispatcher.pending_write.load(Ordering::Acquire))
                    && workers.drained(dispatcher, &generation, threaded)
                {
                    return Claimed::Quiescent;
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
    Quiescent,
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

/// Unplace every entry in `placements` and every sink consumer of `targets`.
/// An entry left placed takes a delivery as a morsel of a
/// pipeline that no dispatcher holds instead of passing it to its inline reader
/// (`Entry::notify`).
fn unplace(placements: &[Placement], targets: &[RunTarget]) {
    for placement in placements {
        placement.set(None);
    }
    for (_, _, entry) in targets {
        match entry {
            TargetEntry::Sink(consumer) => consumer.unplace(),
            TargetEntry::Main(placement, _) => placement.set(None),
        }
    }
}

/// A planning error prevents execution. A subscription failure ends a run that may have delivered output.
#[derive(Debug)]
pub enum Refused {
    Plan(String),
    Subscription(String),
}

impl std::fmt::Display for Refused {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Plan(reason) => f.write_str(reason),
            Self::Subscription(reason) => write!(f, "input subscription failed: {reason}"),
        }
    }
}

impl std::error::Error for Refused {}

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
    Main(Placement, OnceLock<SinkTarget>),
}

impl OutputProgress {
    /// Each reader owes one feed per producer, however many domains reach it.
    pub(super) fn plan_readers(&mut self, producer: usize, outputs: &[Output]) {
        for (reader, ports) in &mut self.readers {
            assert!(
                ports.is_empty(),
                "each producer plans its reader's feed once"
            );
            ports.extend(outputs.iter().enumerate().filter_map(|(id, port)| {
                routes_to(&port.downstream, &pushes_of(&port.tiling), *reader).then_some(id)
            }));
            assert!(
                !ports.is_empty(),
                "every breaker dependency has a notification route from pipeline {producer} to pipeline {reader}"
            );
        }
    }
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
                BaseType::Int => Value::Int(Int::ZERO),
                BaseType::String => Value::String(SmolStr::default()),
                BaseType::Bool => Value::Bool(false),
                BaseType::Unit => Value::Unit,
            }],
            Extent::UInt | Extent::DataSourceDomain(_) => vec![Value::UInt(0)],
            Extent::UIntRange(_) => vec![Value::index(0)],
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

/// Whether any representative push reaches the reader's entry.
fn routes_to(consumer: &SharedConsumer, regions: &[Projection], reader: usize) -> bool {
    let mut landing = Landing::route();
    for region in regions {
        crate::interpreter::notifications::notify_shared(consumer, region, &mut landing);
    }
    landing
        .routes()
        .into_iter()
        .any(|route| route.pipeline.0 == reader)
}

/// The source probe checks reachability and the shape of the reader's input regions together.
fn source_arrivals(
    consumer: &SharedConsumer,
    reader: PipelineId,
    region: &Projection,
) -> Vec<Arrival> {
    let mut landing = Landing::probe(reader);
    crate::interpreter::notifications::notify_shared(consumer, region, &mut landing);
    let mut arrivals = landing.arrivals();
    arrivals.retain(|arrival| arrival.pipeline.0 == reader.0);
    assert!(
        !arrivals.is_empty(),
        "every source dependency has a notification route to pipeline {}",
        reader.0
    );
    arrivals
}

/// Where [`run_program`] finds a pipeline's breaker.
enum Located {
    /// The shared cell owning a breaker subscription.
    Chain(BreakerHandle),
    /// The breaker of the sink, or the `main` output, of this index among the run's targets
    /// ([`SinkConsumer`]).
    ///
    /// [`SinkConsumer`]: crate::interpreter::tile_operators::SinkConsumer
    Sink(usize),
    /// The store that publishes the feedback snapshot for this fan-out.
    Store { fan: usize, store: StoreCell },
}

struct PipelinePlan {
    location: Located,
    name: String,
    reads: Vec<usize>,
    leaves: Vec<(SharedConsumer, SourceSubscription)>,
}

/// Pipelines discovered beneath the outputs. Their indices are dispatcher pipeline IDs.
#[derive(Default)]
pub(super) struct Planner {
    /// Outstanding reader statements from a previous version, taken before any worker starts.
    inherited: Vec<(SharedConsumer, Projection)>,
    pipelines: Vec<PipelinePlan>,
    /// Entries to clear together on pause, refusal or unwind.
    placements: Vec<Placement>,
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
            for placement in &self.placements {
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
    leaves: Vec<(SharedConsumer, SourceSubscription)>,
    /// The constant collections above those breakers that are no function operand: producers
    /// with no input and keys of their own that keep no consumer, so no probe names their keys.
    unprobed: Vec<String>,
}

/// A leaf subscription. Only a domain backed by external sources can advance after opening.
struct Leaf {
    consumer: SharedConsumer,
    input: SourceSubscription,
    notified: Projection,
    readers: Vec<usize>,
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
        self.refused.get_or_insert(Refused::Plan(why));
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
            let pipeline = self.pipelines.iter().position(
                |located| matches!(&located.location, Located::Store { fan: id, .. } if *id == fan),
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
            && let Some(pipeline) = self.pipelines.iter().position(
                |at| matches!(&at.location, Located::Chain(seen) if Arc::ptr_eq(seen, handle)),
            )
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
        self.placements.push(placement);
        Beneath {
            pipelines: vec![(pipeline, true)],
            ..Beneath::default()
        }
    }

    /// Register the store before following its feedback edges back to its readers.
    pub(super) fn store_pipeline(
        &mut self,
        read: crate::interpreter::tile_operators::StoreRead,
    ) -> Option<usize> {
        if let Some(id) = self.pipelines.iter().position(
            |location| matches!(&location.location, Located::Store { fan, .. } if *fan == read.fan),
        ) {
            return Some(id);
        }
        if read.store.read().as_transaction_store().is_some()
            && !matches!(read.store.read().tiling(), Tiling::Store { .. })
        {
            self.refuse(format!(
                "a nested transaction store has a separate frontier per enclosing row: {}",
                read.store.read().tiling()
            ));
            return None;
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
        self.pipelines[id].reads = below.pipelines.into_iter().map(|(dep, _)| dep).collect();
        self.pipelines[id].leaves = below.leaves;
        let breaker = store
            .as_breaking()
            .expect("a planned store consumes decisions");
        let mut placements = breaker.entry_placements(InputId::ONLY);
        placements.extend(breaker.seed_placements());
        for place in &placements {
            place.set(Some(PipelineId(id)));
        }
        self.placements.extend(placements);
        Some(id)
    }

    /// Add the pipeline and record its input edges.
    fn add(&mut self, located: Located, name: String, below: Beneath) -> usize {
        let pipeline = self.pipelines.len();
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
        self.pipelines.push(PipelinePlan {
            location: located,
            name,
            reads: below.pipelines.into_iter().map(|(read, _)| read).collect(),
            leaves: below.leaves,
        });
        pipeline
    }

    /// Direct readers need exclusive access because releasing their input removes its rows.
    fn check_direct(&mut self) {
        if self.refused.is_some() {
            return;
        }
        for &(read, reader) in &self.direct {
            if self
                .pipelines
                .iter()
                .filter(|plan| plan.reads.contains(&read))
                .count()
                != 1
            {
                self.refused.get_or_insert(Refused::Plan(format!(
                    "{} reads {} directly, which another pipeline reads too; only a fan-out slot \
                     keeps one reader's release from removing what another still reads",
                    self.pipelines[reader].name, self.pipelines[read].name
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
    if pieces.len() < 2 {
        return true;
    }
    // A subscription can map disjoint source keys to the same outer row.
    // Two morsels that touch that row could both read and release it.
    let mut previous = Predicate::False;
    for piece in pieces {
        let Some(guard) = landed(piece) else {
            return false;
        };
        let rows = guard.touched_keys();
        if !previous.intersect(&rows).is_false() {
            return false;
        }
        previous = previous.union(&rows);
    }
    true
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
        let available = self.input.source.available();
        debug_assert_eq!(self.notified.minus(&available), Projection::Nothing);
        let fresh = available.minus(&self.notified);
        if fresh == Projection::Nothing {
            return Vec::new();
        }
        let pieces = self.input.source.morsels(&fresh, rows);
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
            .all(|&id| lands_as_morsels(&self.consumer, PipelineId(id), &pieces))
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

/// Deliver whole operands first so a product can pair them with each range cut.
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
        // A whole operand can wake the same reader as a partitioned source.
        // Keep the source cuts and use one whole wake for any remaining keys.
        let whole = self.morsels.iter().find(|region| region.is_universal());
        for region in self
            .morsels
            .iter()
            .filter(|region| !region.is_universal())
            .chain(whole)
        {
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
fn external_sources<'a>(leaves: impl IntoIterator<Item = &'a Leaf>) -> Vec<ExternalSource> {
    let mut sources: Vec<ExternalSource> = Vec::new();
    for source in leaves
        .into_iter()
        .filter(|leaf| leaf.notified != Projection::Everything)
        .filter_map(|leaf| leaf.input.external.as_ref())
        .flat_map(|external| &external.handles)
    {
        if !sources.iter().any(|seen| Arc::ptr_eq(seen, source)) {
            sources.push(source.clone());
        }
    }
    sources
}

/// Poll each external source once, then deliver through the placed subscriptions.
/// The opening poll carries inherited regions, even when that list is empty.
fn poll_sources(
    dispatcher: &Dispatcher,
    reach: &mut Reach<'_>,
    leaves: &mut Vec<Leaf>,
    observer: &mut dyn RunObserver,
    opening: Option<&[(SharedConsumer, Projection)]>,
) -> bool {
    let sources = external_sources(leaves.iter());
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
        if opening.is_some() && !info.outputs.is_empty() {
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
        for &id in &leaf.readers {
            let at = &mut arrivals[id];
            at.has_leaf = true;
            at.open |= leaf.notified != Projection::Everything;
        }
    }
    // An inherited region needs acknowledgement even if a leaf released the same keys.
    for arrival in Landing::inherited_arrivals(dispatcher, opening.unwrap_or_default()) {
        let id = arrival.pipeline.0;
        arrivals[id].inherit(dispatcher.rows_named(id, &arrival.guard));
    }
    leaves.retain(|leaf| leaf.notified != Projection::Everything);
    for (id, at) in arrivals.into_iter().enumerate() {
        let pipeline = PipelineId(id);
        let info = &dispatcher.infos[id];
        if !at.has_leaf && opening.is_none() {
            continue;
        }
        let input = info.input.as_ref().expect("a placed pipeline has an input");
        #[cfg(test)]
        if opening.is_some() && !at.morsels.is_empty() {
            observer.started(id);
        }
        if !at.morsels.is_empty() || at.inherited.is_some() {
            let mut released = None;
            reach(pipeline, &mut |breaker, input| {
                released = Some(breaker.input_released(input))
            });
            let (pending, inherited) = at.pending_morsels(input, &released.unwrap());
            if let Some(guard) = inherited {
                dispatcher.queue_for(pipeline, &guard);
            }
            for piece in pending {
                dispatcher.admit(pipeline, &piece);
            }
        }
        if !at.open && dispatcher.close_arrivals(pipeline) {
            changed = true;
        }
    }
    changed
}

fn drive(
    dispatcher: &Dispatcher,
    reach: &mut Reach<'_>,
    workers: &WorkerPool,
    threaded: bool,
    leaves: &mut Vec<Leaf>,
    observer: &mut dyn RunObserver,
    mut changed: bool,
) -> bool {
    loop {
        match claim_until_quiescent(dispatcher, reach, workers, threaded, leaves.is_empty()) {
            Claimed::Done => return true,
            Claimed::Failed => return false,
            Claimed::Quiescent => assert!(
                !leaves.is_empty(),
                "a run whose live pipelines have all closed has a pipeline that may finish"
            ),
        }
        #[cfg(debug_assertions)]
        assert!(
            dispatcher.in_flight().is_empty(),
            "a drained boundary holds no claims"
        );
        if observer.drained(changed).is_break() {
            return false;
        }
        changed = poll_sources(dispatcher, reach, leaves, observer, None);
    }
}

#[cfg(test)]
pub(crate) mod observations {
    use super::*;

    #[derive(Debug, Default)]
    pub(crate) struct Pipeline {
        pub name: String,
        pub held: bool,
        pub external_inputs: usize,
        pub started: bool,
        pub worker_claims: usize,
        pub workers_used: usize,
        pub incremental_claims: usize,
    }

    /// Observations for one run. A resumed run starts pipeline indices at zero
    /// and uses a fresh recorder.
    pub(crate) struct Recording<O> {
        inner: O,
        pub pipelines: Vec<Pipeline>,
    }

    impl<O> Recording<O> {
        pub(crate) fn new(inner: O) -> Self {
            Self {
                inner,
                pipelines: Vec::new(),
            }
        }
    }

    impl<O: RunObserver> RunObserver for Recording<O> {
        fn configure_dispatcher(&mut self, dispatcher: &mut Dispatcher) {
            self.inner.configure_dispatcher(dispatcher);
        }

        fn pipeline(&mut self, name: &str, held: bool, external_inputs: usize) {
            self.pipelines.push(Pipeline {
                name: name.to_owned(),
                held,
                external_inputs,
                ..Pipeline::default()
            });
        }

        fn started(&mut self, pipeline: usize) {
            self.pipelines[pipeline].started = true;
        }

        fn claims(&mut self, pipeline: usize, count: usize, workers: usize, incremental: usize) {
            let at = &mut self.pipelines[pipeline];
            at.worker_claims = count;
            at.workers_used = workers;
            at.incremental_claims = incremental;
        }

        fn polled(&mut self) {
            self.inner.polled();
        }

        fn drained(&mut self, changed: bool) -> ControlFlow<()> {
            self.inner.drained(changed)
        }
    }

    pub(crate) fn observe(
        program: &mut CompiledProgram,
        rows: usize,
        workers: usize,
        on_idle: &mut dyn FnMut(),
    ) -> Result<(Option<Tile>, Vec<Pipeline>), Refused> {
        let mut observer = Recording::new(Idle(on_idle));
        let main = collect_run(program, rows, workers, &mut observer)?;
        Ok((main, observer.pipelines))
    }

    pub(crate) fn observe_into(
        program: &mut CompiledProgram,
        rows: usize,
        main: Arc<dyn DataSink>,
        on_idle: &mut dyn FnMut(),
    ) -> Result<Vec<Pipeline>, Refused> {
        let mut observer = Recording::new(Idle(on_idle));
        run_into(program, rows, default_workers(), main, &mut observer)?;
        Ok(observer.pipelines)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[rstest::rstest]
    #[case::main("[1, 2, 3]")]
    #[case::named(indoc::indoc! {"
        out = test_sink()
        out << [1, 2, 3]
    "})]
    fn terminal_storage_failure_prevents_completion(
        #[case] source: &str,
        #[values(1, 4)] workers: usize,
    ) {
        use crate::ccl::{
            context::{GlobalContext, compile_program},
            load::LoadedProgram,
        };
        use crate::interpreter::durability::{
            committer::{CheckpointCommitter, CheckpointStorage},
            records::{Batch, CheckpointError, CheckpointKey, Partition},
        };
        use crate::interpreter::tile_operators::checkpoint;
        struct FailTerminal;
        impl CheckpointStorage for FailTerminal {
            fn open(&self, _: u64) -> Result<HashMap<CheckpointKey, Vec<u8>>, CheckpointError> {
                Ok(HashMap::new())
            }
            fn commit(&self, _: Partition, batches: Vec<Batch>) -> Result<(), CheckpointError> {
                for (key, value) in batches.into_iter().flat_map(|b| b.writes) {
                    if let (CheckpointKey::Sink(_), Some(bytes)) = (key, value) {
                        let (_, terminal): (TileGuard, bool) = checkpoint::decode("sink", &bytes);
                        if terminal {
                            return Err(CheckpointError::Storage("refused terminal output".into()));
                        }
                    }
                }
                Ok(())
            }
        }
        let mut ctx = GlobalContext::default();
        let _sink = ctx.register_test_sink("out");
        let mut program = compile_program(&mut ctx, &LoadedProgram::test(source)).unwrap();
        let mut targets = Targets::default();
        targets.add_sinks(&program);
        if let Some(producer) = program.main_mut().and_then(|o| o.producer.take()) {
            targets.add_main(
                &program,
                Arc::new(RwLock::new(Some(producer))),
                Arc::new(Collected::default()),
            );
        }
        let mut durable = targets
            .bind(
                Arc::new(CheckpointCommitter::new(Arc::new(FailTerminal))),
                1,
            )
            .unwrap();
        let result = durable.run(1, workers, &mut Idle(&mut || {}));
        assert!(
            matches!(result,Err(Refused::Subscription(ref msg)) if msg.contains("refused terminal output")),
            "a terminal storage error must reach the run even after the last finish"
        );
        assert!(
            program.done.try_recv().is_err(),
            "a refused terminal checkpoint must not signal sink completion"
        );
    }

    fn output(reader: usize, tiling: Tiling) -> Output {
        Output {
            downstream: Arc::new(Entry::new(PipelineId(reader), tiling.clone())),
            tiling,
        }
    }

    fn with_outputs(reads: Vec<Vec<usize>>, ports: &[Output]) -> Dispatcher {
        let mut dispatcher = Dispatcher::new(reads, 1);
        dispatcher.set_outputs(0, ports.to_vec());
        dispatcher.states[0].progress().plan_readers(0, ports);
        dispatcher
    }

    #[test]
    fn overlapping_contributions_can_land_after_a_terminal_snapshot() {
        use crate::interpreter::tile_operators::test_helpers::keys_between;
        let rows = Tiling::data_function(Extent::UInt, Tiling::cells(Extent::Base(BaseType::Int)));
        let d = with_outputs(vec![vec![], vec![0]], &[output(1, rows.clone())]);
        let source = PipelineId(0);
        let mut late = d.pushes(source);
        late.publish(0, &keys_between(2, 5), None, |g, _| vec![g.clone()]);
        let mut early = d.pushes(source);
        early.publish(0, &keys_between(0, 3), None, |g, _| {
            assert_eq!(g, &keys_between(0, 1));
            vec![g.clone()]
        });
        d.land(early);
        let mut last = d.pushes(source);
        let all = rows.universal_guard();
        last.publish(0, &all, None, |g, _| {
            assert_eq!(g, &guard_minus(&all, &keys_between(0, 5)));
            vec![g.clone()]
        });
        d.land(last);
        assert!(
            !d.states[1].queue.is_closed(),
            "one contribution is in flight"
        );
        d.land(late);
        assert!(d.states[1].queue.is_closed());
        for _ in 0..3 {
            d.acknowledge(d.claim_morsel(PipelineId(1)).unwrap());
        }
        assert!(d.ready_to_finish(1));
    }

    #[test]
    fn a_stale_snapshot_cannot_undo_a_newer_reservation() {
        use crate::interpreter::tile_operators::test_helpers::keys_between;
        let rows = Tiling::data_function(Extent::UInt, Tiling::cells(Extent::Base(BaseType::Int)));
        let d = with_outputs(vec![vec![], vec![0]], &[output(1, rows)]);
        let source = PipelineId(0);
        let mut stale = d.pushes(source);
        let older = keys_between(0, 4);
        let mut first = d.pushes(source);
        first.publish(0, &keys_between(0, 9), None, |g, _| vec![g.clone()]);
        stale.publish(0, &older, None, |_, _| {
            panic!("a stale snapshot has no fresh keys")
        });
        d.land(stale);
        let mut next = d.pushes(source);
        next.publish(0, &keys_between(0, 11), None, |g, _| vec![g.clone()]);
        d.land(next);
        let suffix = d.claim_morsel(PipelineId(1)).unwrap();
        assert_eq!(suffix.guard, keys_between(10, 11));
        d.acknowledge(suffix);
        d.land(first);
        let first = d.claim_morsel(PipelineId(1)).unwrap();
        assert_eq!(first.guard, keys_between(0, 9));
        d.acknowledge(first);
        assert!(d.claim_morsel(PipelineId(1)).is_none());
    }

    #[test]
    fn concurrent_publications_of_the_same_region_close_after_the_last_landing() {
        use crate::interpreter::tile_operators::test_helpers::keys_between;
        let rows = Tiling::data_function(Extent::UInt, Tiling::cells(Extent::Base(BaseType::Int)));
        let d = with_outputs(vec![vec![], vec![0]], &[output(1, rows.clone())]);
        let reader = PipelineId(1);
        let source = PipelineId(0);
        let all = rows.universal_guard();
        let lower = keys_between(0, 4);
        let mut delayed = d.pushes(source);
        delayed.publish(0, &lower, None, |g, _| vec![g.clone()]);
        let start = std::sync::Barrier::new(4);
        thread::scope(|scope| {
            for _ in 0..4 {
                scope.spawn(|| {
                    let mut pushes = d.pushes(source);
                    start.wait();
                    pushes.publish(0, &all, None, |g, _| vec![g.clone()]);
                    d.land(pushes);
                });
            }
        });
        let upper = d.claim_morsel(reader).expect("the terminal suffix landed");
        assert_eq!(upper.guard, guard_minus(&all, &lower));
        d.acknowledge(upper);
        assert!(d.claim_morsel(reader).is_none());
        assert!(
            !d.states[1].queue.is_closed(),
            "the delayed publication still owes its prefix"
        );
        d.land(delayed);
        let first = d.claim_morsel(reader).unwrap();
        assert_eq!(first.guard, lower);
        assert!(!d.ready_to_finish(1));
        d.acknowledge(first);
        assert!(d.ready_to_finish(1), "each region landed exactly once");
    }

    #[test]
    fn outputs_close_independently_after_the_last_landing() {
        use crate::interpreter::tile_operators::test_helpers::keys_between;
        let scalar = Tiling::cells(Extent::Base(BaseType::Int));
        let rows = Tiling::data_function(Extent::UInt, scalar.clone());
        let d = with_outputs(
            vec![vec![], vec![0], vec![0]],
            &[output(1, rows.clone()), output(2, scalar.clone())],
        );
        let source = PipelineId(0);
        let row_reader = PipelineId(1);
        let scalar_reader = PipelineId(2);
        let sparse = keys_between(1, 1).union(&keys_between(3, 3));
        let mut first = d.pushes(source);
        first.publish(0, &sparse, None, |g, _| vec![g.clone()]);
        let mut last = d.pushes(source);
        last.publish(0, &rows.universal_guard(), None, |g, _| vec![g.clone()]);
        d.land(last);
        assert!(
            !d.states[1].queue.is_closed(),
            "an earlier claim still owes the sparse region"
        );
        d.land(first);
        assert!(
            d.states[1].queue.is_closed(),
            "all completed regions have landed"
        );
        assert!(
            !d.states[2].queue.is_closed(),
            "closing one output leaves its sibling open"
        );
        let mut seen = rows.empty_guard();
        while let Some(m) = d.claim_morsel(row_reader) {
            assert!(seen.intersect(&m.guard).is_empty(), "each key lands once");
            seen = seen.union(&m.guard);
            d.acknowledge(m);
        }
        assert!(
            seen.is_universal(),
            "the two landings cover holes and absent positions"
        );
        assert!(
            d.ready_to_finish(1),
            "the first output releases its reader before its sibling closes"
        );
        d.begin_finish(row_reader);
        d.finish(d.pushes(row_reader));
        let mut repeated = d.pushes(source);
        repeated.publish(0, &sparse, None, |g, _| vec![g.clone()]);
        repeated.publish(1, &scalar.universal_guard(), None, |g, _| vec![g.clone()]);
        d.land(repeated);
        assert!(d.states[0].progress().readers.is_empty());
        assert!(
            d.pushes(source).has_readers(),
            "closing feeds preserves the wiring"
        );
        assert!(
            !d.pushes(scalar_reader).has_readers(),
            "a sink has no output ports"
        );
        assert!(d.claim_morsel(row_reader).is_none());
        let value = d
            .claim_morsel(scalar_reader)
            .expect("the scalar reaches its own reader");
        assert_eq!(value.guard, scalar.universal_guard());
        d.acknowledge(value);
        d.close(source);
        d.begin_finish(source);
        d.finish(d.pushes(source));
        assert!(
            !d.ready_to_finish(1) && d.ready_to_finish(2),
            "finish counts each upstream pipeline once"
        );
    }

    #[test]
    fn released_positions_close_without_an_extra_delivery() {
        use crate::interpreter::tile_operators::test_helpers::keys_between;
        let scalar = Tiling::cells(Extent::Base(BaseType::Int));
        let rows = Tiling::data_function(Extent::UInt, scalar.clone());
        let d = with_outputs(
            vec![vec![], vec![0], vec![0]],
            &[output(1, rows.clone()), output(2, scalar)],
        );
        let mut p = d.pushes(PipelineId(0));
        let held = keys_between(2, 3);
        let all = rows.universal_guard();
        let released = guard_minus(&all, &held);
        p.publish(0, &all, Some(&released), |g, _| vec![g.clone()]);
        assert!(!d.states[1].queue.is_closed(), "held keys remain in flight");
        d.land(p);
        assert!(d.states[1].queue.is_closed());
        let mut stale = d.pushes(PipelineId(0));
        stale.publish(0, &rows.universal_guard(), None, |_, _| {
            panic!("a delayed observation never republishes released positions")
        });
        d.land(stale);
        let m = d.claim_morsel(PipelineId(1)).unwrap();
        assert_eq!(m.guard, held);
        d.acknowledge(m);
        assert!(d.ready_to_finish(1));
        assert!(!d.ready_to_finish(2));
        let all = Tiling::cells(Extent::Base(BaseType::Int)).universal_guard();
        let mut last = d.pushes(PipelineId(0));
        last.publish(1, &all, Some(&all), |_, _| {
            panic!("the reader released all values")
        });
        d.land(last);
        assert!(
            d.ready_to_finish(2),
            "a fully released output needs no notification"
        );
    }

    #[test]
    fn closing_arrivals_leaves_the_breaker_feed_open() {
        let scalar = Tiling::cells(Extent::Base(BaseType::Int));
        let mut d = with_outputs(vec![vec![], vec![0]], &[output(1, scalar.clone())]);
        let reader = PipelineId(1);
        assert!(!d.close_arrivals(reader));
        d.take_arrivals(reader);
        assert!(d.close_arrivals(reader));
        assert!(!d.close_arrivals(reader));
        assert!(!d.only_arrivals_remain(reader));
        assert!(!d.ready_to_finish(1));
        let mut pushes = d.pushes(PipelineId(0));
        pushes.publish(0, &scalar.universal_guard(), None, |g, _| vec![g.clone()]);
        d.land(pushes);
        let m = d
            .claim_morsel(reader)
            .expect("the breaker still delivers its output");
        d.acknowledge(m);
        assert!(d.ready_to_finish(1));
    }

    #[test]
    fn retained_output_leaves_room_for_inherited_work_during_startup() {
        let scalar = Tiling::cells(Extent::Base(BaseType::Int));
        let mut d = with_outputs(vec![vec![], vec![0]], &[output(1, scalar.clone())]);
        let reader = PipelineId(1);
        d.take_arrivals(reader);
        let mut opening = d.pushes(PipelineId(0));
        opening.publish(0, &scalar.universal_guard(), None, |g, _| vec![g.clone()]);
        d.land(opening);
        assert!(d.only_arrivals_remain(reader));
        let inherited: SharedConsumer = Arc::new(Entry::new(reader, scalar));
        for arrival in Landing::inherited_arrivals(&d, &[(inherited, Projection::Everything)]) {
            d.queue_for(arrival.pipeline, &arrival.guard);
        }
        d.close(reader);
        for _ in 0..2 {
            let m = d
                .claim_morsel(reader)
                .expect("retained and inherited deliveries both land");
            d.acknowledge(m);
        }
        assert!(
            d.ready_to_finish(1),
            "the opening poll closed the last feed"
        );
    }

    #[test]
    fn an_output_cuts_a_sparse_publication_at_held_keys() {
        let rows = Tiling::data_function(Extent::UInt, Tiling::cells(Extent::Base(BaseType::Int)));
        let d = with_outputs(vec![vec![], vec![0]], &[output(1, rows.clone())]);
        let mut pushes = d.pushes(PipelineId(0));
        pushes.publish(0, &rows.universal_guard(), None, |g, n| {
            crate::interpreter::tile_operators::cut_at_keys(
                g,
                [Value::UInt(0), Value::UInt(3), Value::UInt(7)],
                n,
                &rows,
            )
        });
        d.land(pushes);
        let mut pieces = Vec::new();
        while let Some(m) = d.claim_morsel(PipelineId(1)) {
            pieces.push(m.guard.clone());
            d.acknowledge(m);
        }
        assert_eq!(pieces.len(), 3, "each single-row morsel holds one value");
        assert!(
            partition_gap(&rows.universal_guard(), &pieces).is_none(),
            "the pieces cover even positions without a value"
        );
    }

    #[test]
    #[should_panic(expected = "every source dependency has a notification route to pipeline 2")]
    fn a_source_must_reach_each_reader_even_when_it_reaches_another() {
        let port = output(1, Tiling::cells(Extent::Base(BaseType::Int)));
        source_arrivals(&port.downstream, PipelineId(2), &Projection::Everything);
    }

    #[test]
    fn finish_closes_a_silent_output() {
        let scalar = Tiling::cells(Extent::Base(BaseType::Int));
        let d = with_outputs(
            vec![vec![], vec![0], vec![0]],
            &[output(1, scalar.clone()), output(2, scalar.clone())],
        );
        let source = PipelineId(0);
        let mut opening = d.pushes(source);
        opening.publish(0, &scalar.universal_guard(), None, |g, _| vec![g.clone()]);
        d.land(opening);
        assert!(
            d.states[1].queue.is_closed(),
            "the delivered output closes early"
        );
        assert!(
            !d.states[2].queue.is_closed(),
            "the silent output can still publish"
        );
        d.close(source);
        d.begin_finish(source);
        d.finish(d.pushes(source));
        assert!(d.ready_to_finish(2), "finish seals even a silent output");
    }

    #[test]
    fn a_reader_of_two_outputs_waits_for_both_on_one_queue() {
        let scalar = Tiling::cells(Extent::Base(BaseType::Int));
        let d = with_outputs(
            vec![vec![], vec![0]],
            &[output(1, scalar.clone()), output(1, scalar.clone())],
        );
        for port in 0..2 {
            let mut pushes = d.pushes(PipelineId(0));
            pushes.publish(port, &scalar.universal_guard(), None, |g, _| {
                vec![g.clone()]
            });
            d.land(pushes);
            let m = d
                .claim_morsel(PipelineId(1))
                .expect("each independent publication wakes the same reader");
            d.acknowledge(m);
            assert_eq!(
                d.states[1].queue.is_closed(),
                port == 1,
                "the only upstream pipeline owes both outputs"
            );
        }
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
        let tiling = Tiling::data_function(Extent::UInt, pair.clone());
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
            TargetEntry::Main(placement, Default::default()),
        );
        assert!(matches!(
            run_targets(&[target], 65536, workers, &mut Idle(&mut || {})).unwrap(),
            Ended::Done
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
            Arc::new(Constant::new(Value::int(42), int)),
            Arc::new(Constant::collection(
                Tile::data_function(
                    Tile::from_indices(vec![]),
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
                readers: vec![0],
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

    #[rstest_log::rstest]
    fn an_empty_source_gets_its_default_on_a_later_poll(#[values(1, 4)] workers: usize) {
        use crate::interpreter::tile_operators::{
            ExtractFinal, IterateExtent, MapResultWithSource, Memo, TileOperator,
        };
        use crate::interpreter::{SubscribeContext, TestDataSource};

        let int = crate::ccl::Type::Base(BaseType::Int);
        let late = TestDataSource::new("late", int.clone(), Extent::Base(BaseType::Int));
        let keys = IterateExtent::new(Extent::DataSourceDomain(late.runtime()));
        let default = Arc::new(MapResultWithSource::new(late.runtime(), Arc::new(keys)));
        let empty = TestDataSource::new(
            "empty",
            crate::ccl::Type::data_fun(int.clone(), int),
            default.tiling().extent(),
        );
        empty.write().unwrap().set_yield_predicate(Predicate::True);
        let keys = IterateExtent::new(Extent::DataSourceDomain(empty.runtime()));
        let values = Arc::new(MapResultWithSource::new(empty.runtime(), Arc::new(keys)));
        let result = Arc::new(Memo::new(Arc::new(ExtractFinal::new(values, default))));
        let (entry, placement) = Entry::unplaced(result.tiling().clone());
        let guard = result.tiling().universal_guard();
        let producer = result.subscribe(guard, Box::new(entry), &mut SubscribeContext::new());
        let sink = Arc::new(Collected::default());
        let target: RunTarget = (
            Arc::new(RwLock::new(Some(producer))),
            sink.clone().into(),
            TargetEntry::Main(placement, Default::default()),
        );
        let mut delivered = false;
        let mut on_idle = || {
            assert!(!delivered, "the default completes the run on the next poll");
            assert_eq!(
                empty.read().unwrap().get_released_predicate(),
                Predicate::True
            );
            assert!(sink.take().is_none(), "the result waits for its default");
            let mut source = late.write().unwrap();
            source.add_data(&[(Value::UInt(0), Value::int(42))]);
            source.set_yield_predicate(Predicate::True);
            delivered = true;
        };
        let mut observer = observations::Recording::new(Idle(&mut on_idle));
        let end = run_targets(&[target], 1, workers, &mut observer).unwrap();
        if workers > 1 {
            let extract = observer
                .pipelines
                .iter()
                .find(|p| p.name.starts_with("ExtractFinal"))
                .expect("the graph contains an extraction");
            assert_eq!(
                extract.worker_claims, 2,
                "the empty source and its late default each wake the extraction"
            );
        }
        assert!(matches!(end, Ended::Done));
        assert!(delivered);
        let answer = sink.take().expect("the sink receives the default");
        assert_eq!(
            crate::interpreter::tile_operators::test_helpers::int_entries(&answer),
            vec![(0, 42)]
        );
        assert!(answer.is_terminal());
    }

    #[test]
    fn two_leaves_poll_a_shared_handle_once_until_both_finish() {
        let handle: ExternalSource = crate::interpreter::TestDataSource::new(
            "s",
            crate::ccl::Type::Base(BaseType::Int),
            Extent::Base(BaseType::Int),
        )
        .runtime();
        let mut leaves = [0, 1].map(|id| Leaf {
            consumer: Arc::new(Entry::new(
                PipelineId(id),
                Tiling::cells(Extent::Base(BaseType::Int)),
            )),
            input: SourceSubscription::live(
                Arc::new(Extent::DataSourceDomain(handle.clone())),
                Projection::admitting(Predicate::point(Value::UInt(0))),
                vec![handle.clone()],
            ),
            notified: Projection::Nothing,
            readers: vec![id],
        });
        assert_eq!(external_sources(&leaves).len(), 1);
        leaves[0].notified = Projection::Everything;
        assert_eq!(external_sources(&leaves).len(), 1);
        leaves[1].notified = Projection::Everything;
        assert!(external_sources(&leaves).is_empty());
    }

    #[test]
    #[should_panic(expected = "source morsels must partition the new region")]
    fn a_source_cannot_close_without_delivering_its_decided_region() {
        struct Missing;
        impl crate::interpreter::tile_operators::Source for Missing {
            fn morsels(&self, _: &Projection, _: usize) -> Vec<Projection> {
                Vec::new()
            }
        }
        let mut leaf = Leaf {
            consumer: Arc::new(Entry::new(
                PipelineId(0),
                Tiling::cells(Extent::Base(BaseType::Int)),
            )),
            input: SourceSubscription::ready(Arc::new(Missing)),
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
                    input: SourceSubscription::ready(Arc::new(input)),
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
    fn a_whole_literal_wake_preserves_the_range_morsels() {
        use intervalsets::{Interval, IntervalSet};

        let domain = Extent::uint_range(5);
        let input =
            Tiling::data_function(domain.clone(), Tiling::cells(Extent::Base(BaseType::Int)));
        let id = PipelineId(0);
        let mut dispatcher = Dispatcher::new(vec![vec![]], 2);
        dispatcher.consumes_input(id, input.clone());
        let consumer: SharedConsumer = Arc::new(Entry::new(id, input.clone()));
        let mut leaves = [Extent::Base(BaseType::Int), domain].map(|extent| Leaf {
            consumer: consumer.clone(),
            input: SourceSubscription::ready(Arc::new(extent)),
            notified: Projection::Nothing,
            readers: vec![0],
        });
        let mut arrivals = [Deliveries::default()];
        assert!(announce(&mut leaves, &dispatcher, &mut arrivals));
        assert!(arrivals[0].morsels[0].is_universal());
        // The range ends at 4, so the final cut holds only the last key.
        let cuts = [(0, 1), (2, 3), (4, 4)].map(|(first, last)| {
            let keys = Interval::closed(Value::index(first), Value::index(last));
            TileGuard::Function(FunctionGuard::Domain(Predicate::intervals(
                IntervalSet::from(keys),
            )))
        });
        let (pending, _) = arrivals[0].pending_morsels(&input, &input.empty_guard());
        assert_eq!(
            pending, cuts,
            "the literal leaves all three range cuts intact"
        );
        assert!(!pending.iter().any(TileGuard::is_universal));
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
                Tile::from_indices(vec![1, 2, 20, 21, 60]),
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
                    readers: vec![0],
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
                    crate::interpreter::tile_operators::split_before(
                        &Predicate::True,
                        &cuts.map(Value::index),
                        &input.domain_extent().unwrap(),
                    )
                    .into_iter()
                    .map(|keys| TileGuard::Function(FunctionGuard::Domain(keys)))
                    .collect()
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
    fn a_later_cut_can_revisit_an_earlier_outer_row() {
        fn row(key: u64) -> Projection {
            Projection::admitting(Predicate::point(Value::index(key)))
        }

        struct RemapLast(Entry, u64);
        impl Consumer for RemapLast {
            fn notify(&self, piece: &Projection, landing: &mut Landing<'_>) {
                if piece == &row(2) {
                    self.0.notify(&row(self.1), landing);
                } else {
                    self.0.notify(piece, landing);
                }
            }
        }

        let id = PipelineId(0);
        let input = Tiling::data_function(
            Extent::uint_range(3),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let pieces = [0, 1, 2].map(row);
        for last in [0, 1, 2] {
            let consumer: SharedConsumer = Arc::new(RemapLast(Entry::new(id, input.clone()), last));
            assert_eq!(lands_as_morsels(&consumer, id, &pieces), last == 2);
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
        let pieces = [0, 1].map(|key| {
            Projection::keys_at(CurryLevel::new(1), Predicate::point(Value::index(key)))
        });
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
            input: SourceSubscription::ready(Arc::new(Extent::Base(BaseType::Int))),
            notified: Projection::Nothing,
            readers: vec![0],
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
                    keys.union(&Predicate::point(Value::index(value)))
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
        let _program = compile_program(&mut ctx, &LoadedProgram::test(source)).unwrap();
        let operators = ctx.take_operator_map();
        operators
            .operators()
            .into_iter()
            .find(|fan| fan.cached_tile().is_some())
            .unwrap()
    }

    #[rstest_log::rstest]
    #[case::inline(1, false)]
    #[case::parallel(4, false)]
    #[case::no_thread_started(4, true)]
    fn startup_replays_retained_output_once_before_source_close(
        #[case] dop: usize,
        #[case] refuse_threads: bool,
    ) {
        use crate::interpreter::{
            ColumnValue,
            tile_operators::{
                MemoProducer, SinkConsumer, TileProducer, share_breaker,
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
        let tile = Tile::Scalar(ColumnValue::ints(vec![42]));
        let (input, _, _) = ProjectionSpy::new(tile.clone(), tiling.clone());
        let mut memo = MemoProducer::over(Box::new(input), &tiling);
        memo.base_mut()
            .pushing_to(Arc::new(Entry::new(sink, tiling.clone())));
        memo.consume_in_pipeline(InputId::ONLY, tiling.universal_guard());
        let reader = share_breaker(memo);
        let chain = first_breaker(&*reader).unwrap();
        let (sent, received) = mpsc::channel();
        let output = Arc::new(SinkConsumer::over(
            Arc::new(RwLock::new(Some(reader))),
            Arc::new(SendTile(sent)),
        ));
        let mut dispatcher = Dispatcher::new(vec![vec![], vec![source.0]], 1);
        let workers = worker_pool(&mut dispatcher, dop, |id| {
            WorkerPipeline::Breaker(if id == source.0 {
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
        dispatcher.plan_outputs(&mut reach);
        // An exhausted input brings no new regions and closes on the first poll.
        dispatcher.consumes_input(source, tiling.clone());
        dispatcher.consumes_input(sink, tiling);
        let mut leaves = vec![];
        if refuse_threads {
            dispatcher.worker_claim_probe = Some(Arc::new(|_| {
                panic!("the coordinator consumes inline when no background thread starts")
            }));
        }
        let mut observer = Idle(&mut || panic!("an exhausted source finishes on its first poll"));
        let changed = in_a_run(|| {
            poll_sources(
                &dispatcher,
                &mut reach,
                &mut leaves,
                &mut observer,
                Some(&[]),
            )
        });
        assert_eq!(
            dispatcher.states[sink.0].queue.reserved(),
            1,
            "retained output is queued before workers start"
        );
        thread::scope(|threads| {
            let handles = if refuse_threads {
                Vec::new()
            } else {
                workers.start(threads, &dispatcher)
            };
            let _coordinator = dispatcher.worker();
            assert!(in_a_run(|| drive(
                &dispatcher,
                &mut reach,
                &workers,
                !handles.is_empty(),
                &mut leaves,
                &mut observer,
                changed,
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

    #[rstest_log::rstest]
    fn a_planned_store_serializes_disjoint_morsels(#[values(1, 4)] workers: usize) {
        use crate::interpreter::tile_operators::test_helpers::indices_between;

        let store = two_writer_fan().store().unwrap();
        let mut dispatcher = Dispatcher::new(vec![vec![]], 1);
        let _pool = worker_pool(&mut dispatcher, workers, |_| {
            WorkerPipeline::Store(store.clone())
        });
        let pipeline = PipelineId(0);
        dispatcher.queue_for(pipeline, &indices_between(0, 0));
        dispatcher.queue_for(pipeline, &indices_between(1, 1));
        let first = dispatcher.claim_morsel(pipeline).unwrap();
        assert!(
            dispatcher.claim_morsel(pipeline).is_none(),
            "a store advances one morsel at a time"
        );
        dispatcher.acknowledge(first);
        let second = dispatcher.claim_morsel(pipeline).unwrap();
        assert_eq!(second.guard, indices_between(1, 1));
        dispatcher.acknowledge(second);
    }

    #[rstest_log::rstest]
    fn an_idle_drain_does_not_revisit_a_store_with_readers(#[values(false, true)] threaded: bool) {
        use std::sync::mpsc;
        use std::time::Duration;

        let store = two_writer_fan().store().unwrap();
        let dispatcher = Dispatcher::new(vec![vec![], vec![0]], 1);
        let workers = WorkerPool::new(
            if threaded { 2 } else { 1 },
            vec![
                WorkerPipeline::Store(store.clone()),
                WorkerPipeline::Store(two_writer_fan().store().unwrap()),
            ],
        );
        let held = store.write();
        thread::scope(|threads| {
            let (sent, received) = mpsc::channel();
            let workers = &workers;
            let dispatcher = &dispatcher;
            threads.spawn(move || {
                let quiet =
                    workers.drained(dispatcher, &Generation(dispatcher.changes()), threaded);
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
                WorkerPipeline::Store(store.clone()),
                WorkerPipeline::Store(peer_store),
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
            let (next, (seed, _activity)) = workers.next(&dispatcher, None, true);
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
        let mut program =
            compile_program(&mut ctx, &LoadedProgram::test("[x * 2 for x in nums()]"))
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
        planner.placements.push(kept.clone());
        drop(planner);
        assert_eq!(
            kept.get(),
            Some(PipelineId(0)),
            "a planner that returns keeps them"
        );
        let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut planner = Planner::default();
            planner.placements.push(cleared.clone());
            panic!("a probe panics");
        }));
        assert!(unwound.is_err());
        assert_eq!(cleared.get(), None);
    }

    #[test]
    fn conditional_body_and_all_its_memos_release_with_their_driver() {
        use crate::ccl::{
            context::{GlobalContext, compile_program},
            load::LoadedProgram,
        };
        let source = indoc::indoc! {"
            r: Cell({a: Int, b: Int}) := (a=1, b=100)
            for x in [1, 2, 3, 4]:
                with begin():
                    r.a := r.a + x
                    if x > 2:
                        r.b := r.b + r.a
            await_final(r).b
        "};
        let mut ctx = GlobalContext::default();
        let program = compile_program(&mut ctx, &LoadedProgram::test(source)).unwrap();
        let mut planner = Planner::default();
        let root = program.main().unwrap().producer.as_ref().unwrap();
        let under = planner.pipelines_under(&**root, "sink", None);
        planner.add(Located::Sink(0), "main".into(), under);
        let groups = planner.checkpoint_groups();
        let group = groups.iter().find(|g| g.store.is_some()).unwrap();
        for name in ["TransactDriver", "TransactWriter", "Memo"] {
            assert!(
                group.members.iter().any(|m| m.name().starts_with(name)),
                "the conditional transaction must include a {name} in the store checkpoint"
            );
        }
        for member in &group.members {
            member.visit_input_producers(&mut |role, input| {
                if role == "source" {
                    assert!(!group.internal(input), "the literal source has no in-group producer");
                    return;
                }
                assert!(group.internal(input),
                    "{} {role} must retire with its attempt even if the conditional branch has not consumed it", member.name());
            });
        }
    }

    #[test]
    fn transaction_seed_keeps_both_writers_and_drivers_with_the_commit_store() {
        use crate::ccl::{
            context::{GlobalContext, compile_program},
            load::LoadedProgram,
        };
        let source = indoc::indoc! {"
            pool: Cell(Int) := 100
            for x in [1, 2, 3]:
                with begin():
                    pool := pool - x
            for x in [4, 5, 6]:
                with begin():
                    pool := pool - x
            total := await_final(pool)
            for x in [1, 2, 3]:
                total += x
            total
        "};
        let mut ctx = GlobalContext::default();
        let program = compile_program(&mut ctx, &LoadedProgram::test(source)).unwrap();
        let mut planner = Planner::default();
        let root = program.main().unwrap().producer.as_ref().unwrap();
        let under = planner.pipelines_under(&**root, "sink", None);
        planner.add(Located::Sink(0), "main".into(), under);
        let groups = planner.checkpoint_groups();
        let transaction = groups
            .iter()
            .find(|g| {
                g.store
                    .as_ref()
                    .is_some_and(|s| s.read().as_transaction_store().is_some())
            })
            .expect("the loop seed reads a transaction store");
        assert!(
            groups.iter().any(|g| g
                .store
                .as_ref()
                .is_some_and(|s| s.read().as_induction_store().is_some())),
            "the transaction result supplies a loop seed"
        );
        let induction = groups
            .iter()
            .find(|g| {
                g.store
                    .as_ref()
                    .is_some_and(|s| s.read().as_induction_store().is_some())
            })
            .unwrap();
        let mut boundaries = Vec::new();
        for member in &induction.members {
            member.visit_input_producers(&mut |role, input| {
                if !induction.internal(input) && transaction.internal(input) {
                    boundaries.push((member.name(), role.to_owned()));
                }
            });
        }
        induction
            .store
            .as_ref()
            .unwrap()
            .read()
            .visit_input_producers(&mut |role, input| {
                if !induction.internal(input) && transaction.internal(input) {
                    boundaries.push(("store".to_owned(), role.to_owned()));
                }
            });
        assert!(
            !boundaries.is_empty(),
            "the transaction result crosses the loop checkpoint boundary"
        );
        for name in ["TransactDriver", "TransactWriter"] {
            let count = transaction
                .pipelines
                .iter()
                .filter(|&&id| planner.pipelines[id].name.starts_with(name))
                .count();
            assert_eq!(
                count, 2,
                "both {name} pipelines must checkpoint with their commit store"
            );
        }
    }

    #[test]
    fn nested_drivers_checkpoint_with_their_own_recurrence_even_across_a_bypass() {
        use crate::ccl::{
            context::{GlobalContext, compile_program},
            load::LoadedProgram,
        };
        let source = indoc::indoc! {"
            total := 0
            for a in [1, 2]:
                for b in [1, 2, 3]:
                    for c in [1, 2]:
                        total += a * b * c
            total
        "};
        let mut ctx = GlobalContext::default();
        let program = compile_program(&mut ctx, &LoadedProgram::test(source)).unwrap();
        let mut planner = Planner::default();
        let root = program.main().unwrap().producer.as_ref().unwrap();
        let under = planner.pipelines_under(&**root, "sink", None);
        planner.add(Located::Sink(0), "main".into(), under);
        let mut paths = Vec::new();
        for group in planner.checkpoint_groups() {
            for (driver, index) in group
                .members
                .iter()
                .zip(&group.pipelines[usize::from(group.store.is_some())..])
            {
                if let Some(fan) = driver.induction_recurrence() {
                    assert!(
                        matches!(planner.pipelines[group.pipelines[0]].location,Located::Store{fan:id,..} if id==fan),
                        "each driver and its own recurrence store share one atomic cut"
                    );
                    paths.push((*index, fan));
                }
            }
        }
        assert_eq!(
            paths.len(),
            3,
            "each nested loop has one driver and one store"
        );
        let (driver, fan) = paths[0];
        let main = planner.pipelines.len() - 1;
        planner.pipelines[main].reads.push(driver);
        let groups = planner.checkpoint_groups();
        let group = groups
            .iter()
            .find(|g| g.pipelines.contains(&driver))
            .unwrap();
        assert!(
            !group.settle,
            "a driver path outside the store prevents external-only settlement"
        );
        assert!(
            matches!(planner.pipelines[group.pipelines[0]].location,Located::Store{fan:id,..} if id==fan),
            "a bypass never moves a driver to another checkpoint group"
        );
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
            let read = || crate::interpreter::tile_operators::StoreRead {
                fan: fan.id(),
                store: store.clone(),
            };
            let id = planner
                .store_pipeline(read())
                .expect("the store has a pipeline");
            let count = planner.pipelines.len();
            assert_eq!(planner.store_pipeline(read()), Some(id));
            assert_eq!(
                planner.pipelines.len(),
                count,
                "a second store read reuses the pipeline"
            );
            let places = store.read().as_breaking().unwrap().seed_placements();
            assert!(!places.is_empty());
            assert!(places.iter().all(|p| p.get() == Some(PipelineId(id))));
        }
        drop(program);
    }
}
