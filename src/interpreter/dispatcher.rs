//! A dispatcher of morsels between the pipelines of a program, shared by the threads that
//! claim them.
//!
//! A pipeline is a [`Breaker`] and the chain it owns; the breaker of a pipeline that
//! another reads is a [`BreakingProducer`]. The dispatcher holds the graph of pipelines and a queue
//! of morsels per pipeline. A cut targets `morsel_rows` held rows
//! where the shape supports cutting, and a shape that does not is one morsel. Each pipeline
//! finishes once, after its queue closes and every morsel is acknowledged. A per-pipeline lock
//! protects ready and in-flight morsels; acknowledgement removes an in-flight entry. Operator
//! execution holds no queue lock. A worker sleeps while there is nothing to claim, and a change
//! that can end a sleep wakes the sleepers. The dispatcher holds no breaker. The single-threaded
//! driver, [`run`], reaches the breakers through
//! the handles its caller passes, indexed by pipeline. Nothing outside unit tests calls it, and
//! only unit tests drive the dispatcher from several threads. See
//! `src/interpreter/design-dispatcher.md`, "The dispatcher".

use std::cell::Cell;
use std::collections::{HashMap, VecDeque};
use std::sync::Arc;
use std::sync::OnceLock;
use std::sync::RwLock;
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex, MutexGuard, PoisonError};
use std::thread;

use intervalsets::Bounding;

use crate::interpreter::tile_operators::InputId;
use crate::interpreter::tile_operators::{
    Breaker, BreakingProducer, FunctionGuard, Tiling, guard_minus, partition_gap, spelled_part,
};
use crate::interpreter::{
    Consumer, Extent, Predicate, Projection, SharedConsumer, TileGuard, Value,
};

mod plan;
mod workers;

pub use plan::{
    Ended, Planned, Refused, Run, RunObserver, Targets, run_program, run_program_into,
    run_program_polling, run_program_with_workers,
};
#[cfg(test)]
pub(crate) use plan::{default_workers, run_program_polling_with_workers};

/// A pipeline, by its index in the [`Dispatcher`].
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq))]
pub struct PipelineId(pub usize);

/// A region of one pipeline's input for its breaker to consume. The pipeline and index
/// identify this delivery even when another morsel names the same region.
#[cfg_attr(test, derive(Clone, Debug, PartialEq))]
pub struct Morsel {
    pub pipeline: PipelineId,
    pub guard: TileGuard,
    /// The morsel's index in its pipeline, never reused within a run.
    pub(crate) index: usize,
}

impl Morsel {
    fn consume(&self, breaker: &dyn Breaker, input: InputId, pushes: &mut Pushes<'_>) {
        debug_assert!(
            self.guard.check_from(&breaker.input_tiling(input)),
            "pipeline {} consumes a guard of the tiling its breaker's input answers: {:?}",
            self.pipeline.0,
            self.guard
        );
        breaker.consume_for_dispatch(input, self.guard.clone(), pushes);
        pushes.dispatcher.states[self.pipeline.0].retire_if_complete(breaker);
    }
}

/// Whether [`Dispatcher::try_admit`] queued a producer morsel.
pub enum Admission {
    /// The region is queued, or names nothing.
    Queued,
    /// The source has as many morsels outstanding as its [limit](Dispatcher::limit); nothing is
    /// queued.
    Full,
    /// The run's claims have stopped or the run has failed, so no claim takes a morsel; nothing
    /// is queued.
    Stopped,
}

/// What a worker does next, as [`Dispatcher::try_claim`] answers.
#[cfg_attr(test, derive(Debug))]
pub enum Next {
    /// Hand the morsel to its pipeline's breaker, then [`acknowledge`](Dispatcher::acknowledge)
    /// it.
    Morsel(Morsel),
    /// Finish the pipeline, which the claim moved to finishing, then
    /// [`finish`](Dispatcher::finish) it: push what it completed and no consume pushed, through the
    /// breaker's [`finish`][Breaker::finish], its last call.
    ///
    /// [Breaker::finish]: crate::interpreter::tile_operators::Breaker::finish
    Finish { pipeline: PipelineId },
    /// Nothing is claimable and some pipeline has not finished: [`wait`](Dispatcher::wait) for a
    /// change after the generation.
    Wait(Generation),
    /// Every pipeline has finished.
    Done,
    /// The run failed ([`Dispatcher::fail`]): stop, whatever has not finished.
    Failed,
}

/// The count of the dispatcher's changes that can make a claim succeed, as a claim observed it.
#[cfg_attr(test, derive(Debug))]
pub struct Generation(u64);

/// Where a pipeline is in the run. It is `Finishing` from the claim, or the
/// [`Dispatcher::begin_finish`], until its owner calls [`Dispatcher::finish`].
/// That call owns final delivery while `Publishing` and marks it `Finished` once it lands.
#[derive(PartialEq)]
#[repr(u8)]
enum Phase {
    Running,
    Finishing,
    Publishing,
    Finished,
}

/// Shutdown is monotonic: a late failure takes precedence over a normal stop.
#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
enum RunState {
    Running,
    Stopped,
    Failed,
}

/// A [`Phase`] read and written atomically.
struct AtomicPhase(AtomicU8);

impl AtomicPhase {
    fn new(phase: Phase) -> Self {
        AtomicPhase(AtomicU8::new(phase as u8))
    }

    fn load(&self) -> Phase {
        match self.0.load(Ordering::Acquire) {
            0 => Phase::Running,
            1 => Phase::Finishing,
            2 => Phase::Publishing,
            3 => Phase::Finished,
            other => unreachable!("an atomic phase holds a phase, not {other}"),
        }
    }

    /// Move from `from` to `to`, and answer whether the phase was `from`. Of two moves from one
    /// phase, exactly one succeeds.
    fn moved(&self, from: Phase, to: Phase) -> bool {
        self.0
            .compare_exchange(from as u8, to as u8, Ordering::AcqRel, Ordering::Acquire)
            .is_ok()
    }
}

/// Queue status shares the reservation counter so an append and a close are ordered.
const CLOSED: usize = 1 << (usize::BITS - 1);
const RETIRED: usize = 1 << (usize::BITS - 2);
const RESERVATION_COUNT: usize = !(CLOSED | RETIRED);

/// Unclaimed and in-flight morsels of one pipeline. Acknowledged morsels retain no entry.
struct Queue {
    // shared-state-ok: morsel lifecycle and guards naming input regions; never tiles.
    state: Mutex<QueueState>,
    /// Reservations include morsels whose append still holds the queue lock. Closing freezes
    /// the count, so a finish compares acknowledgements against that count without taking a lock.
    reserved: AtomicUsize,
}

#[derive(Default)]
struct QueueState {
    /// External arrivals have ended; upstream pipelines may still append work.
    arrivals_closed: bool,
    ready: VecDeque<(usize, TileGuard)>,
    in_flight: HashMap<usize, TileGuard>,
    /// Regions acknowledged, used at finish to check that the breaker released them.
    #[cfg(debug_assertions)]
    consumed: Option<TileGuard>,
}

impl Queue {
    fn new() -> Self {
        Queue {
            state: Mutex::new(QueueState::default()),
            reserved: AtomicUsize::new(0),
        }
    }

    /// A producer's nonempty morsel reserves one queue index.
    fn append_locked(&self, state: &mut QueueState, piece: &TileGuard) -> bool {
        if piece.is_empty() {
            return !self.is_closed();
        }
        let Some(index) = self.reserve() else {
            return false;
        };
        state.ready.push_back((index, piece.clone()));
        true
    }

    fn append(&self, piece: &TileGuard) -> bool {
        let mut state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        self.append_locked(&mut state, piece)
    }

    /// Move the oldest ready morsel to in-flight while its dependencies permit the claim and it
    /// names no region a morsel in flight names.
    fn claim_morsel<R>(
        &self,
        pipeline: usize,
        ordered: bool,
        reserve: impl FnOnce() -> Option<R>,
    ) -> Option<(Morsel, R)> {
        let mut state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        // A pipeline can be notified of a region again before its morsel for the region is
        // acknowledged, as a reader keyed by one row is at each push of what it reads. Two
        // morsels naming one region would read it at once, and the first to finish releases what
        // the other still reads, so the later one waits, and the morsels behind it with it.
        let overlaps = |state: &QueueState| {
            state.ready.front().is_some_and(|(_, next)| {
                state
                    .in_flight
                    .values()
                    .any(|running| !next.intersect(running).is_empty())
            })
        };
        // An append publishes prerequisite work before queuing this morsel. Inspect dependencies
        // after observing it under the lock; the check reads counters and takes no queue lock.
        if state.ready.is_empty() || (ordered && !state.in_flight.is_empty()) || overlaps(&state) {
            return None;
        }
        let reservation = reserve()?;
        let (index, guard) = state.ready.pop_front()?;
        state.in_flight.insert(index, guard.clone());
        Some((
            Morsel {
                pipeline: PipelineId(pipeline),
                guard,
                index,
            },
            reservation,
        ))
    }

    /// Remove a matching claim, and answer whether it was one: `None` where no claim matches, and
    /// otherwise whether the morsel at the head of the queue met the removed one, which
    /// [`claim_morsel`](Self::claim_morsel) holds back while they overlap. Monotonic indices distinguish
    /// repeated reads of the same guard.
    fn acknowledge(&self, morsel: &Morsel, on_ack: impl FnOnce()) -> Option<bool> {
        let mut state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        if state.in_flight.get(&morsel.index) != Some(&morsel.guard) {
            return None;
        }
        #[cfg(debug_assertions)]
        {
            state.consumed = Some(match state.consumed.take() {
                Some(before) => before.union(&morsel.guard),
                None => morsel.guard.clone(),
            });
        }
        on_ack();
        state.in_flight.remove(&morsel.index);
        let freed_head = state
            .ready
            .front()
            .is_some_and(|(_, next)| !next.intersect(&morsel.guard).is_empty());
        Some(freed_head)
    }

    /// Reserve the next morsel index while the queue is open.
    fn reserve(&self) -> Option<usize> {
        let mut reserved = self.reserved.load(Ordering::Acquire);
        loop {
            if reserved & CLOSED != 0 {
                return None;
            }
            match self.reserved.compare_exchange_weak(
                reserved,
                reserved + 1,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(index) => return Some(index),
                Err(now) => reserved = now,
            }
        }
    }

    /// How many indices appends have reserved.
    fn reserved(&self) -> usize {
        self.reserved.load(Ordering::Acquire) & RESERVATION_COUNT
    }

    fn is_closed(&self) -> bool {
        self.reserved.load(Ordering::Acquire) & CLOSED != 0
    }

    fn is_retired(&self) -> bool {
        self.reserved.load(Ordering::Acquire) & RETIRED != 0
    }

    /// Retire an open queue. Morsels reserved before retirement still drain.
    fn retire(&self) {
        let _ = self
            .reserved
            .fetch_update(Ordering::AcqRel, Ordering::Acquire, |reserved| {
                (reserved & CLOSED == 0).then_some(reserved | CLOSED | RETIRED)
            });
    }

    /// Freeze the reservation count. Morsels already reserved still drain.
    fn close(&self) {
        self.reserved.fetch_or(CLOSED, Ordering::AcqRel);
    }
}

/// A breaker's additional output. Its index identifies one position domain
/// within this pipeline. A consumer can lead to any number of reader queues.
#[derive(Clone)]
pub struct Output {
    pub tiling: Tiling,
    pub downstream: SharedConsumer,
}

struct AdditionalOutputs {
    ports: Vec<Output>,
    // shared-state-ok: concurrent claims reserve exact regions before notification.
    // The dispatcher shares only completion guards and outstanding delivery counts.
    progress: Mutex<OutputProgress>,
}

struct OutputProgress {
    ports: Vec<Publication>,
    /// Readers reached only through additional outputs. Each owes one upstream
    /// completion, even when several of those outputs reach the same reader.
    readers: Vec<(usize, Vec<usize>)>,
}

struct Publication {
    announced: TileGuard,
    in_flight: usize,
}

impl AdditionalOutputs {
    fn new(outputs: &[Output]) -> Self {
        Self {
            ports: outputs.to_vec(),
            progress: Mutex::new(OutputProgress {
                ports: outputs
                    .iter()
                    .map(|output| Publication {
                        announced: output.tiling.empty_guard(),
                        in_flight: 0,
                    })
                    .collect(),
                readers: Vec::new(),
            }),
        }
    }

    fn progress(&self) -> MutexGuard<'_, OutputProgress> {
        self.progress.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// The last delivery may precede the landing of an earlier claim. Only
    /// close a feed after every reservation for the completed port has landed.
    fn landed(&self, port: usize, dispatcher: &Dispatcher) {
        let mut progress = self.progress();
        let publication = &mut progress.ports[port];
        publication.in_flight -= 1;
        if publication.in_flight == 0 && publication.announced.is_universal() {
            for (reader, waiting) in &mut progress.readers {
                if let Some(index) = waiting.iter().position(|&p| p == port) {
                    waiting.swap_remove(index);
                    if waiting.is_empty() {
                        dispatcher.count_toward_close(*reader);
                    }
                }
            }
        }
    }
}

/// What the dispatcher knows of one pipeline: where it sits in the graph and how it consumes.
/// It is fixed before the dispatcher is shared, since the methods that set it take `&mut self`.
struct PipelineInfo {
    /// The pipelines it reads: the breakers its chain pulls.
    reads: Vec<usize>,
    /// The pipelines that read it: the queues its finish closes, and the pipelines its pushes may
    /// reach through its breaker's consumer.
    readers: Vec<usize>,
    /// Whether it consumes its morsels in queue order one at a time
    /// ([`order`](Dispatcher::order)).
    ordered: bool,
    /// The pipelines it reads that it takes no push from, and that it waits to be quiescent before
    /// it takes a morsel ([`follow`](Dispatcher::follow)).
    follows: Vec<usize>,
    /// For a source, the most morsels queued for it and not yet acknowledged that a publisher finds
    /// before it queues more ([`limit`](Dispatcher::limit)); `usize::MAX` for none.
    limit: usize,
    /// Whether it takes the arrivals of live sources although it reads pipelines
    /// ([`take_arrivals`](Dispatcher::take_arrivals)).
    arrivals: bool,
    /// The tiling of the breaker input the pipeline consumes, where a planner set it
    /// ([`consumes_input`](Dispatcher::consumes_input)). An entry of another of the breaker's
    /// inputs, as a loop's seed is, or beneath a chain that reshapes this one lands regions of
    /// another tiling, which [`rows_named`](Dispatcher::rows_named) restates as rows of this one.
    input: Option<Tiling>,

    /// The pipelines it reads whose pushes the planner walked, each with whether the walk reached
    /// this pipeline's entry ([`plan_route`](Dispatcher::plan_route)).
    walked: Vec<(usize, bool)>,
}

/// The queue, publication phase, open input count and published output of one pipeline in a run.
struct PipelineState {
    queue: Queue,
    phase: AtomicPhase,
    /// Open input feeds. Each upstream pipeline counts once, as do external arrivals for
    /// a source or a pipeline that takes them alongside upstream pushes.
    unfinished: AtomicUsize,
    /// The region this pipeline's breaker has pushed to its reader, which each push grows by
    /// what it pushes. A push of a breaker's final guard pushes what is not in it.
    // shared-state-ok: the region a pipeline has pushed, which its pushes read and grow under the
    // lock; what crosses it is a guard naming a region, never a tile.
    pushed: Mutex<Option<TileGuard>>,
    // shared-state-ok: the planner installs routes and publication guards once, before claims.
    additional: OnceLock<Box<AdditionalOutputs>>,
    /// How many of the pipeline's morsels have been acknowledged.
    acknowledged: AtomicUsize,
}

impl PipelineState {
    fn new(reads: usize) -> Self {
        Self {
            queue: Queue::new(),
            phase: AtomicPhase::new(Phase::Running),
            unfinished: AtomicUsize::new(reads.max(1)),
            pushed: Mutex::new(None),
            additional: OnceLock::new(),
            acknowledged: AtomicUsize::new(0),
        }
    }

    fn retire_if_complete(&self, breaker: &dyn Breaker) {
        if !self.queue.is_closed()
            && let Some(producer) = breaker.as_producer()
            && producer.retires_on_complete()
            && (self
                .pushed
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .as_ref()
                .is_some_and(TileGuard::is_universal)
                || producer.complete().is_universal())
            && self.additional.get().is_none_or(|outputs| {
                outputs
                    .progress()
                    .ports
                    .iter()
                    .all(|port| port.announced.is_universal())
            })
        {
            self.queue.retire();
        }
    }

    /// An open queue owes only its morsels. Closing also creates a final publication
    /// obligation, discharged after the last notifications land.
    fn finish_published(&self, reserved: usize) -> bool {
        reserved & CLOSED == 0 || self.phase.load() == Phase::Finished
    }

    /// Reservations include every claimable morsel. Read acknowledgements first so the
    /// subsequent reservation count cannot fall behind them.
    fn outstanding(&self) -> usize {
        let acknowledged = self.acknowledged.load(Ordering::Acquire);
        self.queue.reserved() - acknowledged
    }
}

#[cfg(test)]
type TransitionHook = Box<dyn FnOnce() + Send>;

#[cfg(test)]
type StoreConsumeProbe = Arc<dyn Fn(PipelineId) + Sync + Send>;

/// The graph of pipelines, the morsels queued for each pipeline, and what each has consumed.
pub struct Dispatcher {
    /// The held rows a producer targets per morsel, where its shape supports cutting.
    morsel_rows: usize,
    /// What each pipeline is, fixed before the dispatcher is shared.
    infos: Vec<PipelineInfo>,
    /// What each pipeline has done, which the workers change.
    states: Vec<PipelineState>,
    /// How many pipelines have not finished. The finish that brings it to zero ends the run.
    unfinished: AtomicUsize,
    /// The run's shutdown state, shared by claimants and publishers.
    run_state: AtomicU8,
    signal: Arc<DispatchSignal>,
    /// What the workers did, each event recorded before the change that lets a later event happen.
    #[cfg(test)]
    events: Mutex<Vec<Event>>,
    /// Whether `events` records; off, no test-only lock orders the acknowledgements.
    #[cfg(test)]
    recording: bool,
    #[cfg(test)]
    store_consume_probe: Option<StoreConsumeProbe>,
    #[cfg(test)]
    transition_hooks: [OnceLock<Mutex<Option<TransitionHook>>>; 2],
    /// How many pipelines quiescence checks have read the counts of.
    #[cfg(test)]
    quiescence_reads: AtomicUsize,
}

#[derive(Default)]
struct DispatchSignal {
    /// Advances at every change that can make a claim succeed or end the run: an append, a close,
    /// an acknowledgement that frees an ordered pipeline's next morsel, completes a queue or
    /// returns credit to a limited source, a finish, and a failure.
    generation: AtomicU64,
    /// How many threads sleep in [`Dispatcher::wait`]. An advance takes the `sleep` lock only when
    /// it is not zero.
    sleepers: AtomicUsize,
    // shared-state-ok: the lock a sleeping worker waits under; it guards no data.
    sleep: Mutex<()>,
    /// Signalled, under `sleep`, whenever the generation advances while a thread sleeps.
    wake: Condvar,
}

impl DispatchSignal {
    /// Advance the generation, and wake every sleeper when there is one.
    ///
    /// A sleeper counts itself under `sleep` before it reads the generation, and an advance writes
    /// the generation before it reads the count, all four sequentially consistent. So either the
    /// sleeper reads the new generation and does not sleep, or the advance reads its count and
    /// takes `sleep`, which the sleeper holds until it waits on `wake`.
    fn advance(&self) {
        self.generation.fetch_add(1, Ordering::SeqCst);
        if self.sleepers.load(Ordering::SeqCst) > 0 {
            let _sleep = self.sleep.lock().unwrap_or_else(PoisonError::into_inner);
            self.wake.notify_all();
        }
    }
}

impl Dispatcher {
    #[cfg(test)]
    fn run_transition_hook(&self, finishing: bool) {
        let Some(hook) = self.transition_hooks[usize::from(finishing)].get() else {
            return;
        };
        let hook = hook.lock().unwrap_or_else(PoisonError::into_inner).take();
        if let Some(hook) = hook {
            hook();
        }
    }

    /// The dispatcher of the pipelines `reads` describes: `reads[p]` lists the pipelines `p`
    /// reads. A producer targets `morsel_rows` held rows per morsel where the shape
    /// supports cutting, and leaves any other shape whole.
    ///
    /// Crate-private: a run executes the one dispatcher it builds, and a morsel is acknowledged
    /// through the dispatcher that issued it, so no caller holds two.
    ///
    /// # Panics
    ///
    /// When `morsel_rows` is zero, when a pipeline reads one that does not exist or reads one
    /// pipeline twice. Several pipelines may read one: a `FanOut`
    /// between them keeps the release of one from removing what another has still to read. A
    /// pipeline may read several, and its queue closes at the finish of the last of them, and for
    /// one that takes arrivals beside them also at its close
    /// ([`take_arrivals`](Self::take_arrivals)). A completed output can close a feedback cycle.
    pub(crate) fn new(reads: Vec<Vec<usize>>, morsel_rows: usize) -> Self {
        assert!(morsel_rows > 0, "a morsel holds at least one row");
        let count = reads.len();
        let mut readers = vec![Vec::new(); count];
        for (pipeline, pipeline_reads) in reads.iter().enumerate() {
            for (at, &read) in pipeline_reads.iter().enumerate() {
                assert!(
                    !pipeline_reads[..at].contains(&read),
                    "pipeline {pipeline} reads pipeline {read} once"
                );
                assert!(
                    read < count,
                    "pipeline {pipeline} reads {read}, which is not one"
                );
                readers[read].push(pipeline);
            }
        }
        let infos: Vec<_> = reads
            .into_iter()
            .zip(readers)
            .map(|(reads, readers)| PipelineInfo {
                reads,
                readers,
                ordered: false,
                follows: Vec::new(),
                limit: usize::MAX,
                arrivals: false,
                input: None,

                walked: Vec::new(),
            })
            .collect();
        let states = infos
            .iter()
            .map(|info: &PipelineInfo| PipelineState::new(info.reads.len()))
            .collect();
        Self {
            morsel_rows,
            unfinished: AtomicUsize::new(infos.len()),
            infos,
            states,

            run_state: AtomicU8::new(RunState::Running as u8),
            signal: Arc::default(),
            #[cfg(test)]
            events: Mutex::new(Vec::new()),
            #[cfg(test)]
            recording: true,
            #[cfg(test)]
            store_consume_probe: None,
            #[cfg(test)]
            transition_hooks: std::array::from_fn(|_| OnceLock::new()),
            #[cfg(test)]
            quiescence_reads: AtomicUsize::new(0),
        }
    }

    #[cfg(test)]
    fn set_store_consume_probe(&mut self, probe: StoreConsumeProbe) {
        self.store_consume_probe = Some(probe);
    }

    /// The count of the dispatcher's changes so far ([`Generation`]): an equal count read twice
    /// says nothing was queued, consumed or finished between.
    pub(crate) fn changes(&self) -> u64 {
        self.signal.generation.load(Ordering::SeqCst)
    }

    /// Whether every pipeline of `pipelines` has consumed every morsel queued for it, and every
    /// pipeline it reads has drained too. Morsels land their pushes before acknowledging. A
    /// closed pipeline must also have landed its finish's pushes.
    ///
    /// Recheck the reservation counts after the walk. Within a feedback cycle, one pipeline
    /// can publish to an already visited reader before acknowledging its own morsel.
    fn quiescent(&self, pipelines: impl IntoIterator<Item = usize>) -> bool {
        let mut visited = vec![false; self.infos.len()];
        let mut drained = Vec::new();
        let mut pending = Vec::new();
        for root in pipelines {
            pending.push(root);
            while let Some(p) = pending.pop() {
                if std::mem::replace(&mut visited[p], true) {
                    continue;
                }
                #[cfg(test)]
                self.quiescence_reads.fetch_add(1, Ordering::Relaxed);
                let state = &self.states[p];
                let acknowledged = state.acknowledged.load(Ordering::SeqCst);
                let reserved = state.queue.reserved.load(Ordering::SeqCst);
                if acknowledged != reserved & RESERVATION_COUNT || !state.finish_published(reserved)
                {
                    return false;
                }
                drained.push((p, reserved));
                pending.extend(&self.infos[p].reads);
            }
        }
        // Reservation counts only grow. Every queue was drained at the end of the walk
        // if its count stays equal from its observation until this second read.
        drained
            .into_iter()
            .all(|(p, reserved)| self.states[p].queue.reserved.load(Ordering::SeqCst) == reserved)
    }

    /// Queue a guard of the reader's input, including inherited completion on a rebuilt slot.
    ///
    /// # Panics
    ///
    /// When `reader`'s queue closed through its input feeds. A retired queue ignores the guard.
    pub(crate) fn queue_for(&self, reader: PipelineId, guard: &TileGuard) {
        self.queue_in_current(reader, guard);
    }

    fn queue_in_current(&self, reader: PipelineId, guard: &TileGuard) {
        let _publisher = self.publisher();
        let queue = &self.states[reader.0].queue;
        let appended = queue.append(guard);
        assert!(
            appended || queue.is_retired(),
            "pipeline {} takes morsels before the last pipeline it reads finishes",
            reader.0
        );
        self.advance();
    }

    /// Schedule `reader` after the pipeline `read` is quiescent. Its work is supplied
    /// separately, so a publication by `read` does not queue an extra morsel.
    ///
    /// # Panics
    ///
    /// When `reader` does not read `read`.
    pub fn follow(&mut self, reader: PipelineId, read: PipelineId) {
        assert!(
            self.infos[reader.0].reads.contains(&read.0),
            "pipeline {} follows pipeline {}, which it reads",
            reader.0,
            read.0
        );
        self.infos[reader.0].follows.push(read.0);
    }

    /// Record that the planner walked the pushes of `read`, a pipeline `reader` reads, and whether
    /// the walk reached `reader`'s entry. Where it did not, the planner reads `read` by pull, so a
    /// push of `read` that reaches `reader` took a path the walk did not, and fails the run where
    /// it is queued ([`Landing::queue`]).
    ///
    /// # Panics
    ///
    /// When `reader` does not read `read`, or the walk of `read` is already recorded.
    pub(crate) fn plan_route(&mut self, reader: PipelineId, read: PipelineId, reached: bool) {
        let info = &mut self.infos[reader.0];
        assert!(
            info.reads.contains(&read.0),
            "pipeline {} walks the routes of pipeline {}, which it reads",
            reader.0,
            read.0
        );
        assert!(
            info.walked.iter().all(|&(walked, _)| walked != read.0),
            "the routes of pipeline {} to pipeline {} are walked once",
            read.0,
            reader.0
        );
        info.walked.push((read.0, reached));
    }

    /// Mark `pipeline`, which reads pipelines, as also taking leaf deliveries: it is
    /// notified and closed as a source is ([`admit`](Self::admit), [`close`](Self::close)), and
    /// its queue closes once both its close and the finishes of the pipelines it reads have
    /// happened. It takes an arrival as it arrives, or once those pipelines are quiescent where it
    /// follows them ([`follow`](Self::follow)).
    ///
    /// # Panics
    ///
    /// When `pipeline` reads no pipeline or takes arrivals already, and when a source has been
    /// notified or closed already.
    pub fn take_arrivals(&mut self, pipeline: PipelineId) {
        self.mark_arrivals(pipeline);
    }

    fn mark_arrivals(&mut self, pipeline: PipelineId) {
        let p = pipeline.0;
        let state = &self.states[p];
        // Composed scope graphs may already contain their initial queued inputs.
        // This newly configured entry must itself have received nothing yet.
        assert!(
            state.queue.reserved() == 0
                && !state
                    .queue
                    .state
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner)
                    .arrivals_closed
                && state.phase.load() == Phase::Running,
            "pipeline {p} takes arrivals before any notify or close"
        );
        let info = &mut self.infos[p];
        assert!(
            !info.reads.is_empty() && !info.arrivals,
            "pipeline {p} takes arrivals beside the pipelines it reads, once"
        );
        info.arrivals = true;
        // The progress was made before the mark, so its count gains the close of the arrivals.
        self.states[p].unfinished.fetch_add(1, Ordering::AcqRel);
    }

    /// Whether `pipeline` is notified and closed: a source, or a pipeline that takes arrivals
    /// beside the pipelines it reads ([`take_arrivals`](Self::take_arrivals)).
    fn takes_arrivals(&self, pipeline: usize) -> bool {
        self.infos[pipeline].reads.is_empty() || self.infos[pipeline].arrivals
    }

    #[cfg(test)]
    fn only_arrivals_remain(&self, pipeline: PipelineId) -> bool {
        debug_assert!(
            self.infos[pipeline.0].arrivals,
            "pipeline {} takes arrivals beside its reads",
            pipeline.0
        );
        self.states[pipeline.0].unfinished.load(Ordering::Acquire) == 1
    }

    /// Count one feed of `reader`'s queue finished: a pipeline it reads, or the end of
    /// its arrivals. The last of them closes the queue.
    ///
    /// # Panics
    ///
    /// In a debug build, when more feeds close than the planner registered.
    fn count_toward_close(&self, reader: usize) {
        // The decrement orders the appends of every earlier event before the close.
        let unfinished = self.states[reader]
            .unfinished
            .fetch_sub(1, Ordering::AcqRel);
        debug_assert!(
            unfinished > 0,
            "pipeline {reader} counts each event its queue waits for once"
        );
        if unfinished != 1 {
            return;
        }
        self.states[reader].queue.close();
    }

    fn takes_from(&self, pipeline: usize) -> bool {
        self.quiescent(self.infos[pipeline].follows.iter().copied())
    }

    /// Record that `pipeline` consumes a breaker input of `input`'s tiling.
    pub(crate) fn consumes_input(&mut self, pipeline: PipelineId, input: Tiling) {
        self.infos[pipeline.0].input = Some(input);
    }

    /// `guard`, a region an entry of `reader` lands, as rows of the input `reader` consumes. A
    /// region of another tiling, as of a loop's seed or of an input a chain reshapes, is no region
    /// of those rows, and a change of it changes every row ([`rows_named_in`]).
    fn rows_named(&self, reader: usize, guard: &TileGuard) -> TileGuard {
        match &self.infos[reader].input {
            Some(input) => rows_named_in(input, guard),
            None => guard.clone(),
        }
    }

    /// Mark `pipeline` as consuming its morsels one at a time, in the order they were queued, then
    /// its finish. Its breaker's state advances through them in order, as a loop's store completes
    /// its positions ascending.
    pub fn order(&mut self, pipeline: PipelineId) {
        self.infos[pipeline.0].ordered = true;
    }

    /// Wait for credit before admitting another morsel when the source has at least
    /// `morsels` unacknowledged morsels. [`Self::try_admit`] returns [`Admission::Full`]
    /// instead of waiting.
    ///
    /// # Panics
    ///
    /// When `pipeline` reads a pipeline, or `morsels` is zero.
    pub fn limit(&mut self, pipeline: PipelineId, morsels: usize) {
        let p = pipeline.0;
        assert!(
            self.infos[p].reads.is_empty(),
            "pipeline {p} is limited only as a source: a reader is queued what is pushed to it"
        );
        assert!(morsels > 0, "a source's limit is at least one morsel");
        self.infos[p].limit = morsels;
    }

    /// The handle a breaker of `pipeline` pushes through. Its pushes land at
    /// [`land`](Self::land) or [`finish`](Self::finish).
    pub fn pushes(&self, pipeline: PipelineId) -> Pushes<'_> {
        self.state(pipeline);
        Pushes {
            to: None,
            dispatcher: self,
            pipeline: pipeline.0,
            pending: Vec::new(),
            unspelled: false,
        }
    }

    /// The handle a worker thread holds while it claims: when the thread panics, dropping the
    /// handle fails the run, so no other worker waits for a morsel the panicking one claimed.
    pub fn worker(&self) -> Worker<'_> {
        Worker(self)
    }

    /// The handle a thread holds while it publishes, worker or not: when the thread panics,
    /// dropping it fails the run as a [`Worker`] does, so no thread waits for what the panicking
    /// publication would have published, a morsel, a close or a finish.
    fn publisher(&self) -> Worker<'_> {
        Worker(self)
    }

    /// Fail the run, then panic with `message` unless `holds`: a dispatcher whose caller broke its
    /// protocol answers no claim after, and every waiter wakes.
    fn ensure(&self, holds: bool, message: impl FnOnce() -> String) {
        if !holds {
            self.refuse(message());
        }
    }

    /// Fail the run, then panic with `message`.
    fn refuse(&self, message: String) -> ! {
        self.fail();
        panic!("{message}");
    }

    /// The state of `pipeline`.
    ///
    /// # Panics
    ///
    /// When the dispatcher has no such pipeline.
    fn state(&self, pipeline: PipelineId) -> &PipelineState {
        let count = self.states.len();
        self.ensure(pipeline.0 < count, || {
            format!(
                "pipeline {} is one of the dispatcher's {count} pipelines",
                pipeline.0
            )
        });
        &self.states[pipeline.0]
    }

    fn advance(&self) {
        self.signal.advance();
    }

    /// Queue one producer morsel unchanged, waiting for credit on a limited source.
    /// A publisher waiting for credit returns [`Admission::Stopped`] when claims stop or the
    /// run fails. A publisher that checked just before a stop may still queue its morsel.
    ///
    /// # Panics
    ///
    /// When the pipeline takes no arrivals, or a running dispatcher receives a nonempty
    /// morsel after its feed has closed.
    pub fn admit(&self, pipeline: PipelineId, piece: &TileGuard) -> Admission {
        loop {
            // Read before the check: an acknowledgement or a stop the check misses advances the
            // generation past this one, so the wait returns at once.
            let generation = self.signal.generation.load(Ordering::SeqCst);
            match self.try_admit(pipeline, piece) {
                Admission::Full => self.wait(Generation(generation)),
                admitted => return admitted,
            }
        }
    }

    /// [`Self::admit`] without waiting. A full source queues nothing.
    ///
    /// # Panics
    ///
    /// As [`Self::admit`].
    pub fn try_admit(&self, pipeline: PipelineId, piece: &TileGuard) -> Admission {
        let _publisher = self.publisher();
        if self.has_failed() {
            return Admission::Stopped;
        }
        let p = pipeline.0;
        let state = self.state(pipeline);
        self.ensure(self.takes_arrivals(p), || {
            format!(
                "pipeline {p} is queued arrivals only as a source, which reads no pipeline, or \
                 as a pipeline that takes arrivals beside the pipelines it reads"
            )
        });
        if self.run_state() != RunState::Running {
            return Admission::Stopped;
        }
        if piece.is_empty() {
            return Admission::Queued;
        }
        let info = &self.infos[p];
        let queue = &state.queue;
        let mut admission = queue.state.lock().unwrap_or_else(PoisonError::into_inner);
        self.ensure(!admission.arrivals_closed, || {
            format!("pipeline {p} is queued nothing once it is closed to arrivals")
        });
        // Check credit under the append lock so two publishers cannot take the last credit.
        if info.limit != usize::MAX && state.outstanding() >= info.limit {
            return Admission::Full;
        }
        #[cfg(test)]
        self.run_transition_hook(false);
        let appended = queue.append_locked(&mut admission, piece);
        self.ensure(appended || queue.is_retired(), || {
            format!("pipeline {p} is queued nothing once it is closed")
        });
        self.advance();
        Admission::Queued
    }

    /// Close a pipeline that takes arrivals: nothing more of its input arrives. A source's queue
    /// closes; one that takes arrivals beside the pipelines it reads counts the close toward its
    /// queue's close. Later deliveries to a retired pipeline create no morsels.
    ///
    /// # Panics
    ///
    /// When `pipeline` takes no arrivals ([`take_arrivals`](Self::take_arrivals)), or is closed
    /// already.
    pub fn close(&self, pipeline: PipelineId) {
        let _publisher = self.publisher();
        let p = pipeline.0;
        let state = self.state(pipeline);
        self.ensure(self.takes_arrivals(p), || {
            format!(
                "pipeline {p} closes its arrivals only as a source, which reads no pipeline, or as \
                 a pipeline that takes arrivals beside the pipelines it reads"
            )
        });
        let mut admission = state
            .queue
            .state
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        self.ensure(!admission.arrivals_closed, || {
            format!("pipeline {p} closes its queue once")
        });
        admission.arrivals_closed = true;
        self.count_toward_close(p);
        self.advance();
    }

    /// The morsel at the front of `pipeline`'s queue, recorded as claimed, where a claim may take
    /// one after observing its dependencies' progress. An ordered pipeline has at most one morsel
    /// in flight.
    fn claim_morsel_from<R>(
        &self,
        pipeline: usize,
        reserve: impl FnOnce() -> Option<R>,
    ) -> Option<(Morsel, R)> {
        let state = &self.states[pipeline];
        state
            .queue
            .claim_morsel(pipeline, self.infos[pipeline].ordered, || {
                if self.takes_from(pipeline) {
                    reserve()
                } else {
                    None
                }
            })
    }

    /// Whether `pipeline` may finish: it is running, its queue is closed and every morsel in it
    /// acknowledged. Its queue closes once nothing more can be queued for it, so the finish is
    /// its last.
    fn ready_to_finish(&self, pipeline: usize) -> bool {
        let state = &self.states[pipeline];
        // One read of the count and the close: nothing is reserved after the close, so the count
        // of a closed queue is its last.
        let reserved = state.queue.reserved.load(Ordering::Acquire);
        #[cfg(test)]
        self.run_transition_hook(true);
        state.phase.load() == Phase::Running
            && reserved & CLOSED != 0
            && state.acknowledged.load(Ordering::Acquire) == reserved & RESERVATION_COUNT
    }

    /// Claim the finish only from a closed queue's final reservation count.
    fn try_begin_finish<R>(
        &self,
        pipeline: usize,
        reserve: impl FnOnce() -> Option<R>,
    ) -> Option<R> {
        if !self.ready_to_finish(pipeline) {
            return None;
        }
        let reservation = reserve()?;
        self.states[pipeline]
            .phase
            .moved(Phase::Running, Phase::Finishing)
            .then_some(reservation)
    }

    /// What to do next, without blocking. A claim takes the morsel at the front of `preferred`'s
    /// queue where it may, and otherwise of the lowest pipeline whose queue it may take from; an
    /// ordered pipeline is skipped while a morsel of it is in flight. With no morsel to claim,
    /// it moves the lowest pipeline that may finish to finishing and hands its finish out, so
    /// exactly one claim does so for each pipeline. Otherwise it answers [`Next::Done`] once every
    /// pipeline has finished, and [`Next::Wait`] before. After a failure it answers
    /// [`Next::Failed`].
    pub fn try_claim(&self, preferred: Option<PipelineId>) -> Next {
        self.try_claim_with(preferred, &|_| true, &|_| Some(())).0
    }

    /// A successful reservation stays with its claim. A losing finish drops its reservation
    /// before the scan tries another pipeline.
    fn try_claim_with<R: Default>(
        &self,
        preferred: Option<PipelineId>,
        admits: &dyn Fn(PipelineId) -> bool,
        reserve: &dyn Fn(PipelineId) -> Option<R>,
    ) -> (Next, R) {
        // Read before the scan: a change the scan misses advances the generation past this one,
        // so a wait on it returns at once.
        let generation = self.signal.generation.load(Ordering::SeqCst);
        match self.run_state() {
            RunState::Failed => return (Next::Failed, R::default()),
            RunState::Stopped => return (Next::Done, R::default()),
            RunState::Running => {}
        }
        let count = self.infos.len();
        if let Some(preferred) = preferred {
            self.state(preferred);
        }
        let scan = preferred.map(|p| p.0).into_iter().chain(0..count);
        if let Some((morsel, reservation)) = scan
            .filter(|&p| admits(PipelineId(p)))
            .find_map(|p| self.claim_morsel_from(p, || reserve(PipelineId(p))))
        {
            return (Next::Morsel(morsel), reservation);
        }
        for p in (0..count).filter(|&p| admits(PipelineId(p))) {
            if let Some(reservation) = self.try_begin_finish(p, || reserve(PipelineId(p))) {
                return (
                    Next::Finish {
                        pipeline: PipelineId(p),
                    },
                    reservation,
                );
            }
        }
        if self.unfinished.load(Ordering::Acquire) == 0 {
            return (Next::Done, R::default());
        }
        (Next::Wait(Generation(generation)), R::default())
    }

    /// What to do next, blocking while there is nothing to: [`try_claim`](Self::try_claim) and
    /// [`wait`](Self::wait) until it answers something other than [`Next::Wait`].
    pub fn claim(&self, preferred: Option<PipelineId>) -> Next {
        loop {
            match self.try_claim(preferred) {
                Next::Wait(generation) => self.wait(generation),
                next => return next,
            }
        }
    }

    /// Whether a morsel of a pipeline `takes` admits is in flight, or claimable now: a claimant
    /// restricted to those pipelines may still change the run. Read before
    /// [`changed_since`](Self::changed_since), it misses no morsel: one that becomes claimable
    /// after it advances the generation. A morsel held back because its region meets one in
    /// flight becomes claimable at that morsel's acknowledgement, which advances the generation
    /// ([`acknowledge`](Self::acknowledge)).
    pub(crate) fn may_claim_morsel_where(&self, takes: &dyn Fn(PipelineId) -> bool) -> bool {
        (0..self.infos.len())
            .filter(|&p| takes(PipelineId(p)))
            .any(|p| self.may_claim_morsel_from(p))
    }

    fn may_claim_morsel_from(&self, p: usize) -> bool {
        if self.states[p].outstanding() == 0 {
            return false;
        }
        let queue = self.states[p]
            .queue
            .state
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        // A follower with only queued work may be waiting for its body's publication.
        !queue.in_flight.is_empty() || (!queue.ready.is_empty() && self.takes_from(p))
    }

    /// Whether any eligible pipeline can finish.
    pub(crate) fn may_finish_where(&self, finishes: &dyn Fn(PipelineId) -> bool) -> bool {
        (0..self.infos.len())
            .filter(|&p| finishes(PipelineId(p)))
            .any(|p| self.ready_to_finish(p))
    }

    /// Whether the generation has advanced past `generation`: something changed that can make a
    /// claim succeed.
    pub(crate) fn changed_since(&self, generation: &Generation) -> bool {
        self.changes() != generation.0
    }

    /// Wake every thread asleep in [`wait`](Self::wait), as a change that can make a claim succeed
    /// does: a claimant that waited for a morsel in flight learns that it was acknowledged.
    pub(crate) fn wake_claimants(&self) {
        self.advance();
    }

    fn run_state(&self) -> RunState {
        match self.run_state.load(Ordering::SeqCst) {
            0 => RunState::Running,
            1 => RunState::Stopped,
            2 => RunState::Failed,
            state => unreachable!("invalid dispatcher run state {state}"),
        }
    }

    /// Whether the run has failed ([`fail`](Self::fail)).
    pub(crate) fn has_failed(&self) -> bool {
        self.run_state() == RunState::Failed
    }

    /// End the run's claims at a drained boundary: every claim from now answers [`Next::Done`],
    /// every new admission attempt [`Admission::Stopped`], and every waiter wakes, so a
    /// worker of the pool stops before the run returns and a publisher waiting for credit returns.
    pub(crate) fn stop_claims(&self) {
        self.run_state
            .fetch_max(RunState::Stopped as u8, Ordering::SeqCst);
        self.advance();
    }

    /// Block until the generation has advanced past `generation`, or the run has failed. A change
    /// between the claim that read `generation` and this call has advanced it already, so the
    /// wait returns at once rather than missing it.
    pub fn wait(&self, generation: Generation) {
        let changed =
            || self.signal.generation.load(Ordering::SeqCst) != generation.0 || self.has_failed();
        if changed() {
            return;
        }
        let mut sleep = self
            .signal
            .sleep
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        self.signal.sleepers.fetch_add(1, Ordering::SeqCst);
        while !changed() {
            sleep = self
                .signal
                .wake
                .wait(sleep)
                .unwrap_or_else(PoisonError::into_inner);
        }
        self.signal.sleepers.fetch_sub(1, Ordering::SeqCst);
    }

    /// Record `morsel` as consumed. After a failure it records nothing.
    ///
    /// # Panics
    ///
    /// When `morsel` is not one a claim handed out for its pipeline and not yet acknowledged.
    pub fn acknowledge(&self, morsel: Morsel) {
        if self.has_failed() {
            return;
        }
        let p = morsel.pipeline.0;
        let state = self.state(morsel.pipeline);
        let mut acknowledged = 0;
        let freed_head = state.queue.acknowledge(&morsel, || {
            // Record consumption before unlocking the next ordered claim or publishing finish.
            #[cfg(test)]
            self.record(Event::Consume {
                pipeline: morsel.pipeline,
                guard: morsel.guard.clone(),
            });
            acknowledged = state.acknowledged.fetch_add(1, Ordering::AcqRel) + 1;
        });
        let refused = || match self.infos[p].ordered {
            true => format!(
                "ordered pipeline {p} consumes the morsel claimed for it, in queue order: {:?}",
                morsel.guard
            ),
            false => format!(
                "pipeline {p} consumes a morsel claimed for it: {:?}",
                morsel.guard
            ),
        };
        self.ensure(freed_head.is_some(), refused);
        // An acknowledgement frees an ordered pipeline's next morsel or a morsel that waited
        // on the acknowledged one's region, may let the pipeline finish or a pipeline that follows
        // it claim, and returns credit to a limited source. A claimant asleep on the
        // generation wakes only where it advances.
        if self.infos[p].ordered
            || self.infos[p].limit != usize::MAX
            || freed_head == Some(true)
            || acknowledged == state.queue.reserved()
        {
            self.advance();
        }
    }

    /// Move `pipeline` to finishing, outside a claim.
    ///
    /// # Panics
    ///
    /// When the pipeline has begun to finish already, a morsel queued for it has not been
    /// acknowledged, a pipeline it reads has not finished, its queue is not closed, or it is held.
    pub fn begin_finish(&self, pipeline: PipelineId) {
        let p = pipeline.0;
        self.state(pipeline);
        self.ensure(self.try_begin_finish(p, || Some(())).is_some(), || {
            format!("pipeline {p} finishes once, after its queue is closed and consumed and its hold is released")
        });
    }

    /// Land what `pushes` holds now, while the pipeline runs: each morsel climbs the breaker's
    /// consumer to the [`Entry`] of each pipeline that reads it, which queues it there, and the
    /// reader may claim the morsels before the pipeline finishes. A breaker's push names only what
    /// it has completed ([`Pushes::push_final`]), so the reader's chain reads it final. After a
    /// failure it lands nothing.
    ///
    /// # Panics
    ///
    /// When the pipeline has finished.
    pub fn land(&self, mut pushes: Pushes<'_>) {
        let _publisher = self.publisher();
        debug_assert!(
            std::ptr::eq(pushes.dispatcher, self),
            "a pipeline lands its pushes through its own dispatcher"
        );
        let p = pushes.pipeline;
        let pending = std::mem::take(&mut pushes.pending);
        if self.has_failed() {
            return;
        }
        if pending.is_empty() {
            return;
        }
        self.ensure(
            matches!(
                self.states[p].phase.load(),
                Phase::Running | Phase::Finishing
            ),
            || format!("pipeline {p} lands its pushes before it finishes"),
        );
        self.land_in(p, &pending, pushes.to.as_ref());
        self.advance();
    }

    /// Push `pending`, pushed by `pipeline`: each morsel through `to`, its breaker's consumer, as
    /// one region of the breaker's keys, a projection at any level, and each reader's completion
    /// through the subscription it names. A reader's queue closes after its last input feed ends
    /// or when it retires.
    fn land_in(&self, pipeline: usize, pending: &[Push], to: Option<&SharedConsumer>) {
        let mut landing = Landing::push(self, PipelineId(pipeline));
        for push in pending {
            match (push, to) {
                (Push::Additional { port, morsels }, _) => {
                    let outputs = self.states[pipeline]
                        .additional
                        .get()
                        .expect("a push names a planned output");
                    for region in morsels {
                        let projection = Projection::of(region).unwrap_or_else(|why| {
                            self.refuse(format!(
                                "pipeline {pipeline} output {port} pushes a projection: {why}"
                            ))
                        });
                        crate::interpreter::notifications::notify_shared(
                            &outputs.ports[*port].downstream,
                            &projection,
                            &mut landing,
                        );
                    }
                    outputs.landed(*port, self);
                }
                (Push::StoreChange { readers, region }, Some(to)) => {
                    let mut change = Landing::store_change(self, PipelineId(pipeline), readers);
                    crate::interpreter::notifications::notify_shared(to, region, &mut change);
                    self.ensure(change.store_readers.is_none(), || {
                        format!("store pipeline {pipeline} publishes through its fan-out")
                    });
                }
                (Push::StoreChange { .. }, None) => {
                    unreachable!("a store change has a downstream consumer")
                }
                (Push::Morsel(morsel), Some(to)) => {
                    let region = Projection::of(morsel).unwrap_or_else(|why| {
                        self.refuse(format!(
                            "pipeline {pipeline} pushes regions of its keys: {why}"
                        ))
                    });
                    crate::interpreter::notifications::notify_shared(to, &region, &mut landing);
                }
                // A test's push ([`Pushes::push`]) names no consumer and lands in each reader as
                // it is.
                #[cfg(test)]
                (Push::Morsel(morsel), None) => {
                    for &reader in &self.infos[pipeline].readers {
                        landing.queue(PipelineId(reader), morsel);
                    }
                }
                #[cfg(not(test))]
                (Push::Morsel(_), None) => {
                    unreachable!("a breaker's push names the consumer it climbs")
                }
            }
        }
    }

    /// Mark the pipeline `pushes` belongs to finished, land what it pushed, and close the queue of
    /// each pipeline that reads it, where every other pipeline that one reads has finished. A
    /// reader may claim the morsels landed there before, and finish only once its queue is
    /// closed. The last finish ends the run. After a failure it records nothing.
    ///
    /// # Panics
    ///
    /// When the pipeline is outside its finishing phase, or its final delivery reaches a reader
    /// whose queue closed through its input feeds.
    pub fn finish(&self, mut pushes: Pushes<'_>) {
        let _publisher = self.publisher();
        debug_assert!(
            std::ptr::eq(pushes.dispatcher, self),
            "a pipeline finishes through its own dispatcher's pushes"
        );
        let p = pushes.pipeline;
        let pending = std::mem::take(&mut pushes.pending);
        if self.has_failed() {
            return;
        }
        let phase = &self.states[p].phase;
        self.ensure(phase.moved(Phase::Finishing, Phase::Publishing), || {
            format!("pipeline {p} finishes once it has begun to finish")
        });
        // Recorded before the reader's queue is closed, which lets the reader finish.
        #[cfg(test)]
        self.record(Event::Finish(PipelineId(p)));
        self.land_in(p, &pending, pushes.to.as_ref());
        phase.0.store(Phase::Finished as u8, Ordering::Release);
        let additional = self.states[p]
            .additional
            .get()
            .map(|ports| ports.progress());
        for &reader in &self.infos[p].readers {
            if additional.as_ref().is_some_and(|progress| {
                progress
                    .readers
                    .iter()
                    .any(|(id, waiting)| *id == reader && waiting.is_empty())
            }) {
                continue;
            }
            self.count_toward_close(reader);
        }
        drop(additional);
        self.unfinished.fetch_sub(1, Ordering::AcqRel);
        self.advance();
    }

    /// Every pipeline with a claim in flight, and what the claim took: a morsel no acknowledgement
    /// has completed, or the pipeline's finish, which moved it to finishing and which
    /// [`finish`](Self::finish) has not completed.
    #[cfg(debug_assertions)]
    fn in_flight(&self) -> Vec<(usize, &'static str)> {
        let mut in_flight = Vec::new();
        for (pipeline, state) in self.states.iter().enumerate() {
            let queue = state
                .queue
                .state
                .lock()
                .unwrap_or_else(PoisonError::into_inner);
            if !queue.in_flight.is_empty() {
                in_flight.push((pipeline, "a claimed morsel"));
            }
            if matches!(state.phase.load(), Phase::Finishing | Phase::Publishing) {
                in_flight.push((pipeline, "its claimed finish"));
            }
        }
        in_flight
    }

    /// How many of `pipeline`'s morsels are queued and not acknowledged.
    #[cfg(test)]
    pub(crate) fn outstanding(&self, pipeline: PipelineId) -> usize {
        self.state(pipeline).outstanding()
    }

    /// End the run: every claim from now answers [`Next::Failed`], and every waiter wakes. A thread
    /// that panics while it holds a [`Worker`], claiming or publishing, calls it by dropping the
    /// handle, so the others stop instead of waiting for what it held or would have published.
    pub fn fail(&self) {
        self.run_state
            .store(RunState::Failed as u8, Ordering::SeqCst);
        self.advance();
    }

    #[cfg(test)]
    fn record(&self, event: Event) {
        if !self.recording {
            return;
        }
        self.events
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push(event);
    }

    /// Claim the first available morsel in pipeline order. Leave finishes for the caller.
    #[cfg(test)]
    pub(crate) fn claim_any_morsel(&self) -> Option<Morsel> {
        (0..self.infos.len()).find_map(|p| self.claim_morsel(PipelineId(p)))
    }

    /// Claim the front morsel of `pipeline` if it is ready.
    #[cfg(test)]
    pub(crate) fn claim_morsel(&self, pipeline: PipelineId) -> Option<Morsel> {
        self.claim_morsel_from(pipeline.0, || Some(()))
            .map(|(morsel, ())| morsel)
    }

    /// Finish `pipeline` as a claim does, with `push` in place of the breaker: begin the finish,
    /// let `push` push, and mark the pipeline finished. A source pipeline is closed first,
    /// whatever was queued for it.
    #[cfg(test)]
    pub(crate) fn finish_by_hand(&self, pipeline: PipelineId, push: impl FnOnce(&mut Pushes<'_>)) {
        if self.takes_arrivals(pipeline.0)
            && !self
                .state(pipeline)
                .queue
                .state
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .arrivals_closed
        {
            self.close(pipeline);
        }
        self.begin_finish(pipeline);
        let mut pushes = self.pushes(pipeline);
        push(&mut pushes);
        self.finish(pushes);
    }

    /// This dispatcher with its event log off.
    #[cfg(test)]
    pub(crate) fn unrecorded(mut self) -> Self {
        self.recording = false;
        self
    }

    /// How many threads sleep in [`wait`](Self::wait).
    #[cfg(test)]
    pub(crate) fn waiting(&self) -> usize {
        self.signal.sleepers.load(Ordering::SeqCst)
    }

    /// What the workers did, each event before the events it let happen.
    #[cfg(test)]
    pub(crate) fn into_events(self) -> Vec<Event> {
        self.events
            .into_inner()
            .unwrap_or_else(PoisonError::into_inner)
    }
}

/// `guard`, `None` where it is empty.
fn nonempty(guard: TileGuard) -> Option<TileGuard> {
    (!guard.is_empty()).then_some(guard)
}

/// The rows of `rows`, a guard of `input`, that `released` does not name, closed over `input`
/// (`TileGuard::closed_over`): where a row's level is a finite range of positions, what the input
/// released through the row's last position covers its paths past it. `None` for none.
///
/// # Panics
///
/// Where the guard algebra has no exact difference of the two ([`guard_minus`]).
fn unreleased(rows: &TileGuard, released: &TileGuard, input: &Tiling) -> Option<TileGuard> {
    if released.is_universal() {
        return None;
    }
    // Of a finite range of outermost positions, a region past the last names no row, nor any
    // part of a row's values beneath it.
    let rows = match input.domain_extent() {
        Some(Extent::UIntRange(positions)) if !rows.is_universal() => {
            let held = TileGuard::Function(FunctionGuard::Domain(Predicate::intervals(
                intervalsets::IntervalSet::from_iter(positions.intervals().iter().filter_map(
                    |run| {
                        Some(intervalsets::Interval::closed(
                            Value::UInt(*run.lval()?),
                            Value::UInt(*run.rval()?),
                        ))
                    },
                )),
            )));
            match Projection::of(rows) {
                Ok(
                    region @ (Projection::Keys { .. }
                    | Projection::Within { .. }
                    | Projection::Or(_)),
                ) => {
                    let Ok(held) = Projection::of(&held) else {
                        unreachable!("a range of positions is keys")
                    };
                    region.intersect(&held).guard(input)
                }
                _ => rows.clone(),
            }
        }
        _ => rows.clone(),
    };
    nonempty(guard_minus(&rows, released).closed_over(input))
}

/// A handle on the dispatcher that fails the run when its thread unwinds: a worker holds one while
/// it claims ([`Dispatcher::worker`]), and a call that publishes holds one while it publishes.
pub struct Worker<'d>(&'d Dispatcher);

impl Drop for Worker<'_> {
    /// Fails the run when the thread is unwinding from a panic.
    fn drop(&mut self) {
        if thread::panicking() {
            self.0.fail();
        }
    }
}

/// What a breaker pushes through: the morsels of its output. The dispatcher
/// [lands](Dispatcher::land) them, as the driver does after each consume, or
/// [finishes](Dispatcher::finish) the pipeline: each morsel climbs the breaker's consumer as a push
/// ([`Consumer::notify`]), each operator on the way restates it in its own keys, and the [`Entry`] of
/// each breaker it reaches queues it for that breaker's pipeline.
pub struct Pushes<'d> {
    dispatcher: &'d Dispatcher,
    pipeline: usize,
    pending: Vec<Push>,
    /// The consumer the morsels climb, the pushing breaker's.
    to: Option<SharedConsumer>,
    /// Whether the breaker completed a region no projection spells, which no push names yet
    /// ([`push_final`](Self::push_final)). A finish leaves none.
    unspelled: bool,
}

/// One push a [`Pushes`] holds until it lands.
enum Push {
    /// A region of the breaker's keys, which climbs the breaker's consumer.
    Morsel(TileGuard),
    Additional {
        port: usize,
        morsels: Vec<TileGuard>,
    },
    StoreChange {
        readers: StoreReaders,
        region: Projection,
    },
}

/// The store subscriptions affected by a change independent of its commit clock.
pub(crate) enum StoreReaders {
    Attempts(Predicate),
    ClosedKeys(Vec<Value>),
}

impl StoreReaders {
    pub(crate) fn includes(&self, consumer: &dyn Consumer) -> bool {
        match self {
            Self::Attempts(writers) => consumer.attempt_writer().is_some_and(|writer| {
                writers.contains(&Value::UInt(crate::interpreter::uint_of_row(writer)))
            }),
            Self::ClosedKeys(keys) => consumer
                .completion_key()
                .is_some_and(|key| keys.contains(key)),
        }
    }
}

impl Pushes<'_> {
    /// Complete a breaker morsel. A follower can observe the body's last acknowledgement,
    /// so all pending output must land and a previous release decision must expire first.
    fn acknowledge(self, morsel: Morsel) {
        let dispatcher = self.dispatcher;
        assert_eq!(self.pipeline, morsel.pipeline.0);
        if !self.pending.is_empty() {
            dispatcher.land(self);
        }
        dispatcher.acknowledge(morsel);
    }

    /// Whether this plan has already announced any of the producer's output.
    pub(crate) fn has_published(&self) -> bool {
        self.dispatcher.states[self.pipeline]
            .pushed
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .is_some()
    }

    /// Deliver a store change through the store's fan-out to interested subscriptions.
    pub(crate) fn push_store_change(
        &mut self,
        breaker: &dyn BreakingProducer,
        readers: StoreReaders,
        region: Projection,
    ) {
        if self.has_readers()
            && (breaker.base().downstream.is_some() || breaker.additional_outputs().is_empty())
        {
            self.to = Some(
                breaker
                    .base()
                    .downstream
                    .clone()
                    .expect("a publishing store has a consumer"),
            );
            self.pending.push(Push::StoreChange { readers, region });
        }
    }

    pub(crate) fn has_completion_push(&self) -> bool {
        self.pending
            .iter()
            .any(|push| matches!(push, Push::Morsel(_)))
    }

    pub(crate) fn has_readers(&self) -> bool {
        !self.dispatcher.infos[self.pipeline].readers.is_empty()
    }

    pub(crate) fn morsel_rows(&self) -> usize {
        self.dispatcher.morsel_rows
    }

    /// Push what `breaker` has completed and the pipeline has not pushed before, its final guard
    /// less the region pushed, for the pipelines that read it: the morsels in the order
    /// the breaker produces them. A push of nothing new pushes nothing, and so does a
    /// breaker no pipeline reads. The difference and the region's growth are one step under the
    /// region's lock, so two pushes of one pipeline from two threads push disjoint regions, and a
    /// finish pushes only what no consume pushed.
    ///
    /// # Panics
    ///
    /// Where the guard algebra has no exact difference of the two ([`guard_minus`]); in a debug
    /// build, when the morsels do not partition what is pushed ([`partition_gap`]).
    pub fn push_final<B: BreakingProducer + ?Sized>(&mut self, breaker: &B) {
        if !self.has_readers()
            || (breaker.base().downstream.is_none() && !breaker.additional_outputs().is_empty())
        {
            return;
        }
        // A push names a projection of the breaker's keys, so it pushes the part of the final
        // guard a projection spells. The rest, such as a record whose collection field is
        // complete through some rows, is pushed once a projection spells what it has grown to, at
        // the latest once it is whole, which a finish checks.
        let complete = breaker.final_guard();
        let spelled = spelled_part(&complete).unwrap_or_else(|| breaker.tiling().empty_guard());
        self.unspelled = Projection::of(&complete).is_err() && !complete.is_empty();
        self.push_region(breaker, &spelled, |guard, rows| {
            breaker.morsels(guard, rows)
        });
    }

    /// Announce a cumulative region on one additional output. A producer
    /// calls this on startup and as its published state advances. The
    /// reservation happens now, and notification waits for the claim to land.
    ///
    /// The guard names complete keys on this output. The cut must partition
    /// the new region into projections, including decided-absent keys.
    pub fn push_additional(
        &mut self,
        port: usize,
        complete: &TileGuard,
        cut: impl FnOnce(&TileGuard, usize) -> Vec<TileGuard>,
    ) {
        if !self.has_readers() {
            return;
        }
        let outputs = self.dispatcher.states[self.pipeline]
            .additional
            .get()
            .expect("a producer declares its additional outputs before publication");
        let tiling = &outputs.ports[port].tiling;
        assert!(
            complete.check_from(tiling),
            "completion belongs to the selected output's tiling"
        );
        let mut progress = outputs.progress();
        let publication = &mut progress.ports[port];
        let region = guard_minus(complete, &publication.announced);
        if region.is_empty() {
            return;
        }
        publication.announced = publication.announced.union(&region);
        publication.in_flight += 1;
        drop(progress);
        let morsels = cut(&region, self.dispatcher.morsel_rows);
        debug_assert!(
            partition_gap(&region, &morsels).is_none(),
            "the output's morsels must partition every newly complete key exactly once"
        );
        self.pending.push(Push::Additional { port, morsels });
    }

    /// Record a publishable region once across all claimants, then cut only its new part.
    pub(crate) fn push_region<B: BreakingProducer + ?Sized>(
        &mut self,
        breaker: &B,
        region: &TileGuard,
        cut: impl FnOnce(&TileGuard, usize) -> Vec<TileGuard>,
    ) {
        let to = breaker.base().downstream.clone();
        self.dispatcher.ensure(to.is_some(), || {
            format!(
                "{}, which pipeline {} reads, pushes to a consumer",
                breaker.name(),
                self.pipeline
            )
        });
        self.to = to;
        let guard = self.record(|pushed| match pushed {
            Some(pushed) => guard_minus(region, pushed),
            None => region.clone(),
        });
        self.cut(&guard, cut);
    }

    /// Add the region `next` computes from the region pushed so far to that region, under its
    /// lock, and answer it.
    fn record(&self, next: impl FnOnce(&Option<TileGuard>) -> TileGuard) -> TileGuard {
        let mut pushed = self.dispatcher.states[self.pipeline]
            .pushed
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        let guard = next(&pushed);
        debug_assert!(
            pushed
                .as_ref()
                .is_none_or(|pushed| pushed.intersect(&guard).is_empty()),
            "the reader of pipeline {} consumes each region once: {guard:?} meets {pushed:?}",
            self.pipeline
        );
        if !guard.is_empty() {
            *pushed = Some(match pushed.take() {
                Some(pushed) => pushed.union(&guard),
                None => guard.clone(),
            });
        }
        guard
    }

    /// Push `guard`, cut by `cut` into morsels that target the dispatcher's `morsel_rows` held
    /// rows, as [`push_final`](Self::push_final) pushes a breaker's final guard. It names no
    /// consumer, so each morsel lands in every reader's queue as it is, as it does through an
    /// [`Entry`] the breaker's consumer is.
    #[cfg(test)]
    pub(crate) fn push(
        &mut self,
        guard: &TileGuard,
        cut: impl FnOnce(&TileGuard, usize) -> Vec<TileGuard>,
    ) {
        if self.dispatcher.infos[self.pipeline].readers.is_empty() || guard.is_empty() {
            return;
        }
        self.record(|_| guard.clone());
        self.cut(guard, cut);
    }

    /// Cut `guard`, recorded as pushed, into the morsels it lands as.
    fn cut(&mut self, guard: &TileGuard, cut: impl FnOnce(&TileGuard, usize) -> Vec<TileGuard>) {
        if guard.is_empty() {
            return;
        }
        let morsels = cut(guard, self.dispatcher.morsel_rows);
        debug_assert!(
            partition_gap(guard, &morsels).is_none(),
            "the morsels of a pushed guard partition it: {}",
            partition_gap(guard, &morsels).unwrap_or_default()
        );
        self.pending.extend(morsels.into_iter().map(Push::Morsel));
    }
}

impl Drop for Pushes<'_> {
    /// Refuses to drop pushes that never landed, which would lose the reader's morsels.
    fn drop(&mut self) {
        if !thread::panicking() {
            let landed = self.pending.is_empty();
            self.dispatcher.ensure(landed, || {
                format!(
                    "pipeline {} lands its pushes through Dispatcher::land or \
                         Dispatcher::finish",
                    self.pipeline
                )
            });
        }
    }
}

/// Where a push lands: its target, which queues it or, in a planner's probe or route walk, records
/// it; and the pipeline that pushed it.
pub struct Landing<'d> {
    target: Target<'d>,
    from: usize,
    /// Per shared consumer this landing has notified, by address, the region it passed on
    /// ([`unjoined`](Self::unjoined)).
    joined: Vec<(usize, Projection)>,
    /// The selection consumed by the first fan-out, before delivering to its subscribers.
    store_readers: Option<&'d StoreReaders>,
}

/// What a [`Landing`] does with the regions that reach an [`Entry`].
enum Target<'d> {
    /// Deliver a breaker's push to its readers.
    Queue { dispatcher: &'d Dispatcher },
    /// Records each, for a planner that probes which region of a reader's input a pipeline's push
    /// names; which edges keep keys the planner reads off a route walk ([`Landing::route`]).
    Probe(Vec<Arrival>),
    /// Leaf and inherited notifications have no publishing pipeline. Collect all their readers.
    Subscription(&'d Dispatcher, Vec<Arrival>),
    /// Records each entry the push reaches, for a planner that reads a pusher's routes
    /// ([`Landing::route`]).
    Route { routes: Vec<Route> },
}

/// A region that reached an [`Entry`] during planning or startup.
pub(crate) struct Arrival {
    /// The pipeline whose entry it reached.
    pub(crate) pipeline: PipelineId,
    /// The region as a guard of that pipeline's breaker's input.
    pub(crate) guard: TileGuard,
}

impl<'d> Landing<'d> {
    pub(crate) fn store_change(
        dispatcher: &'d Dispatcher,
        from: PipelineId,
        readers: &'d StoreReaders,
    ) -> Self {
        Self {
            store_readers: Some(readers),
            ..Self::push(dispatcher, from)
        }
    }

    pub(crate) fn take_store_readers(&mut self) -> Option<&'d StoreReaders> {
        self.store_readers.take()
    }

    /// Whether consumers should process this notification as an actual delivery.
    pub(crate) fn is_delivery(&self) -> bool {
        matches!(self.target, Target::Queue { .. } | Target::Subscription(..))
    }

    fn new(target: Target<'_>, from: usize) -> Landing<'_> {
        Landing {
            target,
            from,
            joined: Vec::new(),
            store_readers: None,
        }
    }

    /// The part of `region` that the shared consumer at address `join` has not passed on in this
    /// landing, recorded as passed on; `None` where that part is empty. A push that fans out and
    /// meets again at one shared consumer reaches it once per path, and a reader reads its
    /// morsel only once the landing has ended, so a region repeated within one landing names
    /// nothing new. A landing that queues nothing passes every region on: a planner's probe or
    /// route walk reads every path.
    pub(crate) fn unjoined(&mut self, join: usize, region: &Projection) -> Option<Projection> {
        if !self.is_delivery() {
            return Some(region.clone());
        }
        let Some((_, passed)) = self.joined.iter_mut().find(|(at, _)| *at == join) else {
            self.joined.push((join, region.clone()));
            return Some(region.clone());
        };
        let new = region.minus(passed);
        if new == Projection::Nothing {
            return None;
        }
        *passed = passed.union(region);
        Some(new)
    }

    /// A landing that records where `from`'s push arrives, and queues nothing.
    pub(crate) fn probe(from: PipelineId) -> Landing<'static> {
        Landing::new(Target::Probe(Vec::new()), from.0)
    }

    /// Deliver pending subscription statements after placement, before workers start.
    pub(crate) fn inherited_arrivals(
        dispatcher: &Dispatcher,
        pending: &[(SharedConsumer, Projection)],
    ) -> Vec<Arrival> {
        if pending.is_empty() {
            return Vec::new();
        }
        // All inherited regions are already readable before this delivery. Paths that
        // reconverge can announce their common region once, as in a single fan-out push.
        let mut landing = Landing::subscription(dispatcher);
        in_a_run(|| {
            for (reader, region) in pending {
                crate::interpreter::notifications::notify_shared(reader, region, &mut landing);
            }
        });
        landing.arrivals()
    }

    /// A breaker publishes to each pipeline reading it.
    pub(crate) fn push(dispatcher: &Dispatcher, from: PipelineId) -> Landing<'_> {
        Landing::new(Target::Queue { dispatcher }, from.0)
    }

    fn subscription(dispatcher: &Dispatcher) -> Landing<'_> {
        Landing::new(Target::Subscription(dispatcher, Vec::new()), usize::MAX)
    }

    /// A landing that records the routes a push takes: each entry it reaches. A planner walks a
    /// pusher's consumer with it ([`Consumer::notify`]), so the routes it plans are the paths a
    /// push takes.
    pub(crate) fn route() -> Landing<'static> {
        Landing::new(Target::Route { routes: Vec::new() }, usize::MAX)
    }

    /// Arrivals recorded by a probe or from a subscription.
    pub(crate) fn arrivals(self) -> Vec<Arrival> {
        match self.target {
            Target::Probe(arrivals) | Target::Subscription(_, arrivals) => arrivals,
            Target::Queue { .. } | Target::Route { .. } => {
                panic!("only probe and subscription landings record arrivals")
            }
        }
    }

    /// What a routing landing recorded.
    pub(crate) fn routes(self) -> Vec<Route> {
        match self.target {
            Target::Route { routes, .. } => routes,
            _ => panic!("only a routing landing records routes"),
        }
    }

    /// Queue `guard`, a guard of the input of `reader`'s breaker, as a morsel of `reader`, named as
    /// the rows of that input ([`Dispatcher::rows_named`]). A
    /// reader that follows the pipeline that pushed ([`Dispatcher::follow`]) takes no push: a loop's
    /// round queues its rows. A probe and a routing landing record the arrival and queue nothing.
    ///
    /// # Panics
    ///
    /// When `reader` does not read the pipeline that pushed or its queue closed through its input
    /// feeds. A retired queue ignores the guard.
    pub fn queue(&mut self, reader: PipelineId, guard: &TileGuard) {
        let dispatcher = match &mut self.target {
            Target::Queue { dispatcher } => *dispatcher,
            Target::Probe(arrivals) | Target::Subscription(_, arrivals) => {
                arrivals.push(Arrival {
                    pipeline: reader,
                    guard: guard.clone(),
                });
                return;
            }
            Target::Route { routes, .. } => {
                routes.push(Route { pipeline: reader });
                return;
            }
        };
        let (from, r) = (self.from, reader.0);
        let guard = &dispatcher.rows_named(r, guard);
        dispatcher.state(reader);
        dispatcher.ensure(dispatcher.infos[r].reads.contains(&from), || {
            format!("pipeline {from} pushes to pipeline {r}, which reads it")
        });
        let info = &dispatcher.infos[r];
        // A follower's morsels are scheduled separately.
        if info.follows.contains(&from) {
            return;
        }
        dispatcher.ensure(!info.walked.contains(&(from, false)), || {
            format!(
                "a push of pipeline {from} reaches pipeline {r} along a path its planner's \
                     route walk did not take"
            )
        });
        let queue = &dispatcher.states[r];
        dispatcher.ensure(
            queue.queue.append(guard) || queue.queue.is_retired(),
            || format!("pipeline {r} receives morsels before the last pipeline it reads finishes"),
        );
    }

    /// Fail the run: the push re-entered a consumer it is passing through, so its chain is a
    /// cycle, which only a store closes.
    pub fn reentered(&mut self) {
        let message = format!(
            "a push of pipeline {} re-enters a consumer it is passing through",
            self.from
        );
        match &self.target {
            Target::Queue { dispatcher } | Target::Subscription(dispatcher, _) => {
                dispatcher.ensure(false, || message)
            }
            Target::Probe(_) | Target::Route { .. } => {
                panic!("{message}")
            }
        }
    }
}

/// One path of a push to the entry of a pipeline, as a route walk records it ([`Landing::route`]).
pub(crate) struct Route {
    /// The pipeline whose entry the path reaches.
    pub(crate) pipeline: PipelineId,
}

/// The consumer at the input of a pipeline's breaker: a push that reaches it is queued as a
/// morsel of the breaker's pipeline, and a notification passes to the consumer it wraps.
///
/// A push arrives as a region of the input's keys at any level, which `Entry` takes as a guard of
/// the input's tiling: `Everything` is the universal guard, and a region of keys is the guard of
/// those keys.
pub struct Entry {
    pipeline: Placement,
    inline: Option<Box<dyn Consumer>>,
    input: Tiling,
}

/// The pipeline an [`Entry`] queues for, which a planner sets once it has put the entry's breaker
/// in one: `None` before, as in a run that only pulls, where the entry queues nothing.
#[derive(Clone, Default)]
pub struct Placement {
    // shared-state-ok: the breaker and the entry at its input both hold it, the planner writes it
    // before the run, and what crosses it is a pipeline's index, never a tile.
    pipeline: Arc<RwLock<Option<PipelineId>>>,
}

impl Placement {
    pub fn get(&self) -> Option<PipelineId> {
        *self.pipeline.read().unwrap_or_else(PoisonError::into_inner)
    }

    pub fn set(&self, pipeline: Option<PipelineId>) {
        *self
            .pipeline
            .write()
            .unwrap_or_else(PoisonError::into_inner) = pipeline;
    }
}

impl Entry {
    /// The entry of `pipeline`, whose breaker reads `input`.
    #[cfg(test)]
    pub fn new(pipeline: PipelineId, input: Tiling) -> Self {
        let placement = Placement::default();
        placement.set(Some(pipeline));
        Entry {
            pipeline: placement,
            input,
            inline: None,
        }
    }

    /// The entry of a breaker that reads `input`, and its placement, which
    /// the breaker keeps for a planner to set ([`ProducerBase::placement`]).
    ///
    /// [`ProducerBase::placement`]: crate::interpreter::tile_operators::ProducerBase
    pub fn unplaced(input: Tiling) -> (Self, Placement) {
        let placement = Placement::default();
        (Self::at(placement.clone(), input), placement)
    }

    pub(crate) fn at(pipeline: Placement, input: Tiling) -> Self {
        Self {
            pipeline,
            input,
            inline: None,
        }
    }

    pub(crate) fn inline_through(mut self, consumer: Box<dyn Consumer>) -> Self {
        self.inline = Some(consumer);
        self
    }
}

// Whether this thread is in a compiled program's dispatched run (`run_program`), which a debug
// build checks no cache invalidation is delivered in.
//
// shared-state-ok: a debug check's one bit. Nothing crosses it between operators; the run sets it
// and the consumers a notification passes read it.
thread_local! {
    // shared-state-ok: the flag itself, for the reason on the macro above. The checker's upward
    // scan stops at `thread_local! {`, so the note above does not reach this line.
    static IN_A_RUN: Cell<bool> = const { Cell::new(false) };
}

/// Execute `run` within a dispatched pipeline's evaluation context.
pub(crate) fn in_a_run<R>(run: impl FnOnce() -> R) -> R {
    struct Leave(bool);
    impl Drop for Leave {
        fn drop(&mut self) {
            IN_A_RUN.with(|in_a_run| in_a_run.set(self.0));
        }
    }
    let _leave = Leave(IN_A_RUN.with(|in_a_run| in_a_run.replace(true)));
    run()
}

/// Whether this thread is inside a compiled program's dispatched run ([`in_a_run`]).
#[cfg(any(test, feature = "test-helpers"))]
pub(crate) fn is_in_a_run() -> bool {
    IN_A_RUN.with(Cell::get)
}

impl Consumer for Entry {
    fn notify(&self, region: &Projection, landing: &mut Landing<'_>) {
        if let Some(pipeline) = self.pipeline.get() {
            if let Some(guard) = pushed_guard(region, &self.input) {
                landing.queue(pipeline, &guard);
            }
            return;
        }
        if landing.is_delivery()
            && let Some(inline) = &self.inline
        {
            inline.notify(region, landing);
        }
    }
}

/// `guard`, a region an entry lands, as rows of `input`, the breaker input its pipeline consumes
/// ([`Dispatcher::rows_named`]): itself where it is a guard of `input`, and every row where it is a
/// region of another tiling, as of another of the breaker's inputs or of an input a chain
/// reshapes.
pub(crate) fn rows_named_in(input: &Tiling, guard: &TileGuard) -> TileGuard {
    match guard.check_from(input) {
        true => guard.clone(),
        false => input.universal_guard(),
    }
}

/// The guard of `input` a push of `region` names at a pipeline's entry, and `None` where it names
/// nothing. It is closed over `input`, so a region under every tag of a tagged union is the
/// universal guard, as a pull of every arm is.
pub(crate) fn pushed_guard(region: &Projection, input: &Tiling) -> Option<TileGuard> {
    match region {
        Projection::Within { .. } => Some(region.guard(input).closed_over(input)),
        Projection::Nothing => None,
        Projection::Everything => Some(input.universal_guard()),
        // Keys past the last position state the enclosing row's end. Keep that statement
        // both on its own and beside the final values of a field in a combined notification.
        Projection::Keys { .. } | Projection::Or(_) => {
            Some(region.guard(input).closed_keeping_row_ends(input))
        }
        // A tagged delta closes only the selected parts of each payload.
        Projection::Arms(parts) => {
            let Tiling::Union(arms) = input else {
                panic!("{region:?} selects arms of {input}")
            };
            Some(TileGuard::Union(arms.map(|tag, ty| {
                pushed_guard(parts.get(tag).unwrap(), ty).unwrap_or_else(|| ty.empty_guard())
            })))
        }
        // Each field is closed over its own tiling, as a push of that field alone would be.
        Projection::Fields { .. } => {
            let Tiling::Record(fields) = input else {
                panic!("{region:?} names the fields of a record, and {input} is none")
            };
            Some(TileGuard::Record(
                fields
                    .iter()
                    .map(|(name, field)| {
                        let part = pushed_guard(&region.field(name), field)
                            .unwrap_or_else(|| field.empty_guard());
                        (name.clone(), part)
                    })
                    .collect(),
            ))
        }
    }
}

/// One breaker subscription shared by the execution plan and its downstream readers.
pub type BreakerHandle = Arc<dyn BreakingProducer>;

/// What the workers did.
#[cfg(test)]
#[derive(Debug, PartialEq)]
pub(crate) enum Event {
    Consume {
        pipeline: PipelineId,
        guard: TileGuard,
    },
    Finish(PipelineId),
}

/// Run every pipeline to its end on the calling thread. A source pipeline, one that reads no
/// pipeline, starts with its breaker's input whole, one source morsel at a time,
/// and is closed. The driver consumes the morsel of the lowest pipeline that has one; when no
/// pipeline has one, it finishes the lowest pipeline that may finish. It stops when every pipeline
/// has finished. Every breaker initializes its per-run state before the first morsel.
///
/// # Panics
///
/// When a pipeline cannot finish though nothing is queued, which an acyclic graph rules out; in a
/// debug build, when a morsel's guard is not a guard of the tiling its breaker's input answers,
/// when a pipeline consumes a region it consumed before, or when a breaker's morsels do not
/// partition its final guard; and at any of the invariants [`finish_pipeline`] asserts.
pub fn run(dispatcher: &Dispatcher, breakers: &[BreakerHandle]) {
    in_a_run(|| {
        assert_eq!(
            breakers.len(),
            dispatcher.infos.len(),
            "one breaker per pipeline"
        );
        for (id, (info, breaker)) in dispatcher.infos.iter().zip(breakers).enumerate() {
            let Some(producer) = breaker.as_producer() else {
                continue;
            };
            let outputs = producer.additional_outputs();
            if outputs.is_empty() || info.readers.is_empty() {
                continue;
            }
            let mut ports = AdditionalOutputs::new(outputs);
            for &reader in &info.readers {
                let primary = producer.base().downstream.as_ref().is_some_and(|consumer| {
                    !plan::routes_to(consumer, &plan::pushes_of(producer.tiling()), reader)
                        .is_empty()
                });
                if !primary {
                    ports.plan_reader(reader);
                }
            }
            assert!(
                dispatcher.states[id]
                    .additional
                    .set(Box::new(ports))
                    .is_ok(),
                "a manual plan installs its outputs before the first claim"
            );
        }
        drive(dispatcher, &mut handles(breakers));
    });
}

/// Execute a component operation as one dispatched unit command.
#[cfg(any(test, feature = "test-helpers"))]
pub(crate) fn in_pipeline_for_test<R>(work: impl FnOnce() -> R) -> R {
    if is_in_a_run() {
        return work();
    }
    struct Command<F, R> {
        work: std::cell::RefCell<Option<F>>,
        result: std::cell::RefCell<Option<R>>,
    }
    impl<F: FnOnce() -> R, R> Breaker for Command<F, R> {
        fn as_producer(&self) -> Option<&dyn BreakingProducer> {
            None
        }
        fn consume_impl(&self, _: InputId, _: TileGuard) {
            *self.result.borrow_mut() = Some(self.work.borrow_mut().take().expect("one command")());
        }
        fn input_tiling(&self, _: InputId) -> Tiling {
            Tiling::cells(Extent::Base(crate::interpreter::BaseType::Unit))
        }
        fn input_released(&self, _: InputId) -> TileGuard {
            TileGuard::Scalar(if self.work.borrow().is_none() {
                Predicate::True
            } else {
                Predicate::False
            })
        }
    }
    let mut command = Command {
        work: std::cell::RefCell::new(Some(work)),
        result: std::cell::RefCell::new(None),
    };
    let dispatcher = Dispatcher::new(vec![vec![]], usize::MAX);
    in_a_run(|| {
        drive(&dispatcher, &mut |_, call| {
            call(&mut command, InputId::ONLY)
        })
    });
    command
        .result
        .into_inner()
        .expect("the dispatcher consumes the command")
}

/// Evaluate a component query inside one dispatched unit command, for protocol fixtures.
#[cfg(any(test, feature = "test-helpers"))]
pub fn read_for_test<P: crate::interpreter::tile_operators::TileProducer + ?Sized>(
    producer: &P,
    guard: TileGuard,
) -> crate::interpreter::Tile {
    in_pipeline_for_test(|| producer.get(guard))
}

#[cfg(test)]
pub(crate) fn notify_for_test<C: Consumer + ?Sized>(consumer: &C, region: &Projection) {
    let dispatcher = Dispatcher::new(vec![vec![]], usize::MAX);
    let mut landing = Landing::subscription(&dispatcher);
    consumer.notify(region, &mut landing);
}

/// Each pipeline's breaker, reached for one call at a time: through a handle ([`handles`]), or by
/// walking a compiled program's producer chains (`run_program`).
type Reach<'r> = dyn FnMut(PipelineId, &mut Call<'_>) + 'r;

/// One call on a pipeline's breaker, which a [`Reach`] makes, with the input of the breaker the
/// pipeline consumes.
type Call<'c> = dyn FnMut(&dyn Breaker, InputId) + 'c;

/// The breakers `breakers` holds, by pipeline, each borrowed for one call.
fn handles(breakers: &[BreakerHandle]) -> impl FnMut(PipelineId, &mut Call<'_>) {
    move |pipeline, call| {
        let breaker = &*breakers[pipeline.0];
        debug_assert!(
            breaker.as_producer().is_some(),
            "{} answers itself as a producer, so its pushes reach its readers",
            breaker.name()
        );
        call(breaker, InputId::ONLY)
    }
}

/// [`run`] over the breakers `reach` reaches.
fn drive(dispatcher: &Dispatcher, reach: &mut Reach<'_>) {
    start_with(dispatcher, reach);
    loop {
        match dispatcher.try_claim(None) {
            Next::Morsel(morsel) => consume_with(dispatcher, reach, morsel),
            Next::Finish { pipeline } => finish_with(dispatcher, reach, pipeline),
            Next::Wait(_) => {
                panic!("an acyclic graph with nothing queued has a pipeline that may finish")
            }
            Next::Done => return,
            Next::Failed => panic!("a run on one thread fails only by panicking on it"),
        }
    }
}

/// Queue each source pipeline's input whole, one source morsel at a time, and
/// close it. [`run`] starts here.
fn start_with(dispatcher: &Dispatcher, reach: &mut Reach<'_>) {
    for (pipeline, info) in dispatcher.infos.iter().enumerate() {
        if info.reads.is_empty() {
            let mut input = None;
            reach(PipelineId(pipeline), &mut |breaker, at| {
                input = Some(breaker.input_tiling(at));
            });
            let input = input.expect("a reach calls the breaker it reaches");
            // This driver preloads its inputs before it can claim a morsel to return credit.
            let whole = input.universal_guard();
            let pieces = crate::interpreter::tile_operators::morsels::range_morsels(
                &input,
                &whole,
                dispatcher.morsel_rows,
            );
            debug_assert_eq!(partition_gap(&whole, &pieces), None);
            for piece in pieces {
                dispatcher.queue_for(PipelineId(pipeline), &piece);
            }
            dispatcher.close(PipelineId(pipeline));
        }
    }
}

/// Hand `morsel` to its pipeline's breaker. If the breaker publishes while consuming,
/// land its pushes before acknowledging the morsel. The acknowledgement may let the
/// pipeline finish.
///
/// # Panics
///
/// As [`Dispatcher::acknowledge`] says of a morsel; in a debug build, as [`run`] says of a
/// morsel.
#[cfg(test)]
pub(crate) fn consume(dispatcher: &Dispatcher, breakers: &[BreakerHandle], morsel: Morsel) {
    consume_with(dispatcher, &mut handles(breakers), morsel);
}

fn consume_with(dispatcher: &Dispatcher, reach: &mut Reach<'_>, morsel: Morsel) {
    let mut pushes = dispatcher.pushes(morsel.pipeline);
    reach(morsel.pipeline, &mut |breaker, input| {
        morsel.consume(breaker, input, &mut pushes);
    });
    pushes.acknowledge(morsel);
}

/// Finish `pipeline`, after checking what a finish rests on.
///
/// # Panics
///
/// When the pipeline has begun to finish already, its queue is not closed or not empty, a morsel
/// claimed for it is in flight, or a pipeline it reads has not finished. In a debug build, also
/// when its breaker's input has not released every guard the pipeline acknowledged
/// ([`Breaker::input_released`]), and where the guard algebra has no exact difference of the
/// acknowledged guards and the guard the input released ([`guard_minus`]).
pub fn finish_pipeline(dispatcher: &Dispatcher, breakers: &[BreakerHandle], pipeline: PipelineId) {
    dispatcher.begin_finish(pipeline);
    finish_with(dispatcher, &mut handles(breakers), pipeline);
}

/// Finish `pipeline`, which has begun: in a debug build check that its breaker's input has
/// released every guard the pipeline acknowledged ([`Breaker::input_released`]), push what it
/// completed and no consume pushed, through the breaker's [`finish`][Breaker::finish], then mark
/// it finished.
///
/// [Breaker::finish]: crate::interpreter::tile_operators::Breaker::finish
fn finish_with(dispatcher: &Dispatcher, reach: &mut Reach<'_>, pipeline: PipelineId) {
    let p = pipeline.0;
    #[cfg(debug_assertions)]
    let consumed = dispatcher.states[p]
        .queue
        .state
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .consumed
        .clone();
    // As in `consume_with`, the pushes land once the reach has returned.
    let mut finished = None;
    reach(pipeline, &mut |breaker, input| {
        #[cfg(debug_assertions)]
        {
            let released = breaker.input_released(input);
            let left = consumed
                .as_ref()
                .and_then(|consumed| unreleased(consumed, &released, &breaker.input_tiling(input)));
            dispatcher.ensure(left.is_none(), || {
                format!(
                    "pipeline {p} finishes after its input has released every guard the \
                     pipeline acknowledged: {left:?} is not released by {}",
                    breaker
                        .as_producer()
                        .map_or_else(|| "sink".to_owned(), |p| p.name())
                )
            });
        }
        let mut pushes = dispatcher.pushes(pipeline);
        breaker.finish(input, &mut pushes);
        dispatcher.ensure(!pushes.unspelled, || {
            format!(
                "pipeline {p} finishes having pushed all it completed: a region no projection \
                 spells would reach no reader"
            )
        });
        finished = Some(pushes);
    });
    dispatcher.finish(finished.expect("a reach calls the breaker it reaches"));
}

#[cfg(test)]
mod tests {
    #[test]
    #[should_panic(
        expected = "pipeline 0 takes morsels before the last pipeline it reads finishes"
    )]
    fn an_open_feed_does_not_allow_appending_to_an_ordinary_closed_queue() {
        let dispatcher = Dispatcher::new(vec![vec![]], 1);
        dispatcher.states[0].queue.close();
        dispatcher.queue_for(PipelineId(0), &TileGuard::Scalar(Predicate::True));
    }

    #[test]
    fn a_retired_queue_ignores_later_deliveries_and_drains_its_morsels() {
        let dispatcher = Dispatcher::new(vec![vec![], vec![0]], 1);
        let source = PipelineId(0);
        let reader = PipelineId(1);
        let guard = TileGuard::Scalar(Predicate::True);
        dispatcher.queue_for(reader, &guard);
        dispatcher.states[reader.0].queue.retire();

        Landing::push(&dispatcher, source).queue(reader, &guard);
        dispatcher.queue_for(reader, &guard);

        let Next::Morsel(morsel) = dispatcher.try_claim(None) else {
            panic!("the retired queue still has its reserved morsel");
        };
        assert_eq!(morsel.pipeline, reader);
        assert!(!dispatcher.ready_to_finish(reader.0));
        dispatcher.acknowledge(morsel);
        assert!(dispatcher.ready_to_finish(reader.0));
    }

    #[test]
    fn a_row_end_lands_alongside_the_last_field_delivery() {
        use crate::interpreter::CurryLevel;

        let int = Tiling::cells(Extent::Base(BaseType::Int));
        let input = Tiling::data_function(
            Extent::Base(BaseType::Unit),
            Tiling::data_function(
                Extent::uint_range(2),
                Tiling::Record([("x".into(), int.clone()), ("y".into(), int)].into()),
            ),
        );
        let level = CurryLevel::new(1);
        let rows = Predicate::at_or_below(Value::UInt(1));
        let end = Projection::keys_at(level, Predicate::True.minus(&rows));
        let field = Projection::within(
            level,
            rows,
            Projection::fields(
                [("x".into(), Projection::Everything)].into(),
                Projection::Nothing,
            ),
        );
        let both = end.union(&field);
        assert_eq!(
            pushed_guard(&both, &input).unwrap(),
            end.guard(&input).union(&field.guard(&input))
        );
    }

    #[test]
    fn an_absent_nested_tag_drops_when_a_field_update_lands() {
        use crate::ccl::{FieldKey, TagMap};
        use crate::interpreter::CurryLevel;
        let present = FieldKey::Name("present".into());
        let absent = FieldKey::Name("absent".into());
        let int = Tiling::cells(Extent::Base(BaseType::Int));
        let input = Tiling::data_function(
            Extent::Base(BaseType::Unit),
            Tiling::data_function(
                Extent::Union(TagMap::from_arms(vec![(
                    present.clone(),
                    Extent::Base(BaseType::Unit),
                )])),
                Tiling::Record([("x".into(), int.clone()), ("y".into(), int)].into()),
            ),
        );
        let tag = |name| Predicate::tagged(TagMap::from_arms(vec![(name, Predicate::True)]), false);
        let level = CurryLevel::new(1);
        let field = Projection::within(
            level,
            tag(present),
            Projection::fields(
                [("x".into(), Projection::Everything)].into(),
                Projection::Nothing,
            ),
        );
        let missing = Projection::keys_at(level, tag(absent));
        let landed = pushed_guard(&missing.union(&field), &input).unwrap();
        assert!(landed.check_from(&input));
        assert_eq!(landed, field.guard(&input));
    }

    #[test]
    fn a_read_counts_as_finished_for_intake_only_after_its_last_push_lands() {
        use crate::interpreter::tile_operators::test_helpers::keys_between;
        struct LastPush {
            reader: PipelineId,
        }
        impl Consumer for LastPush {
            fn notify(&self, _: &Projection, landing: &mut Landing<'_>) {
                let Target::Queue { dispatcher } = &landing.target else {
                    unreachable!()
                };
                assert!(
                    !dispatcher.quiescent(dispatcher.infos[self.reader.0].reads.iter().copied())
                );
                assert!(
                    dispatcher.claim_morsel(PipelineId(3)).is_none(),
                    "the follower must wait for this publication"
                );
                assert!(!dispatcher.only_arrivals_remain(self.reader));
                landing.queue(self.reader, &keys_between(0, 0));
            }
        }

        let mut dispatcher = Dispatcher::new(vec![vec![], vec![], vec![0, 1], vec![1]], 1);
        let reader = PipelineId(2);
        dispatcher.take_arrivals(reader);
        let follower = PipelineId(3);
        dispatcher.follow(follower, PipelineId(1));
        dispatcher.queue_for(follower, &keys_between(1, 1));
        for p in [PipelineId(0), PipelineId(1)] {
            dispatcher.close(p);
            dispatcher.begin_finish(p);
        }
        dispatcher.finish(dispatcher.pushes(PipelineId(0)));
        let mut pushes = dispatcher.pushes(PipelineId(1));
        pushes.push(&keys_between(0, 0), |guard, _| vec![guard.clone()]);
        pushes.to = Some(Arc::new(LastPush { reader }));
        dispatcher.finish(pushes);
        assert!(dispatcher.only_arrivals_remain(reader));
        dispatcher.close(reader);
        let morsel = dispatcher
            .claim_morsel(follower)
            .expect("the last push is claimable");
        assert_eq!(morsel.guard, keys_between(1, 1));
        dispatcher.acknowledge(morsel);
        let last = dispatcher
            .claim_morsel(reader)
            .expect("the final publication landed");
        assert_eq!(last.guard, keys_between(0, 0));
        assert!(!dispatcher.ready_to_finish(reader.0));
        dispatcher.acknowledge(last);
        assert!(dispatcher.ready_to_finish(reader.0));
    }

    /// A chain of diamonds: each layer's two pipelines read the one below, and the pipeline
    /// above reads both. A path of reads to the bottom doubles at each layer, and a quiescence
    /// check of the top reads each pipeline once.
    #[test]
    fn a_quiescence_check_reads_each_pipeline_once() {
        const LAYERS: usize = 16;
        let mut reads = vec![vec![]];
        for _ in 0..LAYERS {
            let below = reads.len() - 1;
            reads.push(vec![below]);
            reads.push(vec![below]);
            reads.push(vec![below + 1, below + 2]);
        }
        let top = reads.len() - 1;
        let pipelines = reads.len();
        let dispatcher = Dispatcher::new(reads, 1).unrecorded();
        assert!(dispatcher.quiescent([top]), "nothing is queued");
        assert_eq!(
            dispatcher.quiescence_reads.load(Ordering::Relaxed),
            pipelines
        );
    }

    #[test]
    fn a_feedback_delivery_during_a_quiescence_check_requires_another_check() {
        let dispatcher = Dispatcher::new(vec![vec![1], vec![0]], 1);
        let roots = [0].into_iter().chain(std::iter::once_with(|| {
            dispatcher.queue_for(PipelineId(0), &TileGuard::Scalar(Predicate::True));
            1
        }));
        assert!(!dispatcher.quiescent(roots));
    }

    use super::*;
    use crate::interpreter::BaseType;

    /// A morsel whose region meets one in flight waits for that morsel's acknowledgement, and the
    /// morsels behind it wait with it; a morsel disjoint from every one in flight claims at once.
    #[test]
    fn a_morsel_waits_for_an_overlapping_one_in_flight() {
        use crate::interpreter::tile_operators::test_helpers::keys_between;
        let dispatcher = Dispatcher::new(vec![vec![]], 1 << 20).unrecorded();
        let source = PipelineId(0);
        dispatcher.admit(source, &keys_between(0, 9));
        let first = dispatcher
            .claim_morsel(source)
            .expect("the first morsel claims");
        dispatcher.admit(source, &keys_between(20, 29));
        let disjoint = dispatcher
            .claim_morsel(source)
            .expect("a morsel disjoint from the one in flight claims");
        assert_eq!(disjoint.guard, keys_between(20, 29));
        dispatcher.admit(source, &keys_between(5, 14));
        dispatcher.admit(source, &keys_between(40, 49));
        assert!(
            dispatcher.claim_morsel(source).is_none(),
            "a morsel meeting one in flight waits, and the morsel behind it waits with it"
        );
        dispatcher.acknowledge(first);
        let overlapping = dispatcher
            .claim_morsel(source)
            .expect("the acknowledgement frees the overlapping morsel");
        assert_eq!(overlapping.guard, keys_between(5, 14));
        for morsel in [disjoint, overlapping] {
            dispatcher.acknowledge(morsel);
        }
    }

    #[test]
    fn disjoint_fields_can_be_claimed_on_the_same_row() {
        let scalar = Tiling::cells(Extent::Base(BaseType::Int));
        let tiling = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::Record([("a".into(), scalar.clone()), ("b".into(), scalar)].into()),
        );
        let field = |key, name| {
            Projection::within(
                crate::interpreter::CurryLevel::OUTERMOST,
                Predicate::point(Value::UInt(key)),
                Projection::of_field(name, Projection::Everything),
            )
            .guard(&tiling)
        };
        let first = field(0, "a");
        let other = field(1, "b");
        let same = field(0, "b");
        assert!(first.intersect(&same).is_empty());
        let queue = Queue::new();
        let guards = [first, other, same];
        for guard in &guards {
            queue.append(guard);
        }
        for guard in guards {
            let (morsel, ()) = queue
                .claim_morsel(0, false, || Some(()))
                .expect("disjoint field");
            assert_eq!(morsel.guard, guard);
        }
    }

    /// The acknowledgement that frees a morsel waiting on an overlapping one wakes a claimant
    /// asleep on the pipeline, with no other change to the dispatcher. The claimant is asleep in
    /// [`Dispatcher::wait`] before the acknowledgement, and must return within a bounded wait.
    #[test]
    fn acknowledging_an_overlap_wakes_a_sleeping_claimant() {
        use crate::interpreter::tile_operators::test_helpers::keys_between;
        use std::time::{Duration, Instant};
        let dispatcher = Dispatcher::new(vec![vec![]], 1 << 20).unrecorded();
        let source = PipelineId(0);
        dispatcher.admit(source, &keys_between(0, 9));
        let first = dispatcher
            .claim_morsel(source)
            .expect("the first morsel claims");
        dispatcher.admit(source, &keys_between(5, 14));
        let (claimed, woke) = std::sync::mpsc::channel();
        thread::scope(|scope| {
            scope.spawn(|| {
                let next = dispatcher.claim(None);
                claimed.send(next).expect("the test waits for the claim");
            });
            // The claimant finds only the overlapping morsel and sleeps.
            let deadline = Instant::now() + Duration::from_secs(10);
            while dispatcher.signal.sleepers.load(Ordering::SeqCst) == 0 {
                assert!(Instant::now() < deadline, "the claimant never slept");
                thread::sleep(Duration::from_millis(1));
            }
            dispatcher.acknowledge(first);
            let next = woke.recv_timeout(Duration::from_secs(5));
            if next.is_err() {
                // Release the claimant so the scope can end, then report the missed wake.
                dispatcher.fail();
            }
            let Ok(Next::Morsel(morsel)) = next else {
                panic!("the acknowledgement left the claimant asleep: {next:?}")
            };
            assert_eq!(morsel.guard, keys_between(5, 14));
            dispatcher.acknowledge(morsel);
        });
    }

    #[test]
    fn a_failure_takes_precedence_in_both_shutdown_orders() {
        for fail_first in [false, true] {
            let dispatcher = Dispatcher::new(vec![vec![]], 1);
            if fail_first {
                dispatcher.fail();
                dispatcher.stop_claims();
            } else {
                dispatcher.stop_claims();
                assert!(matches!(dispatcher.try_claim(None), Next::Done));
                dispatcher.fail();
            }
            assert!(dispatcher.has_failed());
            assert!(matches!(dispatcher.try_claim(None), Next::Failed));
        }
    }

    #[test]
    fn concurrent_publishers_share_one_credit() {
        use crate::interpreter::tile_operators::test_helpers::keys_between;
        let mut dispatcher = Dispatcher::new(vec![vec![]], 1).unrecorded();
        let source = PipelineId(0);
        dispatcher.limit(source, 1);
        let start = std::sync::Barrier::new(2);
        let publish = |key| {
            start.wait();
            dispatcher.try_admit(source, &keys_between(key, key))
        };
        thread::scope(|scope| {
            let other = scope.spawn(|| publish(0));
            let results = (publish(1), other.join().unwrap());
            assert!(matches!(
                results,
                (Admission::Queued, Admission::Full) | (Admission::Full, Admission::Queued)
            ));
        });
        assert_eq!(dispatcher.outstanding(source), 1);
    }

    /// An admission attempt after the run's claims stop queues nothing: no claim will take it.
    #[test]
    fn admission_after_claims_stop_queues_nothing() {
        use crate::interpreter::tile_operators::test_helpers::keys_between;
        let mut dispatcher = Dispatcher::new(vec![vec![]], 1).unrecorded();
        let source = PipelineId(0);
        dispatcher.limit(source, 1);
        dispatcher.stop_claims();
        for keys in [keys_between(0, 0), keys_between(1, 1)] {
            assert!(matches!(
                dispatcher.try_admit(source, &keys),
                Admission::Stopped
            ));
        }
        assert_eq!(
            dispatcher.outstanding(source),
            0,
            "a stopped run queues nothing"
        );
    }

    /// A publisher waiting for credit on a limited source returns once the run's claims stop,
    /// since no claim will acknowledge a morsel to give it credit. It is asleep in
    /// [`Dispatcher::wait`] before the stop, and must return within a bounded wait.
    #[test]
    fn a_publisher_waiting_for_credit_returns_when_claims_stop() {
        use crate::interpreter::tile_operators::test_helpers::keys_between;
        use std::time::{Duration, Instant};
        let mut dispatcher = Dispatcher::new(vec![vec![]], 1).unrecorded();
        let source = PipelineId(0);
        dispatcher.limit(source, 1);
        let _ = dispatcher.admit(source, &keys_between(0, 0));
        let (returned, done) = std::sync::mpsc::channel();
        thread::scope(|scope| {
            scope.spawn(|| {
                let admitted = dispatcher.admit(source, &keys_between(1, 1));
                returned
                    .send(matches!(admitted, Admission::Stopped))
                    .expect("the test waits for the publisher");
            });
            // The publisher finds no credit and sleeps.
            let deadline = Instant::now() + Duration::from_secs(10);
            while dispatcher.signal.sleepers.load(Ordering::SeqCst) == 0 {
                assert!(Instant::now() < deadline, "the publisher never slept");
                thread::sleep(Duration::from_millis(1));
            }
            dispatcher.stop_claims();
            let outcome = done.recv_timeout(Duration::from_secs(5));
            if outcome.is_err() {
                // Release the publisher so the scope can end, then report that it stayed blocked.
                dispatcher.fail();
            }
            assert_eq!(
                outcome.ok(),
                Some(true),
                "the publisher returns stopped once the claims stop"
            );
        });
        assert_eq!(
            dispatcher.outstanding(source),
            1,
            "the stop admitted nothing more"
        );
    }

    #[test]
    fn concurrent_ordered_claims_reserve_one_morsel() {
        use crate::interpreter::tile_operators::test_helpers::keys_between;
        use std::sync::Barrier;
        let mut dispatcher = Dispatcher::new(vec![vec![]], 1).unrecorded();
        let source = PipelineId(0);
        dispatcher.order(source);
        dispatcher.admit(source, &keys_between(0, 0));
        dispatcher.admit(source, &keys_between(1, 1));
        let start = Barrier::new(8);
        let morsels = thread::scope(|scope| {
            let claims: Vec<_> = (0..8)
                .map(|_| {
                    scope.spawn(|| {
                        start.wait();
                        dispatcher.claim_morsel(source)
                    })
                })
                .collect();
            claims
                .into_iter()
                .filter_map(|claim| claim.join().unwrap())
                .collect::<Vec<_>>()
        });
        assert_eq!(morsels.len(), 1);
        for morsel in morsels {
            dispatcher.acknowledge(morsel);
        }
        let next = dispatcher
            .claim_morsel(source)
            .expect("acknowledgement unlocks the next claim");
        assert_eq!(next.guard, keys_between(1, 1));
        dispatcher.acknowledge(next);
        assert!(dispatcher.claim_morsel(source).is_none());
    }

    /// A morsel claimed and not acknowledged, and a finish claimed and not completed, are each in
    /// flight; nothing is once each completes.
    #[test]
    #[cfg(debug_assertions)]
    fn a_claim_is_in_flight_until_it_completes() {
        use crate::interpreter::tile_operators::test_helpers::keys_between;

        let dispatcher = Dispatcher::new(vec![vec![]], usize::MAX).unrecorded();
        let source = PipelineId(0);
        dispatcher.admit(source, &keys_between(0, 0));
        let morsel = dispatcher
            .claim_morsel(source)
            .expect("the delivered morsel");
        assert_eq!(dispatcher.in_flight(), [(0, "a claimed morsel")]);
        dispatcher.acknowledge(morsel);
        assert_eq!(dispatcher.in_flight(), []);
        dispatcher.close(source);
        let Next::Finish { pipeline, .. } = dispatcher.try_claim(None) else {
            panic!("the drained source finishes")
        };
        assert_eq!(dispatcher.in_flight(), [(0, "its claimed finish")]);
        dispatcher.finish(dispatcher.pushes(pipeline));
        assert_eq!(dispatcher.in_flight(), []);
    }

    #[rstest::rstest]
    fn a_finish_snapshot_cannot_miss_an_arrival_before_close(#[values(false, true)] manual: bool) {
        use crate::interpreter::tile_operators::test_helpers::keys_between;
        use std::sync::{Arc, Barrier};

        let dispatcher = Dispatcher::new(vec![vec![]], 1).unrecorded();
        let snapshot = Arc::new(Barrier::new(2));
        let resume = Arc::new(Barrier::new(2));
        let (seen, go) = (snapshot.clone(), resume.clone());
        *dispatcher.transition_hooks[1]
            .get_or_init(|| Mutex::new(None))
            .lock()
            .unwrap() = Some(Box::new(move || {
            seen.wait();
            go.wait();
        }));
        thread::scope(|scope| {
            let worker = scope.spawn(|| {
                if manual {
                    assert!(
                        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                            dispatcher.begin_finish(PipelineId(0));
                        }))
                        .is_err()
                    );
                } else {
                    assert!(matches!(dispatcher.try_claim(None), Next::Wait(_)));
                }
            });
            snapshot.wait();
            dispatcher.admit(PipelineId(0), &keys_between(0, 0));
            dispatcher.close(PipelineId(0));
            resume.wait();
            worker.join().unwrap();
        });
        assert!(dispatcher.states[0].phase.load() == Phase::Running);
        assert_eq!(dispatcher.states[0].queue.reserved(), 1);
        assert_eq!(dispatcher.states[0].acknowledged.load(Ordering::Acquire), 0);
        if !manual {
            let Next::Morsel(morsel) = dispatcher.try_claim(None) else {
                panic!("the arrival remains claimable")
            };
            dispatcher.acknowledge(morsel);
            assert!(matches!(dispatcher.try_claim(None), Next::Finish { .. }));
            dispatcher.finish(dispatcher.pushes(PipelineId(0)));
            assert!(matches!(dispatcher.try_claim(None), Next::Done));
        }
    }

    /// A range cut over the unreleased part of a million positions covers its last
    /// two positions. A full release leaves no work.
    #[test]
    fn a_source_started_after_its_release_cuts_only_what_is_left() {
        use intervalsets::{Interval, IntervalSet};
        let input = Tiling::data_function(
            Extent::UIntRange(IntervalSet::from(Interval::closed(0, 999_999))),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let released = |through: u64| {
            TileGuard::Function(FunctionGuard::Domain(Predicate::at_or_below(Value::UInt(
                through,
            ))))
        };
        let remaining = |released: &TileGuard| {
            unreleased(&input.universal_guard(), released, &input)
                .map(|guard| {
                    crate::interpreter::tile_operators::morsels::range_morsels(&input, &guard, 1)
                })
                .unwrap_or_default()
        };
        let pieces = remaining(&released(999_997));
        assert_eq!(pieces.len(), 2);
        assert_eq!(
            partition_gap(
                &guard_minus(&input.universal_guard(), &released(999_997)).closed_over(&input),
                &pieces
            ),
            None
        );
        assert!(remaining(&input.universal_guard()).is_empty());
    }
}

#[cfg(test)]
mod in_a_run_tests {
    use super::*;
    use crate::interpreter::tile_operators::Arrivals;

    /// A run that panics leaves the thread outside a run, so a later notification passes.
    #[test]
    fn a_run_that_panics_leaves_the_thread_outside_a_run() {
        let unwound = std::panic::catch_unwind(|| in_a_run(|| panic!("the run fails")));
        assert!(unwound.is_err());
        assert!(!is_in_a_run());
        let _consumer = Arrivals::new().consumer(Box::new(|| {}));
    }
}
