//! Generic sink infrastructure: completion notification and the sink consumer.
//!
//! These types are independent of any particular data source (HTTP, stdin, etc.)
//! and are used by [`crate::ccl::context`] to wire compiled sink operators into
//! dispatcher runs.

use crate::interpreter::tile_operators::SinkOutput;
use crate::interpreter::{FunctionGuard, Projection, TileGuard};
use std::sync::PoisonError;
use std::sync::RwLock;
use std::sync::{
    Arc,
    atomic::{AtomicBool, AtomicUsize, Ordering},
    mpsc::{self, Receiver, Sender},
};

use crate::interpreter::{Consumer, DataSink, Predicate, Tile, tile_operators::TileProducer};
use crate::interpreter::{
    dispatcher::{Landing, PipelineId, pushed_guard},
    tile_operators::Tiling,
};

/// Shared slot for injecting the producer after `subscribe` returns.
///
/// [`SinkConsumer::new`] hands one clone to the consumer and returns the other
/// to the caller so it can be filled once [`crate::interpreter::tile_operators::TileOperator::subscribe`] completes.
pub type ProducerSlot = Arc<RwLock<Option<Box<dyn TileProducer>>>>;

// ---------------------------------------------------------------------------
// Completion notification
// ---------------------------------------------------------------------------

/// Signals one sink's completion to a shared done channel.
///
/// Each named [`SinkConsumer`] holds one `DoneNotifier`. When a terminal tile is
/// received, [`signal`](Self::signal) decrements the shared `remaining` counter;
/// the last sink to complete sends `()` on `tx`, firing `SinksHandle::done`.
#[derive(Clone)]
pub struct DoneNotifier {
    /// Number of sinks that have not yet completed.
    remaining: Arc<AtomicUsize>,
    /// Fires `SinksHandle::done` when the last sink completes.
    tx: Sender<()>,
}

impl DoneNotifier {
    /// Record this sink's completion.  Sends on the shared channel iff this was the last one.
    /// The caller signals once.
    pub fn signal(&self) {
        if self.remaining.fetch_sub(1, Ordering::AcqRel) == 1 {
            let _ = self.tx.send(());
        }
    }

    /// Create `n` notifiers all wired to the same completion channel.
    pub fn create(n: usize) -> (Vec<Self>, Receiver<()>) {
        let (tx, rx) = mpsc::channel();
        let remaining = Arc::new(AtomicUsize::new(n));
        let notifiers = (0..n)
            .map(|_| Self {
                remaining: remaining.clone(),
                tx: tx.clone(),
            })
            .collect();
        (notifiers, rx)
    }
}

// ---------------------------------------------------------------------------
// Sink consumer
// ---------------------------------------------------------------------------

pub(crate) enum Completion {
    /// Main reconciles its answer when its pipeline finishes.
    AtFinish,
    /// Named outputs reconcile together and notify the caller after all pipelines finish.
    Notify(DoneNotifier),
}

/// The dispatcher consumer of a program's sink output.
/// A region delivery queues work for its sink pipeline. Durable sinks reconcile
/// during their finish claim and signal [`DoneNotifier`] after the terminal commit.
/// Ordinary named sinks reconcile after all pipelines finish.
/// The producer slot is filled after subscription returns.
///
/// The operator the consumer subscribes to holds it weakly
/// ([`crate::ccl::context::compile_program`]), so the program's output is its only strong owner.
/// Dropping the output therefore ends the consumer's dispatch and frees the producer chain behind
/// it. A [`DataSink`] outlives any one version of a program, and the consumer that feeds it does
/// not.
///
/// Every method takes `&self`: the compiled output shares the consumer with the runs that place
/// it (`CompiledOutput::sink_consumer`), and a notification takes no lock on it.
pub struct SinkConsumer {
    // shared-state-ok: one immutable storage binding for this subscription.
    checkpoint: std::sync::OnceLock<super::durability::session::Root>,
    /// The compiled responses producer, filled in after subscribe returns.
    pub(crate) producer: ProducerSlot,
    /// The sink that receives completed morsels and the final terminal tile.
    pub(crate) sink: SinkOutput,
    completion: Completion,
    // shared-state-ok: the subscription reserves each delivery before calling the sink.
    pub(crate) callbacks_done: std::sync::Condvar,
    pub(crate) delivery: std::sync::Mutex<super::tile_operators::OutputState>,
    /// Whether [`complete`](Self::try_complete) has run, which signals `done` at most once.
    completed: AtomicBool,
    /// The sink's pipeline in a dispatched run, and the tiling of the producer it pulls,
    /// which a push names regions of ([`place`](Self::place)).
    // shared-state-ok: the planner writes the placement before a run and `notify` reads it; what
    // crosses it is a pipeline's index and a tiling, never a tile.
    placed: RwLock<Option<(PipelineId, Tiling)>>,
}

impl SinkConsumer {
    pub(crate) fn with_output(
        producer: ProducerSlot,
        sink: SinkOutput,
        completion: Completion,
    ) -> Self {
        Self {
            producer,
            sink,
            checkpoint: Default::default(),
            completion,
            callbacks_done: Default::default(),
            delivery: Default::default(),
            completed: AtomicBool::new(false),
            placed: RwLock::new(None),
        }
    }

    #[cfg(test)]
    pub(crate) fn over(producer: ProducerSlot, sink: impl Into<SinkOutput>) -> Self {
        let done = DoneNotifier::create(1).0.pop().unwrap();
        Self::with_output(producer, sink.into(), Completion::Notify(done))
    }

    /// Pair `sink` and `done` with an empty producer slot for the caller to fill after subscription.
    pub fn new(sink: Arc<dyn DataSink>, done: DoneNotifier) -> (Self, ProducerSlot) {
        let producer = Arc::new(RwLock::new(None));
        let subscription = Self::with_output(
            producer.clone(),
            SinkOutput::new(sink),
            Completion::Notify(done),
        );
        (subscription, producer)
    }

    /// A durable finish writes its terminal record before retiring the claim.
    /// Ordinary named outputs reconcile together after all pipelines finish.
    pub(crate) fn finish_pipeline(&self) -> Result<(), super::SinkError> {
        if matches!(self.completion, Completion::AtFinish) || self.checkpoint.get().is_some() {
            self.try_complete()
        } else {
            self.settle_at_pause()
        }
    }

    #[cfg(test)]
    pub(crate) fn complete(&self) {
        self.try_complete().unwrap();
    }

    /// Reconcile terminal output and signal the optional completion notifier.
    pub(crate) fn try_complete(&self) -> Result<(), super::SinkError> {
        if self.completed.swap(true, Ordering::AcqRel) {
            return Ok(());
        }
        // A callback can read or replace the producer slot. No slot borrow
        // crosses user code, and a failed callback cannot acknowledge an input.
        struct Completing<'a>(&'a AtomicBool);
        impl Drop for Completing<'_> {
            fn drop(&mut self) {
                if std::thread::panicking() {
                    self.0.store(false, Ordering::Release);
                }
            }
        }
        let _claim = Completing(&self.completed);
        if let Err(error) = self.settle_at_pause() {
            self.completed.store(false, Ordering::Release);
            return Err(error);
        }
        let (id, tile) = {
            let slot = self.producer.read().unwrap_or_else(PoisonError::into_inner);
            let producer = slot.as_ref().expect("a compiled sink holds its producer");
            (
                producer.subscription_id(),
                terminal_at_finish(&**producer, &self.sink),
            )
        };
        let release = sink_release(self.sink.target.as_ref(), &tile);
        let tile = live_rows(tile);
        if let Completion::Notify(_) = self.completion {
            assert!(
                tile.is_terminal(),
                "a named sink reconciles a terminal tile"
            );
        }
        if let Err(error) = self.finish_answer(id, &tile, release) {
            self.completed.store(false, Ordering::Release);
            return Err(error);
        }
        if self.checkpoint.get().is_none()
            && let Completion::Notify(done) = &self.completion
        {
            done.signal();
        }
        Ok(())
    }

    pub(crate) fn bind_root(&self, root: super::durability::session::Root, terminal: bool) {
        assert!(
            self.checkpoint.set(root).is_ok(),
            "a durable subscription has one checkpoint file"
        );
        if terminal
            && !self.completed.swap(true, Ordering::AcqRel)
            && let Completion::Notify(done) = &self.completion
        {
            done.signal();
        }
    }
    pub(crate) fn closed(&self) -> bool {
        self.completed.load(Ordering::Acquire)
    }
    pub(crate) fn record_delivery(
        &self,
        id: (&'static str, usize),
        terminal: bool,
    ) -> Result<(), super::SinkError> {
        if let Some(checkpoint) = self.checkpoint.get() {
            let slot = self.producer.read().unwrap();
            if slot.as_ref().is_none_or(|p| p.subscription_id() != id) {
                return Err(super::SinkError(
                    "a durable sink lost its original subscription".into(),
                ));
            }
            checkpoint
                .record(
                    terminal,
                    match &self.completion {
                        Completion::Notify(done) => Some(done),
                        Completion::AtFinish => None,
                    },
                )
                .map_err(|e| super::SinkError(e.to_string()))?;
        }
        Ok(())
    }
    pub(crate) fn release_delivery(&self, id: (&'static str, usize), guard: TileGuard) {
        let slot = self.producer.read().unwrap_or_else(PoisonError::into_inner);
        if let Some(producer) = slot.as_ref()
            && producer.subscription_id() == id
        {
            producer.release(guard);
        }
    }

    /// The slot holding the producer this consumer pulls, which a dispatched run walks.
    pub(crate) fn producer_slot(&self) -> &ProducerSlot {
        &self.producer
    }

    /// The sink this consumer hands its producer's answers to.
    pub(crate) fn sink(&self) -> SinkOutput {
        self.sink.clone()
    }

    /// Take the sink out of the pipeline it was placed in: a push that reaches it queues nothing.
    pub(crate) fn unplace(&self) {
        *self.placed.write().unwrap_or_else(PoisonError::into_inner) = None;
    }

    /// Place the sink in `pipeline` of a dispatched run, whose breaker pulls a producer of
    /// `input`: a push that reaches the sink queues for that pipeline what it names of `input`.
    pub(crate) fn place(&self, pipeline: PipelineId, input: Tiling) {
        *self.placed.write().unwrap_or_else(PoisonError::into_inner) = Some((pipeline, input));
    }
}

pub(super) fn sink_release(sink: &dyn DataSink, tile: &Tile) -> TileGuard {
    if sink.consumes_whole_rows() {
        TileGuard::Function(FunctionGuard::Domain(tile.complete_keys()))
    } else {
        tile.to_guard()
    }
}

impl Consumer for SinkConsumer {
    /// Cache invalidation executes no sink; output delivery is scheduled by `notify`.
    fn notify(&self, region: &Projection, landing: &mut Landing<'_>) {
        let queued = match &*self.placed.read().unwrap_or_else(PoisonError::into_inner) {
            Some((pipeline, input)) => pushed_guard(region, input).map(|guard| {
                let guard = if self.sink.target.consumes_whole_rows() {
                    TileGuard::Function(FunctionGuard::Domain(guard.touched_keys()))
                } else {
                    guard
                };
                (*pipeline, guard)
            }),
            None => None,
        };
        if let Some((pipeline, guard)) = queued {
            landing.queue(pipeline, &guard);
        }
    }
}

/// `tile` without the rows it marks deleted ([`Tile::compact`]), which is what a sink is
/// handed.
///
/// Removing the marked rows leaves whether the tile is terminal unchanged, which a debug build
/// checks. `Tile::is_terminal` counts held keys toward closing a collection over a finite key
/// type, and `MainOutput` reads it from the tile it is handed. A filter and `Restrict` state
/// each key they reject complete (`Tile::reject_keys`), and a tagged union carries each arm's
/// statement under the arm's tag, so a removed key stays stated.
///
/// A filter and `Restrict` mark the keys they reject, and a union carries its arms' marks. Every
/// sink reads each row it is handed. `Collected`, which `Run.main` reads, and the CLI's
/// `PrintedMain` would therefore print a marked row. `TestSink` and the HTTP sink check in a
/// debug build, as each tile is handed to them, that it marks no row. The release guard is computed before compaction
/// so it includes keys known absent.
pub(crate) fn live_rows(mut tile: Tile) -> Tile {
    let terminal = cfg!(debug_assertions).then(|| tile.is_terminal());
    tile.compact();
    debug_assert!(
        terminal.is_none_or(|terminal| terminal == tile.is_terminal()),
        "removing the rows a tile marks deleted leaves whether it is terminal unchanged: \
         {tile:?}"
    );
    tile
}

/// The empty tile that closes collection levels after every sink morsel has been consumed.
/// A scalar main already received its value in a morsel, so this tile adds nothing to it.
pub(crate) fn terminal_at_finish(producer: &dyn TileProducer, _output: &SinkOutput) -> Tile {
    let tiling = producer.tiling();
    #[cfg(debug_assertions)]
    {
        let released = producer.obsolete_guard().whole_keys();
        let remaining = Predicate::True.minus(&released);
        if !remaining.is_false() {
            let rest = producer.get(Projection::admitting(remaining).guard(tiling));
            debug_assert!(
                _output.already_delivered(&rest),
                "{} has undelivered collection rows at finish: {rest:?}; released keys: {released:?}",
                producer.name()
            );
        }
    }

    let mut tile = tiling.empty_tile();
    tile.map_level_predicates(&mut |_, _| Predicate::True);
    tile
}
