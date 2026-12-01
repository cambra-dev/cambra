//! A sink as a pipeline breaker, for `crate::interpreter::dispatcher::run_program`.
//! See `src/interpreter/design-dispatcher.md`, "Running a compiled program".

use crate::interpreter::Tile;
#[cfg(test)]
use crate::interpreter::tile_operators::test_helpers::ConsumeInPipeline as _;
use std::collections::VecDeque;
use std::sync::Arc;
use std::sync::PoisonError;

use super::*;
use crate::interpreter::DataSink;
use crate::interpreter::sinks::{ProducerSlot, live_rows};

/// The pipeline breaker of a sink or a `main` output: it consumes a package by pulling the
/// producer at the package's guard, handing the answer to the sink ([`Hands`]), and releasing
/// what the answer states once the answer is durable ([`Durable`]). No pipeline reads it, so it
/// is no producer: it offers nothing and pushes nothing.
///
/// A package's answer states only its own region complete, so it is terminal only where the
/// package is the producer's whole input. The sink is done once it has taken its producer's whole
/// input ([`input_taken`]), however many packages that took.
///
/// [`input_taken`]: Breaker::input_taken
pub(crate) struct SinkBreaker {
    producer: ProducerSlot,
    sink: Arc<dyn DataSink>,
    // shared-state-ok: the sink breaker's own state at the I/O boundary, which each consume changes
    // through `&self`; nothing reads it back into the graph.
    hands: Mutex<Hands>,
    // shared-state-ok: as `hands`. Locked inside `hands` where both are held, so the breaker
    // numbers its hands in the order it calls `process`.
    not_durable: Mutex<NotDurable>,
    /// Claims a batching sink for this breaker alone, in a debug build.
    _sole: SoleBreaker,
}

/// A claim on a batching sink by the one [`SinkBreaker`] that hands to it. The breaker numbers
/// its hands as the sink's [`DataSink::durable_through`] counts them, which holds only while it is
/// the only caller of `process`: a second breaker over the sink would interleave its hands with
/// the first's. A debug build checks it, and panics where a second breaker claims a sink that a
/// live one has claimed. A sink that does not batch is not claimed, since nothing numbers its
/// hands.
struct SoleBreaker {
    /// The sink's address, while the sink batches.
    #[cfg(debug_assertions)]
    sink: Option<usize>,
}

/// The addresses of the batching sinks a live [`SinkBreaker`] has claimed ([`SoleBreaker`]).
#[cfg(debug_assertions)]
// shared-state-ok: a debug check across breakers, which only their construction and drop reach;
// no operator reads it.
static CLAIMED_SINKS: Mutex<std::collections::BTreeSet<usize>> =
    Mutex::new(std::collections::BTreeSet::new());

impl SoleBreaker {
    /// Claim `sink` where it batches.
    ///
    /// # Panics
    ///
    /// In a debug build, where a live breaker has claimed `sink`.
    #[cfg_attr(not(debug_assertions), expect(unused_variables))]
    fn claim(sink: &Arc<dyn DataSink>, batches: bool) -> Self {
        #[cfg(debug_assertions)]
        {
            let sink = batches.then(|| Arc::as_ptr(sink).cast::<()>() as usize);
            if let Some(address) = sink {
                let claimed = CLAIMED_SINKS
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner)
                    .insert(address);
                assert!(
                    claimed,
                    "one sink breaker at a time hands to a batching sink, which numbers its hands \
                     as the sink counts them"
                );
            }
            Self { sink }
        }
        #[cfg(not(debug_assertions))]
        Self {}
    }
}

#[cfg(debug_assertions)]
impl Drop for SoleBreaker {
    fn drop(&mut self) {
        if let Some(address) = self.sink {
            CLAIMED_SINKS
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .remove(&address);
        }
    }
}

/// Where an answer handed to the sink is durable, which is where the [`SinkBreaker`] releases the
/// producer at what the answer states. The sink's record holds the release, so a release before
/// the answer is durable would let a recovered run skip rows the sink never wrote
/// (`docs/durability.md`, "Sinks persist their release").
enum Durable {
    /// When the sink's `process` returns: the sink does not batch
    /// ([`DataSink::durable_through`] answers `None`).
    Handed,
    /// Where the sink's [`DataSink::durable_through`] reaches the hand. The guard is what the
    /// hands it has reached state, less those the breaker has already released. It is `None`
    /// where the count reached no new hand.
    Through(Option<TileGuard>),
    /// At the breaker's finish, which hands the merged answer: the breaker keeps the guard until
    /// then. Until the finish, the producer's holders keep every row of the output while the
    /// merged answer holds a copy.
    AtFinish,
}

/// The hands of a sink that batches its writes ([`DataSink::durable_through`]) that are not yet
/// durable.
struct NotDurable {
    /// Whether the sink batches its writes: its `durable_through` answers `Some`, at every call.
    batches: bool,
    /// The number of the breaker's last hand. A sink outlives the breaker of one run, and its
    /// count of durable tiles goes on across runs, so a breaker numbers its hands on from the
    /// count at its first hand ([`NotDurable::number`]).
    handed: u64,
    /// Whether the breaker has taken the sink's count, which its first hand or its finish does.
    numbered: bool,
    /// The highest count `durable_through` has answered, which never decreases.
    through: u64,
    /// Each hand's number and what its answer states, in hand order, for every hand past the
    /// sink's `durable_through`. A hand at the finish has no entry: the finish releases what its
    /// answer states itself.
    guards: VecDeque<(u64, TileGuard)>,
}

impl NotDurable {
    /// The hands of a breaker over `sink`, numbered from the sink's count at the first hand
    /// ([`number`](Self::number)). Building the breaker does no I/O.
    fn new(sink: &dyn DataSink) -> Self {
        Self {
            batches: sink.durable_through().is_some(),
            handed: 0,
            numbered: false,
            through: 0,
            guards: VecDeque::new(),
        }
    }

    /// Take the sink's count before the breaker's first hand to a sink that batches. Every tile an
    /// earlier breaker handed `sink` is made durable first ([`DataSink::flush`]), so the count of
    /// durable tiles is the count of tiles handed, and the first hand is numbered one past it.
    /// Answers whether it flushed the sink.
    fn number(&mut self, sink: &dyn DataSink) -> bool {
        if !self.batches || self.numbered {
            return false;
        }
        sink.flush();
        let through = sink
            .durable_through()
            .expect("a sink either batches its writes at every call or at none");
        self.handed = through;
        self.through = through;
        self.numbered = true;
        true
    }

    /// Remove the hands numbered `through` or below, and answer the union of what they state.
    fn durable(&mut self, through: u64) -> Option<TileGuard> {
        debug_assert!(
            self.through <= through && through <= self.handed,
            "a sink's count of durable tiles never decreases and never passes the tiles it was \
             handed: {through} after {}, of {}",
            self.through,
            self.handed
        );
        self.through = through;
        let mut durable: Option<TileGuard> = None;
        while let Some((_, taken)) = self.guards.pop_front_if(|(hand, _)| *hand <= through) {
            durable = Some(match durable {
                Some(before) => before.union(&taken),
                None => taken,
            });
        }
        durable
    }

    /// Have `sink` make every hand durable ([`DataSink::flush`]), remove every hand, and answer
    /// the union of what they state.
    fn flush(&mut self, sink: &dyn DataSink) -> Option<TileGuard> {
        if !self.number(sink) {
            sink.flush();
        }
        self.durable(self.handed)
    }

    /// The union of what every hand not yet durable states.
    fn taken(&self) -> Option<TileGuard> {
        self.guards
            .iter()
            .map(|(_, taken)| taken)
            .fold(None, |union, taken| {
                Some(match union {
                    Some(union) => union.union(taken),
                    None => taken.clone(),
                })
            })
    }
}

/// Merge `tile` into `answer`.
fn merge_into(answer: &mut Option<Box<Tile>>, tile: Tile) {
    match answer {
        None => *answer = Some(Box::new(tile)),
        Some(answer) => answer.merge(tile),
    }
}

/// When a [`SinkBreaker`] hands its sink what it pulled.
enum Hands {
    /// Each package's answer, as the package is consumed: a sink output's breaker.
    EachPackage,
    /// A `main` output's breaker, whose driver prints each answer. At its finish it pulls the
    /// producer at the universal guard, which states what the producer states complete.
    Main {
        /// Whether it hands each package's answer as it consumes it, and at its finish the answer
        /// that states it complete where no answer before was terminal
        /// ([`SinkBreaker::hand_each_package`]); otherwise it merges the answers and hands them
        /// once, at its finish.
        each_package: bool,
        /// The answers of the packages consumed, merged: all of them, or, where it hands each
        /// package's answer, in a debug build only, for the check that they add up to a terminal
        /// one.
        answer: Option<Box<Tile>>,
        /// What the answers merged into `answer` state, which the finish releases once the
        /// answer it hands is durable ([`Durable::AtFinish`]). Empty where it hands each
        /// package's answer.
        held: Option<TileGuard>,
        /// Whether an answer handed so far was terminal, in this run or an earlier one over the
        /// same output (`Targets::add_main`). It outlives the run, as the release of the
        /// producer does, so a run after a recovery does not hand the terminal answer again.
        handed_terminal: Arc<std::sync::atomic::AtomicBool>,
        /// Whether `handed_terminal` was set as the run began: an earlier run handed the terminal
        /// answer, so this one hands nothing.
        handed_before: bool,
        /// Whether the output reads a loop's scope, directly or through other pipelines
        /// ([`SinkBreaker::reads_a_loop`]).
        loop_beneath: bool,
    },
}

impl SinkBreaker {
    /// Hand `tile`, which states `taken`, to the sink, or merge it into the `main` output's
    /// answer, without the rows it marks deleted ([`live_rows`]). Answers where the answer is
    /// durable.
    fn deliver(&self, tile: Tile, taken: &TileGuard, tiling: &Tiling) -> Durable {
        let tile = live_rows(tile);
        match &mut *self.hands.lock().unwrap_or_else(PoisonError::into_inner) {
            Hands::EachPackage => {
                Self::hand(&*self.sink, &mut self.not_durable(), &tile, Some(taken))
            }
            Hands::Main {
                each_package,
                answer,
                held,
                handed_terminal,
                ..
            } => {
                if *each_package {
                    let durable =
                        Self::hand(&*self.sink, &mut self.not_durable(), &tile, Some(taken));
                    if tile.is_terminal() {
                        Self::terminal_handed(&*self.sink, handed_terminal);
                    }
                    if cfg!(debug_assertions) {
                        merge_into(answer, tile);
                    }
                    return durable;
                }
                // Two consumes over one region can both pull it before either holds it: the answer
                // adds only what it states beyond the held guard.
                let new = match held.as_ref() {
                    Some(held) => guard_minus(taken, held),
                    None => taken.clone(),
                };
                if new.is_empty() {
                    return Durable::AtFinish;
                }
                let mut tile = tile;
                if new != *taken {
                    let region = Projection::of(&new).unwrap_or_else(|why| {
                        panic!("a sink's held guard leaves a projection of its keys: {why}")
                    });
                    tile.restrict_to(&region, tiling);
                }
                merge_into(answer, tile);
                *held = Some(match held.take() {
                    Some(before) => before.union(&new),
                    None => new,
                });
                Durable::AtFinish
            }
        }
    }

    /// `guard` without what the breaker has taken and not released: the merged answers it holds
    /// until its finish ([`Durable::AtFinish`]), and the hands not yet durable
    /// ([`Durable::Through`]).
    fn unheld(&self, guard: TileGuard) -> TileGuard {
        let guard = match &*self.hands.lock().unwrap_or_else(PoisonError::into_inner) {
            Hands::Main {
                held: Some(held), ..
            } => guard_minus(&guard, held),
            _ => guard,
        };
        match self.not_durable().taken() {
            Some(taken) => guard_minus(&guard, &taken),
            None => guard,
        }
    }

    /// Hand `tile` to `sink`, and answer where it is durable. `taken`, what the tile states, is
    /// the guard to release once it is. A hand at the finish passes none: the finish releases
    /// what its answer states itself.
    ///
    /// Every caller holds the breaker's `hands`, or owns the breaker, so concurrent consumes
    /// number their hands in the order they call `process`, which is the order
    /// [`DataSink::durable_through`] counts.
    fn hand(
        sink: &dyn DataSink,
        not_durable: &mut NotDurable,
        tile: &Tile,
        taken: Option<&TileGuard>,
    ) -> Durable {
        not_durable.number(sink);
        sink.process(tile);
        let durable = sink.durable_through();
        debug_assert_eq!(
            durable.is_some(),
            not_durable.batches,
            "a sink either batches its writes at every hand or at none"
        );
        let Some(through) = durable else {
            return Durable::Handed;
        };
        not_durable.handed += 1;
        if let Some(taken) = taken {
            let hand = not_durable.handed;
            not_durable.guards.push_back((hand, taken.clone()));
        }
        Durable::Through(not_durable.durable(through))
    }

    fn not_durable(&self) -> std::sync::MutexGuard<'_, NotDurable> {
        self.not_durable
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
    }

    /// Record that the `main` output has its terminal answer, which the breaker has just handed.
    /// The sink makes the answer durable first ([`DataSink::flush`]): the sink's record, written
    /// at the end of the operation, holds `handed_terminal`, and a recovered run whose record
    /// holds it hands nothing. A consume flushes while it holds `hands`, so every other consume
    /// waits for the flush.
    fn terminal_handed(sink: &dyn DataSink, handed_terminal: &std::sync::atomic::AtomicBool) {
        sink.flush();
        handed_terminal.store(true, std::sync::atomic::Ordering::SeqCst);
    }

    /// The breaker of the sink that hands what it pulls of `producer`, which `subscribe` has
    /// filled, to `sink`, one answer per package.
    pub(crate) fn new(producer: ProducerSlot, sink: Arc<dyn DataSink>) -> Self {
        Self {
            producer,
            not_durable: Mutex::new(NotDurable::new(&*sink)),
            _sole: SoleBreaker::claim(&sink, sink.durable_through().is_some()),
            sink,
            hands: Mutex::new(Hands::EachPackage),
        }
    }

    /// The breaker of a `main` output, which hands what it pulls of `producer` to `sink` once, at
    /// its finish ([`Hands::Main`]). `handed_terminal` records whether a run over this output has
    /// handed the terminal answer.
    pub(crate) fn main(
        producer: ProducerSlot,
        sink: Arc<dyn DataSink>,
        handed_terminal: Arc<std::sync::atomic::AtomicBool>,
    ) -> Self {
        let handed_before = handed_terminal.load(std::sync::atomic::Ordering::SeqCst);
        Self {
            producer,
            not_durable: Mutex::new(NotDurable::new(&*sink)),
            _sole: SoleBreaker::claim(&sink, sink.durable_through().is_some()),
            sink,
            hands: Mutex::new(Hands::Main {
                each_package: false,
                answer: None,
                held: None,
                handed_terminal,
                handed_before,
                loop_beneath: false,
            }),
        }
    }

    /// Have a `main` output hand each package's answer as it consumes it, and at its finish the
    /// answer that states it complete: a run over a live source finishes it only once every
    /// source yields everything.
    pub(crate) fn hand_each_package(&mut self) {
        if let Hands::Main { each_package, .. } =
            self.hands.get_mut().unwrap_or_else(PoisonError::into_inner)
        {
            *each_package = true;
        }
    }

    /// Record that this `main` output reads a loop's scope: the pull at its finish reads, through
    /// that scope's store, rows the loop's rounds have written. Each is final as it
    /// is written, and the producer states it complete.
    pub(crate) fn reads_a_loop(&mut self) {
        if let Hands::Main { loop_beneath, .. } =
            self.hands.get_mut().unwrap_or_else(PoisonError::into_inner)
        {
            *loop_beneath = true;
        }
    }

    fn input(
        producer: &ProducerSlot,
    ) -> std::sync::RwLockWriteGuard<'_, Option<Box<dyn TileProducer>>> {
        producer.write().unwrap_or_else(PoisonError::into_inner)
    }

    fn reading(
        producer: &ProducerSlot,
    ) -> std::sync::RwLockReadGuard<'_, Option<Box<dyn TileProducer>>> {
        producer.read().unwrap_or_else(PoisonError::into_inner)
    }
}

impl Breaker for SinkBreaker {
    /// A consume hands the sink what the answer holds and releases what is durable of it
    /// ([`Durable`]). A `main` output that merges its answers and hands them once, at its
    /// finish, releases nothing here, and publishes nothing a read before its finish could bring
    /// forward.
    ///
    /// A sink's breaker keeps no mode: it pulls its producer at each consume, in a dispatched run
    /// only.
    fn consume_impl(&self, _: InputId, guard: TileGuard) {
        // `get` and `release` take the producer shared, so workers consume several packages at
        // once.
        let slot = Self::reading(&self.producer);
        let producer = slot.as_ref().expect("a sink has subscribed its producer");
        // An operation on the root, so the sink's record covers the release
        // (`crate::interpreter::durability`).
        let operation = crate::interpreter::durability::begin(&**producer);
        // A region the breaker has taken and not released is not pulled again: a pull answers
        // nothing of it, as it answers nothing of a released region.
        let ask = self.unheld(guard);
        let tiling = producer.tiling().clone();
        let tile = producer.get(ask);
        drop(slot);
        // A sink that consumes whole rows takes only the rows the tile completes
        // (`sinks::sink_release`); the rest is pulled again with the rows that complete it.
        let taken = crate::interpreter::sinks::sink_release(self.sink.as_ref(), &tile);
        let durable = self.deliver(tile, &taken, &tiling);
        let slot = Self::reading(&self.producer);
        let producer = slot.as_ref().expect("a sink has subscribed its producer");
        match durable {
            Durable::Handed => producer.release(taken),
            Durable::Through(Some(durable)) => producer.release(durable),
            Durable::Through(None) | Durable::AtFinish => {}
        }
        // After the answer is handed or merged: the sink's record holds the release, which covers
        // only durable answers, and whether the output has its terminal answer.
        if let Some(operation) = operation {
            operation.end_root(&**producer);
        }
    }

    /// A finish has a batching sink make every hand durable ([`DataSink::flush`]) and releases what
    /// the hands not yet released state. A `main` output's finish then hands its answer
    /// ([`Hands::Main`]), which it makes durable before it records the terminal answer handed.
    fn finish(&mut self, _input: InputId, _: &mut Pushes<'_>) {
        let Self {
            producer: slot,
            sink,
            hands,
            not_durable,
            _sole: _,
        } = self;
        let not_durable = not_durable
            .get_mut()
            .unwrap_or_else(PoisonError::into_inner);
        let hands = hands.get_mut().unwrap_or_else(PoisonError::into_inner);
        if !not_durable.batches && matches!(hands, Hands::EachPackage) {
            // Every hand was durable as it returned, and released at its consume.
            return;
        }
        let mut slot = Self::input(slot);
        let producer = slot.as_mut().expect("a sink has subscribed its producer");
        let operation = crate::interpreter::durability::begin(&**producer);
        // Every hand of the consumes is durable after the flush, so their guards are released
        // before a `main` output's pull below, which then reads none of their keys again.
        if let Some(durable) = not_durable.flush(&**sink) {
            producer.release(durable);
        }
        if let Hands::Main {
            each_package,
            answer,
            held,
            handed_terminal,
            loop_beneath,
            handed_before,
        } = hands
        {
            // The merged answers are durable after the hand below, or were after an earlier
            // run's. Released inside the finish's operation, they reach the sink's record only
            // with that hand, which the record writes after it.
            if let Some(taken) = held.take() {
                producer.release(taken);
            }
            'handed: {
                if *handed_before {
                    break 'handed;
                }
                let rest = crate::interpreter::sinks::pull_at_finish(&mut **producer);
                producer.release(rest.to_guard());
                let rest = live_rows(rest);
                // The packages consumed all the producer holds, so the pull adds no key, except
                // the rows of a loop's rounds where the output reads a loop's scope
                // (`reads_a_loop`).
                debug_assert!(
                    rest.is_empty()
                        || *loop_beneath
                            && matches!(&rest, Tile::DataFunction { domain_predicate, .. }
                            if rest.within(&Projection::admitting(domain_predicate.clone())).is_ok()),
                    "the pull at the finish of a `main` output adds no key, unless it reads a \
                     loop's scope, and then only keys the producer states complete: {rest:?}"
                );
                let merged = answer.take().map(|mut answer| {
                    answer.merge(rest.clone());
                    *answer
                });
                let handed = if *each_package {
                    debug_assert!(
                        merged.as_ref().is_none_or(Tile::is_terminal) || rest.is_terminal(),
                        "the answers handed to a `main` output add up to a terminal one: {merged:?}"
                    );
                    // Handed even with no row where no answer handed before was terminal: it
                    // states the output complete, as after a delivery of no key or a key a filter
                    // drops.
                    if handed_terminal.load(std::sync::atomic::Ordering::SeqCst) {
                        break 'handed;
                    }
                    rest
                } else {
                    // Packages merge in the order they finish, so the answer is put in key order
                    // once, here.
                    let answer = merged.unwrap_or(rest).in_key_order();
                    debug_assert!(
                        answer.is_terminal(),
                        "a `main` output is handed a terminal answer at its finish"
                    );
                    answer
                };
                let durable = Self::hand(&**sink, not_durable, &handed, None);
                debug_assert!(
                    matches!(durable, Durable::Handed | Durable::Through(None)),
                    "the flush above left no hand to release"
                );
                Self::terminal_handed(&**sink, handed_terminal);
            }
        }
        debug_assert!(
            sink.durable_through()
                .is_none_or(|through| through == not_durable.handed),
            "a flush makes every tile handed durable"
        );
        // The sink's record holds the release and that the output was handed its terminal answer.
        if let Some(operation) = operation {
            operation.end_root(&**producer);
        }
    }

    fn input_tiling(&self, _: InputId) -> Tiling {
        Self::reading(&self.producer)
            .as_ref()
            .expect("a sink has subscribed its producer")
            .tiling()
            .clone()
    }

    /// What the producer has released, what an answer merged and not yet handed states, and what
    /// every hand not yet durable states: the breaker has taken all three from its input.
    fn input_taken(&self, _: InputId) -> TileGuard {
        let released = Self::reading(&self.producer)
            .as_ref()
            .expect("a sink has subscribed its producer")
            .obsolete_guard()
            .clone();
        let released = match &*self.hands.lock().unwrap_or_else(PoisonError::into_inner) {
            Hands::Main {
                held: Some(taken), ..
            } => released.union(taken),
            _ => released,
        };
        // A consume releases a hand's guard after it leaves the queue, so between the two a
        // concurrent read reports less than the breaker has taken. Only the finish check reads
        // this as exact, after every consume has returned.
        match self.not_durable().taken() {
            Some(taken) => released.union(&taken),
            None => released,
        }
    }

    fn as_producer(&self) -> Option<&dyn BreakingProducer> {
        None
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;
    use std::sync::RwLock;
    use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

    use super::*;
    use crate::interpreter::tile_operators::test_helpers::{ProjectionSpy, TestTileProducer};
    use crate::interpreter::{BaseType, ColumnValue, Extent};

    /// A sink that counts the tiles it is handed.
    #[derive(Default)]
    struct Counting(AtomicUsize);

    impl DataSink for Counting {
        fn process(&self, _tile: &Tile) {
            self.0.fetch_add(1, Ordering::SeqCst);
        }
    }

    /// A sink breaker over a producer answering `tile`, and its sink.
    fn sink_over(tile: Tile) -> (SinkBreaker, Arc<Counting>) {
        let tiling = Tiling::cells(Extent::Base(BaseType::Int));
        let (spy, _, _) = ProjectionSpy::new(tile, tiling);
        let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
        let sink = Arc::new(Counting::default());
        (SinkBreaker::new(producer, sink.clone()), sink)
    }

    /// A package reaches the sink as the producer's answer at its guard, and the producer is
    /// released at what the answer states.
    #[test]
    fn a_package_reaches_the_sink_and_releases_what_it_answered() {
        let (mut breaker, sink) = sink_over(Tile::Scalar(ColumnValue::Ints(vec![3])));
        breaker.consume_in_pipeline(
            InputId::ONLY,
            breaker.input_tiling(InputId::ONLY).universal_guard(),
        );
        assert_eq!(sink.0.load(Ordering::SeqCst), 1);
        assert!(breaker.input_taken(InputId::ONLY).is_universal());
    }

    /// A collection consumed in two packages is released whole only once both are consumed.
    #[test]
    fn a_collection_is_released_whole_once_every_package_is_consumed() {
        let tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::Ints(vec![1, 2])),
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![10, 20]))),
            Predicate::True,
            bit_set::BitSet::new(),
        );
        let (spy, _, _) = ProjectionSpy::new(tile, tiling);
        let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
        let sink = Arc::new(Counting::default());
        let mut breaker = SinkBreaker::new(producer, sink.clone());
        let one = Predicate::from_column_value(&Tile::Scalar(ColumnValue::Ints(vec![1])));
        let domain = |keys: Predicate| TileGuard::Function(FunctionGuard::Domain(keys));
        breaker.consume_in_pipeline(InputId::ONLY, domain(one.clone()));
        assert!(
            !breaker.input_taken(InputId::ONLY).is_universal(),
            "one package of two"
        );
        breaker.consume_in_pipeline(InputId::ONLY, domain(Predicate::True.minus(&one)));
        assert!(
            breaker.input_taken(InputId::ONLY).is_universal(),
            "both packages"
        );
        assert_eq!(sink.0.load(Ordering::SeqCst), 2);
    }

    /// An answer that states nothing complete releases nothing, so the sink is not done.
    #[test]
    fn an_answer_stating_nothing_releases_nothing() {
        let tiling = Tiling::cells(Extent::Base(BaseType::Int));
        let (mut breaker, sink) = sink_over(tiling.empty_tile());
        breaker.consume_in_pipeline(
            InputId::ONLY,
            breaker.input_tiling(InputId::ONLY).universal_guard(),
        );
        assert_eq!(sink.0.load(Ordering::SeqCst), 1);
        assert!(!breaker.input_taken(InputId::ONLY).is_universal());
    }

    /// A sink is handed only the rows its producer's answer holds live, and the producer is
    /// released at the answer's marked keys too.
    #[test]
    fn a_sink_is_handed_no_marked_row_and_its_producer_is_released_at_it() {
        let tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let mut deleted = bit_set::BitSet::new();
        deleted.insert(1);
        let answer = Tile::data_function(
            Tile::Scalar(ColumnValue::Ints(vec![1, 2, 3])),
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![10, 20, 30]))),
            Predicate::False,
            deleted,
        );
        let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(TestTileProducer::new(
            answer,
            tiling.clone(),
        )))));
        let sink = Arc::new(Recording::default());
        let mut breaker = SinkBreaker::new(producer, sink.clone());
        breaker.consume_in_pipeline(InputId::ONLY, tiling.universal_guard());
        let handed = sink.0.lock().expect("no hand-off panics");
        let [
            Tile::DataFunction {
                domain, deleted, ..
            },
        ] = handed.as_slice()
        else {
            panic!("one collection handed: {handed:?}")
        };
        assert_eq!(
            *domain,
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![1, 3]))),
            "{handed:?}"
        );
        assert!(deleted.is_empty(), "{handed:?}");
        let TileGuard::Function(FunctionGuard::Domain(released)) =
            breaker.input_taken(InputId::ONLY)
        else {
            panic!("a collection's release names its keys")
        };
        assert!(released.contains(&Value::Int(2)), "{released:?}");
    }

    /// A sink that keeps each tile it is handed.
    #[derive(Default)]
    struct Recording(Mutex<Vec<Tile>>);

    impl DataSink for Recording {
        fn process(&self, tile: &Tile) {
            self.0
                .lock()
                .expect("no hand-off panics")
                .push(tile.clone());
        }
    }

    /// A `main` output over the scripted producer, its sink, and the producer's script: key 0
    /// complete through 0, then keys 0, 2 and 3 complete.
    fn main_over() -> (SinkBreaker, Arc<Recording>, Arc<RwLock<Tile>>) {
        let tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let (spy, script) = ProjectionSpy::scripted(input(vec![0], through(0)), tiling);
        let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
        let sink = Arc::new(Recording::default());
        (
            SinkBreaker::main(producer, sink.clone(), Arc::default()),
            sink,
            script,
        )
    }

    fn input(keys: Vec<i64>, complete: Predicate) -> Tile {
        let values = keys.iter().map(|key| key * 10).collect();
        Tile::data_function(
            Tile::Scalar(ColumnValue::Ints(keys)),
            Box::new(Tile::Scalar(ColumnValue::Ints(values))),
            complete,
            bit_set::BitSet::new(),
        )
    }

    fn keys(keys: Vec<i64>) -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(Predicate::from_column_value(
            &Tile::Scalar(ColumnValue::Ints(keys)),
        )))
    }

    fn through(key: i64) -> Predicate {
        Predicate::at_or_below(Value::Int(key))
    }

    /// Consume key 0, then keys 2 and 3 once the producer states everything complete, and
    /// finish: what the sink was handed, as each answer's keys and whether it is terminal.
    fn handed(
        mut breaker: SinkBreaker,
        sink: &Recording,
        script: &RwLock<Tile>,
    ) -> Vec<(Vec<i64>, bool)> {
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![0]));
        *script.write().unwrap_or_else(PoisonError::into_inner) =
            input(vec![0, 2, 3], Predicate::True);
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![2]));
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![3]));
        let dispatcher = crate::interpreter::dispatcher::Dispatcher::new(vec![vec![]], 1);
        breaker.finish(
            InputId::ONLY,
            &mut dispatcher.pushes(crate::interpreter::dispatcher::PipelineId(0)),
        );
        assert!(breaker.input_taken(InputId::ONLY).is_universal());
        let handed = sink.0.lock().expect("no hand-off panics");
        handed
            .iter()
            .map(|tile| match tile {
                Tile::DataFunction { domain, .. } => (
                    match domain.as_ref() {
                        Tile::Scalar(ColumnValue::Ints(keys)) => keys.clone(),
                        _ => panic!("expected integer keys"),
                    },
                    tile.is_terminal(),
                ),
                other => panic!("an answer of keys: {other:?}"),
            })
            .collect()
    }

    /// A `main` output's breaker merges its packages' answers and hands them once, at its finish,
    /// with what the producer states complete: a terminal answer.
    #[test]
    fn a_main_output_is_handed_its_merged_answers_at_its_finish() {
        let (breaker, sink, script) = main_over();
        assert_eq!(handed(breaker, &sink, &script), [(vec![0, 2, 3], true)]);
    }

    /// A `main` output that hands its answer at its finish releases nothing before its finish, so
    /// the sink's record holds no release of rows the sink was not handed. A process that stops
    /// after the consumes leaves the producer whole, and a breaker over it in the next process
    /// hands the whole answer.
    #[test]
    fn a_main_output_releases_its_merged_answers_only_once_it_hands_them() {
        let tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::Scalar(Extent::Base(BaseType::Int)),
        );
        let (spy, _) = ProjectionSpy::scripted(input(vec![0, 2, 3], Predicate::True), tiling);
        let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
        let released = || {
            producer
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .as_ref()
                .expect("a subscribed producer")
                .obsolete_guard()
                .clone()
        };
        let finish = |mut breaker: SinkBreaker| {
            let dispatcher = crate::interpreter::dispatcher::Dispatcher::new(vec![vec![]], 1);
            breaker.finish(
                InputId::ONLY,
                &mut dispatcher.pushes(crate::interpreter::dispatcher::PipelineId(0)),
            );
        };

        let crashed = Arc::new(Recording::default());
        let mut breaker = SinkBreaker::main(producer.clone(), crashed.clone(), Arc::default());
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![0, 2]));
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![3]));
        assert!(released().is_empty(), "no release before the hand");
        assert!(
            breaker
                .input_taken(InputId::ONLY)
                .subsumes(&keys(vec![0, 2, 3])),
            "the breaker has taken what it merged"
        );
        assert!(crashed.0.lock().unwrap().is_empty());
        drop(breaker);

        let recovered = Arc::new(Recording::default());
        let mut breaker = SinkBreaker::main(producer.clone(), recovered.clone(), Arc::default());
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![0, 2, 3]));
        finish(breaker);
        assert!(released().is_universal(), "released once handed");
        let handed = recovered.0.lock().unwrap();
        let [answer] = handed.as_slice() else {
            panic!("one answer handed: {handed:?}")
        };
        assert!(answer.is_terminal());
        let Tile::DataFunction { domain, .. } = answer else {
            panic!("an answer of keys: {answer:?}")
        };
        let Tile::Scalar(ColumnValue::Ints(keys)) = &**domain else {
            panic!("an answer of keys: {answer:?}")
        };
        assert_eq!(*keys, [0, 2, 3]);
    }

    /// A `main` output that hands its answer at its finish takes a region it consumes again only
    /// once: the region is held, so the second pull answers nothing of it.
    #[test]
    fn a_main_output_consuming_a_region_twice_hands_each_row_once() {
        let (mut breaker, sink, script) = main_over();
        *script.write().unwrap_or_else(PoisonError::into_inner) =
            input(vec![0, 2, 3], Predicate::True);
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![0, 2]));
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![0, 2]));
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![2, 3]));
        let dispatcher = crate::interpreter::dispatcher::Dispatcher::new(vec![vec![]], 1);
        breaker.finish(
            InputId::ONLY,
            &mut dispatcher.pushes(crate::interpreter::dispatcher::PipelineId(0)),
        );
        let handed = sink.0.lock().unwrap();
        let [Tile::DataFunction { domain, .. }] = handed.as_slice() else {
            panic!("one answer of keys: {handed:?}")
        };
        let Tile::Scalar(ColumnValue::Ints(handed_keys)) = &**domain else {
            panic!("one answer of keys: {handed:?}")
        };
        assert_eq!(*handed_keys, [0, 2, 3]);
    }

    /// A `main` output whose terminal answer an earlier run handed hands nothing, and its finish
    /// releases what its consumes merged.
    #[test]
    fn a_main_output_handed_before_releases_its_merged_answers_and_hands_nothing() {
        let tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::Scalar(Extent::Base(BaseType::Int)),
        );
        let (spy, _) = ProjectionSpy::scripted(input(vec![0, 2, 3], Predicate::True), tiling);
        let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
        let sink = Arc::new(Recording::default());
        let handed = Arc::new(std::sync::atomic::AtomicBool::new(true));
        let mut breaker = SinkBreaker::main(producer.clone(), sink.clone(), handed);
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![0, 2, 3]));
        let dispatcher = crate::interpreter::dispatcher::Dispatcher::new(vec![vec![]], 1);
        breaker.finish(
            InputId::ONLY,
            &mut dispatcher.pushes(crate::interpreter::dispatcher::PipelineId(0)),
        );
        assert!(sink.0.lock().unwrap().is_empty(), "nothing handed again");
        let released = producer
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .as_ref()
            .expect("a subscribed producer")
            .obsolete_guard()
            .clone();
        assert!(released.subsumes(&keys(vec![0, 2, 3])), "{released:?}");
    }

    /// A `main` output's breaker that hands each package's answer hands each as it consumes it,
    /// then at its finish the answer that states it complete, since none before was terminal.
    #[test]
    fn a_main_output_handing_each_package_hands_its_answers_as_it_consumes_them() {
        let (mut breaker, sink, script) = main_over();
        breaker.hand_each_package();
        assert_eq!(
            handed(breaker, &sink, &script),
            [
                (vec![0], false),
                (vec![2], false),
                (vec![3], false),
                (vec![], true)
            ]
        );
    }

    /// A sink that batches its writes: the tiles it is handed are durable up to the count the
    /// test sets, and all of them after a flush.
    #[derive(Default)]
    struct Batching {
        handed: AtomicU64,
        durable: AtomicU64,
        /// The `main` output's flag, which a flush reads.
        handed_terminal: Arc<std::sync::atomic::AtomicBool>,
        /// Whether a flush made a hand durable while `handed_terminal` was still unset.
        flushed_before_terminal: std::sync::atomic::AtomicBool,
        /// The keys of every collection handed, in hand order.
        keys: Mutex<Vec<i64>>,
    }

    impl DataSink for Batching {
        fn process(&self, tile: &Tile) {
            self.handed.fetch_add(1, Ordering::SeqCst);
            if let Tile::DataFunction { domain, .. } = tile
                && let Tile::Scalar(ColumnValue::Ints(keys)) = &**domain
            {
                self.keys.lock().expect("no hand-off panics").extend(keys);
            }
        }

        fn durable_through(&self) -> Option<u64> {
            Some(self.durable.load(Ordering::SeqCst))
        }

        fn flush(&self) {
            let handed = self.handed.load(Ordering::SeqCst);
            if handed > self.durable.load(Ordering::SeqCst)
                && !self.handed_terminal.load(Ordering::SeqCst)
            {
                self.flushed_before_terminal.store(true, Ordering::SeqCst);
            }
            self.durable.store(handed, Ordering::SeqCst);
        }
    }

    /// A sink that batches its writes has its producer released only at the hands it states
    /// durable, and at every hand once the finish flushes it. The hands not yet durable count as
    /// taken from the input.
    #[test]
    fn a_batching_sink_releases_only_what_is_durable_and_everything_at_its_finish() {
        let tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::Scalar(Extent::Base(BaseType::Int)),
        );
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::Ints(vec![1, 2, 3])),
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![10, 20, 30]))),
            Predicate::True,
            bit_set::BitSet::new(),
        );
        let (spy, _, _) = ProjectionSpy::new(tile, tiling);
        let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
        let sink = Arc::new(Batching::default());
        let mut breaker = SinkBreaker::new(producer.clone(), sink.clone());
        let released = || {
            let guard = producer
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .as_ref()
                .expect("the producer stays subscribed")
                .obsolete_guard()
                .clone();
            if guard.is_universal() {
                return vec![1, 2, 3];
            }
            let TileGuard::Function(FunctionGuard::Domain(keys)) = guard else {
                panic!("a collection's release names its keys: {guard:?}")
            };
            [1, 2, 3]
                .into_iter()
                .filter(|key| keys.contains(&Value::Int(*key)))
                .collect::<Vec<i64>>()
        };
        let domain = |keys: Vec<i64>| {
            TileGuard::Function(FunctionGuard::Domain(Predicate::from_column_value(
                &Tile::Scalar(ColumnValue::Ints(keys)),
            )))
        };
        breaker.consume_in_pipeline(InputId::ONLY, domain(vec![1]));
        assert_eq!(released(), Vec::<i64>::new(), "no hand is durable");
        sink.durable.store(1, Ordering::SeqCst);
        breaker.consume_in_pipeline(InputId::ONLY, domain(vec![2]));
        assert_eq!(released(), vec![1], "the first hand is durable");
        let rest = Predicate::True.minus(&Predicate::from_column_value(&Tile::Scalar(
            ColumnValue::Ints(vec![1, 2]),
        )));
        breaker.consume_in_pipeline(
            InputId::ONLY,
            TileGuard::Function(FunctionGuard::Domain(rest)),
        );
        assert_eq!(released(), vec![1], "the later hands are not durable");
        assert!(
            breaker.input_taken(InputId::ONLY).is_universal(),
            "every package is taken, so the sink is done"
        );
        let dispatcher = crate::interpreter::dispatcher::Dispatcher::new(vec![vec![]], 1);
        breaker.finish(
            InputId::ONLY,
            &mut dispatcher.pushes(crate::interpreter::dispatcher::PipelineId(0)),
        );
        assert_eq!(sink.handed.load(Ordering::SeqCst), 3);
        assert!(
            producer
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .as_ref()
                .expect("the producer stays subscribed")
                .obsolete_guard()
                .is_universal(),
            "the finish flushes the sink and releases every hand"
        );
    }

    fn obsolete(producer: &ProducerSlot) -> TileGuard {
        producer
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .as_ref()
            .expect("the producer stays subscribed")
            .obsolete_guard()
            .clone()
    }

    fn finish(breaker: &mut SinkBreaker) {
        let dispatcher = crate::interpreter::dispatcher::Dispatcher::new(vec![vec![]], 1);
        breaker.finish(
            InputId::ONLY,
            &mut dispatcher.pushes(crate::interpreter::dispatcher::PipelineId(0)),
        );
    }

    /// A breaker built for a later run over the same batching sink numbers its hands on from the
    /// sink's count, so the tiles an earlier breaker made durable do not release its own hands.
    #[test]
    fn a_later_run_over_a_batching_sink_releases_none_of_its_hands_before_they_are_durable() {
        let sink = Arc::new(Batching::default());
        let scalar = || {
            let tiling = Tiling::Scalar(Extent::Base(BaseType::Int));
            let (spy, _, _) = ProjectionSpy::new(Tile::Scalar(ColumnValue::Ints(vec![3])), tiling);
            let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
            producer
        };
        let earlier = scalar();
        let mut breaker = SinkBreaker::new(earlier.clone(), sink.clone());
        breaker.consume_in_pipeline(
            InputId::ONLY,
            breaker.input_tiling(InputId::ONLY).universal_guard(),
        );
        finish(&mut breaker);
        assert!(
            obsolete(&earlier).is_universal(),
            "the earlier run finished"
        );
        drop(breaker);
        let later = scalar();
        let mut breaker = SinkBreaker::new(later.clone(), sink.clone());
        breaker.consume_in_pipeline(
            InputId::ONLY,
            breaker.input_tiling(InputId::ONLY).universal_guard(),
        );
        assert_eq!(sink.handed.load(Ordering::SeqCst), 2);
        assert!(
            obsolete(&later).is_empty(),
            "the later run's hand is not durable: {:?}",
            obsolete(&later)
        );
    }

    /// A second breaker over a batching sink that a live breaker hands to would interleave the
    /// two breakers' hand numbering, so a debug build refuses it. A sink that does not batch takes
    /// any number of breakers.
    #[test]
    #[cfg(debug_assertions)]
    fn a_batching_sink_takes_one_breaker_at_a_time() {
        let scalar = || {
            let tiling = Tiling::Scalar(Extent::Base(BaseType::Int));
            let (spy, _, _) = ProjectionSpy::new(Tile::Scalar(ColumnValue::Ints(vec![3])), tiling);
            let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
            producer
        };
        let batching: Arc<dyn DataSink> = Arc::new(Batching::default());
        let first = SinkBreaker::new(scalar(), batching.clone());
        let second = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            SinkBreaker::new(scalar(), batching.clone())
        }));
        assert!(second.is_err(), "a second live breaker is refused");
        drop(first);
        drop(SinkBreaker::new(scalar(), batching));
        let recording: Arc<dyn DataSink> = Arc::new(Recording::default());
        let _breakers = [
            SinkBreaker::new(scalar(), recording.clone()),
            SinkBreaker::new(scalar(), recording),
        ];
    }

    /// A `main` output over a batching sink records its terminal answer handed only after the
    /// sink has flushed it, and its finish releases everything, whether it hands each package's
    /// answer or the merged answer at its finish.
    #[test]
    fn a_main_output_over_a_batching_sink_records_its_terminal_answer_once_it_is_durable() {
        for each_package in [false, true] {
            let tiling = Tiling::data_function(
                Extent::Base(BaseType::Int),
                Tiling::Scalar(Extent::Base(BaseType::Int)),
            );
            let (spy, script) = ProjectionSpy::scripted(input(vec![0], through(0)), tiling);
            let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
            let sink = Arc::new(Batching::default());
            let handed_terminal = sink.handed_terminal.clone();
            let mut breaker =
                SinkBreaker::main(producer.clone(), sink.clone(), handed_terminal.clone());
            if each_package {
                breaker.hand_each_package();
            }
            breaker.consume_in_pipeline(InputId::ONLY, keys(vec![0]));
            *script.write().unwrap_or_else(PoisonError::into_inner) =
                input(vec![0, 2, 3], Predicate::True);
            breaker.consume_in_pipeline(InputId::ONLY, keys(vec![2]));
            breaker.consume_in_pipeline(InputId::ONLY, keys(vec![3]));
            finish(&mut breaker);
            let handed = sink.handed.load(Ordering::SeqCst);
            assert!(handed > 0, "each_package {each_package}");
            assert!(
                handed_terminal.load(Ordering::SeqCst),
                "each_package {each_package}"
            );
            assert!(
                sink.flushed_before_terminal.load(Ordering::SeqCst),
                "each_package {each_package}: the terminal answer is durable before it is recorded"
            );
            assert_eq!(
                sink.durable.load(Ordering::SeqCst),
                handed,
                "each_package {each_package}"
            );
            assert!(
                obsolete(&producer).is_universal(),
                "each_package {each_package}: the finish releases everything"
            );
        }
    }

    /// A sink output over a batching sink pulls a region it consumes again only once while the
    /// region's hand is not durable: the hand holds the region, so the second pull answers
    /// nothing of it.
    #[test]
    fn a_batching_sink_consuming_a_region_twice_is_handed_each_row_once() {
        let tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::Scalar(Extent::Base(BaseType::Int)),
        );
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::Ints(vec![1, 2, 3])),
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![10, 20, 30]))),
            Predicate::True,
            bit_set::BitSet::new(),
        );
        let (spy, _, _) = ProjectionSpy::new(tile, tiling);
        let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
        let sink = Arc::new(Batching::default());
        let mut breaker = SinkBreaker::new(producer.clone(), sink.clone());
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![1, 2]));
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![1, 2]));
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![2, 3]));
        finish(&mut breaker);
        assert_eq!(*sink.keys.lock().expect("no hand-off panics"), [1, 2, 3]);
        let TileGuard::Function(FunctionGuard::Domain(released)) = obsolete(&producer) else {
            panic!("a collection's release names its keys")
        };
        assert!(
            [1, 2, 3]
                .into_iter()
                .all(|key| released.contains(&Value::Int(key))),
            "the finish releases every hand: {released:?}"
        );
    }
}
