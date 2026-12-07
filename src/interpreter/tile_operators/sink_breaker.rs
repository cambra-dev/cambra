//! A sink as a pipeline breaker, for `crate::interpreter::dispatcher::run_program`.
//! See `src/interpreter/design-dispatcher.md`, "Running a compiled program".

use crate::interpreter::Tile;
#[cfg(test)]
use crate::interpreter::tile_operators::test_helpers::ConsumeInPipeline as _;
use std::sync::Arc;
use std::sync::PoisonError;

use super::*;
use crate::interpreter::DataSink;
use crate::interpreter::sinks::{ProducerSlot, live_rows};

/// The pipeline breaker of a sink or a `main` output: it consumes a package by pulling the
/// producer at the package's guard, releasing what the answer states, and handing the answer
/// to the sink ([`Hands`]). No
/// pipeline reads it, so it is no producer: it offers nothing and pushes nothing.
///
/// A package's answer states only its own region complete, so it is terminal only where the package
/// package is the producer's whole input. The sink is done once its producer is released whole
/// ([`input_released`]), however many packages that took.
///
/// [`input_released`]: Breaker::input_released
pub(crate) struct SinkBreaker {
    producer: ProducerSlot,
    sink: Arc<dyn DataSink>,
    // shared-state-ok: the sink breaker's own state at the I/O boundary, which each consume changes
    // through `&self`; nothing reads it back into the graph.
    hands: Mutex<Hands>,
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
        /// Whether an answer handed so far was terminal, in this run or, in a durable run, the
        /// run its root's record is of ([`SinkBreaker::hand_terminal`]).
        handed_terminal: bool,
        /// Whether `handed_terminal` was set as the run began: an earlier run handed the terminal
        /// answer, so this one hands nothing.
        handed_before: bool,
        /// Whether the output reads a loop's scope, directly or through other pipelines
        /// ([`SinkBreaker::reads_a_loop`]).
        loop_beneath: bool,
    },
}

impl SinkBreaker {
    /// Hand `tile` to the sink, or merge it into the `main` output's answer, without the rows it
    /// marks deleted ([`live_rows`]). `producer` is the root it pulled the tile from.
    fn deliver(&self, tile: Tile, producer: &dyn TileProducer) {
        let tile = live_rows(tile);
        match &mut *self.hands.lock().unwrap_or_else(PoisonError::into_inner) {
            Hands::EachPackage => self.sink.process(&tile),
            Hands::Main {
                each_package,
                answer,
                handed_terminal,
                ..
            } => {
                if *each_package {
                    if tile.is_terminal() {
                        Self::hand_terminal(handed_terminal, producer);
                    }
                    self.sink.process(&tile);
                    if !cfg!(debug_assertions) {
                        return;
                    }
                }
                match answer {
                    None => *answer = Some(Box::new(tile)),
                    Some(answer) => answer.merge(tile),
                }
            }
        }
    }

    /// The breaker of the sink that hands what it pulls of `producer`, which `subscribe` has
    /// filled, to `sink`, one answer per package.
    pub(crate) fn new(producer: ProducerSlot, sink: Arc<dyn DataSink>) -> Self {
        Self {
            producer,
            sink,
            hands: Mutex::new(Hands::EachPackage),
        }
    }

    /// The breaker of a `main` output, which hands what it pulls of `producer` to `sink` once, at
    /// its finish ([`Hands::Main`]). In a durable run, the root's record says whether an earlier
    /// run handed the terminal answer.
    pub(crate) fn main(producer: ProducerSlot, sink: Arc<dyn DataSink>) -> Self {
        let handed_before = Self::reading(&producer)
            .as_ref()
            .expect("a sink has subscribed its producer")
            .base()
            .capture
            .get()
            .is_some_and(|capture| capture.handed_terminal());
        Self {
            producer,
            sink,
            hands: Mutex::new(Hands::Main {
                each_package: false,
                answer: None,
                handed_terminal: handed_before,
                handed_before,
                loop_beneath: false,
            }),
        }
    }

    /// Have a `main` output hand each package's answer as it consumes it, and at its finish the
    /// answer that states it complete: a run over a live source finishes it only once every
    /// source yields everything.
    pub(crate) fn hand_each_package(&self) {
        if let Hands::Main { each_package, .. } =
            &mut *self.hands.lock().unwrap_or_else(PoisonError::into_inner)
        {
            *each_package = true;
        }
    }

    /// Record that this `main` output reads a loop's scope: the pull at its finish reads, through
    /// that scope's store, rows the loop's rounds have written. Each is final as it
    /// is written, and the producer states it complete.
    pub(crate) fn reads_a_loop(&self) {
        if let Hands::Main { loop_beneath, .. } =
            &mut *self.hands.lock().unwrap_or_else(PoisonError::into_inner)
        {
            *loop_beneath = true;
        }
    }

    /// Record that the output was handed its terminal answer, in `handed_terminal` and, in a
    /// durable run, in the capture of `producer`, the root, whose next record holds it.
    fn hand_terminal(handed_terminal: &mut bool, producer: &dyn TileProducer) {
        *handed_terminal = true;
        if let Some(capture) = producer.base().capture.get() {
            capture.hand_terminal();
        }
    }

    fn reading(
        producer: &ProducerSlot,
    ) -> std::sync::RwLockReadGuard<'_, Option<Box<dyn TileProducer>>> {
        producer.read().unwrap_or_else(PoisonError::into_inner)
    }
}

impl Breaker for SinkBreaker {
    /// A consume hands the sink what the answer holds and releases it, so a row is handed once. A
    /// `main` output that merges its answers and hands them once, at its finish, publishes
    /// nothing a read before its finish could bring forward.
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
        let tile = producer.get(guard);
        let release = crate::interpreter::sinks::sink_release(self.sink.as_ref(), &tile);
        self.deliver(tile, &**producer);
        producer.release(release);
        drop(slot);
        // After the answer is handed: the sink's record holds whether the output has its
        // terminal answer.
        if let Some(operation) = operation {
            let slot = Self::reading(&self.producer);
            operation.end_root(&**slot.as_ref().expect("a sink has subscribed its producer"));
        }
    }

    fn finish_impl(&self, _input: InputId, _: &mut Pushes<'_>) {
        let Hands::Main {
            each_package,
            answer,
            handed_terminal,
            loop_beneath,
            handed_before,
        } = &mut *self.hands.lock().unwrap_or_else(PoisonError::into_inner)
        else {
            return;
        };
        if *handed_before {
            return;
        }
        let slot = Self::reading(&self.producer);
        let producer = slot.as_ref().expect("a sink has subscribed its producer");
        let operation = crate::interpreter::durability::begin(&**producer);
        'handed: {
            let rest = crate::interpreter::sinks::pull_at_finish(&**producer);
            producer.release(rest.to_guard());
            let rest = live_rows(rest);
            // The packages consumed all the producer holds, so the pull adds no key, except the
            // rows of a loop's rounds where the output reads a loop's scope (`reads_a_loop`).
            debug_assert!(
                rest.is_empty()
                    || *loop_beneath
                        && matches!(&rest, Tile::DataFunction { domain_predicate, .. }
                        if rest.within(&Projection::admitting(domain_predicate.clone())).is_ok()),
                "the pull at the finish of a `main` output adds no key, unless it reads a loop's \
                 scope, and then only keys the producer states complete: {rest:?}"
            );
            let merged = answer.take().map(|mut answer| {
                answer.merge(rest.clone());
                *answer
            });
            if *each_package {
                debug_assert!(
                    merged.as_ref().is_none_or(Tile::is_terminal) || rest.is_terminal(),
                    "the answers handed to a `main` output add up to a terminal one: {merged:?}"
                );
                // Handed even with no row where no answer handed before was terminal: it states the
                // output complete, as after a delivery of no key or a key a filter drops.
                if !*handed_terminal {
                    self.sink.process(&rest);
                    Self::hand_terminal(handed_terminal, &**producer);
                }
                break 'handed;
            }
            // Packages merge in the order they finish, so the answer is put in key order once,
            // here.
            let answer = merged.unwrap_or(rest).in_key_order();
            debug_assert!(
                answer.is_terminal(),
                "a `main` output is handed a terminal answer at its finish"
            );
            self.sink.process(&answer);
            Self::hand_terminal(handed_terminal, &**producer);
        }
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

    fn input_released(&self, _: InputId) -> TileGuard {
        Self::reading(&self.producer)
            .as_ref()
            .expect("a sink has subscribed its producer")
            .obsolete_guard()
            .clone()
    }

    fn as_producer(&self) -> Option<&dyn BreakingProducer> {
        None
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;
    use std::sync::RwLock;
    use std::sync::atomic::{AtomicUsize, Ordering};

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
        let (breaker, sink) = sink_over(Tile::Scalar(ColumnValue::Ints(vec![3])));
        breaker.consume_in_pipeline(
            InputId::ONLY,
            breaker.input_tiling(InputId::ONLY).universal_guard(),
        );
        assert_eq!(sink.0.load(Ordering::SeqCst), 1);
        assert!(breaker.input_released(InputId::ONLY).is_universal());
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
        let breaker = SinkBreaker::new(producer, sink.clone());
        let one = Predicate::from_column_value(&Tile::Scalar(ColumnValue::Ints(vec![1])));
        let domain = |keys: Predicate| TileGuard::Function(FunctionGuard::Domain(keys));
        breaker.consume_in_pipeline(InputId::ONLY, domain(one.clone()));
        assert!(
            !breaker.input_released(InputId::ONLY).is_universal(),
            "one package of two"
        );
        breaker.consume_in_pipeline(InputId::ONLY, domain(Predicate::True.minus(&one)));
        assert!(
            breaker.input_released(InputId::ONLY).is_universal(),
            "both packages"
        );
        assert_eq!(sink.0.load(Ordering::SeqCst), 2);
    }

    /// An answer that states nothing complete releases nothing, so the sink is not done.
    #[test]
    fn an_answer_stating_nothing_releases_nothing() {
        let tiling = Tiling::cells(Extent::Base(BaseType::Int));
        let (breaker, sink) = sink_over(tiling.empty_tile());
        breaker.consume_in_pipeline(
            InputId::ONLY,
            breaker.input_tiling(InputId::ONLY).universal_guard(),
        );
        assert_eq!(sink.0.load(Ordering::SeqCst), 1);
        assert!(!breaker.input_released(InputId::ONLY).is_universal());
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
        let breaker = SinkBreaker::new(producer, sink.clone());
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
            breaker.input_released(InputId::ONLY)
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
        (SinkBreaker::main(producer, sink.clone()), sink, script)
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
        breaker: SinkBreaker,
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
        assert!(breaker.input_released(InputId::ONLY).is_universal());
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

    /// A `main` output's breaker that hands each package's answer hands each as it consumes it,
    /// then at its finish the answer that states it complete, since none before was terminal.
    #[test]
    fn a_main_output_handing_each_package_hands_its_answers_as_it_consumes_them() {
        let (breaker, sink, script) = main_over();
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
}
