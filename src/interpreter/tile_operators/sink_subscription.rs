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

/// What a finish read can still see after a delivered group's members are released.
#[cfg(debug_assertions)]
#[derive(PartialEq)]
enum DeliveredIdentity {
    Key,
    Tag(crate::ccl::FieldKey),
}

#[cfg(debug_assertions)]
impl DeliveredIdentity {
    fn from_entry(entry: EntryValue) -> Option<Self> {
        match entry {
            EntryValue::Key => Some(Self::Key),
            EntryValue::Tag(tag) => Some(Self::Tag(tag)),
            _ => None,
        }
    }
}

/// One sink subscription, shared by its successive runs and its finish check.
#[derive(Clone)]
pub(crate) struct SinkOutput {
    pub(crate) target: Arc<dyn DataSink>,
    #[cfg(debug_assertions)]
    // shared-state-ok: this sink subscription remembers delivered paths for its debug finish check.
    delivered: Arc<Mutex<HashMap<EntryKey, DeliveredIdentity>>>,
}

impl SinkOutput {
    pub(crate) fn new(target: Arc<dyn DataSink>) -> Self {
        Self {
            target,
            #[cfg(debug_assertions)]
            delivered: Default::default(),
        }
    }

    #[cfg(debug_assertions)]
    fn record(&self, tile: &Tile, release: &TileGuard) {
        let retired = release.whole_keys();
        // A morsel releasing every row it carries adds no identities. Its release can
        // still retire history from earlier morsels, even if this tile has no rows.
        let open_rows = !retired.is_true()
            && tile
                .live_keys()
                .is_none_or(|mut keys| keys.any(|(_, key)| !retired.contains(&key)));
        let entries = open_rows.then(|| completion_view(tile).1);
        let mut delivered = self
            .delivered
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if retired.is_true() {
            delivered.clear();
            return;
        }
        if !retired.is_false() {
            delivered.retain(|(_, path), _| !retired.contains(&path[0]));
        }
        if let Some(entries) = entries {
            for (key, entry) in entries {
                if let Some(outer) = key.1.first()
                    && !retired.contains(outer)
                    && let Some(identity) = DeliveredIdentity::from_entry(entry.value)
                {
                    delivered.insert(key, identity);
                }
            }
        }
    }

    #[cfg(debug_assertions)]
    pub(crate) fn already_delivered(&self, tile: &Tile) -> bool {
        if tile.is_empty() {
            return true;
        }
        let (_, entries) = completion_view(tile);
        let delivered = self
            .delivered
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        entries.into_iter().all(|(path, entry)| {
            DeliveredIdentity::from_entry(entry.value)
                .is_some_and(|identity| delivered.get(&path) == Some(&identity))
        })
    }
}

#[cfg(test)]
impl<T: DataSink + 'static> From<Arc<T>> for SinkOutput {
    fn from(target: Arc<T>) -> Self {
        Self::new(target)
    }
}

/// The subscription is the breaker. Only a main output buffers an answer
/// or needs to remember that a previous delivery was terminal.
pub(crate) enum OutputMode {
    Named,
    Finite(FiniteMain),
    Live(LiveMain),
}

#[derive(Default)]
pub(crate) struct FiniteMain {
    answer: Option<Box<Tile>>,
}

impl FiniteMain {
    fn accept(&mut self, tile: Tile) {
        match &mut self.answer {
            None => self.answer = Some(Box::new(tile)),
            Some(answer) => answer.merge(tile),
        }
    }

    fn finish(&mut self, rest: Tile, target: &dyn DataSink) {
        self.accept(rest);
        let answer = self
            .answer
            .take()
            .expect("finish supplied a final tile")
            .in_key_order();
        debug_assert!(answer.is_terminal(), "the merged main answer is terminal");
        target.process(&answer);
    }
}

#[derive(Default)]
pub(crate) struct LiveMain {
    sent_terminal: bool,
    #[cfg(debug_assertions)]
    delivered: FiniteMain,
}

impl LiveMain {
    fn accept(&mut self, tile: Tile, target: &dyn DataSink) {
        self.sent_terminal |= tile.is_terminal();
        target.process(&tile);
        #[cfg(debug_assertions)]
        self.delivered.accept(tile);
    }

    fn finish(&mut self, rest: Tile, target: &dyn DataSink) {
        #[cfg(debug_assertions)]
        {
            self.delivered.accept(rest.clone());
            let merged = self
                .delivered
                .answer
                .take()
                .expect("finish supplied a final tile");
            debug_assert!(
                merged.is_terminal() || rest.is_terminal(),
                "live main deliveries cover the terminal answer"
            );
        }
        if !self.sent_terminal {
            target.process(&rest);
            self.sent_terminal = true;
        }
    }
}

impl SinkConsumer {
    fn deliver(&self, tile: Tile, _release: &TileGuard) {
        let tile = live_rows(tile);
        #[cfg(debug_assertions)]
        self.sink.record(&tile, _release);
        match &mut *self.output.lock().unwrap_or_else(PoisonError::into_inner) {
            OutputMode::Named => self.sink.target.process(&tile),
            OutputMode::Finite(main) => main.accept(tile),
            OutputMode::Live(main) => main.accept(tile, &*self.sink.target),
        }
    }

    pub(crate) fn main(producer: ProducerSlot, sink: impl Into<SinkOutput>) -> Self {
        Self::with_output(
            producer,
            sink.into(),
            OutputMode::Finite(FiniteMain::default()),
        )
    }

    pub(crate) fn hand_each_morsel(&self) {
        let mut mode = self.output.lock().unwrap_or_else(PoisonError::into_inner);
        assert!(
            matches!(&*mode, OutputMode::Finite(main) if main.answer.is_none()),
            "the planner selects live main before the first delivery"
        );
        *mode = OutputMode::Live(LiveMain::default());
    }

    fn reading(
        producer: &ProducerSlot,
    ) -> std::sync::RwLockReadGuard<'_, Option<Box<dyn TileProducer>>> {
        producer.read().unwrap_or_else(PoisonError::into_inner)
    }
}

impl Breaker for SinkConsumer {
    /// A consume hands the sink what the answer holds and releases it, so a row is handed once. A
    /// `main` output that merges its answers and hands them once, at its finish, publishes
    /// nothing a read before its finish could bring forward.
    ///
    /// Only the dispatcher pulls this subscription.
    fn consume_impl(&self, _: InputId, guard: TileGuard) {
        // `get` and `release` take the producer shared, so workers consume several morsels at
        // once.
        let slot = Self::reading(&self.producer);
        let producer = slot.as_ref().expect("a sink has subscribed its producer");
        let tile = producer.get(guard);
        let release = crate::interpreter::sinks::sink_release(self.sink.target.as_ref(), &tile);
        self.deliver(tile, &release);
        producer.release(release);
    }

    fn finish(&self, _input: InputId, _: &mut Pushes<'_>) {
        let mut output = self.output.lock().unwrap_or_else(PoisonError::into_inner);
        if matches!(*output, OutputMode::Named) {
            return;
        }
        let slot = Self::reading(&self.producer);
        let producer = slot
            .as_ref()
            .expect("a main output has subscribed its producer");
        let rest = crate::interpreter::sinks::terminal_at_finish(&**producer, &self.sink);
        producer.release(rest.to_guard());
        drop(slot);
        let rest = live_rows(rest);
        match &mut *output {
            OutputMode::Finite(main) => main.finish(rest, &*self.sink.target),
            OutputMode::Live(main) => main.finish(rest, &*self.sink.target),
            OutputMode::Named => unreachable!(),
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
    fn sink_over(tile: Tile) -> (SinkConsumer, Arc<Counting>) {
        let tiling = Tiling::cells(Extent::Base(BaseType::Int));
        let (spy, _, _) = ProjectionSpy::new(tile, tiling);
        let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
        let sink = Arc::new(Counting::default());
        (SinkConsumer::over(producer, sink.clone()), sink)
    }

    /// A morsel reaches the sink as the producer's answer at its guard, and the producer is
    /// released at what the answer states.
    #[test]
    fn a_morsel_reaches_the_sink_and_releases_what_it_answered() {
        let (breaker, sink) = sink_over(Tile::Scalar(ColumnValue::Ints(vec![3])));
        breaker.consume_in_pipeline(
            InputId::ONLY,
            breaker.input_tiling(InputId::ONLY).universal_guard(),
        );
        assert_eq!(sink.0.load(Ordering::SeqCst), 1);
        assert!(breaker.input_released(InputId::ONLY).is_universal());
    }

    /// A collection consumed in two morsels is released whole only once both are consumed.
    #[test]
    fn a_collection_is_released_whole_once_every_morsel_is_consumed() {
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
        let breaker = SinkConsumer::over(producer, sink.clone());
        let one = Predicate::from_column_value(&Tile::Scalar(ColumnValue::Ints(vec![1])));
        let domain = |keys: Predicate| TileGuard::Function(FunctionGuard::Domain(keys));
        breaker.consume_in_pipeline(InputId::ONLY, domain(one.clone()));
        assert!(
            !breaker.input_released(InputId::ONLY).is_universal(),
            "one morsel of two"
        );
        breaker.consume_in_pipeline(InputId::ONLY, domain(Predicate::True.minus(&one)));
        assert!(
            breaker.input_released(InputId::ONLY).is_universal(),
            "both morsels"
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
        let breaker = SinkConsumer::over(producer, sink.clone());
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
    fn main_over() -> (SinkConsumer, Arc<Recording>, Arc<RwLock<Tile>>) {
        let tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let (spy, script) = ProjectionSpy::scripted(input(vec![0], through(0)), tiling);
        let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
        let sink = Arc::new(Recording::default());
        (SinkConsumer::main(producer, sink.clone()), sink, script)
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
        breaker: SinkConsumer,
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

    /// A `main` output's breaker merges its morsels' answers and hands them once, at its finish,
    /// with what the producer states complete: a terminal answer.
    #[test]
    fn a_main_output_is_handed_its_merged_answers_at_its_finish() {
        let (breaker, sink, script) = main_over();
        assert_eq!(handed(breaker, &sink, &script), [(vec![0, 2, 3], true)]);
    }

    /// A `main` output's breaker that hands each morsel's answer hands each as it consumes it,
    /// then at its finish the answer that states it complete, since none before was terminal.
    #[test]
    fn a_main_output_handing_each_morsel_hands_its_answers_as_it_consumes_them() {
        let (breaker, sink, script) = main_over();
        breaker.hand_each_morsel();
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

    fn obsolete(producer: &ProducerSlot) -> TileGuard {
        producer
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .as_ref()
            .expect("the producer stays subscribed")
            .obsolete_guard()
    }

    fn finish(breaker: &SinkConsumer) {
        let dispatcher = crate::interpreter::dispatcher::Dispatcher::new(vec![vec![]], 1);
        breaker.finish(
            InputId::ONLY,
            &mut dispatcher.pushes(crate::interpreter::dispatcher::PipelineId(0)),
        );
    }

    /// Consuming the whole collection releases it even when the sink still owes a final
    /// send. Finishing must preserve that send without evaluating the producer again.
    #[test]
    fn finishing_a_fully_released_collection_does_not_pull_it_again() {
        for stream in [false, true] {
            let tile = input(vec![1, 2], Predicate::True);
            let tiling = Tiling::data_function(
                Extent::Base(BaseType::Int),
                Tiling::cells(Extent::Base(BaseType::Int)),
            );
            let (spy, pulls, _) = ProjectionSpy::new(tile.clone(), tiling.clone());
            let slot: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
            let sink = Arc::new(Recording::default());
            let breaker = SinkConsumer::main(slot.clone(), sink.clone());
            if stream {
                breaker.hand_each_morsel();
            }
            breaker.consume_in_pipeline(InputId::ONLY, tiling.universal_guard());
            assert!(obsolete(&slot).is_universal());
            finish(&breaker);
            assert_eq!(sink.0.lock().unwrap().as_slice(), &[tile]);
            assert_eq!(
                pulls.read().unwrap().as_slice(),
                &[tiling.universal_guard()]
            );
        }
    }

    #[test]
    fn finishing_a_scalar_main_sends_the_value_from_its_morsel() {
        let tiling = Tiling::cells(Extent::Base(BaseType::Int));
        let value = Tile::Scalar(ColumnValue::Ints(vec![42]));
        let (spy, pulls, _) = ProjectionSpy::new(value.clone(), tiling.clone());
        let slot: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
        let sink = Arc::new(Recording::default());
        let breaker = SinkConsumer::main(slot, sink.clone());

        breaker.consume_in_pipeline(InputId::ONLY, tiling.universal_guard());
        finish(&breaker);
        assert_eq!(*sink.0.lock().unwrap(), [value]);
        assert_eq!(*pulls.read().unwrap(), [tiling.universal_guard()]);
    }

    #[test]
    fn finishing_one_of_two_readers_does_not_repeat_a_lookup() {
        use crate::interpreter::sinks::{DoneNotifier, SinkConsumer};
        use crate::interpreter::tile_operators::test_helpers::ProjectionSpyOp;

        let int = Extent::Base(BaseType::Int);
        let tiling = Tiling::data_function(int.clone(), Tiling::cells(int));
        let arguments = Constant::collection(input(vec![1, 2], Predicate::True), tiling.clone());
        // Keys 1 and 2 call the function at 10 and 20. Its log sees the actual arguments,
        // before the fan-out can hide a repeated lookup from the sink.
        let (function, lookups, _) =
            ProjectionSpyOp::new(input(vec![10, 20], Predicate::True), tiling.clone());
        let mapped = MapResult::new_at(Arc::new(arguments), Arc::new(function), CurryLevel::new(1));
        let fan = FanOut::new(Arc::new(mapped));
        let mut cx = SubscribeContext::new();
        let mut reader = || {
            fan.slot()
                .subscribe(tiling.empty_guard(), Box::new(|| {}), &mut cx)
        };
        let sink = Arc::new(Recording::default());
        let (mut done, _) = DoneNotifier::create(1);
        let (consumer, slot) = SinkConsumer::new(sink.clone(), done.pop().unwrap());
        *slot.write().unwrap() = Some(reader());
        let other = reader();

        let breaker = &consumer;
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![1]));
        assert_eq!(obsolete(&slot), keys(vec![1]));
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![2]));
        assert_eq!(*lookups.read().unwrap(), [keys(vec![10]), keys(vec![20])]);
        consumer.complete();

        // The debug check can ask the map about the remaining (absent) keys. A release
        // build performs no lookup at all, even an empty one.
        let pulls = lookups.read().unwrap();
        if cfg!(debug_assertions) {
            assert!(pulls[2..].iter().all(TileGuard::is_empty));
        } else {
            assert_eq!(pulls.len(), 2);
        }
        drop(pulls);
        let sent = sink.0.lock().unwrap();
        let [first, second, last] = sent.as_slice() else {
            panic!("expected two morsels and a terminal send: {sent:?}")
        };
        for (morsel, key) in [(first, 1), (second, 2)] {
            assert!(!morsel.is_terminal());
            let Tile::DataFunction {
                domain, codomain, ..
            } = morsel
            else {
                panic!("expected a collection: {morsel:?}")
            };
            assert_eq!(**domain, Tile::Scalar(ColumnValue::Ints(vec![key])));
            assert_eq!(**codomain, Tile::Scalar(ColumnValue::Ints(vec![100 * key])));
        }
        assert!(last.is_terminal() && last.is_empty());
        assert!(
            !other.get(keys(vec![1])).is_empty(),
            "the other reader still holds key 1"
        );
    }

    #[cfg(debug_assertions)]
    fn tagged_group(parent: i64, tag: usize, members: &[i64]) -> Tile {
        Tile::data_function(
            Tile::from_ints(vec![parent]),
            Box::new(Tile::tagged_union(
                vec![crate::ccl::FieldKey::Index(tag)],
                &[0],
                vec![Tile::data_function(
                    Tile::from_ints(members.to_vec()),
                    Box::new(Tile::from_ints(vec![42; members.len()])),
                    Predicate::False,
                    Default::default(),
                )],
            )),
            Predicate::False,
            Default::default(),
        )
    }

    #[cfg(debug_assertions)]
    #[test]
    fn sink_history_recognizes_only_the_delivered_tag_at_its_path() {
        let output = SinkOutput::new(Arc::new(Recording::default()));
        let mut group = tagged_group(10, 0, &[1]);
        let release = group.to_guard();
        assert!(!release.whole_keys().contains(&Value::Int(10)));
        output.record(&group, &release);
        assert!(
            !output.already_delivered(&group),
            "a remaining payload is undelivered"
        );
        group.remove_guarded(release);
        group.compact();
        group.map_level_predicates(&mut |_, _| Predicate::True);
        assert!(!group.is_empty());
        assert!(output.already_delivered(&group));
        assert!(!output.already_delivered(&tagged_group(10, 1, &[])));
        assert!(!output.already_delivered(&tagged_group(11, 0, &[])));
    }

    #[cfg(debug_assertions)]
    #[test]
    fn sink_history_retires_groups_as_their_outer_keys_are_released() {
        let output = SinkOutput::new(Arc::new(Recording::default()));
        let open = tagged_group(0, 0, &[1]);
        output.record(&open, &open.to_guard());
        for key in 1..=64 {
            let group = tagged_group(key, 0, &[1]);
            output.record(&group, &group.to_guard());
            output.record(&group, &keys(vec![key]));
            assert!(!output.already_delivered(&tagged_group(key, 0, &[])));
            assert_eq!(
                output.delivered.lock().unwrap().len(),
                1,
                "only the open group's tag remains"
            );
        }
        assert!(output.already_delivered(&tagged_group(0, 0, &[])));
        output.record(
            &open,
            &TileGuard::Function(FunctionGuard::Domain(Predicate::True)),
        );
        assert!(output.delivered.lock().unwrap().is_empty());
    }

    #[cfg(debug_assertions)]
    fn finish_after_delivering_one_group(unseen: bool) {
        use crate::interpreter::sinks::{DoneNotifier, SinkConsumer};
        let int = Extent::Base(BaseType::Int);
        let tiling = Tiling::data_function(
            int.clone(),
            Tiling::data_function(int.clone(), Tiling::cells(int)),
        );
        let group = |parents: Vec<i64>, closed| {
            let starts = (0..parents.len()).collect();
            Tile::data_function(
                Tile::from_ints(parents),
                Box::new(Tile::grouped(
                    starts,
                    Tile::from_ints(vec![1]),
                    Box::new(Tile::from_ints(vec![42])),
                    Predicate::False,
                    Default::default(),
                )),
                closed,
                Default::default(),
            )
        };
        let (spy, script) =
            ProjectionSpy::scripted(group(vec![10], Predicate::False), tiling.clone());
        let sink = Arc::new(Recording::default());
        let (mut done, _) = DoneNotifier::create(1);
        let (consumer, slot) = SinkConsumer::new(sink.clone(), done.pop().unwrap());
        *slot.write().unwrap() = Some(Box::new(spy));
        let member = Projection::keys_at(
            CurryLevel::new(1),
            Predicate::exactly(&[Value::Int(10), Value::Int(1)]),
        )
        .guard(&tiling);
        let breaker = &consumer;
        breaker.consume_in_pipeline(InputId::ONLY, member.clone());
        assert!(obsolete(&slot).subsumes(&member));
        assert!(!obsolete(&slot).covers_path(&[Value::Int(10)]));
        assert_eq!(
            sink.0.lock().unwrap()[0].paths_at(CurryLevel::new(1)),
            [vec![Value::Int(10), Value::Int(1)]]
        );
        *script.write().unwrap() = group(
            if unseen { vec![10, 11] } else { vec![10] },
            Predicate::True,
        );
        consumer.complete();
        let deliveries = sink.0.lock().unwrap();
        assert_eq!(deliveries.len(), 2);
        assert!(deliveries[1].is_empty() && deliveries[1].is_terminal());
    }

    #[cfg(debug_assertions)]
    #[test]
    fn finishing_accepts_a_delivered_group_after_its_member_is_released() {
        finish_after_delivering_one_group(false);
    }

    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "undelivered collection rows at finish")]
    fn finishing_rejects_an_unseen_empty_group_beside_a_delivered_group() {
        finish_after_delivering_one_group(true);
    }

    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "undelivered collection rows at finish")]
    fn finishing_a_sink_detects_a_missing_morsel() {
        let int = Extent::Base(BaseType::Int);
        let tiling = Tiling::data_function(int.clone(), Tiling::cells(int));
        let (producer, _, _) = ProjectionSpy::new(input(vec![1, 2], Predicate::True), tiling);
        producer.release(keys(vec![1]));
        crate::interpreter::sinks::terminal_at_finish(
            &producer,
            &SinkOutput::new(Arc::new(Counting::default())),
        );
    }
}
