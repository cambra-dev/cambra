//! A sink as a pipeline breaker, for `crate::interpreter::dispatcher::run_program`.
//! See `src/interpreter/design-dispatcher.md`, "Running a compiled program".

use crate::interpreter::Tile;
#[cfg(test)]
use crate::interpreter::tile_operators::test_helpers::ConsumeInPipeline as _;
use std::sync::Arc;
use std::sync::PoisonError;

use super::*;
use crate::interpreter::DataSink;
use crate::interpreter::sinks::{Completion, ProducerSlot, live_rows};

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

/// A finite main keeps its answer until the recipient accepts it.
/// Debug builds also check live coverage against the union of deliveries.
#[derive(Default)]
struct MainAnswer {
    // shared-state-ok: output buffering belongs to this sink alone.
    tile: Mutex<Option<Tile>>,
}
impl MainAnswer {
    fn append(&self, tile: &Tile) {
        let mut held = self.tile.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(answer) = held.as_mut() {
            answer.merge(tile.clone());
        } else {
            *held = Some(tile.clone());
        }
    }

    /// Finish runs after the last morsel. The remainder closes levels without adding rows,
    /// so a retry can apply it again to the saved answer.
    fn finish(&self, rest: Option<&Tile>, deliver: impl FnOnce(&Tile)) {
        if let Some(tile) = rest {
            self.append(tile);
        }
        let answer = self
            .tile
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .take()
            .expect("main receives a morsel or a terminal remainder");
        if let Err(panic) =
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| deliver(&answer)))
        {
            *self.tile.lock().unwrap_or_else(PoisonError::into_inner) = Some(answer);
            std::panic::resume_unwind(panic);
        }
    }
}

struct FiniteMain {
    target: Arc<dyn DataSink>,
    answer: MainAnswer,
}
impl DataSink for FiniteMain {
    fn process(&self, tile: &Tile) {
        self.answer.append(tile);
    }
    fn finish(&self, rest: Option<&Tile>) {
        self.answer.finish(rest, |answer| {
            debug_assert!(answer.is_terminal(), "the merged main answer is terminal");
            self.target.finish(Some(&answer.in_key_order()));
        });
    }
    fn consumes_whole_rows(&self) -> bool {
        self.target.consumes_whole_rows()
    }
}

struct LiveMain {
    target: Arc<dyn DataSink>,
    sent_terminal: std::sync::atomic::AtomicBool,
    #[cfg(debug_assertions)]
    delivered: MainAnswer,
}
impl DataSink for LiveMain {
    fn process(&self, tile: &Tile) {
        self.target.process(tile);
        #[cfg(debug_assertions)]
        self.delivered.append(tile);
        if tile.is_terminal() {
            self.sent_terminal
                .store(true, std::sync::atomic::Ordering::Release);
        }
    }
    fn finish(&self, rest: Option<&Tile>) {
        let remaining = rest.filter(|_| {
            !self
                .sent_terminal
                .load(std::sync::atomic::Ordering::Acquire)
        });
        #[cfg(debug_assertions)]
        self.delivered.finish(remaining, |answer| {
            assert!(
                answer.is_terminal() || remaining.is_some_and(Tile::is_terminal),
                "live main deliveries cover the terminal answer"
            );
            self.target.finish(remaining);
        });
        #[cfg(not(debug_assertions))]
        self.target.finish(remaining);
    }
    fn consumes_whole_rows(&self) -> bool {
        self.target.consumes_whole_rows()
    }
}

impl SinkConsumer {
    fn deliver(&self, tile: Tile, _release: &TileGuard) {
        let tile = live_rows(tile);
        self.sink.target.process(&tile);
        #[cfg(debug_assertions)]
        self.sink.record(&tile, _release);
    }
    pub(crate) fn main(producer: ProducerSlot, sink: impl Into<SinkOutput>, live: bool) -> Self {
        let mut sink = sink.into();
        let target = sink.target;
        sink.target = if live {
            Arc::new(LiveMain {
                target,
                sent_terminal: Default::default(),
                #[cfg(debug_assertions)]
                delivered: Default::default(),
            })
        } else {
            Arc::new(FiniteMain {
                target,
                answer: Default::default(),
            })
        };
        Self::with_output(producer, sink, Completion::AtFinish)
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
    fn consume(
        &self,
        _: InputId,
        guard: TileGuard,
        layout: crate::interpreter::dispatcher::OutputLayout,
    ) -> Deltas {
        let deltas = layout.deltas();
        // `get` and `release` take the producer shared, so workers consume several morsels at
        // once.
        let slot = Self::reading(&self.producer);
        let producer = slot.as_ref().expect("a sink has subscribed its producer");
        // A release can overtake a queued notification. Pull only the portion
        // this subscription can still consume.
        let released = producer.obsolete_guard();
        let guard = if released.is_empty() {
            guard
        } else {
            guard_minus(&guard, &released)
        };
        if guard.is_empty() {
            return deltas;
        }
        let tile = producer.get(guard);
        let release = crate::interpreter::sinks::sink_release(self.sink.target.as_ref(), &tile);
        let id = producer.producer_id();
        drop(slot);
        // An empty answer can establish a new gap or close a collection.
        if !tile.is_empty() || !release.is_empty() || tile.is_terminal() {
            self.deliver(tile, &release);
        }
        self.release_delivery(id, release);
        deltas
    }

    fn finish(&self, _input: InputId, _: &mut Deltas) {
        self.finish_pipeline();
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
            .into_inner()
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
        let (breaker, sink) = sink_over(Tile::Scalar(ColumnValue::ints(vec![3])));
        breaker.consume_in_pipeline(
            InputId::ONLY,
            breaker.input_tiling(InputId::ONLY).universal_guard(),
        );
        assert_eq!(sink.0.load(Ordering::SeqCst), 1);
        assert!(breaker.input_released(InputId::ONLY).is_universal());
    }

    #[test]
    fn named_sink_callbacks_can_run_concurrently() {
        use std::sync::mpsc;
        use std::time::Duration;

        struct Rendezvous(mpsc::Sender<mpsc::Sender<()>>);
        impl DataSink for Rendezvous {
            fn process(&self, _: &Tile) {
                let (resume, wait) = mpsc::channel();
                self.0.send(resume).unwrap();
                wait.recv_timeout(Duration::from_secs(5))
                    .expect("one named sink callback can wait for another");
            }
        }

        let (entered, calls) = mpsc::channel();
        let consumer =
            SinkConsumer::over(Arc::new(RwLock::new(None)), Arc::new(Rendezvous(entered)));
        std::thread::scope(|scope| {
            for key in [1, 2] {
                let sink = &consumer;
                scope.spawn(move || {
                    sink.deliver(input(vec![key], Predicate::False), &keys(vec![key]))
                });
            }
            let first = calls.recv_timeout(Duration::from_secs(5)).unwrap();
            let second = calls.recv_timeout(Duration::from_secs(5)).unwrap();
            first.send(()).unwrap();
            second.send(()).unwrap();
        });
    }

    /// A collection consumed in two morsels is released whole only once both are consumed.
    #[test]
    fn a_collection_is_released_whole_once_every_morsel_is_consumed() {
        let tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::ints(vec![1, 2])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 20]))),
            Predicate::True,
            bit_set::BitSet::new(),
        );
        let (spy, _, _) = ProjectionSpy::new(tile, tiling);
        let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
        let sink = Arc::new(Counting::default());
        let breaker = SinkConsumer::over(producer, sink.clone());
        let one = Predicate::from_column_value(&Tile::Scalar(ColumnValue::ints(vec![1])));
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
    fn an_unknown_scalar_neither_calls_the_sink_nor_advances_release() {
        let tiling = Tiling::cells(Extent::Base(BaseType::Int));
        let (breaker, sink) = sink_over(tiling.empty_tile());
        breaker.consume_in_pipeline(
            InputId::ONLY,
            breaker.input_tiling(InputId::ONLY).universal_guard(),
        );
        assert_eq!(sink.0.load(Ordering::SeqCst), 0);
        assert!(!breaker.input_released(InputId::ONLY).is_universal());
    }

    #[test]
    fn a_wider_sink_request_keeps_the_unreleased_field_of_a_row() {
        let scalar = Tiling::cells(Extent::Base(BaseType::Int));
        let tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::Record([("a".into(), scalar.clone()), ("b".into(), scalar)].into()),
        );
        let row = Tile::data_function(
            Tile::from_ints(vec![7]),
            Box::new(Tile::record(
                [
                    ("a".into(), Tile::from_ints(vec![17])),
                    ("b".into(), Tile::from_ints(vec![29])),
                ]
                .into(),
            )),
            Predicate::False,
            Default::default(),
        );
        let field = |name| {
            Projection::within(
                CurryLevel::OUTERMOST,
                Predicate::point(Value::int(7)),
                Projection::of_field(name, Projection::Everything),
            )
            .guard(&tiling)
        };
        let (spy, _, _) = ProjectionSpy::new(row, tiling.clone());
        let sink = Arc::new(Recording::default());
        let breaker = SinkConsumer::over(Arc::new(RwLock::new(Some(Box::new(spy)))), sink.clone());
        breaker.consume_in_pipeline(InputId::ONLY, field("a"));
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![7]));
        let handed = sink.0.lock().unwrap();
        assert_eq!(handed.len(), 2);
        for (tile, name) in handed.iter().zip(["a", "b"]) {
            let actual = tile.to_guard();
            let expected = field(name);
            assert!(
                actual.subsumes(&expected) && expected.subsumes(&actual),
                "the sink receives only field {name}: {actual:?}"
            );
        }
    }

    #[test]
    fn a_tagged_collection_can_grow_after_its_first_member_is_released() {
        use crate::{ccl::TagMap, interpreter::UnionArm};
        let int = Extent::Base(BaseType::Int);
        let tiling = Tiling::data_function(
            int.clone(),
            Tiling::Union(TagMap::from_positional(vec![Tiling::data_function(
                int.clone(),
                Tiling::cells(int),
            )])),
        );
        let row = |k| {
            Tile::data_function(
                Tile::from_ints(vec![7]),
                Box::new(Tile::Union(TagMap::from_positional(vec![UnionArm {
                    rows: vec![0],
                    tile: Tile::grouped(
                        vec![0],
                        Tile::from_ints(vec![k]),
                        Box::new(Tile::from_ints(vec![10 * k])),
                        Predicate::False,
                        Default::default(),
                    ),
                }]))),
                Predicate::False,
                Default::default(),
            )
        };
        let (spy, script) = ProjectionSpy::scripted(row(1), tiling);
        let sink = Arc::new(Recording::default());
        let breaker = SinkConsumer::over(Arc::new(RwLock::new(Some(Box::new(spy)))), sink.clone());
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![7]));
        *script.write().unwrap() = row(2);
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![7]));
        assert_eq!(*sink.0.lock().unwrap(), vec![row(1), row(2)]);
    }

    #[test]
    fn closing_a_row_after_releasing_a_member_keeps_its_end() {
        let int = Extent::Base(BaseType::Int);
        let tiling = Tiling::data_function(
            int.clone(),
            Tiling::data_function(int.clone(), Tiling::cells(int)),
        );
        let row = Tile::data_function(
            Tile::from_ints(vec![10]),
            Box::new(Tile::grouped(
                vec![0],
                Tile::from_ints(vec![1]),
                Box::new(Tile::from_ints(vec![42])),
                Predicate::True,
                Default::default(),
            )),
            Predicate::False,
            Default::default(),
        );
        let (spy, _, _) = ProjectionSpy::new(row, tiling.clone());
        let sink = Arc::new(Recording::default());
        let breaker = SinkConsumer::over(Arc::new(RwLock::new(Some(Box::new(spy)))), sink.clone());
        let member = Projection::keys_at(
            CurryLevel::new(1),
            Predicate::exactly(&[Value::int(10), Value::int(1)]),
        )
        .guard(&tiling);
        breaker.consume_in_pipeline(InputId::ONLY, member);
        assert!(
            !breaker
                .input_released(InputId::ONLY)
                .covers_path(&[Value::int(10)])
        );
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![10]));
        assert!(
            breaker
                .input_released(InputId::ONLY)
                .covers_path(&[Value::int(10)]),
            "the row closes when its remaining positions arrive"
        );
        let handed = sink.0.lock().unwrap();
        assert_eq!(handed.len(), 2);
        assert!(
            handed[1].paths_at(CurryLevel::new(1)).is_empty(),
            "the closing delivery never repeats the member"
        );
    }

    #[test]
    fn a_wider_sink_request_delivers_a_fresh_gap_and_still_finishes() {
        let int = Extent::Base(BaseType::Int);
        let tiling = Tiling::data_function(int.clone(), Tiling::cells(int));
        let (spy, _, _) = ProjectionSpy::new(input(vec![], Predicate::True), tiling.clone());
        let sink = Arc::new(Recording::default());
        let breaker = SinkConsumer::over(Arc::new(RwLock::new(Some(Box::new(spy)))), sink.clone());
        for guard in [
            keys(vec![7]),
            keys(vec![7, 8]),
            tiling.universal_guard(),
            tiling.universal_guard(),
        ] {
            breaker.consume_in_pipeline(InputId::ONLY, guard);
        }
        assert!(breaker.input_released(InputId::ONLY).is_universal());
        breaker.complete();
        let handed = sink.0.lock().unwrap();
        assert_eq!(handed[1].to_guard(), keys(vec![8]));
        assert_eq!(
            handed.len(),
            4,
            "three new regions and the terminal callback"
        );
        assert!(handed.last().unwrap().is_terminal());
    }

    #[test]
    fn a_repeated_pull_after_a_gap_never_repeats_the_callback() {
        let tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let answer = input(vec![], Predicate::point(Value::int(7)));
        let (spy, script) = ProjectionSpy::scripted(answer, tiling);
        let pulled = spy.pulled.clone();
        let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
        let sink = Arc::new(Recording::default());
        let breaker = SinkConsumer::over(producer, sink.clone());
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![7]));
        assert_eq!(breaker.input_released(InputId::ONLY), keys(vec![7]));
        *script.write().unwrap() = input(vec![], Predicate::False);
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![7]));
        assert_eq!(
            pulled.read().unwrap().len(),
            1,
            "a fully released request avoids a second pull"
        );
        *script.write().unwrap() = input(vec![8], Predicate::point(Value::int(8)));
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![7, 8]));
        assert_eq!(
            pulled.read().unwrap().as_slice(),
            &[keys(vec![7]), keys(vec![8])],
            "a partial overlap pulls only the live key"
        );
        assert_eq!(breaker.input_released(InputId::ONLY), keys(vec![7, 8]));
        let handed = sink.0.lock().unwrap();
        assert_eq!(
            handed.len(),
            2,
            "the sink observes the gap and the fresh row once each"
        );
        assert!(handed[0].is_empty());
        assert_eq!(handed[0].to_guard(), keys(vec![7]));
        assert!(
            !handed[1].is_empty(),
            "the second pull delivers the fresh row"
        );
        assert_eq!(handed[1].to_guard(), keys(vec![8]));
    }

    #[test]
    fn a_repeated_pull_after_a_gap_in_a_memo_never_repeats_the_callback() {
        let tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let answer = input(vec![], Predicate::point(Value::int(7)));
        let memo = MemoProducer::over(
            Box::new(TestTileProducer::new(answer, tiling.clone())),
            &tiling,
        );
        memo.consume_in_pipeline(InputId::ONLY, tiling.universal_guard());
        let producer: ProducerSlot = Arc::new(RwLock::new(Some(share_breaker(memo))));
        let sink = Arc::new(Recording::default());
        let breaker = SinkConsumer::over(producer, sink.clone());
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![7]));
        assert_eq!(breaker.input_released(InputId::ONLY), keys(vec![7]));
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![7]));
        // The wider request still needs key 8, but the only decided gap is key 7.
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![7, 8]));
        assert_eq!(breaker.input_released(InputId::ONLY), keys(vec![7]));
        let handed = sink.0.lock().unwrap();
        assert_eq!(handed.len(), 1, "the sink observes a decided gap once");
        assert!(handed[0].is_empty());
        assert_eq!(handed[0].to_guard(), keys(vec![7]));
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
            Tile::Scalar(ColumnValue::ints(vec![1, 2, 3])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 20, 30]))),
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
            Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 3]))),
            "{handed:?}"
        );
        assert!(deleted.is_empty(), "{handed:?}");
        let TileGuard::Function(FunctionGuard::Domain(released)) =
            breaker.input_released(InputId::ONLY)
        else {
            panic!("a collection's release names its keys")
        };
        assert!(released.contains(&Value::int(2)), "{released:?}");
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
    fn main_over(live: bool) -> (SinkConsumer, Arc<Recording>, Arc<RwLock<Tile>>) {
        let tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let (spy, script) = ProjectionSpy::scripted(input(vec![0], through(0)), tiling);
        let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
        let sink = Arc::new(Recording::default());
        (
            SinkConsumer::main(producer, sink.clone(), live),
            sink,
            script,
        )
    }

    fn input(keys: Vec<i64>, complete: Predicate) -> Tile {
        let values = keys.iter().map(|key| key * 10).collect();
        Tile::data_function(
            Tile::Scalar(ColumnValue::ints(keys)),
            Box::new(Tile::Scalar(ColumnValue::ints(values))),
            complete,
            bit_set::BitSet::new(),
        )
    }

    fn keys(keys: Vec<i64>) -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(Predicate::from_column_value(
            &Tile::Scalar(ColumnValue::ints(keys)),
        )))
    }

    fn through(key: i64) -> Predicate {
        Predicate::at_or_below(Value::int(key))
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
            &mut dispatcher.deltas(crate::interpreter::dispatcher::PipelineId(0)),
        );
        assert!(breaker.input_released(InputId::ONLY).is_universal());
        let handed = sink.0.lock().expect("no hand-off panics");
        handed
            .iter()
            .map(|tile| match tile {
                Tile::DataFunction { domain, .. } => (
                    match domain.as_ref() {
                        Tile::Scalar(ColumnValue::Ints(keys)) => keys.as_small().unwrap().to_vec(),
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
        let (breaker, sink, script) = main_over(false);
        assert_eq!(handed(breaker, &sink, &script), [(vec![0, 2, 3], true)]);
    }

    /// A `main` output's breaker that hands each morsel's answer hands each as it consumes it,
    /// then at its finish the answer that states it complete, since none before was terminal.
    #[test]
    fn a_main_output_handing_each_morsel_hands_its_answers_as_it_consumes_them() {
        let (breaker, sink, script) = main_over(true);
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
            .into_inner()
    }

    fn finish(breaker: &SinkConsumer) {
        let dispatcher = crate::interpreter::dispatcher::Dispatcher::new(vec![vec![]], 1);
        breaker.finish(
            InputId::ONLY,
            &mut dispatcher.deltas(crate::interpreter::dispatcher::PipelineId(0)),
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
            let breaker = SinkConsumer::main(slot.clone(), sink.clone(), stream);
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
    fn terminal_callbacks_can_borrow_the_slot_and_retry_a_failure() {
        struct Flush {
            slot: ProducerSlot,
            calls: AtomicUsize,
            live: bool,
        }
        impl DataSink for Flush {
            fn process(&self, tile: &Tile) {
                assert!(self.live && tile.is_terminal());
                assert!(
                    self.slot.try_write().is_ok(),
                    "a streaming callback can borrow its producer slot"
                );
            }
            fn finish(&self, rest: Option<&Tile>) {
                assert!(
                    self.slot.try_write().is_ok(),
                    "a terminal callback can borrow its producer slot"
                );
                if self.calls.fetch_add(1, Ordering::SeqCst) == 0 {
                    panic!("the first flush failed")
                }
                if self.live {
                    assert!(rest.is_none(), "terminal data was already streamed");
                } else {
                    assert_eq!(
                        rest,
                        Some(&input(vec![1], Predicate::True)),
                        "a failed flush preserves the buffered answer"
                    );
                }
            }
        }
        for live in [false, true] {
            let tiling = Tiling::data_function(
                Extent::Base(BaseType::Int),
                Tiling::cells(Extent::Base(BaseType::Int)),
            );
            let (spy, _, _) = ProjectionSpy::new(input(vec![1], Predicate::True), tiling.clone());
            let slot: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
            let sink = Arc::new(Flush {
                slot: slot.clone(),
                calls: AtomicUsize::new(0),
                live,
            });
            let consumer = SinkConsumer::main(slot, sink.clone(), live);
            consumer.consume_in_pipeline(InputId::ONLY, tiling.universal_guard());
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| finish(&consumer)))
                    .is_err()
            );
            finish(&consumer);
            finish(&consumer);
            assert_eq!(
                sink.calls.load(Ordering::SeqCst),
                2,
                "only a successful reconciliation suppresses future calls"
            );
        }
    }

    #[test]
    fn empty_main_finishes_once_in_both_modes() {
        for live in [false, true] {
            let (consumer, sink, script) = main_over(live);
            *script.write().unwrap() = input(vec![], Predicate::True);
            finish(&consumer);
            finish(&consumer);
            let sent = sink.0.lock().unwrap();
            assert!(
                sent.len() == 1 && sent[0].is_empty() && sent[0].is_terminal(),
                "an empty main has one terminal delivery"
            );
        }
    }

    #[test]
    fn a_failed_live_callback_leaves_the_delivery_unreleased() {
        struct Refuse;
        impl DataSink for Refuse {
            fn process(&self, _: &Tile) {
                panic!("the sink refused its morsel")
            }
        }
        let (reader, _, _) = ProjectionSpy::new(
            input(vec![1], Predicate::True),
            Tiling::data_function(
                Extent::Base(BaseType::Int),
                Tiling::cells(Extent::Base(BaseType::Int)),
            ),
        );
        let slot: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(reader))));
        let consumer = SinkConsumer::main(slot.clone(), Arc::new(Refuse), true);
        let refused = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            consumer.consume_in_pipeline(InputId::ONLY, keys(vec![1]))
        }));
        assert!(
            refused.is_err() && obsolete(&slot).is_empty(),
            "a failed delivery never releases its input"
        );
    }

    #[test]
    fn named_sink_reconciles_and_signals_only_after_the_run() {
        let sink = Arc::new(Recording::default());
        let (mut done, rx) = crate::interpreter::sinks::DoneNotifier::create(1);
        let (consumer, slot) = SinkConsumer::new(sink.clone(), done.pop().unwrap());
        let (reader, _, _) = ProjectionSpy::new(
            input(vec![], Predicate::True),
            Tiling::data_function(
                Extent::Base(BaseType::Int),
                Tiling::cells(Extent::Base(BaseType::Int)),
            ),
        );
        *slot.write().unwrap() = Some(Box::new(reader));
        finish(&consumer);
        assert!(sink.0.lock().unwrap().is_empty() && rx.try_recv().is_err());
        consumer.complete();
        consumer.complete();
        assert_eq!(sink.0.lock().unwrap().len(), 1);
        assert!(rx.try_recv().is_ok() && rx.try_recv().is_err());
    }

    #[test]
    fn finishing_a_scalar_main_sends_the_value_from_its_morsel() {
        let tiling = Tiling::cells(Extent::Base(BaseType::Int));
        let value = Tile::Scalar(ColumnValue::ints(vec![42]));
        let (spy, pulls, _) = ProjectionSpy::new(value.clone(), tiling.clone());
        let slot: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
        let sink = Arc::new(Recording::default());
        let breaker = SinkConsumer::main(slot, sink.clone(), false);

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
            assert_eq!(**domain, Tile::Scalar(ColumnValue::ints(vec![key])));
            assert_eq!(**codomain, Tile::Scalar(ColumnValue::ints(vec![100 * key])));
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
        assert!(!release.whole_keys().contains(&Value::int(10)));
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
            Predicate::exactly(&[Value::int(10), Value::int(1)]),
        )
        .guard(&tiling);
        let breaker = &consumer;
        breaker.consume_in_pipeline(InputId::ONLY, member.clone());
        assert!(obsolete(&slot).subsumes(&member));
        assert!(!obsolete(&slot).covers_path(&[Value::int(10)]));
        assert_eq!(
            sink.0.lock().unwrap()[0].paths_at(CurryLevel::new(1)),
            [vec![Value::int(10), Value::int(1)]]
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
        producer.release(keys(vec![1]).into());
        crate::interpreter::sinks::terminal_at_finish(
            &producer,
            &SinkOutput::new(Arc::new(Counting::default())),
        );
    }
}
