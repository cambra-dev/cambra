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
        // A package releasing every row it carries adds no identities. Its release can
        // still retire history from earlier packages, even if this tile has no rows.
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

/// The pipeline breaker of a sink or a `main` output: it consumes a package by pulling the
/// producer at the package's guard, releasing what the answer states, and handing the answer
/// to the sink ([`Hands`]). No
/// pipeline reads it, so it is no producer: it offers nothing and pushes nothing.
///
/// A package's answer states only its own region complete, so it is terminal only where the
/// package is the producer's whole input. The sink is done once its producer is released whole
/// ([`input_released`]), however many packages that took.
///
/// [`input_released`]: Breaker::input_released
pub(crate) struct SinkBreaker {
    producer: ProducerSlot,
    sink: SinkOutput,
    // shared-state-ok: the sink breaker's own state at the I/O boundary, which each consume changes
    // through `&self`; nothing reads it back into the graph.
    hands: Mutex<Hands>,
}

/// When a [`SinkBreaker`] hands its sink what it pulled.
enum Hands {
    /// Each package's answer, as the package is consumed: a sink output's breaker.
    EachPackage,
    /// A `main` output's breaker, whose driver prints each answer. At finish it hands the
    /// driver the terminal answer.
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
        /// Whether an answer handed so far was terminal.
        handed_terminal: bool,
    },
}

impl SinkBreaker {
    /// Hand `tile` to the sink, or merge it into the `main` output's answer, without the rows it
    /// marks deleted ([`live_rows`]).
    fn deliver(&self, tile: Tile, _release: &TileGuard) {
        let tile = live_rows(tile);
        #[cfg(debug_assertions)]
        self.sink.record(&tile, _release);
        match &mut *self.hands.lock().unwrap_or_else(PoisonError::into_inner) {
            Hands::EachPackage => self.sink.target.process(&tile),
            Hands::Main {
                each_package,
                answer,
                handed_terminal,
                ..
            } => {
                if *each_package {
                    *handed_terminal |= tile.is_terminal();
                    self.sink.target.process(&tile);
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
    pub(crate) fn new(producer: ProducerSlot, sink: impl Into<SinkOutput>) -> Self {
        Self {
            producer,
            sink: sink.into(),
            hands: Mutex::new(Hands::EachPackage),
        }
    }

    /// The breaker of a `main` output, which hands what it pulls of `producer` to `sink` once, at
    /// its finish ([`Hands::Main`]).
    pub(crate) fn main(producer: ProducerSlot, sink: impl Into<SinkOutput>) -> Self {
        Self {
            producer,
            sink: sink.into(),
            hands: Mutex::new(Hands::Main {
                each_package: false,
                answer: None,
                handed_terminal: false,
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
        let tile = producer.get(guard);
        let release = crate::interpreter::sinks::sink_release(self.sink.target.as_ref(), &tile);
        self.deliver(tile, &release);
        producer.release(release);
    }

    fn finish(&self, _input: InputId, _: &mut Pushes<'_>) {
        let Hands::Main {
            each_package,
            answer,
            handed_terminal,
        } = &mut *self.hands.lock().unwrap_or_else(PoisonError::into_inner)
        else {
            return;
        };
        let slot = Self::reading(&self.producer);
        let producer = slot.as_ref().expect("a sink has subscribed its producer");
        let rest = crate::interpreter::sinks::terminal_at_finish(&**producer, &self.sink);
        producer.release(rest.to_guard());
        let rest = live_rows(rest);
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
                self.sink.target.process(&rest);
            }
            return;
        }
        // Packages merge in the order they finish, so the answer is put in key order once, here.
        let answer = merged.unwrap_or(rest).in_key_order();
        debug_assert!(
            answer.is_terminal(),
            "a `main` output is handed a terminal answer at its finish"
        );
        self.sink.target.process(&answer);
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

    #[rstest::rstest]
    #[case::column_has_not_arrived(false, false)]
    #[case::sibling_has_its_payload(true, false)]
    #[case::live_keys_cell_was_released(true, true)]
    fn sink_projects_a_partially_arrived_field(
        #[case] sibling_ready: bool,
        #[case] first_is_live: bool,
    ) {
        use crate::interpreter::tile_operators::test_helpers::ProjectionSpyOp;
        let uint = Extent::Base(BaseType::UInt);
        let fields = Tiling::Record(
            [
                ("keep".into(), Tiling::cells(Extent::Base(BaseType::Bool))),
                ("payload".into(), Tiling::cells(Extent::Base(BaseType::Int))),
            ]
            .into(),
        );
        let tiling = Tiling::data_function(uint.clone(), Tiling::data_function(uint, fields));
        // Key 7 occurs in two groups. The first group has no payload cell.
        let payload = if sibling_ready { vec![42] } else { vec![] };
        let rows = Tile::Record {
            fields: [
                (
                    "keep".into(),
                    Tile::Scalar(ColumnValue::Bools(vec![first_is_live, true])),
                ),
                (
                    "payload".into(),
                    Tile::from_ints(if first_is_live {
                        vec![17, 42]
                    } else {
                        payload.clone()
                    }),
                ),
            ]
            .into(),
            absent: if sibling_ready && !first_is_live {
                [("payload".into(), [0].into_iter().collect())].into()
            } else {
                Default::default()
            },
        };
        let members = Tile::grouped(
            vec![0, 1],
            Tile::from_uints(vec![7, 7]),
            Box::new(rows),
            Predicate::False,
            Default::default(),
        );
        let mut input = Tile::data_function(
            Tile::from_uints(vec![1, 2]),
            Box::new(members),
            Predicate::False,
            Default::default(),
        );
        if first_is_live {
            let path = Predicate::exactly(&[Value::UInt(1), Value::UInt(7)]);
            input.remove_guarded(
                CurryLevel::new(2).wrap_guard(TileGuard::Record(
                    [
                        ("keep".into(), TileGuard::Scalar(Predicate::False)),
                        (
                            "payload".into(),
                            TileGuard::Scalar(Predicate::qualified(path, Predicate::True)),
                        ),
                    ]
                    .into(),
                )),
            );
        }
        let (source, _, releases) = ProjectionSpyOp::new(input, tiling);
        let filter = Filter::over_column(Arc::new(source), vec!["keep".into()], CurryLevel::new(1));
        let selected = Arc::new(SelectField::new(Arc::new(filter), "payload"));
        let all = selected.tiling().universal_guard();
        let subscribe = || {
            selected
                .clone()
                .subscribe(all.clone(), Box::new(|| {}), &mut SubscribeContext::new())
        };
        let mut reader = subscribe();
        let answer = reader.read_in_pipeline(all.clone());
        let Tile::DataFunction {
            deleted,
            domain_predicate,
            ..
        } = answer.values_at(CurryLevel::new(1))
        else {
            unreachable!()
        };
        assert_eq!(deleted.contains(0), !first_is_live);
        assert_eq!(deleted.len(), usize::from(!first_is_live));
        if sibling_ready {
            let Tile::Sparse { absent, cells } = answer.deepest_values() else {
                panic!("projecting the field keeps its packed cells and their row mapping");
            };
            assert_eq!(absent.iter().collect::<Vec<_>>(), [0]);
            assert_eq!(**cells, Tile::from_ints(vec![42]));
        } else {
            assert_eq!(*answer.deepest_values(), Tile::from_ints(vec![]));
        }
        assert!(domain_predicate.is_false());
        assert!(answer.level_statement().is_false());
        let groups = match (first_is_live, sibling_ready) {
            (true, _) => vec![2],
            (false, true) => vec![1, 2],
            (false, false) => vec![1],
        };
        let expected = CurryLevel::new(1).wrap_guard(TileGuard::Function(FunctionGuard::Domain(
            Predicate::qualified(
                Predicate::from_column_value(&Tile::from_uints(groups)),
                Predicate::point(Value::UInt(7)),
            ),
        )));
        let guard = answer.to_guard();
        assert!(
            guard.subsumes(&expected) && expected.subsumes(&guard),
            "{guard:?} vs {expected:?}"
        );
        let slot: ProducerSlot = Arc::new(RwLock::new(Some(reader)));
        let sink = Arc::new(Recording::default());
        let breaker = SinkBreaker::new(slot, sink.clone());
        breaker.consume_in_pipeline(InputId::ONLY, all.clone());
        assert_eq!(
            releases.read().unwrap().as_slice(),
            std::slice::from_ref(&guard)
        );
        let delivered = sink.0.lock().unwrap();
        assert_eq!(
            delivered[0].row_paths_at(2),
            [vec![Value::UInt(2), Value::UInt(7)]]
        );
        assert_eq!(*delivered[0].deepest_values(), Tile::from_ints(payload));
        assert!(!delivered[0].holds_deleted_rows());
        let fresh = subscribe();
        fresh.release(guard.clone());
        assert_eq!(*releases.read().unwrap(), [guard.clone(), guard]);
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

    fn obsolete(producer: &ProducerSlot) -> TileGuard {
        producer
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .as_ref()
            .expect("the producer stays subscribed")
            .obsolete_guard()
    }

    fn finish(breaker: &SinkBreaker) {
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
            let breaker = SinkBreaker::main(slot.clone(), sink.clone());
            if stream {
                breaker.hand_each_package();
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
    fn finishing_a_scalar_main_sends_the_value_from_its_package() {
        let tiling = Tiling::cells(Extent::Base(BaseType::Int));
        let value = Tile::Scalar(ColumnValue::Ints(vec![42]));
        let (spy, pulls, _) = ProjectionSpy::new(value.clone(), tiling.clone());
        let slot: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
        let sink = Arc::new(Recording::default());
        let breaker = SinkBreaker::main(slot, sink.clone());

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

        let breaker = SinkBreaker::new(slot.clone(), consumer.sink());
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
            panic!("expected two packages and a terminal send: {sent:?}")
        };
        for (package, key) in [(first, 1), (second, 2)] {
            assert!(!package.is_terminal());
            let Tile::DataFunction {
                domain, codomain, ..
            } = package
            else {
                panic!("expected a collection: {package:?}")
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
        let breaker = SinkBreaker::new(slot.clone(), consumer.sink());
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
    fn finishing_a_sink_detects_a_missing_package() {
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
