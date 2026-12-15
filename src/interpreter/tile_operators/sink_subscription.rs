//! A sink as a pipeline breaker, for `crate::interpreter::dispatcher::run_program`.
//! See `src/interpreter/design-dispatcher.md`, "Running a compiled program".

use crate::interpreter::Tile;
#[cfg(test)]
use crate::interpreter::tile_operators::test_helpers::ConsumeInPipeline as _;
use std::sync::Arc;
use std::sync::PoisonError;

use super::*;
use crate::interpreter::sinks::{Completion, ProducerSlot, live_rows};
use crate::interpreter::{DataSink, SinkDelivery, SinkError, SinkReleases};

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

    fn merged(&self, rest: Option<&Tile>) -> Tile {
        let mut held = self
            .tile
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .clone();
        if let Some(tile) = rest {
            if let Some(answer) = held.as_mut() {
                answer.merge(tile.clone());
            } else {
                held = Some(tile.clone());
            }
        }
        held.expect("main receives a morsel or a terminal remainder")
    }
    fn clear(&self) {
        self.tile
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .take();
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
    fn deliver(&self, tile: &Tile, input: SinkDelivery) -> Result<(), SinkError> {
        self.process(tile);
        input.buffer_answer();
        input.release();
        Ok(())
    }
    fn finish_delivery(&self, rest: Option<&Tile>, input: SinkDelivery) -> Result<(), SinkError> {
        let answer = self.answer.merged(rest).in_key_order();
        debug_assert!(answer.is_terminal(), "the merged main answer is terminal");
        let mut input = input;
        input.guard = crate::interpreter::sinks::sink_release(&*self.target, &answer);
        let deliveries = input.input.clone();
        self.target.finish_delivery(Some(&answer), input)?;
        self.target.flush()?;
        if deliveries
            .upgrade()
            .is_some_and(|r| r.lock().unwrap().outstanding != 0)
        {
            return Err(SinkError("flush left the main answer unreleased".into()));
        }
        self.answer.clear();
        Ok(())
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
    fn deliver(&self, tile: &Tile, input: SinkDelivery) -> Result<(), SinkError> {
        if self
            .sent_terminal
            .load(std::sync::atomic::Ordering::Acquire)
        {
            input.mark_terminal();
            input.release();
            return Ok(());
        }
        if tile.is_terminal() {
            input.mark_terminal();
        }
        self.target.deliver(tile, input)?;
        #[cfg(debug_assertions)]
        self.delivered.append(tile);
        if tile.is_terminal() {
            self.sent_terminal
                .store(true, std::sync::atomic::Ordering::Release);
        }
        Ok(())
    }
    fn finish_delivery(&self, rest: Option<&Tile>, input: SinkDelivery) -> Result<(), SinkError> {
        let remaining = rest.filter(|_| {
            !self
                .sent_terminal
                .load(std::sync::atomic::Ordering::Acquire)
        });
        #[cfg(debug_assertions)]
        assert!(
            self.delivered.merged(remaining).is_terminal()
                || remaining.is_some_and(Tile::is_terminal),
            "live main deliveries cover the terminal answer"
        );
        // Preserve the coverage check until the subscription's flush succeeds.
        self.target.finish_delivery(remaining, input)
    }
    fn flush(&self) -> Result<(), SinkError> {
        self.target.flush()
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

/// The subscription remembers in-flight positions independently of storage.
/// Empty deliveries spend one unit so a stream of absent rows also flushes.
const FLUSH_ROWS: usize = 4096;
#[derive(Default)]
pub(crate) struct OutputState {
    held: Option<TileGuard>,
    forwarding: bool,
    callbacks: usize,
    id: Option<(&'static str, usize)>,
    rows: usize,
    error: Option<SinkError>,
    // shared-state-ok: delayed releases carry only exact guards back into the subscription.
    releases: Arc<Mutex<SinkReleases>>,
}
impl OutputState {
    fn delivery(&mut self, id: (&'static str, usize), guard: TileGuard) -> SinkDelivery {
        assert_eq!(
            *self.id.get_or_insert(id),
            id,
            "a pending delivery belongs to one producer"
        );
        self.held = Some(match self.held.take() {
            Some(old) => old.union(&guard),
            None => guard.clone(),
        });
        self.releases.lock().unwrap().outstanding += 1;
        SinkDelivery {
            guard,
            input: Arc::downgrade(&self.releases),
        }
    }

    fn flush(&mut self, sink: &dyn DataSink) -> Result<(), SinkError> {
        sink.flush()?;
        if self.releases.lock().unwrap().outstanding != 0 {
            return Err(SinkError("flush left an unreleased delivery".into()));
        }
        self.rows = 0;
        Ok(())
    }
}

impl SinkConsumer {
    fn output_state(&self) -> Result<std::sync::MutexGuard<'_, OutputState>, SinkError> {
        // A callback that unwound may have staged an uncommitted release.
        self.delivery
            .lock()
            .map_err(|_| SinkError("sink callback unwound during delivery".into()))
    }
    // One worker forwards the accumulated releases. A peer can deliver disjoint
    // rows while upstream is blocked. Held rows remain excluded until the
    // producer has recorded every release and no delivery is outstanding.
    fn drain<'a>(
        &'a self,
        mut out: std::sync::MutexGuard<'a, OutputState>,
    ) -> Result<(), SinkError> {
        if out.forwarding {
            return Ok(());
        }
        out.forwarding = true;
        loop {
            if let Some(error) = out.error.clone() {
                out.forwarding = false;
                return Err(error);
            }
            if out.callbacks != 0 {
                out.forwarding = false;
                return Ok(());
            }
            let (release, terminal, buffered, empty) = {
                let mut r = out.releases.lock().unwrap();
                (
                    r.released.take(),
                    r.terminal,
                    r.buffered,
                    r.outstanding == 0,
                )
            };
            let Some(g) = release else {
                if empty {
                    out.held = None;
                    out.id = None;
                    out.rows = 0;
                }
                out.forwarding = false;
                return Ok(());
            };
            let id = out.id.expect("a released delivery belongs to one producer");
            drop(out);
            self.release_delivery(id, g);
            let result = if buffered && !terminal {
                Ok(())
            } else {
                self.record_delivery(id, terminal)
            };
            out = self.output_state()?;
            if let Err(e) = result {
                out.forwarding = false;
                out.error = Some(e.clone());
                return Err(e);
            }
        }
    }

    pub(crate) fn settle_at_pause(&self) -> Result<(), SinkError> {
        let mut out = self.output_state()?;
        if let Some(error) = &out.error {
            return Err(error.clone());
        }
        if out.held.is_some() {
            out.flush(&*self.sink.target)?;
            return self.drain(out);
        }
        Ok(())
    }

    pub(crate) fn finish_answer(
        &self,
        id: (&'static str, usize),
        tile: &Tile,
        g: TileGuard,
    ) -> Result<(), SinkError> {
        // A terminal callback can unwind. No delivery it retained may discharge
        // a later attempt to finish this subscription.
        let mut out = OutputState::default();
        let input = out.delivery(id, g);
        self.sink.target.finish_delivery(Some(tile), input)?;
        out.flush(&*self.sink.target)?;
        let release = out
            .releases
            .lock()
            .unwrap()
            .released
            .take()
            .expect("a successful terminal flush releases its delivery");
        self.release_delivery(id, release);
        self.record_delivery(id, true)
    }

    fn send(&self, guard: TileGuard) -> Result<(), SinkError> {
        if self.closed() {
            return Ok(());
        }
        // A pull may depend on a peer landing its delivery. Reserve the answer after the pull.
        let (id, mut tile) = {
            let slot = Self::reading(&self.producer);
            let p = slot.as_ref().expect("a placed sink holds its producer");
            (p.subscription_id(), p.get(guard))
        };
        let mut out = self.output_state()?;
        let target = &*self.sink.target;
        let g = loop {
            if let Some(error) = &out.error {
                return Err(error.clone());
            }
            if self.closed() {
                return Ok(());
            }
            // A parallel pull can finish after a peer has persisted overlapping rows.
            let slot = SinkConsumer::reading(&self.producer);
            let Some(p) = slot.as_ref().filter(|p| p.subscription_id() == id) else {
                return Ok(());
            };
            p.base().cut_issued(Some(p.obsolete_guard()), &mut tile);
            drop(slot);
            let mut g = crate::interpreter::sinks::sink_release(target, &tile);
            if let Some(held) = out.held.clone() {
                if held.subsumes(&g) {
                    return Ok(());
                }
                if !g.intersect(&held).is_empty() {
                    // A cumulative statement can still name rows removed from the payload.
                    // Keep independently persisted deliveries disjoint. A partial overlap
                    // without a representable difference must first persist the old rows.
                    if matches!((&g,&held),(TileGuard::Function(FunctionGuard::Domain(a)),TileGuard::Function(FunctionGuard::Domain(b))) if !a.qualifies() && !b.qualifies())
                    {
                        g = guard_minus(&g, &held);
                    } else {
                        if out.callbacks != 0 {
                            // A peer may release or reserve more rows while the lock is free.
                            out = self
                                .callbacks_done
                                .wait(out)
                                .unwrap_or_else(PoisonError::into_inner);
                            continue;
                        }
                        if let Err(e) = out.flush(target) {
                            out.error = Some(e.clone());
                            return Err(e);
                        }
                    }
                }
                tile.drop_guarded(held);
            }
            break g;
        };
        let tile = live_rows(tile);
        let input = out.delivery(id, g.clone());
        out.callbacks += 1;
        drop(out);

        // Callbacks on disjoint morsels can wait for each other. Releases become eligible
        // only after every overlapping callback has returned successfully.
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            target.deliver(&tile, input)?;
            #[cfg(debug_assertions)]
            self.sink.record(&tile, &g);
            Ok::<_, SinkError>(())
        }));
        let mut out = self.output_state()?;
        out.callbacks -= 1;
        if out.callbacks == 0 {
            self.callbacks_done.notify_all();
        }
        match result {
            Err(panic) => {
                out.error = Some(SinkError("sink callback unwound during delivery".into()));
                drop(out);
                std::panic::resume_unwind(panic);
            }
            Ok(Err(e)) => {
                out.error = Some(e.clone());
                return Err(e);
            }
            Ok(Ok(())) => {}
        }
        if let Some(error) = &out.error {
            return Err(error.clone());
        }
        let rows = match &tile {
            Tile::DataFunction { domain, .. } => domain.len(),
            _ => tile.rows(),
        };
        out.rows = out.rows.saturating_add(rows.max(1));
        if tile.is_terminal() {
            out.rows = FLUSH_ROWS;
        }
        if out.callbacks != 0 {
            return Ok(());
        }
        if out.rows >= FLUSH_ROWS
            && let Err(e) = out.flush(target)
        {
            out.error = Some(e.clone());
            return Err(e);
        }
        self.drain(out)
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
    fn consume_impl(&self, _: InputId, guard: TileGuard) {
        self.send(guard).unwrap();
    }
    fn consume_for_dispatch(&self, _: InputId, guard: TileGuard, pushes: &mut Pushes<'_>) {
        if let Err(e) = self.send(guard) {
            pushes.fail_subscription(e.to_string());
        }
    }
    fn finish(&self, _: InputId, pushes: &mut Pushes<'_>) {
        if let Err(e) = self.finish_pipeline() {
            pushes.fail_subscription(e.to_string());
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
        let out = self.delivery.lock().unwrap_or_else(PoisonError::into_inner);
        let g = Self::reading(&self.producer)
            .as_ref()
            .unwrap()
            .obsolete_guard();
        out.held.as_ref().map_or_else(|| g.clone(), |h| g.union(h))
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
        let t = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let (spy, _, _) = ProjectionSpy::new(input(vec![1, 2], Predicate::True), t);
        let slot: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
        let consumer = SinkConsumer::over(slot, Arc::new(Rendezvous(entered)));
        std::thread::scope(|scope| {
            for key in [1, 2] {
                let sink = &consumer;
                scope.spawn(move || sink.send(keys(vec![key])).unwrap());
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
            &mut dispatcher.pushes(crate::interpreter::dispatcher::PipelineId(0)),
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
            let breaker = SinkConsumer::main(slot.clone(), sink.clone(), stream);
            breaker.consume_in_pipeline(InputId::ONLY, tiling.universal_guard());
            if stream {
                breaker.consume_in_pipeline(InputId::ONLY, tiling.universal_guard());
            }
            assert!(obsolete(&slot).is_universal());
            finish(&breaker);
            assert_eq!(sink.0.lock().unwrap().as_slice(), &[tile]);
            assert_eq!(
                pulls.read().unwrap().as_slice(),
                vec![tiling.universal_guard(); 1 + usize::from(stream)]
            );
        }
    }

    #[rstest_log::rstest]
    fn terminal_flush_failure_preserves_main_for_retry(#[values(false, true)] live: bool) {
        struct FailOnce {
            fail: std::sync::atomic::AtomicBool,
            answers: Mutex<Vec<Tile>>,
        }
        impl DataSink for FailOnce {
            fn process(&self, tile: &Tile) {
                self.answers.lock().unwrap().push(tile.clone())
            }
            fn flush(&self) -> Result<(), SinkError> {
                if self.fail.swap(false, Ordering::AcqRel) {
                    Err(SinkError("first terminal flush failed".into()))
                } else {
                    Ok(())
                }
            }
        }
        let tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let expected = input(vec![1], Predicate::True);
        let (spy, _, _) = ProjectionSpy::new(expected.clone(), tiling.clone());
        let slot: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
        let sink = Arc::new(FailOnce {
            fail: Default::default(),
            answers: Default::default(),
        });
        let consumer = SinkConsumer::main(slot, sink.clone(), live);
        consumer.consume_in_pipeline(InputId::ONLY, tiling.universal_guard());
        sink.fail.store(true, Ordering::Release);
        assert!(
            consumer.try_complete().is_err(),
            "an unsuccessful flush cannot complete the subscription"
        );
        consumer.try_complete().unwrap();
        consumer.try_complete().unwrap();
        let answers = sink.answers.lock().unwrap();
        assert_eq!(
            *answers,
            vec![expected; if live { 1 } else { 2 }],
            "only the unflushed finite answer needs another delivery"
        );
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
        producer.release(keys(vec![1]));
        crate::interpreter::sinks::terminal_at_finish(
            &producer,
            &SinkOutput::new(Arc::new(Counting::default())),
        );
    }

    #[derive(Default)]
    struct Buffered {
        pending: Mutex<Vec<SinkDelivery>>,
        received: AtomicUsize,
        fail: std::sync::atomic::AtomicBool,
    }
    impl DataSink for Buffered {
        fn process(&self, _: &Tile) {}
        fn deliver(&self, _: &Tile, input: SinkDelivery) -> Result<(), SinkError> {
            self.pending.lock().unwrap().push(input);
            self.received.fetch_add(1, Ordering::Relaxed);
            Ok(())
        }
        fn flush(&self) -> Result<(), SinkError> {
            if self.fail.load(Ordering::Acquire) {
                return Err(SinkError("refused flush".into()));
            }
            for input in self.pending.lock().unwrap().drain(..).rev() {
                input.release();
            }
            Ok(())
        }
    }

    #[test]
    fn panicking_delivery_cannot_be_acknowledged_by_a_disjoint_peer() {
        struct PanicOnce;
        impl DataSink for PanicOnce {
            fn process(&self, _: &Tile) {
                unreachable!()
            }
            fn deliver(&self, _: &Tile, input: SinkDelivery) -> Result<(), SinkError> {
                let first = input.guard() == &keys(vec![1]);
                input.release();
                if first {
                    panic!("delivery unwound after staging a release")
                }
                Ok(())
            }
        }
        let t = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let (spy, _, _) = ProjectionSpy::new(input(vec![1, 2], Predicate::True), t);
        let slot: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
        let consumer = SinkConsumer::over(slot.clone(), Arc::new(PanicOnce));
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            consumer.send(keys(vec![1]))
        }));
        assert!(result.is_err(), "the first callback unwinds");
        assert!(
            consumer.send(keys(vec![2])).is_err(),
            "a peer must refuse the poisoned subscription"
        );
        assert!(
            consumer.settle_at_pause().is_err(),
            "pause cannot persist a poisoned delivery"
        );
        assert!(
            obsolete(&slot).is_empty(),
            "neither row may be reclaimed after the callback unwinds"
        );
    }

    #[test]
    fn failed_callback_cannot_leave_a_release_for_a_peer() {
        struct Refuse;
        impl DataSink for Refuse {
            fn process(&self, _: &Tile) {
                unreachable!()
            }
            fn deliver(&self, _: &Tile, input: SinkDelivery) -> Result<(), SinkError> {
                input.release();
                Err(SinkError("delivery failed after staging a release".into()))
            }
        }
        let t = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let (spy, _, _) = ProjectionSpy::new(input(vec![1], Predicate::True), t);
        let slot: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
        let consumer = SinkConsumer::over(slot.clone(), Arc::new(Refuse));
        assert!(
            consumer.send(keys(vec![1])).is_err(),
            "a callback can fail after staging a release"
        );
        assert!(
            consumer.drain(consumer.delivery.lock().unwrap()).is_err(),
            "a peer must observe the failure before draining releases"
        );
        assert!(
            obsolete(&slot).is_empty(),
            "the failed callback leaves its input available on recovery"
        );
    }

    #[test]
    fn later_delivery_cannot_acknowledge_an_earlier_pending_row() {
        let t = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let (p, _, _) = ProjectionSpy::new(input(vec![1, 2], Predicate::True), t);
        let slot: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(p))));
        let sink = Arc::new(Buffered::default());
        let consumer = SinkConsumer::over(slot.clone(), sink.clone());
        consumer.send(keys(vec![1])).unwrap();
        consumer.send(keys(vec![1, 2])).unwrap();
        let later = sink.pending.lock().unwrap().pop().unwrap();
        assert_eq!(
            later.guard(),
            &keys(vec![2]),
            "a later delivery owns only newly delivered positions"
        );
        later.release();
        consumer.drain(consumer.delivery.lock().unwrap()).unwrap();
        assert_eq!(
            obsolete(&slot),
            keys(vec![2]),
            "the earlier row is still pending"
        );
        consumer.settle_at_pause().unwrap();
        assert_eq!(obsolete(&slot), keys(vec![1, 2]), "flush covers both rows");
    }
    #[rstest_log::rstest]
    fn buffered_delivery_preserves_holes_until_flush(#[values(false, true)] fail: bool) {
        let t = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let (p, _, _) = ProjectionSpy::new(input(vec![1, 3], Predicate::True), t);
        let slot: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(p))));
        let sink = Arc::new(Buffered::default());
        let consumer = SinkConsumer::over(slot.clone(), sink.clone());
        let g = keys(vec![1, 2]);
        consumer.send(g.clone()).unwrap();
        consumer.send(g.clone()).unwrap();
        assert_eq!(
            sink.received.load(Ordering::Acquire),
            1,
            "a buffered delivery cannot be sent twice before flush"
        );
        assert_eq!(
            sink.pending.lock().unwrap()[0].guard(),
            &g,
            "a failed lookup still decides its absent key"
        );
        assert!(
            obsolete(&slot).is_empty(),
            "the sink has not persisted its rows"
        );
        sink.fail.store(fail, Ordering::Release);
        assert_eq!(consumer.settle_at_pause().is_err(), fail);
        if fail {
            assert!(
                obsolete(&slot).is_empty(),
                "a failed flush releases no input"
            );
        } else {
            assert_eq!(
                obsolete(&slot),
                g,
                "only the flushed region can be reclaimed"
            );
        }
    }
}
