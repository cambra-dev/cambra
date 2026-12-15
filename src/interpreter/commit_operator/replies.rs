use super::*;
use crate::interpreter::tile_operators::FanOut;
use std::sync::{Arc, Mutex, Weak};

/// A driver's second output is an empty collection over the source domain.
/// It proves finished positions even when no body runs. No source value,
/// proposal step or commit tick travels on this edge.
pub(crate) struct Finished {
    base: OperatorBase,
    // shared-state-ok: this driver output holds only the guard its subscription reads as a tile.
    complete: Mutex<Predicate>,
}
impl Finished {
    pub(crate) fn new(domain: Extent) -> Arc<Self> {
        Arc::new(Self {
            base: OperatorBase::new(read_tiling(domain, &Extent::Base(BaseType::UInt))),
            complete: Mutex::new(Predicate::False),
        })
    }
    pub(super) fn include(&self, keys: &Predicate) {
        let mut complete = self.complete.lock().unwrap();
        *complete = complete.union(keys);
    }
    pub(super) fn keys(&self) -> Predicate {
        self.complete.lock().unwrap().clone()
    }
}
impl TileOperator for Finished {
    impl_operator_base!();
    fn visit_inputs(&self, _: &mut dyn FnMut(InputEdgeSpec<'_>)) {}
    fn subscribe(
        self: Arc<Self>,
        _: TileGuard,
        _: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        Box::new(FinishedReader {
            base: ProducerBase::new(FinishedReader::alloc_id(), self.tiling(), self.clone(), cx),
            output: self,
        })
    }
}
struct FinishedReader {
    base: ProducerBase,
    output: Arc<Finished>,
}
impl TileProducer for FinishedReader {
    impl_producer_base!();
    fn get_impl(&self, guard: TileGuard) -> Tile {
        let mut tile = self.tiling().empty_tile();
        let Tile::DataFunction {
            domain_predicate, ..
        } = &mut tile
        else {
            unreachable!()
        };
        *domain_predicate = self.output.keys();
        tile.restrict_to(&guard.projection_for(self), self.tiling());
        tile
    }
    fn release_impl(&self, _: TileGuard) {}
}

/// All taps of one writer decide the same source positions, even if none fire.
#[derive(Default)]
pub(crate) struct WriterProgress {
    // shared-state-ok: the commit producer publishes one item guard for all of its writer's ports.
    state: Mutex<Progress>,
}
struct Progress {
    complete: Predicate,
    visible: Predicate,
}
impl Default for Progress {
    fn default() -> Self {
        Self {
            complete: Predicate::False,
            visible: Predicate::False,
        }
    }
}
impl WriterProgress {
    pub(super) fn include(&self, keys: &Predicate) -> bool {
        let mut state = self.state.lock().unwrap();
        if keys.minus(&state.complete).is_false() {
            return false;
        }
        state.complete = state.complete.union(keys);
        true
    }
    pub(super) fn staged(&self) -> Predicate {
        self.state.lock().unwrap().complete.clone()
    }
    pub(super) fn expose(&self, covered: Predicate) {
        let mut state = self.state.lock().unwrap();
        debug_assert!(
            state.visible.minus(&covered).is_false(),
            "published reply completeness never retreats"
        );
        state.visible = covered;
    }
    pub(super) fn decide(&self, item: &Position) {
        let mut state = self.state.lock().unwrap();
        state.complete = state
            .complete
            .union(&Predicate::point(item.value().clone()));
    }
    fn visible(&self) -> Predicate {
        self.state.lock().unwrap().visible.clone()
    }
}

pub(crate) struct ReplyTap {
    pub(crate) key: Value,
    positions: Extent,
    values: Extent,
    pub(super) progress: Arc<WriterProgress>,
    // shared-state-ok: the single fan-out input owns its buffer. A retired
    // input never releases or clears a later subscription's rows.
    buffer: Mutex<Weak<Mutex<Replies>>>,
}
// shared-state-ok: sparse rows for the single fan-out input, served only via get.
type ReplyBuffer = Arc<Mutex<Replies>>;

struct Replies {
    dirty: Option<std::collections::HashSet<Value>>,
    rows: HashMap<Value, Value>,
    released: TileGuard,
}
impl ReplyTap {
    pub(crate) fn new(
        key: Value,
        positions: Extent,
        values: Extent,
        progress: Arc<WriterProgress>,
    ) -> Arc<Self> {
        Arc::new(Self {
            key,
            positions,
            values,
            progress,
            buffer: Mutex::new(Weak::new()),
        })
    }
    fn buffer(&self) -> Option<ReplyBuffer> {
        self.buffer.lock().unwrap().upgrade()
    }
    pub(super) fn stage(&self, item: &Position, value: Value) {
        let item = item.value();
        debug_assert!(
            !self.progress.visible().contains(item),
            "a published reply position cannot acquire a new value"
        );
        let Some(buffer) = self.buffer() else { return };
        let mut state = buffer.lock().unwrap();
        if !state.released.whole_keys().contains(item) {
            if let Some(keys) = &mut state.dirty {
                keys.insert(item.clone());
            }
            assert!(
                state.rows.insert(item.clone(), value).is_none(),
                "a writer commits a reply item only once"
            );
        }
    }
    pub(super) fn publish(&self, closed: bool) {
        let mut state = self.progress.state.lock().unwrap();
        state.visible = if closed {
            Predicate::True
        } else {
            state.complete.clone()
        };
    }
    pub(super) fn push(
        &self,
        port: usize,
        pushes: &mut crate::interpreter::dispatcher::Pushes<'_>,
        tiling: &Tiling,
    ) {
        let complete = TileGuard::Function(FunctionGuard::Domain(self.progress.visible()));
        pushes.publish(port, &complete, |region, rows| {
            let requested = region.touched_keys();
            if requested
                .as_uint_range()
                .is_some_and(|r| r.end() - r.start() < uint_of_row(rows))
            {
                return vec![region.clone()];
            }
            let Some(buffer) = self.buffer() else {
                return vec![region.clone()];
            };
            let state = buffer.lock().unwrap();
            if state.rows.len() <= rows {
                return vec![region.clone()];
            }
            let keys = state
                .rows
                .keys()
                .filter(|k| requested.contains(k))
                .cloned()
                .collect::<Vec<_>>();
            drop(state);
            crate::interpreter::tile_operators::cut_at_keys(region, keys, rows, tiling)
        });
    }
    pub(crate) fn fan(self: &Arc<Self>) -> Arc<FanOut> {
        Arc::new(FanOut::new(Arc::new(ReplyRead {
            base: OperatorBase::new(read_tiling(self.positions.clone(), &self.values)),
            tap: self.clone(),
        })))
    }
    pub(super) fn held(&self) -> usize {
        self.buffer()
            .map_or(0, |buffer| buffer.lock().unwrap().rows.len())
    }
}
struct ReplyRead {
    base: OperatorBase,
    tap: Arc<ReplyTap>,
}
impl TileOperator for ReplyRead {
    impl_operator_base!();
    fn visit_inputs(&self, _: &mut dyn FnMut(InputEdgeSpec<'_>)) {}
    fn subscribe(
        self: Arc<Self>,
        _: TileGuard,
        _: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        let buffer = Arc::new(Mutex::new(Replies {
            dirty: None,
            rows: HashMap::new(),
            released: self.tiling().empty_guard(),
        }));
        *self.tap.buffer.lock().unwrap() = Arc::downgrade(&buffer);
        Box::new(ReplyReader {
            buffer,
            base: ProducerBase::new(ReplyReader::alloc_id(), self.tiling(), self.clone(), cx),
            tap: self.tap.clone(),
        })
    }
}
struct ReplyReader {
    buffer: ReplyBuffer,
    base: ProducerBase,
    tap: Arc<ReplyTap>,
}
impl TileProducer for ReplyReader {
    impl_producer_base!();
    fn restates(&self) -> Restates {
        Restates::Every
    }

    fn input_level(&self, _: &str, _: CurryLevel) -> Option<CurryLevel> {
        None
    }

    fn get_impl(&self, guard: TileGuard) -> Tile {
        let projection = guard.projection_for(self);
        // A nested request can name only a field of an item. Discard a row
        // before cloning only when the request touches no part of it.
        let requested = guard.touched_keys();
        let complete = self.tap.progress.visible();
        let state = self.buffer.lock().unwrap();
        let (items, values): (Vec<_>, Vec<_>) = if let Some(keys) = requested.as_uint_range()
            && keys.end() - keys.start() < uint_of_row(state.rows.len())
        {
            keys.filter_map(|k| {
                let key = Value::UInt(k);
                let value = state.rows.get(&key)?;
                complete.contains(&key).then(|| (key, value.clone()))
            })
            .unzip()
        } else {
            state
                .rows
                .iter()
                .filter(|(item, _)| requested.contains(item) && complete.contains(item))
                .map(|(item, value)| (item.clone(), value.clone()))
                .unzip()
        };
        drop(state);
        let mut out = read_tile(
            Tile::from_values(items, &self.tap.positions),
            values,
            &self.tap.values,
            complete,
        );
        out.remove_guarded(self.obsolete_guard());
        out.restrict_to(&projection, self.tiling());
        out
    }
    fn release_impl(&self, guard: TileGuard) {
        let mut state = self.buffer.lock().unwrap();
        state.released = state.released.union(&guard);
        let whole = state.released.whole_keys();
        let Replies { dirty, rows, .. } = &mut *state;
        rows.retain(|item, _| {
            if !whole.contains(item) {
                return true;
            }
            if let Some(keys) = dirty {
                keys.insert(item.clone());
            }
            false
        });
    }
}

/// Only unreleased values need their own record. The finished input
/// carries absence across recovery even when the source release lags.
pub(super) type Saved = HashMap<Value, Value>;

impl ReplyTap {
    pub(super) fn detach(&self, index: usize, changes: &mut store_parts::Changes) {
        let Some(buffer) = self.buffer() else { return };
        let mut state = buffer.lock().unwrap();
        let Replies { dirty, rows, .. } = &mut *state;
        let delta = checkpoint::parts::detach(
            dirty,
            || rows.iter().map(|(k, v)| (k.clone(), v.clone())).collect(),
            |k| rows.get(k).cloned(),
        );
        changes
            .replies
            .extend(delta.into_iter().map(|(k, v)| (index, k, v)));
    }
    #[cfg(test)]
    pub(super) fn snapshot(&self) -> Saved {
        self.buffer()
            .map_or_else(HashMap::new, |buffer| buffer.lock().unwrap().rows.clone())
    }
    pub(super) fn restore(&self, rows: Saved) {
        if let Some(buffer) = self.buffer() {
            let mut state = buffer.lock().unwrap();
            state.rows = rows;
            state.dirty = Some(Default::default());
        } else {
            assert!(
                rows.is_empty(),
                "an unreleased reply has a subscribed tap after recompilation"
            );
        }
    }
}
impl WriterProgress {
    pub(super) fn restore(
        &self,
        finished: &TileGuard,
        outcome: Option<&crate::interpreter::StoreAttempt>,
    ) {
        self.include(&finished.whole_keys());
        if let Some(outcome) = outcome.filter(|outcome| outcome.committed) {
            self.decide(&outcome.item);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn tap() -> Arc<ReplyTap> {
        ReplyTap::new(
            Value::Unit,
            Extent::Base(BaseType::UInt),
            Extent::Base(BaseType::UInt),
            Default::default(),
        )
    }
    fn rows(keys: Predicate) -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(keys))
    }
    fn item(n: u64) -> TileGuard {
        rows(Predicate::point(Value::UInt(n)))
    }
    fn read_from(tap: &Arc<ReplyTap>) -> Box<dyn TileProducer> {
        subscribe(&tap.fan())
    }
    fn subscribe(fan: &FanOut) -> Box<dyn TileProducer> {
        let op = fan.slot();
        op.clone().subscribe(
            op.tiling().universal_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        )
    }

    #[test]
    fn sparse_reads_keep_item_value_pairs_and_absent_completion() {
        let tap = tap();
        let reader = read_from(&tap);
        {
            let buffer = tap.buffer().unwrap();
            let mut state = buffer.lock().unwrap();
            for key in [8, 2, 5, 0] {
                state.rows.insert(Value::UInt(key), Value::UInt(key + 100));
            }
            tap.progress.state.lock().unwrap().visible = Predicate::at_or_below(Value::UInt(8));
        }
        let query = item(8).union(&item(0)).union(&item(5));
        let answer = reader.get_impl(query).in_key_order();
        let Tile::DataFunction {
            domain, codomain, ..
        } = answer
        else {
            panic!("a tap returns a collection")
        };
        assert_eq!(
            *domain,
            Tile::from_values(
                vec![Value::UInt(0), Value::UInt(5), Value::UInt(8)],
                &tap.positions
            )
        );
        assert_eq!(
            *codomain,
            Tile::from_values(
                vec![Value::UInt(100), Value::UInt(105), Value::UInt(108)],
                &tap.values
            )
        );
        let absent = reader.get_impl(item(3));
        assert!(
            absent.level_statement().contains(&Value::UInt(3)),
            "a proven absent item is complete without a fired value"
        );
        assert!(
            !absent.level_statement().contains(&Value::UInt(2)),
            "the request excludes the adjacent reply"
        );
        assert!(
            reader
                .get_impl(rows(Predicate::False))
                .level_statement()
                .is_false()
        );
    }

    #[test]
    fn nested_read_keeps_the_requested_child_of_a_partial_row() {
        let uint = Extent::Base(BaseType::UInt);
        let tap = ReplyTap::new(
            Value::Unit,
            uint.clone(),
            map_extent(&uint, &uint),
            Default::default(),
        );
        let reader = read_from(&tap);
        let buffer = tap.buffer().unwrap();
        let mut state = buffer.lock().unwrap();
        tap.progress.state.lock().unwrap().visible = Predicate::True;
        for key in [2, 0] {
            state.rows.insert(
                Value::UInt(key),
                map_to_value(&HashMap::from([
                    (Value::UInt(1), Value::UInt(100 + key)),
                    (Value::UInt(3), Value::UInt(300 + key)),
                ])),
            );
        }
        drop(state);
        let child = Predicate::qualified(
            Predicate::point(Value::UInt(2)),
            Predicate::point(Value::UInt(3)),
        );
        let request = TileGuard::Function(FunctionGuard::Codomain(Box::new(rows(child))));
        let mut expected = reader.get_impl(rows(Predicate::True));
        expected.restrict_to(&request.projection_for(&*reader), reader.tiling());
        let actual = reader.get_impl(request);
        assert_eq!(
            actual.in_key_order(),
            expected.in_key_order(),
            "prefiltering preserves the exact nested projection"
        );
    }

    #[test]
    fn only_a_jointly_released_reply_generates_a_checkpoint_deletion() {
        let tap = tap();
        let fan = tap.fan();
        let first = subscribe(&fan);
        let second = subscribe(&fan);
        for n in [2, 5] {
            tap.stage(&Position::new(Value::UInt(n)), Value::UInt(100 + n));
        }
        let mut initial = store_parts::Changes::default();
        tap.detach(3, &mut initial);
        first.release(item(2).union(&item(5)));
        let mut partial = store_parts::Changes::default();
        tap.detach(3, &mut partial);
        assert!(
            partial.replies.is_empty(),
            "one reader cannot remove a shared reply"
        );
        second.release(item(5));
        let mut later = store_parts::Changes::default();
        tap.detach(3, &mut later);
        assert_eq!(
            later.replies,
            vec![(3, Value::UInt(5), None)],
            "only the intersection becomes a deletion"
        );
        let saved = initial.finish(checkpoint::detach("test".into(), (), vec![]), true)();
        let parts = saved
            .parts
            .into_iter()
            .map(|(k, v)| (k, v.unwrap()))
            .collect();
        let restored = store_parts::Restored::read(parts, 4).unwrap();
        assert_eq!(
            restored.replies[3].len(),
            2,
            "release after detach cannot change the prior durable prefix"
        );
        assert_eq!(restored.replies[3][&Value::UInt(5)], Value::UInt(105));
    }

    #[test]
    fn readers_reclaim_only_the_intersection_including_holes() {
        let tap = tap();
        let fan = tap.fan();
        let a = subscribe(&fan);
        let b = subscribe(&fan);
        for n in 0..4 {
            tap.progress.decide(&Position::new(Value::UInt(n)));
            tap.stage(&Position::new(Value::UInt(n)), Value::UInt(100 + n));
        }
        tap.publish(false);
        a.release(item(0).union(&item(2)));
        b.release(item(2).union(&item(3)));
        let retained = || {
            let buffer = tap.buffer().unwrap();
            let state = buffer.lock().unwrap();
            (0..4)
                .filter(|n| state.rows.contains_key(&Value::UInt(*n)))
                .collect::<Vec<_>>()
        };
        assert_eq!(
            retained(),
            [0, 1, 3],
            "only item 2 is covered by both readers"
        );
        b.release(item(0));
        assert_eq!(
            retained(),
            [1, 3],
            "item 1 is retained between released items"
        );
        a.release(rows(Predicate::True));
        assert_eq!(retained(), [1], "the second reader still holds 1");
        b.release(item(1));
        assert!(retained().is_empty());
        assert!(
            tap.progress.visible().contains(&Value::UInt(1)),
            "reclamation preserves completion"
        );
    }

    #[test]
    fn retiring_a_lagging_reader_reclaims_without_another_delivery() {
        let tap = tap();
        let fan = tap.fan();
        let fast = subscribe(&fan);
        let slow = subscribe(&fan.published_by(&fan, true));
        tap.stage(&Position::new(Value::UInt(2)), Value::UInt(9));
        tap.publish(false);
        fast.release(item(2));
        assert_eq!(tap.held(), 1, "the slow subscription still owns the reply");
        drop(slow);
        assert_eq!(
            tap.held(),
            0,
            "the surviving reader already released the reply"
        );
    }

    #[rstest_log::rstest]
    fn a_reader_after_a_gap_gets_only_future_replies(#[values(false, true)] released_all: bool) {
        let tap = tap();
        let base = tap.fan();
        let fan = base.published_by(&base, true);
        let stage = |n| {
            let item = Position::new(Value::UInt(n));
            tap.stage(&item, Value::UInt(n));
            tap.progress.decide(&item);
            tap.publish(false);
        };
        let reader = subscribe(&fan);
        stage(0);
        assert_eq!(tap.held(), 1);
        if released_all {
            reader.release(rows(Predicate::True));
        }
        drop(reader);
        assert_eq!(tap.held(), 0, "the final reader has gone");
        stage(2);
        assert_eq!(tap.held(), 0, "no subscription retains a gap");
        let later = subscribe(&fan);
        stage(4);
        let Tile::DataFunction {
            domain,
            domain_predicate,
            ..
        } = later.get(rows(Predicate::True))
        else {
            panic!()
        };
        assert_eq!(*domain, Tile::from_uints(vec![4]));
        assert!(domain_predicate.contains(&Value::UInt(2)));
        assert!(
            !domain_predicate.contains(&Value::UInt(1)),
            "the gap did not fill a hole"
        );
    }

    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "a published reply position cannot acquire a new value")]
    fn closure_rejects_a_new_reply_even_after_reclamation() {
        let tap = tap();
        let reader = read_from(&tap);
        let pos = Position::new(Value::UInt(3));
        tap.stage(&pos, Value::UInt(9));
        tap.progress.decide(&pos);
        tap.publish(true);
        reader.release(item(3));
        assert_eq!(tap.held(), 0);
        tap.stage(&pos, Value::UInt(10));
    }

    #[test]
    fn a_tap_closes_without_another_fired_reply() {
        let tap = tap();
        let _reader = read_from(&tap);
        tap.progress.decide(&Position::new(Value::UInt(3)));
        tap.stage(&Position::new(Value::UInt(3)), Value::UInt(9));
        assert!(
            !tap.progress.visible().contains(&Value::UInt(3)),
            "staged replies wait for store publication"
        );
        tap.publish(false);
        {
            let state = tap.progress.state.lock().unwrap();
            assert!(
                !state.visible.contains(&Value::UInt(2)),
                "a UInt key does not prove a prefix"
            );
            assert!(!state.visible.contains(&Value::UInt(4)));
        }
        tap.publish(true);
        let buffer = tap.buffer().unwrap();
        let state = buffer.lock().unwrap();
        assert!(
            tap.progress.visible().is_true(),
            "the writer closes the tap even when its final item fires nothing"
        );
        assert_eq!(state.rows.len(), 1);
    }

    #[rstest_log::rstest]
    fn restored_coverage_uses_finished_input_and_only_a_successful_outcome(
        #[values(true, false)] committed: bool,
        #[values(true, false)] terminal: bool,
    ) {
        use crate::interpreter::tile_operators::checkpoint::{decode, encode};
        let before = tap();
        let _reader = read_from(&before);
        let fired = Position::new(Value::UInt(7));
        if committed {
            before.stage(&fired, Value::UInt(77));
        }
        let saved = encode("reply", &before.snapshot());
        let after = tap();
        let reader = read_from(&after);
        after.restore(decode("reply", &saved));
        let finished = item(2).union(&item(5));
        after.progress.restore(
            &finished,
            Some(&crate::interpreter::StoreAttempt {
                item: fired,
                snapshot: Position::new(Value::UInt(19)),
                step: 3,
                committed,
            }),
        );
        after.publish(terminal);
        let expected = if terminal {
            Predicate::True
        } else if committed {
            finished.union(&item(7)).whole_keys()
        } else {
            finished.whole_keys()
        };
        let result = reader.get(rows(Predicate::True));
        let got = result.level_statement();
        assert!(
            expected.minus(&got).is_false() && got.minus(&expected).is_false(),
            "a stale outcome completes no item and a successful outcome fills exactly its own hole"
        );
        let Tile::DataFunction { domain, .. } = result else {
            panic!()
        };
        assert_eq!(
            domain.len(),
            usize::from(committed),
            "unreleased fired values survive independently of absent positions"
        );
    }
    #[rstest_log::rstest]
    fn handover_keeps_a_published_reply_before_delivery(
        #[values(false, true)] feedback_first: bool,
        #[values(false, true)] keep_feedback: bool,
    ) {
        use crate::ccl::provenance::NodeId;
        use crate::interpreter::tile_operators::{Constant, SlotReader, Version};
        let owner = Arc::new(FanOut::new(Arc::new(Constant::new(
            Value::UInt(0),
            Extent::Base(BaseType::UInt),
        ))));
        let tap = tap();
        let base = tap.fan();
        let external = base.published_by(&owner, false);
        let feedback = base.published_by(&owner, true);
        let v1 = Version::default();
        let v2 = Version::default();
        let first = SlotReader::new(NodeId::fresh());
        let next = SlotReader::new(NodeId::fresh());
        let named = |reader, predecessor, version: &Version| {
            let slot = external.slot_read_by(reader, predecessor, version);
            slot.clone().subscribe(
                slot.tiling().universal_guard(),
                Box::new(|| {}),
                &mut SubscribeContext::new(),
            )
        };
        let mut sibling = feedback_first.then(|| subscribe(&feedback));
        let old = named(first, None, &v1);
        let fast = sibling.take().unwrap_or_else(|| subscribe(&feedback));
        let pos = Position::new(Value::UInt(3));
        fast.release(item(3));
        tap.stage(&pos, Value::UInt(70));
        tap.progress.decide(&pos);
        tap.publish(false);
        external.reopen();
        drop(old);
        if !keep_feedback {
            drop(fast);
        }
        assert_eq!(
            tap.held(),
            1,
            "a pending publication belongs to the retired named reader during handover"
        );
        let replacement = named(next, Some(first), &v2);
        external.settle_handover();
        let Tile::DataFunction {
            domain, codomain, ..
        } = replacement.get(item(3))
        else {
            panic!()
        };
        assert_eq!(
            (*domain, *codomain),
            (Tile::from_uints(vec![3]), Tile::from_uints(vec![70]))
        );
        replacement.release(item(3));
        assert_eq!(
            tap.held(),
            0,
            "the whole-key intersection now covers the pending row"
        );
    }
}
