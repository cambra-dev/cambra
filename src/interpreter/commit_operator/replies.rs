use super::*;
#[cfg(test)]
use crate::interpreter::tile_operators::FanOut;

use std::sync::{Arc, Mutex};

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
    pub(super) fn include(&self, items: &Predicate) {
        let mut state = self.state.lock().unwrap();
        state.complete = state.complete.union(items);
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

/// The port retains payloads while a reader or a reload handover needs them.
pub(crate) struct ReplyData {
    pub(crate) key: Value,
    positions: Extent,
    values: Extent,
    pub(super) progress: Arc<WriterProgress>,
    // shared-state-ok: the reply output serves reads and reclaims under the same lock.
    buffer: Mutex<Option<Replies>>,
}
impl ReplyData {
    pub(crate) fn open(&self, tiling: &Tiling) {
        self.buffer.lock().unwrap().get_or_insert_with(|| Replies {
            rows: HashMap::new(),
            released: tiling.empty_guard(),
        });
    }

    pub(crate) fn close(&self) {
        *self.buffer.lock().unwrap() = None;
    }
}

struct Replies {
    rows: HashMap<Value, Value>,
    released: TileGuard,
}
impl FanOutPort {
    pub(crate) fn new_reply(
        key: Value,
        positions: Extent,
        values: Extent,
        progress: Arc<WriterProgress>,
    ) -> Arc<Self> {
        let tiling = read_tiling(positions.clone(), &values);
        Self::replies(
            tiling,
            ReplyData {
                positions,
                values,
                key,
                progress,
                buffer: Mutex::new(None),
            },
        )
    }
    pub(crate) fn reply(&self) -> &ReplyData {
        self.reply_data()
            .expect("a transaction reply owns a reply port")
    }
    pub(super) fn stage(&self, item: &Position, value: Value) {
        let item = item.value();
        debug_assert!(
            !self.reply().progress.visible().contains(item),
            "a published reply position cannot acquire a new value"
        );
        // Readers subscribe at graph construction or take over an existing subscription.
        // With no buffer, the item still completes and a later reader sees only future replies.
        let mut buffer = self.reply().buffer.lock().unwrap();
        let Some(state) = buffer.as_mut() else { return };
        if !state.released.whole_keys().contains(item) {
            assert!(
                state.rows.insert(item.clone(), value).is_none(),
                "a resumed drive skips finished items, so each reply buffer receives item {item:?} at most once"
            );
        }
    }
    pub(super) fn publish(&self, closed: bool) -> (TileGuard, bool) {
        self.expose(closed.then_some(Predicate::True))
    }

    pub(super) fn expose(&self, covered: Option<Predicate>) -> (TileGuard, bool) {
        let mut state = self.reply().progress.state.lock().unwrap();
        let next = covered.unwrap_or_else(|| state.complete.clone());
        debug_assert!(
            state.visible.minus(&next).is_false(),
            "published reply completeness never retreats"
        );
        let delta = next.minus(&state.visible);
        state.visible = next;
        (
            TileGuard::Function(FunctionGuard::Domain(delta)),
            state.visible.is_true(),
        )
    }

    pub(super) fn push(&self, port: usize, pushes: &mut Deltas) {
        let complete = TileGuard::Function(FunctionGuard::Domain(self.reply().progress.visible()));
        pushes.publish(port, &complete);
    }
    pub(super) fn cut(&self, region: &TileGuard, rows: usize) -> Vec<TileGuard> {
        let tiling = self.tiling();
        let requested = region.touched_keys();
        if requested
            .as_uint_range()
            .is_some_and(|r| r.end() - r.start() < uint_of_row(rows))
        {
            return vec![region.clone()];
        }
        let buffer = self.reply().buffer.lock().unwrap();
        let Some(state) = buffer.as_ref() else {
            return vec![region.clone()];
        };
        if state.rows.len() <= rows {
            return vec![region.clone()];
        }
        let keys = state
            .rows
            .keys()
            .filter(|k| requested.contains(k))
            .cloned()
            .collect::<Vec<_>>();
        drop(buffer);
        crate::interpreter::tile_operators::cut_at_keys(region, keys, rows, tiling)
    }
    #[cfg(test)]
    fn fan(self: &Arc<Self>) -> FanOut {
        FanOut::new(Arc::new(crate::interpreter::tile_operators::Constant::new(
            Value::UInt(0),
            Extent::UInt,
        )))
        .port(self)
    }
    pub(super) fn held(&self) -> usize {
        self.reply()
            .buffer
            .lock()
            .unwrap()
            .as_ref()
            .map_or(0, |state| state.rows.len())
    }
}
impl ReplyData {
    pub(crate) fn read(&self, guard: &TileGuard) -> Tile {
        let requested = guard.touched_keys();
        let complete = self.progress.visible();
        let buffer = self.buffer.lock().unwrap();
        let state = buffer
            .as_ref()
            .expect("a subscribed output has an open reply buffer");
        let (items, values): (Vec<_>, Vec<_>) = if let Some(keys) = requested.as_uint_range()
            && keys.end() - keys.start() < uint_of_row(state.rows.len())
        {
            keys.filter_map(|k| {
                let key = self.positions.position(k);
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
        drop(buffer);
        read_tile(
            Tile::from_values(items, &self.positions),
            values,
            &self.values,
            complete,
        )
    }
    pub(crate) fn release(&self, guard: TileGuard) {
        let mut buffer = self.buffer.lock().unwrap();
        let Some(state) = buffer.as_mut() else { return };
        state.released = state.released.union(&guard);
        let whole = state.released.whole_keys();
        state.rows.retain(|item, _| !whole.contains(item));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn tap() -> Arc<FanOutPort> {
        FanOutPort::new_reply(Value::Unit, Extent::UInt, Extent::UInt, Default::default())
    }
    fn rows(keys: Predicate) -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(keys))
    }
    fn item(n: u64) -> TileGuard {
        rows(Predicate::point(Value::UInt(n)))
    }
    fn read_from(tap: &Arc<FanOutPort>) -> Box<dyn TileProducer> {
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
            let mut buffer = tap.reply().buffer.lock().unwrap();
            let state = buffer.as_mut().unwrap();
            for key in [8, 2, 5, 0] {
                state.rows.insert(Value::UInt(key), Value::UInt(key + 100));
            }
            tap.reply().progress.state.lock().unwrap().visible =
                Predicate::at_or_below(Value::UInt(8));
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
                &tap.reply().positions
            )
        );
        assert_eq!(
            *codomain,
            Tile::from_values(
                vec![Value::UInt(100), Value::UInt(105), Value::UInt(108)],
                &tap.reply().values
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
        let uint = Extent::UInt;
        let tap = FanOutPort::new_reply(
            Value::Unit,
            uint.clone(),
            map_extent(&uint, &uint),
            Default::default(),
        );
        let reader = read_from(&tap);
        let mut buffer = tap.reply().buffer.lock().unwrap();
        let state = buffer.as_mut().unwrap();
        tap.reply().progress.state.lock().unwrap().visible = Predicate::True;
        for key in [2, 0] {
            state.rows.insert(
                Value::UInt(key),
                map_to_value(&HashMap::from([
                    (Value::UInt(1), Value::UInt(100 + key)),
                    (Value::UInt(3), Value::UInt(300 + key)),
                ])),
            );
        }
        drop(buffer);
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
    fn readers_reclaim_only_the_intersection_including_holes() {
        let tap = tap();
        let fan = tap.fan();
        let a = subscribe(&fan);
        let b = subscribe(&fan);
        for n in 0..4 {
            tap.reply().progress.decide(&Position::new(Value::UInt(n)));
            tap.stage(&Position::new(Value::UInt(n)), Value::UInt(100 + n));
        }
        tap.publish(false);
        a.release(item(0).union(&item(2)).into());
        b.release(item(2).union(&item(3)).into());
        let retained = || {
            let buffer = tap.reply().buffer.lock().unwrap();
            let state = buffer.as_ref().unwrap();
            (0..4)
                .filter(|n| state.rows.contains_key(&Value::UInt(*n)))
                .collect::<Vec<_>>()
        };
        assert_eq!(
            retained(),
            [0, 1, 3],
            "only item 2 is covered by both readers"
        );
        b.release(item(0).into());
        assert_eq!(
            retained(),
            [1, 3],
            "item 1 is retained between released items"
        );
        a.release(rows(Predicate::True).into());
        assert_eq!(retained(), [1], "the second reader still holds 1");
        b.release(item(1).into());
        assert!(retained().is_empty());
        assert!(
            tap.reply().progress.visible().contains(&Value::UInt(1)),
            "reclamation preserves completion"
        );
    }

    #[test]
    fn replies_share_writer_completion_but_reclaim_independently() {
        let first = tap();
        let second = FanOutPort::new_reply(
            Value::UInt(1),
            Extent::UInt,
            Extent::UInt,
            first.reply().progress.clone(),
        );
        let owner = FanOut::new(Arc::new(crate::interpreter::tile_operators::Constant::new(
            Value::UInt(0),
            Extent::UInt,
        )));
        let a = subscribe(&owner.port(&first));
        let b = subscribe(&owner.port(&second));
        let key = Position::new(Value::UInt(7));
        first.stage(&key, Value::UInt(11));
        second.stage(&key, Value::UInt(22));
        first.reply().progress.decide(&key);
        first.publish(false);
        a.release(item(7).into());
        drop(a);
        assert!(
            first.reply().buffer.lock().unwrap().is_none(),
            "the last reader closes only its own reply buffer"
        );
        assert_eq!(second.held(), 1, "the sibling port still owes the reply");
        let Tile::DataFunction {
            domain,
            codomain,
            domain_predicate,
            ..
        } = b.get(item(7))
        else {
            panic!()
        };
        assert!(
            domain_predicate.contains(key.value()),
            "both ports see the writer's decision"
        );
        assert_eq!(
            (*domain, *codomain),
            (Tile::from_uints(vec![7]), Tile::from_uints(vec![22]))
        );
        b.release(item(7).into());
        assert_eq!(
            second.held(),
            0,
            "the second port reclaims on its own release"
        );
    }

    #[test]
    fn retiring_a_lagging_reader_reclaims_without_another_delivery() {
        let tap = tap();
        let fan = tap.fan();
        let fast = subscribe(&fan);
        let slow = subscribe(&fan.feedback());
        tap.stage(&Position::new(Value::UInt(2)), Value::UInt(9));
        tap.publish(false);
        fast.release(item(2).into());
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
        let fan = base.feedback();
        let stage = |n| {
            let item = Position::new(Value::UInt(n));
            tap.stage(&item, Value::UInt(n));
            tap.reply().progress.decide(&item);
            tap.publish(false);
        };
        let reader = subscribe(&fan);
        stage(0);
        assert_eq!(tap.held(), 1);
        if released_all {
            reader.release(rows(Predicate::True).into());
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
        tap.reply().progress.decide(&pos);
        tap.publish(true);
        reader.release(item(3).into());
        assert_eq!(tap.held(), 0);
        tap.stage(&pos, Value::UInt(10));
    }

    #[test]
    fn redundant_wakes_cannot_expose_a_staged_reply_or_decide_a_hole() {
        let tap = tap();
        let reader = read_from(&tap);
        let pos = Position::new(Value::UInt(5));
        tap.stage(&pos, Value::UInt(42));
        tap.reply().progress.decide(&pos);
        tap.reply().progress.decide(&Position::new(Value::UInt(6)));
        let query = item(5).union(&item(6));
        std::thread::scope(|scope| {
            scope.spawn(|| {
                for _ in 0..2 {
                    let early = reader.get_impl(query.clone());
                    assert!(
                        early.to_guard().is_empty(),
                        "a staged decision must not be releasable"
                    );
                    reader.release(early.to_guard().into());
                }
            });
        });
        let (delta, closed) = tap.publish(false);
        assert_eq!(
            delta, query,
            "an absent reply advances the same guard as a fired reply"
        );
        assert!(!closed);
        assert!(
            tap.publish(false).0.is_empty(),
            "a second publication has no new positions"
        );
        let answer = reader.get_impl(query.clone());
        assert!(answer.to_guard().subsumes(&query));
        let Tile::DataFunction {
            domain, codomain, ..
        } = &answer
        else {
            unreachable!()
        };
        assert_eq!(domain.index_at(0), Value::UInt(5));
        assert_eq!(codomain.index_at(0), Value::UInt(42));
        assert_eq!(domain.len(), 1);
        reader.release(answer.to_guard().into());
        assert_eq!(tap.held(), 0);
    }

    #[test]
    fn a_tap_closes_without_another_fired_reply() {
        let tap = tap();
        let _reader = read_from(&tap);
        tap.reply().progress.decide(&Position::new(Value::UInt(3)));
        tap.stage(&Position::new(Value::UInt(3)), Value::UInt(9));
        assert!(
            !tap.reply().progress.visible().contains(&Value::UInt(3)),
            "staged replies wait for store publication"
        );
        tap.publish(false);
        {
            let state = tap.reply().progress.state.lock().unwrap();
            assert!(
                !state.visible.contains(&Value::UInt(2)),
                "a UInt key does not prove a prefix"
            );
            assert!(!state.visible.contains(&Value::UInt(4)));
        }
        tap.publish(true);
        let buffer = tap.reply().buffer.lock().unwrap();
        let state = buffer.as_ref().unwrap();
        assert!(
            tap.reply().progress.visible().is_true(),
            "the writer closes the tap even when its final item fires nothing"
        );
        assert_eq!(state.rows.len(), 1);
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
            Extent::UInt,
        ))));
        let tap = tap();
        let external = owner.port(&tap);
        let feedback = external.feedback();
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
        fast.release(item(3).into());
        tap.stage(&pos, Value::UInt(70));
        tap.reply().progress.decide(&pos);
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
        replacement.release(item(3).into());
        assert_eq!(
            tap.held(),
            0,
            "the whole-key intersection now covers the pending row"
        );
    }
}
