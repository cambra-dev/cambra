use super::*;
#[cfg(test)]
use crate::interpreter::ColumnValue;
use crate::interpreter::Tile;
use crate::interpreter::operator_graph::value;
use crate::interpreter::{BaseType, Consumer, Extent, Value, tuple_field};
#[cfg(test)]
use std::sync::PoisonError;

/// Re-keys a collection of pairs by each pair's first component, `𝐾 ⤇ (𝐽, 𝑉)` to `𝐽 ⤇ 𝑉`, where
/// those keys are distinct: the `map` constructor's re-keying (group by the new key, then take the
/// group's one element) for input whose every new key appears once.
///
/// Its one use is a commit store's reply tap (`src/ccl/design/mutability.md`, "Replies ride
/// their transaction"): the tap's `StoreValueStream`, `Txn ⤇ (𝐼, 𝑉)`, holds the item position the
/// writer committed each value with, and a site commits its items once each. No CCL term names
/// it: op-conversion builds it for the read.
///
/// Where the keys rise with the input's own key order ([`KeyOrder::Rising`]), as a site's do
/// when it commits its items in its source's order, the rising keys are what the operator is
/// for. Once the input is complete through a position, no later position carries a key at or
/// below the one there, so the output is complete through that key: an entry is final as soon
/// as the input is complete through it, where a group-by of the pairs could close no group before
/// the whole input completes. Where they need not ([`KeyOrder::Any`]), the output states complete
/// the keys of the rows in the continuous prefix of positions the input states complete, and
/// every key once the input completes.
///
/// The input release is exact, above a gap as well. A scheduled consume retains the output and
/// releases each input position it consumed. A reader that reads the input directly releases the
/// position of each row whose output key its consumer released, and drops that row from its
/// output. Downstream release removes retained output without delaying release of consumed input.
///
/// Completeness is separate from the input release. Under either order it reads only the rows in
/// the continuous prefix of positions the input states complete. On the consuming path the
/// position-to-key mappings above a gap therefore stay held until the gap closes, although their
/// positions may already be released.
pub struct RekeySorted {
    /// Output tiling: `DataFunction { domain: 𝐽, codomain: 𝑉 }`.
    base: OperatorBase,
    /// The pairs, `DataFunction { domain: 𝐾, codomain: (𝐽, 𝑉) }`.
    input: Arc<dyn TileOperator>,
    /// Whether the keys rise with the input's positions.
    order: KeyOrder,
}

/// How the new keys of [`RekeySorted`]'s input are ordered against its positions.
#[derive(Clone, Copy)]
pub enum KeyOrder {
    /// Each position carries a key above every key at the positions before it.
    Rising,
    /// The keys come in any order.
    Any,
}

impl KeyOrder {
    /// The order a site commits its items in, from its source's positions. A stream's positions,
    /// `UInt`s or a range of them, are delivered in their own order, so its items commit rising.
    /// Any other source's need not be: a product's, a record of its dimensions' positions, and a
    /// concatenation's, a union of its parts', deliver their parts independently, and a keyed
    /// collection's keys, a group-by's say, arrive as their groups complete.
    pub fn of_items(positions: &Extent) -> KeyOrder {
        match positions {
            Extent::Base(BaseType::UInt) | Extent::UIntRange(_) => KeyOrder::Rising,
            _ => KeyOrder::Any,
        }
    }
}

impl RekeySorted {
    pub fn new(input: Arc<dyn TileOperator>, order: KeyOrder) -> Self {
        let tiling = rekeyed_tiling(input.tiling());
        Self {
            base: OperatorBase::new(tiling),
            input,
            order,
        }
    }
}

/// The output tiling for an input of pairs, keyed by the pairs' first component and valued
/// by their second.
fn rekeyed_tiling(input: &Tiling) -> Tiling {
    let Tiling::DataFunction { codomain, .. } = input else {
        panic!("RekeySorted expected a collection, got {input:?}")
    };
    let Tiling::Record(fields) = codomain.as_ref() else {
        panic!("RekeySorted expected a pair, got {input:?}")
    };
    let key = fields
        .get(&tuple_field(0))
        .filter(|key| key.is_scalar())
        .map(Tiling::extent);
    let value = fields.get(&tuple_field(1)).cloned();
    let (Some(key), Some(value)) = (key, value) else {
        panic!("RekeySorted expected pairs of a scalar key and a value, got {input:?}")
    };
    Tiling::data_function(key, value)
}

impl TileOperator for RekeySorted {
    /// A breaker: its pipeline pushes its output to the pipelines that read it.
    fn keys_arrive_by_push(&self) -> bool {
        true
    }

    impl_operator_base!();

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        visit(value("input", &*self.input));
    }

    fn subscribe(
        self: Arc<Self>,
        _intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        let input = BreakerInput::new(consumer, self.input.tiling(), false);
        share_breaker(RekeySortedProducer {
            base: ProducerBase::new(
                RekeySortedProducer::alloc_id(),
                self.tiling(),
                self.clone(),
                cx,
            )
            .breaking(input.downstream, input.placement),
            input: self.input.clone().subscribe(
                self.input.tiling().universal_guard(),
                input.consumer,
                cx,
            ),
            state: Mutex::new(RekeyState {
                output: self.tiling().empty_tile(),
                held: Vec::new(),
                complete: Complete::new(self.order),
                released_through: None,
                consumed: Predicate::False,
                changes: None,
            }),
        })
    }
}

/// Producer for [`RekeySorted`].
struct RekeySortedProducer {
    base: ProducerBase,
    input: Box<dyn TileProducer>,
    // shared-state-ok: this producer's own state, which `get`, `consume_impl` and `release` change
    // through `&self` on any worker thread; no other operator holds it.
    state: Mutex<RekeyState>,
}
#[derive(serde::Serialize, serde::Deserialize)]
struct RekeyState {
    output: Tile,
    /// Position-to-key mappings above the consumed input prefix, in position order. These
    /// survive output release until an earlier input gap closes and their keys can advance
    /// output completeness.
    held: Vec<(Value, Value)>,
    /// The keys the output has called complete. They only grow, and a release of their rows
    /// does not shrink them.
    complete: Complete,
    /// Under rising keys, the greatest key whose row a release of an unplaced breaker dropped
    /// from `held` without calling it complete (`release_impl`). A row that arrives later carries
    /// a key above it.
    released_through: Option<Value>,
    consumed: Predicate,
    /// The keys changed and removed since a durable run's latest copy took them
    /// ([`Checkpointed::take_changes`]), `None` until the first copy asks.
    #[serde(skip)]
    changes: Option<Changes>,
}

/// A [`RekeyState`]'s parts outside its output's keys, which a delta carries whole.
#[derive(PartialEq, serde::Serialize, serde::Deserialize)]
struct RekeyWhole {
    held: Vec<(Value, Value)>,
    complete: Complete,
    released_through: Option<Value>,
    consumed: Predicate,
    /// The output's domain predicate: the keys it states complete.
    stated: Predicate,
}

impl RekeyState {
    fn whole(&self) -> RekeyWhole {
        RekeyWhole {
            held: self.held.clone(),
            complete: self.complete.clone(),
            released_through: self.released_through.clone(),
            consumed: self.consumed.clone(),
            stated: stated(&self.output).clone(),
        }
    }

    /// The output compacted and the whole parts, for comparing two states: a release marks the
    /// keys it removes deleted, where a delta applied to a copy drops them.
    fn compacted(mut self) -> (Tile, RekeyWhole) {
        self.output.compact();
        let whole = self.whole();
        (self.output, whole)
    }
}

/// The keys `output` states complete.
fn stated(output: &Tile) -> &Predicate {
    let Tile::DataFunction {
        domain_predicate, ..
    } = output
    else {
        unreachable!("RekeySorted outputs a collection")
    };
    domain_predicate
}

impl TileProducer for RekeySortedProducer {
    impl_producer_base!();

    /// Output keys name different positions; the input is read whole.
    fn input_level(&self, _role: &str, _level: CurryLevel) -> Option<CurryLevel> {
        None
    }

    fn state_info(&self) -> ProducerStateInfo {
        let mut state_guard = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        let state = &mut *state_guard;

        ProducerStateInfo::holding(state.output.cell_count() + state.held.len())
    }

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("input", &*self.input);
    }

    fn visit_input_producers_mut(&mut self, visit: &mut dyn FnMut(&str, &mut dyn TileProducer)) {
        visit("input", &mut *self.input);
    }

    fn as_breaking_mut(&mut self) -> Option<&mut dyn BreakingProducer> {
        Some(self)
    }

    fn answers_from_state(&self) -> bool {
        true
    }

    fn get_impl(&self, guard: TileGuard) -> Tile {
        let mut state_guard = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        let state = &mut *state_guard;

        let mut tile = state.output.clone();
        tile.restrict_to(&guard.projection_for(self), self.tiling());
        tile
    }

    fn release_impl(&self, _obsolete_guard: TileGuard) {
        let mut state_guard = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        let state = &mut *state_guard;

        state.output.remove_guarded(self.reclaimed_guard().clone());
        // The reclaimed guard names every key released so far, and the output holds none of them:
        // a consume drops a released key from what it merges (`read_input`).
        if let Some(Changes::Keyed {
            removed,
            whole_changed,
            ..
        }) = &mut state.changes
        {
            *removed = removed.union(&self.reclaimed_guard());
            *whole_changed = true;
        }
        if self
            .base
            .placement
            .as_ref()
            .is_some_and(|at| at.get().is_some())
        {
            return;
        }
        let released = self.reclaimed_guard().clone();
        if released.is_universal() {
            return self.input.release(self.input.tiling().universal_guard());
        }
        // Each row whose key is released is this read's no longer, so its position goes
        // upstream exactly, above a gap as well: the input's slot then holds what this read
        // has finished with, which is where a read that replaces it across a reload starts.
        let (done, held): (Vec<_>, Vec<_>) = std::mem::take(&mut state.held)
            .into_iter()
            .partition(|(key, _)| released.covers_path(std::slice::from_ref(key)));
        state.held = held;
        if done.is_empty() {
            return;
        }
        if matches!(state.complete, Complete::Through(_)) {
            let greatest = done
                .iter()
                .map(|(key, _)| key)
                .max_by(|a, b| a.partial_cmp(b).expect("the keys of one domain compare"));
            if let Some(greatest) = greatest
                && state
                    .released_through
                    .as_ref()
                    .is_none_or(|through| greatest > through)
            {
                state.released_through = Some(greatest.clone());
            }
        }
        let positions = Predicate::union_all(
            done.into_iter()
                .map(|(_, at)| Predicate::point(at))
                .collect(),
        );
        self.input
            .release(TileGuard::Function(FunctionGuard::Domain(positions)));
    }
}

impl RekeySortedProducer {
    /// The continuous consumed prefix, whose keys rising keys make complete.
    fn consumed_prefix(&self, state: &RekeyState) -> Predicate {
        match &state.consumed {
            Predicate::True => Predicate::True,
            Predicate::False => Predicate::False,
            Predicate::Intervals(intervals) => {
                intervals
                    .intervals()
                    .first()
                    .map_or(Predicate::False, |first| {
                        let prefix =
                            Predicate::intervals(intervalsets::IntervalSet::from(first.clone()));
                        if prefix.as_at_or_below().is_some() {
                            prefix
                        } else {
                            Predicate::False
                        }
                    })
            }
            other => panic!("RekeySorted consumes a region of ordered input positions: {other:?}"),
        }
    }

    fn read_input(&self, state: &mut RekeyState, input_guard: TileGuard) -> Tile {
        let input = self.input.get(input_guard);
        let Tile::DataFunction {
            row_starts,
            domain: positions,
            codomain,
            domain_predicate,
            deleted,
            ..
        } = input
        else {
            panic!("RekeySorted expected a collection, got {input:?}")
        };
        assert_eq!(row_starts, vec![0], "RekeySorted re-keys one collection");
        assert!(
            deleted.is_empty(),
            "RekeySorted re-keys every row of its input"
        );
        let Tile::Record { mut fields, absent } = *codomain else {
            panic!("RekeySorted expected pairs")
        };
        assert!(absent.is_empty(), "RekeySorted reads whole pairs");
        let keys = fields.remove(&tuple_field(0)).expect("a pair has a key");
        let mut values = fields.remove(&tuple_field(1)).expect("a pair has a value");
        let rows: Vec<(Value, Value)> = (0..positions.len())
            .map(|row| (keys.index_at(row), positions.index_at(row)))
            .collect();
        // `held` is in position order, so a position is looked up by binary search.
        let arrived: Vec<(Value, Value)> = rows
            .iter()
            .filter(|(_, at)| {
                state
                    .held
                    .binary_search_by(|(_, held)| {
                        held.partial_cmp(at).expect("ordered input positions")
                    })
                    .is_err()
            })
            .cloned()
            .collect();
        // A released key is complete, so its row had arrived when it was released: a row
        // seen for the first time cannot carry one.
        debug_assert!(
            arrived.iter().all(|(key, _)| !self
                .reclaimed_guard()
                .covers_path(std::slice::from_ref(key))),
            "a row arrived under a key {} has already released",
            self.name()
        );
        // Rising keys are the precondition the completeness below rests on, so a violation
        // stops here rather than declaring a key complete that a later row carries. Every key
        // through `through` is complete, so a row not seen before carries a key above it. The
        // check reads `complete` rather than `held`, because rows of the consumed prefix have
        // left `held`.
        if let Complete::Through(Some(through)) = &state.complete
            && let Some((key, at)) = arrived.iter().find(|(key, _)| key <= through)
        {
            panic!(
                "RekeySorted's keys rise with its input's order: key {key:?} at position \
                 {at:?} arrived after keys through {through:?} were complete"
            );
        }
        // A release of an unplaced breaker drops rows from `held` without calling their keys
        // complete, so the greatest key it dropped bounds what arrives after it the same way.
        if let Some(through) = &state.released_through
            && let Some((key, at)) = arrived.iter().find(|(key, _)| key <= through)
        {
            panic!(
                "RekeySorted's keys rise with its input's order: key {key:?} at position \
                 {at:?} arrived after the row of key {through:?} was released"
            );
        }
        state.consumed = state.consumed.union(&domain_predicate);
        state.held.extend(arrived);
        state
            .held
            .sort_by(|a, b| a.1.partial_cmp(&b.1).expect("ordered input positions"));
        // `held` holds every arrived row above the consumed prefix in position order, so its
        // keys rise across morsels and within this one.
        assert!(
            !matches!(state.complete, Complete::Through(_))
                || state.held.windows(2).all(|w| w[0].0 < w[1].0),
            "RekeySorted's keys rise with its input's order"
        );
        let prefix = self.consumed_prefix(state);
        for (key, at) in &state.held {
            if prefix.contains(at) {
                state.complete.add(key);
            }
        }
        let complete = match prefix.is_true() {
            true => Predicate::True,
            false => {
                let Tiling::DataFunction { domain, .. } = self.tiling() else {
                    unreachable!("RekeySorted outputs a collection")
                };
                state.complete.predicate(domain)
            }
        };
        if values.holds_a_level() {
            // Nested statements name the input positions. Extracting each value removes
            // that position; placing it under its new key qualifies the statements there.
            let source_values = Tile::data_function(
                *positions,
                Box::new(values),
                domain_predicate.clone(),
                deleted.clone(),
            );
            let level = CurryLevel::new(1);
            values = self.tiling().values_at(level).empty_at_no_rows();
            for (row, (key, _)) in rows.iter().enumerate() {
                let mut value = source_values
                    .group_at(level, row)
                    .expect("a re-keyed value has an input row")
                    .into_owned();
                value.map_level_predicates(&mut |depth, pred| {
                    pred.beneath(std::slice::from_ref(key), depth)
                });
                values.merge_rows(value);
            }
        }
        // A collection's keys ascend, which keys in any order are put in.
        let mut order: Vec<usize> = (0..rows.len()).collect();
        order.sort_by(|&a, &b| {
            rows[a]
                .0
                .partial_cmp(&rows[b].0)
                .expect("the keys of one domain compare")
        });
        assert!(
            order.windows(2).all(|w| rows[w[0]].0 != rows[w[1]].0),
            "RekeySorted's keys are distinct"
        );
        let (keys, values) = match order.iter().enumerate().all(|(at, &row)| at == row) {
            true => (keys, values),
            false => (
                keys.select_indices(order.iter().copied(), order.len()),
                values.select_rows(&order),
            ),
        };
        let mut out = Tile::data_function(keys, Box::new(values), complete, deleted);
        // The rows above a gap in the released keys, which the input still holds.
        let released = self.reclaimed_guard().clone();
        if !released.is_empty() {
            out.remove_guarded(released);
        }
        out
    }
}

impl Breaker for RekeySortedProducer {
    /// The keys complete with the consumed prefix of its input, which packages extend in order.
    fn consumes_concurrently(&self) -> bool {
        false
    }

    fn input_tiling(&self, _: InputId) -> Tiling {
        self.input.tiling().clone()
    }

    fn input_taken(&self, _: InputId) -> TileGuard {
        self.input.obsolete_guard().clone()
    }

    fn as_producer(&self) -> Option<&dyn BreakingProducer> {
        Some(self)
    }

    fn consume_impl(&self, _: InputId, guard: TileGuard) {
        let mut state_guard = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        let state = &mut *state_guard;

        let tile = self.read_input(state, guard.clone());
        if let Some(Changes::Keyed {
            changed,
            whole_changed,
            ..
        }) = &mut state.changes
        {
            // A consume moves the input consumed and the rows held, which the whole parts hold.
            *whole_changed = true;
            if let Some(keys) = tile.live_keys() {
                let keys =
                    Predicate::union_all(keys.map(|(_, key)| Predicate::point(key)).collect());
                *changed = changed.union(&TileGuard::Function(FunctionGuard::Domain(keys)));
            }
        }
        state.output.merge(tile);
        // What is consumed goes upstream exactly, above a gap as well, so the input's slot holds
        // what this read has finished with. The rows above a gap stay held: their keys become
        // complete only once the gap closes.
        self.input
            .release(TileGuard::Function(FunctionGuard::Domain(
                state.consumed.clone(),
            )));
        let prefix = self.consumed_prefix(state);
        state
            .held
            .retain(|(_, position)| !prefix.contains(position));
    }
}

impl BreakingProducer for RekeySortedProducer {
    fn complete(&self) -> TileGuard {
        let mut state_guard = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        let state = &mut *state_guard;

        state.output.to_guard()
    }

    fn morsels(&self, guard: &TileGuard, rows: usize) -> Vec<TileGuard> {
        let mut state_guard = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        let state = &mut *state_guard;

        cut_at_keys(
            guard,
            state
                .output
                .live_keys()
                .into_iter()
                .flatten()
                .map(|(_, key)| key),
            rows,
            self.tiling(),
        )
    }
}

impl Checkpointed for RekeySortedProducer {
    /// The output, the rows held above a gap, the keys called complete, and the input consumed and
    /// released.
    fn checkpoint(&self) -> Vec<u8> {
        let state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        checkpoint::encode(
            &self.name(),
            &RekeyState {
                output: state.output.clone(),
                held: state.held.clone(),
                complete: state.complete.clone(),
                released_through: state.released_through.clone(),
                consumed: state.consumed.clone(),
                changes: None,
            },
        )
    }

    fn restore(&mut self, state: &[u8]) {
        *self.state.get_mut().unwrap_or_else(PoisonError::into_inner) =
            checkpoint::decode::<RekeyState>(&self.name(), state);
    }

    /// The keys each consume merged into the output, and the keys released as of the latest
    /// release. A first call starts gathering and answers [`Changes::Whole`].
    fn take_changes(&self) -> Changes {
        let mut state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        let empty = Changes::Keyed {
            changed: self.tiling().empty_guard(),
            removed: self.tiling().empty_guard(),
            whole_changed: false,
        };
        state.changes.replace(empty).unwrap_or(Changes::Whole)
    }

    /// The output's entries at the keys `changed` covers, and the rest of the state whole: the
    /// rows held above a gap, the keys called complete, the input consumed, and the keys the
    /// output states complete. The cut tests each of the output's keys ([`Tile::select_part`]):
    /// a consume merges its rows into the output in the order they arrive.
    fn checkpoint_delta(&self, changed: &TileGuard) -> DeltaParts {
        let state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        let mut region = state
            .output
            .select_part(&TileGuard::Function(FunctionGuard::Domain(
                changed.whole_keys(),
            )));
        region.compact();
        DeltaParts {
            region: checkpoint::encode(&self.name(), &region),
            whole: checkpoint::encode(&self.name(), &state.whole()),
        }
    }

    fn apply_deltas(&self, state: &[u8], deltas: &[Delta]) -> Vec<u8> {
        let name = self.name();
        let mut saved = checkpoint::decode::<RekeyState>(&name, state);
        for delta in deltas {
            saved
                .output
                .remove_guarded(delta.changed.union(&delta.removed));
            saved.output.compact();
            saved
                .output
                .merge(checkpoint::decode::<Tile>(&name, &delta.region));
            let whole = checkpoint::decode::<RekeyWhole>(&name, &delta.whole);
            let Tile::DataFunction {
                domain_predicate, ..
            } = &mut saved.output
            else {
                unreachable!("RekeySorted outputs a collection")
            };
            *domain_predicate = whole.stated;
            saved.held = whole.held;
            saved.complete = whole.complete;
            saved.released_through = whole.released_through;
            saved.consumed = whole.consumed;
        }
        checkpoint::encode(&name, &saved)
    }

    /// A release marks the keys it removes deleted, where a delta drops them, so the outputs
    /// compare compacted.
    fn same_checkpoint(&self, a: &[u8], b: &[u8]) -> bool {
        let name = self.name();
        checkpoint::decode::<RekeyState>(&name, a).compacted()
            == checkpoint::decode::<RekeyState>(&name, b).compacted()
    }
}

/// The keys a [`RekeySortedProducer`] has called complete.
#[derive(Clone, PartialEq, serde::Serialize, serde::Deserialize)]
enum Complete {
    /// Under [`KeyOrder::Rising`], every key through the highest complete one, `None` before
    /// any.
    Through(Option<Value>),
    /// Under [`KeyOrder::Any`], the complete keys themselves.
    Any(Predicate),
}

impl Complete {
    fn new(order: KeyOrder) -> Complete {
        match order {
            KeyOrder::Rising => Complete::Through(None),
            KeyOrder::Any => Complete::Any(Predicate::False),
        }
    }

    /// Call `key`'s row complete.
    fn add(&mut self, key: &Value) {
        match self {
            Complete::Through(through) => {
                if through.as_ref().is_none_or(|through| key > through) {
                    *through = Some(key.clone());
                }
            }
            Complete::Any(keys) if !keys.contains(key) => {
                *keys = keys.union(&Predicate::point(key.clone()));
            }
            Complete::Any(_) => {}
        }
    }

    /// The complete keys over the output's domain `key`.
    fn predicate(&self, key: &Extent) -> Predicate {
        match self {
            Complete::Through(None) => Predicate::False,
            Complete::Through(Some(through)) => Predicate::at_or_below_in(through.clone(), key),
            Complete::Any(keys) => keys.clone(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interpreter::BaseType;
    use crate::interpreter::tile_operators::test_helpers::ReleaseSpy;
    use bit_set::BitSet;
    use std::collections::HashMap;

    /// Commits at `positions`, each carrying the pair `(key, value)`.
    fn pairs(positions: &[u64], keys: &[u64], values: &[i64], complete: Predicate) -> Tile {
        Tile::data_function(
            Tile::from_uints(positions.to_vec()),
            Box::new(Tile::record(HashMap::from([
                (tuple_field(0), Tile::from_uints(keys.to_vec())),
                (
                    tuple_field(1),
                    Tile::Scalar(ColumnValue::Ints(values.to_vec())),
                ),
            ]))),
            complete,
            BitSet::new(),
        )
    }

    fn pair_tiling() -> Tiling {
        Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::cells(Extent::Record(HashMap::from([
                (tuple_field(0), Extent::Base(BaseType::UInt)),
                (tuple_field(1), Extent::Base(BaseType::Int)),
            ]))),
        )
    }

    /// A producer over `input`, pulled once, with the guards it forwards upstream.
    fn pulled(input: Tile) -> (RekeySortedProducer, Tile, Arc<RwLock<Vec<TileGuard>>>) {
        pulled_in(input, KeyOrder::Rising)
    }

    /// [`pulled`] for keys ordered as `order` says.
    fn pulled_in(
        input: Tile,
        order: KeyOrder,
    ) -> (RekeySortedProducer, Tile, Arc<RwLock<Vec<TileGuard>>>) {
        let (spy, released) = ReleaseSpy::new(input, pair_tiling());
        let tiling = rekeyed_tiling(&pair_tiling());
        let mut producer = RekeySortedProducer {
            base: ProducerBase::unowned(RekeySortedProducer::alloc_id(), &tiling),
            input: Box::new(spy),
            state: Mutex::new(RekeyState {
                output: tiling.empty_tile(),
                held: Vec::new(),
                complete: Complete::new(order),
                released_through: None,
                consumed: Predicate::False,
                changes: None,
            }),
        };
        producer.consume_in_pipeline(InputId::ONLY, pair_tiling().universal_guard());
        let out = producer.get(tiling.universal_guard());
        (producer, out, released)
    }

    /// A producer over rising keys that consumed `input` and runs unplaced, and the guards it
    /// forwards upstream from then on. The input states its rows incomplete, so they are no
    /// consumed prefix: the consume holds every row and releases no position, and a release of
    /// the output's keys forwards the positions that carry them
    /// (`RekeySortedProducer::release_impl`).
    fn consumed_unreleased(input: Tile) -> (RekeySortedProducer, Arc<RwLock<Vec<TileGuard>>>) {
        let (spy, released) = ReleaseSpy::new(input, pair_tiling());
        let tiling = rekeyed_tiling(&pair_tiling());
        let mut producer = RekeySortedProducer {
            base: ProducerBase::unowned(RekeySortedProducer::alloc_id(), &tiling),
            input: Box::new(spy),
            state: Mutex::new(RekeyState {
                output: tiling.empty_tile(),
                held: Vec::new(),
                complete: Complete::new(KeyOrder::Rising),
                released_through: None,
                consumed: Predicate::False,
                changes: None,
            }),
        };
        producer.consume_in_pipeline(InputId::ONLY, pair_tiling().universal_guard());
        // Unplaced after the consume, as a scope body's source runs: a placed breaker's input
        // releases only the consumed prefix.
        if let Some(placement) = &producer.base.placement {
            placement.set(None);
        }
        let mut released_now = released.write().unwrap_or_else(PoisonError::into_inner);
        assert!(
            released_now.iter().all(TileGuard::is_empty),
            "a consume of rows stated incomplete releases no position: {released_now:?}"
        );
        released_now.clear();
        drop(released_now);
        (producer, released)
    }

    fn keys(keys: Predicate) -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(keys))
    }

    fn uint(n: u64) -> Value {
        Value::UInt(n)
    }

    /// A later morsel releases its own tick and no unread earlier one, and does not rule the
    /// earlier tick's output key absent.
    #[test]
    fn reverse_morsels_release_only_what_they_consumed() {
        use crate::interpreter::tile_operators::test_helpers::ProjectionSpy;
        let input_tiling = pair_tiling();
        let (spy, _, releases) = ProjectionSpy::new(
            pairs(&[0, 1], &[0, 1], &[10, 20], Predicate::True),
            input_tiling,
        );
        let tiling = rekeyed_tiling(&pair_tiling());
        let mut producer = RekeySortedProducer {
            base: ProducerBase::unowned(RekeySortedProducer::alloc_id(), &tiling),
            input: Box::new(spy),
            state: Mutex::new(RekeyState {
                output: tiling.empty_tile(),
                held: Vec::new(),
                complete: Complete::new(KeyOrder::Rising),
                released_through: None,
                consumed: Predicate::False,
                changes: None,
            }),
        };
        producer.consume_in_pipeline(InputId::ONLY, keys(Predicate::point(uint(1))));
        assert_eq!(
            producer.input.obsolete_guard(),
            keys(Predicate::point(uint(1)))
        );
        let Tile::DataFunction {
            domain_predicate, ..
        } = &producer.state.get_mut().unwrap().output
        else {
            unreachable!()
        };
        assert!(!domain_predicate.contains(&uint(0)));
        producer.release(keys(Predicate::point(uint(1))));
        producer.consume_in_pipeline(InputId::ONLY, keys(Predicate::point(uint(0))));
        let domain = producer
            .tiling()
            .domain_extent()
            .expect("a keyed collection");
        assert!(
            producer
                .state
                .get_mut()
                .unwrap()
                .complete
                .predicate(&domain)
                .contains(&uint(1))
        );
        assert_eq!(
            producer.input.obsolete_guard(),
            keys(Predicate::at_or_below(uint(1)))
        );
        // Every release names consumed ticks only.
        assert!(
            releases
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .iter()
                .all(|guard| keys(Predicate::at_or_below(uint(1))).subsumes(guard)),
            "{:?}",
            releases.read().unwrap_or_else(PoisonError::into_inner)
        );
    }

    /// The output is complete through the key at the input's last complete position, before
    /// the input completes.
    #[test]
    fn completeness_passes_through_by_key() {
        let (_, out, _) = pulled(pairs(
            &[3, 7, 9],
            &[0, 1, 2],
            &[10, 20, 30],
            Predicate::at_or_below(uint(7)),
        ));
        let Tile::DataFunction {
            domain,
            codomain,
            domain_predicate,
            ..
        } = out
        else {
            panic!("expected a collection")
        };
        assert_eq!(domain, Box::new(Tile::from_uints(vec![0, 1, 2])));
        assert_eq!(*codomain, Tile::Scalar(ColumnValue::Ints(vec![10, 20, 30])));
        assert_eq!(domain_predicate, Predicate::at_or_below(uint(1)));
    }

    #[test]
    fn nested_variant_statements_follow_the_new_keys() {
        use crate::ccl::{FieldKey, TagMap};
        use crate::interpreter::UnionArm;

        let tag = FieldKey::Name("payload".into());
        let value_tiling = Tiling::Union(TagMap::from_arms(vec![(
            tag.clone(),
            Tiling::data_function(
                Extent::Base(BaseType::UInt),
                Tiling::Scalar(Extent::Base(BaseType::Int)),
            ),
        )]));
        let input_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::Record(HashMap::from([
                (tuple_field(0), Tiling::cells(Extent::Base(BaseType::UInt))),
                (tuple_field(1), value_tiling),
            ])),
        );
        let nested = Tile::grouped(
            vec![0, 1],
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![10, 20]))),
            Predicate::qualified(Predicate::point(uint(7)), Predicate::point(uint(0))).union(
                &Predicate::qualified(Predicate::point(uint(9)), Predicate::point(uint(1))),
            ),
            BitSet::new(),
        );
        let input = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![7, 9])),
            Box::new(Tile::record(HashMap::from([
                (tuple_field(0), Tile::Scalar(ColumnValue::UInts(vec![0, 2]))),
                (
                    tuple_field(1),
                    Tile::Union(TagMap::from_arms(vec![(
                        tag.clone(),
                        UnionArm {
                            rows: vec![0, 1],
                            tile: nested,
                        },
                    )])),
                ),
            ]))),
            Predicate::False,
            BitSet::new(),
        );
        let (spy, _) = ReleaseSpy::new(input, input_tiling.clone());
        let tiling = rekeyed_tiling(&input_tiling);
        let mut producer = RekeySortedProducer {
            base: ProducerBase::unowned(RekeySortedProducer::alloc_id(), &tiling),
            input: Box::new(spy),
            state: Mutex::new(RekeyState {
                output: tiling.empty_tile(),
                held: Vec::new(),
                complete: Complete::new(KeyOrder::Rising),
                released_through: None,
                consumed: Predicate::False,
                changes: None,
            }),
        };
        producer.consume_in_pipeline(InputId::ONLY, input_tiling.universal_guard());
        let out = producer.get(tiling.universal_guard());
        let Tile::DataFunction { codomain, .. } = out else {
            panic!("a collection")
        };
        let Tile::Union(arms) = *codomain else {
            panic!("a variant")
        };
        let Tile::DataFunction {
            domain_predicate, ..
        } = &arms.get(&tag).unwrap().tile
        else {
            panic!("a collection payload")
        };
        assert!(domain_predicate.contains_path(&[uint(0), uint(0)]));
        assert!(domain_predicate.contains_path(&[uint(2), uint(1)]));
        assert!(!domain_predicate.contains_path(&[uint(0), uint(1)]));
        assert!(!domain_predicate.contains_path(&[uint(7), uint(0)]));
        assert!(!domain_predicate.contains_path(&[uint(9), uint(1)]));
    }

    /// Released keys whose rows were consumed and not released release exactly the positions
    /// that carry them.
    #[test]
    fn released_keys_release_the_positions_that_carry_them() {
        let (producer, released) = consumed_unreleased(pairs(
            &[3, 7, 9],
            &[0, 1, 2],
            &[10, 20, 30],
            Predicate::False,
        ));
        producer.release(keys(Predicate::at_or_below(uint(1))));
        assert_eq!(
            *released.read().unwrap_or_else(PoisonError::into_inner),
            vec![keys(
                Predicate::point(uint(3)).union(&Predicate::point(uint(7)))
            )]
        );
    }

    /// A key released above a gap releases its position at once, and the key leaves the output;
    /// the gap's position is released when its key is.
    #[test]
    fn a_key_released_above_a_gap_releases_its_position() {
        let (producer, released) = consumed_unreleased(pairs(
            &[3, 7, 9],
            &[0, 1, 2],
            &[10, 20, 30],
            Predicate::False,
        ));
        producer.release(keys(Predicate::point(uint(1))));
        assert_eq!(
            *released.read().unwrap_or_else(PoisonError::into_inner),
            vec![keys(Predicate::point(uint(7)))]
        );
        let out = producer.get(producer.tiling().universal_guard());
        assert_eq!(
            out.live_keys()
                .map(|k| k.map(|(_, key)| key).collect::<Vec<_>>()),
            Some(vec![uint(0), uint(2)])
        );
        producer.release(keys(Predicate::point(uint(0))));
        assert_eq!(
            *released.read().unwrap_or_else(PoisonError::into_inner),
            vec![
                keys(Predicate::point(uint(7))),
                keys(Predicate::point(uint(3)))
            ]
        );
    }

    /// Key 10 at position 0 is consumed while nothing is complete and then released, which drops
    /// its row. Key 5 then arrives at position 1, beneath it.
    #[test]
    #[should_panic(expected = "RekeySorted's keys rise with its input's order")]
    fn keys_falling_beneath_a_released_row_fail() {
        let (mut producer, _) = consumed_unreleased(pairs(&[0], &[10], &[1], Predicate::False));
        producer.release(keys(Predicate::point(uint(10))));
        // The input answers what arrived since, without the released position 0.
        let (grown, _) = ReleaseSpy::new(pairs(&[1], &[5], &[2], Predicate::False), pair_tiling());
        producer.input = Box::new(grown);
        producer.consume_in_pipeline(InputId::ONLY, pair_tiling().universal_guard());
    }

    #[test]
    fn a_pull_at_some_keys_answers_those_keys() {
        let (producer, _, _) = pulled(pairs(
            &[3, 7, 9],
            &[0, 1, 2],
            &[10, 20, 30],
            Predicate::True,
        ));
        let out = producer.get(keys(Predicate::point(uint(1))));
        let Tile::DataFunction {
            domain, codomain, ..
        } = out
        else {
            panic!("expected a collection")
        };
        assert_eq!(domain, Box::new(Tile::from_uints(vec![1])));
        assert_eq!(*codomain, Tile::Scalar(ColumnValue::Ints(vec![20])));
    }

    /// A pull of nothing answers the empty tile without pulling the input, and keeps the rows
    /// the last consume held.
    #[test]
    fn a_pull_of_nothing_reads_no_input() {
        use crate::interpreter::tile_operators::test_helpers::{ProjectionSpy, keys_between};
        let (spy, pulled, _) = ProjectionSpy::new(
            pairs(&[3, 7, 9], &[0, 1, 2], &[10, 20, 30], Predicate::True),
            pair_tiling(),
        );
        let tiling = rekeyed_tiling(&pair_tiling());
        let mut producer = RekeySortedProducer {
            base: ProducerBase::unowned(RekeySortedProducer::alloc_id(), &tiling),
            input: Box::new(spy),
            state: Mutex::new(RekeyState {
                output: tiling.empty_tile(),
                held: Vec::new(),
                complete: Complete::new(KeyOrder::Rising),
                released_through: None,
                consumed: Predicate::False,
                changes: None,
            }),
        };
        assert_eq!(producer.get(tiling.empty_guard()), tiling.empty_tile());
        assert!(
            pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty(),
            "{:?}",
            pulled.read().unwrap_or_else(PoisonError::into_inner)
        );
        assert!(producer.state.get_mut().unwrap().held.is_empty());
        // Positions 3 through 9 are no prefix of the input, so their rows stay held.
        producer.consume_in_pipeline(InputId::ONLY, keys_between(3, 9));
        let held = producer.state.get_mut().unwrap().held.clone();
        assert_eq!(held.len(), 3);
        assert_eq!(producer.get(tiling.empty_guard()), tiling.empty_tile());
        assert_eq!(
            pulled.read().unwrap_or_else(PoisonError::into_inner).len(),
            1,
            "{:?}",
            pulled.read().unwrap_or_else(PoisonError::into_inner)
        );
        assert_eq!(producer.state.get_mut().unwrap().held, held);
    }

    /// A breaker over rising keys, whose input holds `row_keys` at positions 0, 1, …, consuming
    /// `positions` one morsel at a time, in that order.
    fn consumed_one_at_a_time(row_keys: &[u64], positions: &[u64]) -> RekeySortedProducer {
        consumed_one_at_a_time_in(row_keys, positions, KeyOrder::Rising)
    }

    /// [`consumed_one_at_a_time`] for keys ordered as `order` says.
    fn consumed_one_at_a_time_in(
        row_keys: &[u64],
        positions: &[u64],
        order: KeyOrder,
    ) -> RekeySortedProducer {
        use crate::interpreter::tile_operators::test_helpers::ProjectionSpy;
        let all: Vec<u64> = (0..row_keys.len() as u64).collect();
        let values: Vec<i64> = (0..row_keys.len() as i64).collect();
        let (spy, _, _) = ProjectionSpy::new(
            pairs(&all, row_keys, &values, Predicate::True),
            pair_tiling(),
        );
        let tiling = rekeyed_tiling(&pair_tiling());
        let mut producer = RekeySortedProducer {
            base: ProducerBase::unowned(RekeySortedProducer::alloc_id(), &tiling),
            input: Box::new(spy),
            state: Mutex::new(RekeyState {
                output: tiling.empty_tile(),
                held: Vec::new(),
                complete: Complete::new(order),
                released_through: None,
                consumed: Predicate::False,
                changes: None,
            }),
        };
        for &at in positions {
            producer.consume_in_pipeline(InputId::ONLY, keys(Predicate::point(uint(at))));
        }
        producer
    }

    /// Key 5 at position 1 arrives after position 0's key 10 made every key through 10
    /// complete: the keys fall across the two morsels.
    #[test]
    #[should_panic(expected = "RekeySorted's keys rise with its input's order")]
    fn keys_falling_across_two_morsels_fail() {
        consumed_one_at_a_time(&[10, 5], &[0, 1]);
    }

    /// Key 10 at position 2 arrives above the gap at positions 0 and 1, so nothing is complete,
    /// and key 20 then arrives at position 1, beneath it: the retained rows' keys fall in
    /// position order.
    #[test]
    #[should_panic(expected = "RekeySorted's keys rise with its input's order")]
    fn keys_falling_beneath_a_row_held_above_a_gap_fail() {
        consumed_one_at_a_time(&[5, 20, 10], &[2, 1]);
    }

    /// Positions consumed in reverse with keys rising in position order are valid: nothing is
    /// complete until position 0 arrives, and then keys 10 and 20 are.
    #[test]
    fn rising_keys_consumed_in_reverse_are_complete_once_the_prefix_arrives() {
        let mut producer = consumed_one_at_a_time(&[10, 20], &[1, 0]);
        let Tile::DataFunction {
            domain,
            domain_predicate,
            ..
        } = &producer.state.get_mut().unwrap().output
        else {
            panic!("expected a collection")
        };
        let mut keys: Vec<Value> = (0..domain.len()).map(|row| domain.index_at(row)).collect();
        keys.sort_by(|a, b| a.partial_cmp(b).expect("keys compare"));
        assert_eq!(keys, [uint(10), uint(20)]);
        for key in [10, 20] {
            assert!(
                domain_predicate.contains(&uint(key)),
                "{domain_predicate:?}"
            );
        }
    }

    /// Keys in any order are answered in key order, and each is complete where its row is.
    #[test]
    fn keys_in_any_order_are_complete_where_their_rows_are() {
        let (_, out, _) = pulled_in(
            pairs(
                &[3, 7, 9],
                &[0, 2, 1],
                &[10, 20, 30],
                Predicate::at_or_below(uint(7)),
            ),
            KeyOrder::Any,
        );
        let Tile::DataFunction {
            domain,
            codomain,
            domain_predicate,
            ..
        } = out
        else {
            panic!("expected a collection")
        };
        assert_eq!(domain, Box::new(Tile::from_uints(vec![0, 1, 2])));
        assert_eq!(*codomain, Tile::Scalar(ColumnValue::Ints(vec![10, 30, 20])));
        assert_eq!(
            domain_predicate,
            Predicate::point(uint(0)).union(&Predicate::point(uint(2)))
        );
    }

    #[test]
    fn a_universal_release_releases_the_input() {
        let (producer, _, released) = pulled(pairs(&[3, 7], &[0, 1], &[10, 20], Predicate::True));
        producer.release(producer.tiling().universal_guard());
        assert!(
            released
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .iter()
                .any(TileGuard::is_universal),
            "{:?}",
            released.read().unwrap_or_else(PoisonError::into_inner)
        );
    }

    /// A base and the deltas a rekey names, applied in order, give its checkpoint: after consumes
    /// that add keys, and after a release that drops one. The keys rise with the positions or come
    /// in any order, and the release reaches the rekey placed, as a pipeline's breaker, or
    /// unplaced, as a scope body's source.
    #[rstest::rstest]
    #[case::rising_placed(KeyOrder::Rising, true)]
    #[case::rising_unplaced(KeyOrder::Rising, false)]
    #[case::any_placed(KeyOrder::Any, true)]
    #[case::any_unplaced(KeyOrder::Any, false)]
    fn a_rekey_delta_applied_to_its_base_is_its_checkpoint(
        #[case] order: KeyOrder,
        #[case] placed: bool,
    ) {
        let row_keys: &[u64] = match order {
            KeyOrder::Rising => &[1, 3, 5, 7],
            KeyOrder::Any => &[5, 3, 7, 1],
        };
        let mut producer = consumed_one_at_a_time_in(row_keys, &[], order);
        assert!(
            matches!(producer.take_changes(), Changes::Whole),
            "the first call starts gathering"
        );
        let mut state = producer.checkpoint();
        // Take the changes, check the delta against the checkpoint, and answer the delta.
        let mut step = |producer: &RekeySortedProducer| {
            let Changes::Keyed {
                changed, removed, ..
            } = producer.take_changes()
            else {
                panic!("a rekey gathering its changes names them")
            };
            let parts = producer.checkpoint_delta(&changed);
            let delta = Delta {
                changed,
                removed,
                region: parts.region,
                whole: parts.whole,
            };
            let fresh = producer.checkpoint();
            assert!(producer.same_checkpoint(
                &producer.apply_deltas(&state, std::slice::from_ref(&delta)),
                &fresh
            ));
            state = fresh;
            delta
        };
        let consume = |producer: &mut RekeySortedProducer, at: u64| {
            producer.consume_in_pipeline(InputId::ONLY, keys(Predicate::point(uint(at))));
            if !placed && let Some(placement) = &producer.base.placement {
                placement.set(None);
            }
        };
        consume(&mut producer, 0);
        consume(&mut producer, 1);
        let first = step(&producer);
        assert!(first.changed.covers_path(&[uint(3)]), "{:?}", first.changed);
        consume(&mut producer, 2);
        producer.release(keys(Predicate::point(uint(3))));
        let second = step(&producer);
        assert!(
            !second.changed.covers_path(&[uint(row_keys[0])]),
            "the first key is as it was: {:?}",
            second.changed
        );
        assert!(
            second.removed.covers_path(&[uint(3)]),
            "{:?}",
            second.removed
        );
        consume(&mut producer, 3);
        step(&producer);
    }

    /// A release of a key the output does not hold drops no key of the output and still moves
    /// the whole parts, and the copy after it names that change.
    #[test]
    fn a_release_with_no_key_to_drop_changes_the_whole_parts() {
        let mut producer = consumed_one_at_a_time_in(&[1, 3, 5, 7], &[], KeyOrder::Rising);
        assert!(
            matches!(producer.take_changes(), Changes::Whole),
            "the first call starts gathering"
        );
        producer.consume_in_pipeline(InputId::ONLY, keys(Predicate::point(uint(0))));
        let Changes::Keyed { .. } = producer.take_changes() else {
            panic!("a rekey gathering its changes names them")
        };
        let state = producer.checkpoint();
        producer.release(keys(Predicate::point(uint(7))));
        let Changes::Keyed {
            changed,
            removed,
            whole_changed,
        } = producer.take_changes()
        else {
            panic!("a rekey gathering its changes names them")
        };
        assert!(changed.is_empty(), "{changed:?}");
        assert!(whole_changed, "a release moves the whole parts");
        let parts = producer.checkpoint_delta(&changed);
        let delta = Delta {
            changed,
            removed,
            region: parts.region,
            whole: parts.whole,
        };
        assert!(producer.same_checkpoint(
            &producer.apply_deltas(&state, std::slice::from_ref(&delta)),
            &producer.checkpoint()
        ));
    }
}
