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
                recovery: Recovery::None,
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
    changes: Option<KeyChanges<Value>>,
    /// Whether the state was installed from a checkpoint, and what the rekey had reclaimed when
    /// its run resumed. Each breaker's record is copied on its own, so a reader's record can be
    /// newer than the rekey's: the rekey's copy can wait for an operation still in flight while
    /// its reader releases a key and writes its record. Recovery then replays the reader's release
    /// of a key whose row the rekey's record had not consumed, and that row arrives again under a
    /// key already reclaimed (`docs/durability.md`, "Recovery").
    recovery: Recovery,
}

/// Whether a [`RekeyState`] was installed from a checkpoint, and what the rekey had reclaimed when
/// its run resumed.
enum Recovery {
    /// The state was not installed from a checkpoint.
    None,
    /// The state was installed, and no read has taken the snapshot yet. Recovery replays the
    /// releases of the rekey's readers after the install and before any read.
    Installed,
    /// What the rekey had reclaimed at its first read after the install.
    Reclaimed(TileGuard),
}

/// A [`RekeyState`]'s state that no key of its output holds: its unkeyed part.
#[derive(PartialEq, serde::Serialize, serde::Deserialize)]
struct RekeyUnkeyed {
    held: Vec<(Value, Value)>,
    complete: Complete,
    released_through: Option<Value>,
    consumed: Predicate,
    /// The output's domain predicate: the keys it states complete.
    stated: Predicate,
    /// What the output's root states about its keys through the level beneath. A key's part
    /// states nothing of it ([`Tile::row_stated_under`]).
    follows: crate::interpreter::tiling::KeysFollow,
}

impl RekeyState {
    fn unkeyed(&self) -> RekeyUnkeyed {
        RekeyUnkeyed {
            held: self.held.clone(),
            complete: self.complete.clone(),
            released_through: self.released_through.clone(),
            consumed: self.consumed.clone(),
            stated: stated(&self.output).clone(),
            follows: follows(&self.output),
        }
    }
}

/// What `output`'s root states about its keys through the level beneath.
fn follows(output: &Tile) -> crate::interpreter::tiling::KeysFollow {
    let Tile::DataFunction {
        keys_follow_beneath,
        ..
    } = output
    else {
        unreachable!("RekeySorted outputs a collection")
    };
    *keys_follow_beneath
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

    fn as_breaking(&self) -> Option<&dyn BreakingProducer> {
        Some(self)
    }

    fn answers_from_state(&self) -> bool {
        true
    }

    fn get_impl(&self, guard: TileGuard) -> Tile {
        let mut state_guard = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        let state = &mut *state_guard;

        guard
            .projection_for(self)
            .apply(&state.output, self.tiling())
    }

    fn release_impl(&self, issued: &Issued, _obsolete_guard: TileGuard) {
        let mut state_guard = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        let state = &mut *state_guard;

        let reclaimed = self.reclaimed_guard().clone();
        let names_whole_keys = matches!(
            &reclaimed,
            TileGuard::Function(FunctionGuard::Domain(keys)) if !keys.qualifies()
        );
        // A guard beneath the keys alters the rows it reaches, and drops a row it leaves nothing,
        // so every key the output held before the release may have changed or gone.
        let live_keys = |output: &Tile| -> Vec<Value> {
            output
                .live_keys()
                .into_iter()
                .flatten()
                .map(|(_, key)| key)
                .collect()
        };
        let reached =
            (state.changes.is_some() && !names_whole_keys).then(|| live_keys(&state.output));
        state.output.remove_guarded(reclaimed.clone());
        if let Some(changes) = &mut state.changes {
            // The reclaimed guard names every key released so far. The release drops the keys it
            // names whole from the output, and a consume drops a released key from what it merges
            // (`read_input`), so the output holds none of them again. The copy removes them by the
            // guard itself, whose latest form names every key an earlier one did
            // ([`KeyChanges::remove_where_superseding`]).
            let covers = reclaimed;
            changes.remove_where_superseding(Arc::new(move |key: &[u8]| {
                covers.covers_path(&[checkpoint::decode_key::<Value>(key)])
            }));
            if let Some(reached) = reached {
                let held: std::collections::HashSet<Value> =
                    live_keys(&state.output).into_iter().collect();
                for key in reached {
                    match held.contains(&key) {
                        true => changes.change(key),
                        false => changes.remove(key),
                    }
                }
            }
            changes.change_unkeyed();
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
            return self
                .input
                .release(issued, self.input.tiling().universal_guard());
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
        self.input.release(
            issued,
            TileGuard::Function(FunctionGuard::Domain(positions)),
        );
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
        if matches!(state.recovery, Recovery::Installed) {
            state.recovery = Recovery::Reclaimed(self.reclaimed_guard());
        }
        // A row that a recovered rekey's readers had released before its record consumed it is
        // finished on arrival: it stays out of `held`, its key leaves the answer with the other
        // reclaimed keys, and `consume_impl` releases its position with the rest of the consume.
        let mut arrived = arrived;
        if let Recovery::Reclaimed(recovered) = &state.recovery {
            arrived.retain(|(key, _)| !recovered.covers_path(std::slice::from_ref(key)));
        }
        // A released key is complete, so its row had arrived when it was released: a row seen
        // for the first time cannot carry one, outside the recovered release above.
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

    fn input_released(&self, _: InputId) -> TileGuard {
        self.input.obsolete_guard().clone()
    }

    fn as_producer(&self) -> Option<&dyn BreakingProducer> {
        Some(self)
    }

    fn consume_impl(&self, issued: &Issued, _: InputId, guard: TileGuard) {
        let mut state_guard = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        let state = &mut *state_guard;

        let tile = self.read_input(state, guard.clone());
        if let Some(changes) = &mut state.changes {
            // A consume moves the input consumed and the rows held, which the unkeyed part holds.
            changes.change_unkeyed();
            if let Some(keys) = tile.live_keys() {
                for (_, key) in keys {
                    changes.change(key);
                }
            }
        }
        state.output.merge(tile);
        // What is consumed goes upstream exactly, above a gap as well, so the input's slot holds
        // what this read has finished with. The rows above a gap stay held: their keys become
        // complete only once the gap closes.
        self.input.release(
            issued,
            TileGuard::Function(FunctionGuard::Domain(state.consumed.clone())),
        );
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
}

impl Checkpointed for RekeySortedProducer {
    /// The keys each consume merged, each with its row, and the keys each release dropped. A
    /// consume and a release change the unkeyed part. A first call answers [`Changes::Every`].
    fn take_changes(&self) -> Changes {
        let name = self.name();
        let RekeyState {
            output, changes, ..
        } = &mut *self.state.lock().unwrap_or_else(PoisonError::into_inner);
        // The first changed key's row is found by a scan of the output's keys. From the second on,
        // every row is read by its index, after one scan that indexes the keys, so a copy of 𝑑
        // changed keys costs one or two scans rather than 𝑑.
        let mut indices = None;
        let mut first = true;
        KeyChanges::take(changes, |key| {
            let at = match std::mem::take(&mut first) {
                true => None,
                false => indices
                    .get_or_insert_with(|| output.live_key_indices())
                    .get(key)
                    .copied(),
            };
            let row = match at {
                Some(at) => output.row_stated_at(at, key.clone()),
                None => output.row_stated_under(key.clone()),
            };
            debug_assert!(
                row.live_keys()
                    .is_some_and(|mut keys| keys.next().is_some()),
                "a key a rekey records changed is one its output holds: {key:?}"
            );
            checkpoint::encode(&name, &row)
        })
    }

    /// Every key the output holds a row under, with its row.
    fn keyed_parts(&self) -> KeyedParts {
        let name = self.name();
        let state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        state
            .output
            .live_keys()
            .into_iter()
            .flatten()
            .map(|(at, key)| {
                (
                    checkpoint::encode_key(&key),
                    checkpoint::encode(&name, &state.output.row_stated_at(at, key)),
                )
            })
            .collect()
    }

    /// The rows held above a gap, the keys called complete, the input consumed and released, and
    /// what the output states complete.
    fn encode_unkeyed(&self) -> Vec<u8> {
        let state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        checkpoint::encode(&self.name(), &state.unkeyed())
    }

    /// A row is a tile, and the unkeyed part holds values, whose records hold their fields in a
    /// map.
    fn same_part(&self, part: &Part, a: &[u8], b: &[u8]) -> bool {
        match part {
            Part::Unkeyed => checkpoint::same_decoded::<RekeyUnkeyed>(&self.name(), a, b),
            Part::Key(_) => checkpoint::same_decoded::<Tile>(&self.name(), a, b),
        }
    }

    fn decode_parts(&self, unkeyed: &[u8], keyed: KeyedParts) -> Result<DecodedParts, String> {
        let name = self.name();
        let rows = keyed
            .into_iter()
            .map(|(key, row)| {
                let key: Value = checkpoint::try_decode_key(&key)?;
                Ok((key, checkpoint::try_decode::<Tile>(&name, &row)?))
            })
            .collect::<Result<Vec<_>, String>>()?;
        Tile::check_parts(self.tiling(), &self.tiling().empty_tile(), &rows)
            .map_err(|why| format!("{name}: {why}"))?;
        let unkeyed = checkpoint::try_decode::<RekeyUnkeyed>(&name, unkeyed)?;
        Ok(Box::new((rows, unkeyed)))
    }

    fn install_parts(&self, decoded: DecodedParts) {
        let (rows, unkeyed): (Vec<(Value, Tile)>, RekeyUnkeyed) =
            checkpoint::decoded(&self.name(), decoded);
        let mut guard = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        let state = &mut *guard;
        state.recovery = Recovery::Installed;
        for (_, row) in rows {
            state.output.merge(row);
        }
        let Tile::DataFunction {
            domain_predicate,
            keys_follow_beneath,
            ..
        } = &mut state.output
        else {
            unreachable!("RekeySorted outputs a collection")
        };
        *domain_predicate = unkeyed.stated;
        *keys_follow_beneath = unkeyed.follows;
        state.held = unkeyed.held;
        state.complete = unkeyed.complete;
        state.released_through = unkeyed.released_through;
        state.consumed = unkeyed.consumed;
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
        let producer = RekeySortedProducer {
            base: ProducerBase::unowned(RekeySortedProducer::alloc_id(), &tiling),
            input: Box::new(spy),
            state: Mutex::new(RekeyState {
                output: tiling.empty_tile(),
                held: Vec::new(),
                complete: Complete::new(order),
                released_through: None,
                consumed: Predicate::False,
                changes: None,
                recovery: Recovery::None,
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
        let producer = RekeySortedProducer {
            base: ProducerBase::unowned(RekeySortedProducer::alloc_id(), &tiling),
            input: Box::new(spy),
            state: Mutex::new(RekeyState {
                output: tiling.empty_tile(),
                held: Vec::new(),
                complete: Complete::new(KeyOrder::Rising),
                released_through: None,
                consumed: Predicate::False,
                changes: None,
                recovery: Recovery::None,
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
                recovery: Recovery::None,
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
        producer.release(&Issued::test(), keys(Predicate::point(uint(1))));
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
        let producer = RekeySortedProducer {
            base: ProducerBase::unowned(RekeySortedProducer::alloc_id(), &tiling),
            input: Box::new(spy),
            state: Mutex::new(RekeyState {
                output: tiling.empty_tile(),
                held: Vec::new(),
                complete: Complete::new(KeyOrder::Rising),
                released_through: None,
                consumed: Predicate::False,
                changes: None,
                recovery: Recovery::None,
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
        producer.release(&Issued::test(), keys(Predicate::at_or_below(uint(1))));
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
        producer.release(&Issued::test(), keys(Predicate::point(uint(1))));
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
        producer.release(&Issued::test(), keys(Predicate::point(uint(0))));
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
        producer.release(&Issued::test(), keys(Predicate::point(uint(10))));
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
                recovery: Recovery::None,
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
        let producer = RekeySortedProducer {
            base: ProducerBase::unowned(RekeySortedProducer::alloc_id(), &tiling),
            input: Box::new(spy),
            state: Mutex::new(RekeyState {
                output: tiling.empty_tile(),
                held: Vec::new(),
                complete: Complete::new(order),
                released_through: None,
                consumed: Predicate::False,
                changes: None,
                recovery: Recovery::None,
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
        producer.release(&Issued::test(), producer.tiling().universal_guard());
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

    /// Each copy of a rekey names the keys it merged and dropped, and the parts they name, with the
    /// parts of the copy before, are a fresh encoding of every part: under rising keys and keys in
    /// any order, placed and unplaced, as a scope body's source.
    #[rstest::rstest]
    #[case::rising_placed(KeyOrder::Rising, true)]
    #[case::rising_unplaced(KeyOrder::Rising, false)]
    #[case::any_placed(KeyOrder::Any, true)]
    #[case::any_unplaced(KeyOrder::Any, false)]
    fn each_copy_of_a_rekey_holds_its_parts(#[case] order: KeyOrder, #[case] placed: bool) {
        use crate::interpreter::tile_operators::test_helpers::{Mirror, changed_keys};
        let row_keys: &[u64] = match order {
            KeyOrder::Rising => &[1, 3, 5, 7],
            KeyOrder::Any => &[5, 3, 7, 1],
        };
        let mut producer = consumed_one_at_a_time_in(row_keys, &[], order);
        let mut mirror = Mirror::of(&producer);
        assert!(
            matches!(producer.take_changes(), Changes::Every),
            "the first call starts gathering"
        );
        let consume = |producer: &mut RekeySortedProducer, at: u64| {
            producer.consume_in_pipeline(InputId::ONLY, keys(Predicate::point(uint(at))));
            if !placed && let Some(placement) = &producer.base.placement {
                placement.set(None);
            }
        };
        consume(&mut producer, 0);
        consume(&mut producer, 1);
        let (changed, _) = changed_keys::<Value>(&mirror.copy(&producer));
        assert!(changed.contains(&uint(3)), "{changed:?}");
        consume(&mut producer, 2);
        producer.release(&Issued::test(), keys(Predicate::point(uint(3))));
        let (changed, removed) = changed_keys::<Value>(&mirror.copy(&producer));
        assert!(
            !changed.contains(&uint(row_keys[0])),
            "the first key is as it was: {changed:?}"
        );
        assert!(removed.contains(&uint(3)), "{removed:?}");
        consume(&mut producer, 3);
        mirror.copy(&producer);
    }

    #[test]
    fn a_rekey_refuses_malformed_parts_before_installation() {
        use crate::interpreter::tile_operators::test_helpers::parts_of;
        let producer = consumed_one_at_a_time(&[1, 3], &[0, 1]);
        let (whole, parts) = parts_of(&producer);
        let restored = consumed_one_at_a_time(&[1, 3], &[]);
        let before = parts_of(&restored);
        let mut malformed = parts.clone();
        malformed[1].0.clear();
        let mut swapped = parts.clone();
        swapped[1].1 = parts[0].1.clone();
        let mut scalar = parts.clone();
        scalar[1].1 = checkpoint::encode("scalar", &Tile::from_uints(vec![3]));
        let mut duplicate = parts.clone();
        duplicate[1] = parts[0].clone();
        let mut overfull = parts.clone();
        let mut row: Tile = checkpoint::try_decode("row", &parts[1].1).unwrap();
        let Tile::DataFunction { codomain, .. } = &mut row else {
            panic!("a rekey part is a collection");
        };
        **codomain = Tile::Scalar(ColumnValue::Ints(vec![1, 2]));
        overfull[1].1 = checkpoint::encode("row", &row);
        let mut nested_key = parts.clone();
        let mut row: Tile = checkpoint::try_decode("row", &parts[1].1).unwrap();
        let Tile::DataFunction { domain, .. } = &mut row else {
            panic!("a rekey part is a collection");
        };
        **domain = restored.tiling().empty_tile();
        nested_key[1].1 = checkpoint::encode("row", &row);
        for bad in [malformed, swapped, scalar, duplicate, overfull, nested_key] {
            assert!(
                restored.restore_parts(&whole, bad).is_err(),
                "each rekey part holds one row for its own distinct live key"
            );
            assert!(
                parts_of(&restored) == before,
                "a refused restore changes no rekey state"
            );
        }
    }

    /// A rekey whose parts are installed into a fresh one holds the state it was copied from.
    #[test]
    fn a_rekey_restored_from_its_parts_holds_its_state() {
        use crate::interpreter::tile_operators::test_helpers::parts_of;
        let mut producer = consumed_one_at_a_time_in(&[5, 3, 7, 1], &[0, 1, 2], KeyOrder::Any);
        producer.release(&Issued::test(), keys(Predicate::point(uint(3))));
        let (unkeyed, keyed) = parts_of(&producer);
        let mut restored = consumed_one_at_a_time_in(&[5, 3, 7, 1], &[], KeyOrder::Any);
        restored
            .restore_parts(&unkeyed, keyed)
            .expect("the parts decode");
        let state = |producer: &mut RekeySortedProducer| {
            let state = producer.state.get_mut().unwrap();
            let mut output = state.output.clone();
            output.compact();
            (output, state.unkeyed())
        };
        assert!(state(&mut restored) == state(&mut producer));
    }

    /// A rekey recovered with a row held above a gap in its input's positions holds that row,
    /// and once the gap's position arrives rekeys the rest of its input as the rekey does, to the
    /// same output, every key complete.
    #[test]
    fn a_rekey_recovered_with_a_row_above_a_gap_rekeys_the_rest_as_it_does() {
        use crate::interpreter::tile_operators::test_helpers::{parts_of, recover};
        let mut producer = consumed_one_at_a_time_in(&[1, 3, 5, 7], &[0, 2], KeyOrder::Rising);
        assert!(
            !producer.state.get_mut().unwrap().held.is_empty(),
            "position 2's row waits for position 1"
        );
        let mut recovered = consumed_one_at_a_time_in(&[1, 3, 5, 7], &[], KeyOrder::Rising);
        recover(&producer, &recovered);
        assert!(parts_of(&recovered) == parts_of(&producer));
        for at in [1, 3] {
            for rekey in [&producer, &recovered] {
                rekey.consume_in_pipeline(InputId::ONLY, keys(Predicate::point(uint(at))));
            }
        }
        let state = |producer: &mut RekeySortedProducer| {
            let state = producer.state.get_mut().unwrap();
            let mut output = state.output.clone();
            output.compact();
            (output, state.unkeyed())
        };
        let (output, unkeyed) = state(&mut recovered);
        let Tile::DataFunction {
            domain_predicate, ..
        } = &output
        else {
            panic!("a rekey outputs a collection")
        };
        for key in [1, 3, 5, 7] {
            assert!(
                domain_predicate.contains(&uint(key)),
                "{domain_predicate:?}"
            );
        }
        assert!((output, unkeyed) == state(&mut producer));
    }

    /// A rekey recovered from a record older than its reader's reads a row again under a key the
    /// reader's replayed release has reclaimed. Its record consumed position 0, and the replay
    /// releases key 3, whose row is at position 1. That row arrives as a row of a released key,
    /// stays out of `held`, and its position goes upstream with the consume.
    #[test]
    fn a_recovered_rekey_releases_a_row_under_a_key_its_reader_released_on_arrival() {
        use crate::interpreter::tile_operators::test_helpers::recover;
        let producer = consumed_one_at_a_time(&[1, 3, 5], &[0]);
        let recovered = consumed_one_at_a_time(&[1, 3, 5], &[]);
        recover(&producer, &recovered);
        recovered.release(&Issued::test(), keys(Predicate::point(uint(3))));
        recovered.consume_in_pipeline(InputId::ONLY, keys(Predicate::point(uint(1))));
        assert!(
            recovered
                .state
                .lock()
                .unwrap()
                .held
                .iter()
                .all(|(key, _)| *key != uint(3)),
            "the row of a released key is not held"
        );
        let mut input_released = None;
        recovered.visit_input_producers(&mut |_, input| {
            input_released = Some(input.obsolete_guard());
        });
        let input_released = input_released.expect("a rekey reads one input");
        assert!(
            input_released.covers_path(&[uint(1)]),
            "the row's position goes upstream: {input_released:?}"
        );
        recovered.consume_in_pipeline(InputId::ONLY, keys(Predicate::point(uint(2))));
    }

    /// A release beneath a key, here field `x` of key 3's row, changes that row without dropping
    /// its key. The copy after it names every key the output still holds as changed, and the
    /// parts it writes are a fresh encoding of every part. A second release beneath the key, of
    /// field `y`, leaves the row nothing, and the copy after it removes the key.
    #[test]
    fn a_release_beneath_a_key_rewrites_the_parts_it_reaches() {
        use crate::interpreter::tile_operators::test_helpers::{
            Mirror, ProjectionSpy, changed_keys,
        };
        let int = || Extent::Base(BaseType::Int);
        let value = Extent::Record(HashMap::from([("x".into(), int()), ("y".into(), int())]));
        let input_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::cells(Extent::Record(HashMap::from([
                (tuple_field(0), Extent::Base(BaseType::UInt)),
                (tuple_field(1), value),
            ]))),
        );
        let input = Tile::data_function(
            Tile::from_uints(vec![0, 1, 2]),
            Box::new(Tile::record(HashMap::from([
                (tuple_field(0), Tile::from_uints(vec![5, 3, 7])),
                (
                    tuple_field(1),
                    Tile::record(HashMap::from([
                        (
                            "x".into(),
                            Tile::Scalar(ColumnValue::Ints(vec![50, 30, 70])),
                        ),
                        (
                            "y".into(),
                            Tile::Scalar(ColumnValue::Ints(vec![51, 31, 71])),
                        ),
                    ])),
                ),
            ]))),
            Predicate::True,
            BitSet::new(),
        );
        let (spy, _, _) = ProjectionSpy::new(input, input_tiling.clone());
        let tiling = rekeyed_tiling(&input_tiling);
        let producer = RekeySortedProducer {
            base: ProducerBase::unowned(RekeySortedProducer::alloc_id(), &tiling),
            input: Box::new(spy),
            state: Mutex::new(RekeyState {
                output: tiling.empty_tile(),
                held: Vec::new(),
                complete: Complete::new(KeyOrder::Any),
                released_through: None,
                consumed: Predicate::False,
                changes: None,
                recovery: Recovery::None,
            }),
        };
        assert!(
            matches!(producer.take_changes(), Changes::Every),
            "the first call starts gathering"
        );
        for at in 0..3 {
            producer.consume_in_pipeline(InputId::ONLY, keys(Predicate::point(uint(at))));
        }
        let mut mirror = Mirror::of(&producer);
        let _ = producer.take_changes();
        let x_of_3 = TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
            HashMap::from([
                (
                    "x".into(),
                    TileGuard::Scalar(Predicate::qualified(
                        Predicate::point(uint(3)),
                        Predicate::True,
                    )),
                ),
                ("y".into(), TileGuard::Scalar(Predicate::False)),
            ]),
        ))));
        let part_of = |producer: &RekeySortedProducer, key: u64| {
            let key = checkpoint::encode_key(&uint(key));
            producer
                .keyed_parts()
                .into_iter()
                .find_map(|(held, part)| (held == key).then_some(part))
                .expect("the output holds a row under the key")
        };
        // A row's record encodes its fields in map order, so parts compare decoded.
        let same = |producer: &RekeySortedProducer, key: u64, before: &[u8]| {
            let part = Part::Key(checkpoint::encode_key(&uint(key)));
            producer.same_part(&part, before, &part_of(producer, key))
        };
        let (three, five) = (part_of(&producer, 3), part_of(&producer, 5));
        producer.release(&Issued::test(), x_of_3);
        assert!(
            !same(&producer, 3, &three),
            "the release changes key 3's row"
        );
        assert!(
            same(&producer, 5, &five),
            "the release reaches no other row"
        );
        let (changed, removed) = changed_keys::<Value>(&mirror.copy(&producer));
        assert!(
            [3, 5, 7].iter().all(|&key| changed.contains(&uint(key))),
            "{changed:?}"
        );
        assert!(removed.is_empty(), "{removed:?}");
        producer.release(
            &Issued::test(),
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
                HashMap::from([
                    ("x".into(), TileGuard::Scalar(Predicate::False)),
                    (
                        "y".into(),
                        TileGuard::Scalar(Predicate::qualified(
                            Predicate::point(uint(3)),
                            Predicate::True,
                        )),
                    ),
                ]),
            )))),
        );
        assert!(
            producer
                .keyed_parts()
                .iter()
                .all(|(key, _)| *key != checkpoint::encode_key(&uint(3))),
            "the output holds no row under key 3"
        );
        let copied = mirror.copy(&producer);
        let (changed, removed) = changed_keys::<Value>(&copied);
        assert!(!changed.contains(&uint(3)), "{changed:?}");
        assert!(removed.contains(&uint(3)), "{removed:?}");
    }

    /// A release of a key the output does not hold drops no key of the output and still moves
    /// the unkeyed part, and the copy after it names that change.
    #[test]
    fn a_release_with_no_key_to_drop_changes_the_unkeyed_part() {
        use crate::interpreter::tile_operators::test_helpers::Mirror;
        let producer = consumed_one_at_a_time_in(&[1, 3, 5, 7], &[], KeyOrder::Rising);
        assert!(
            matches!(producer.take_changes(), Changes::Every),
            "the first call starts gathering"
        );
        producer.consume_in_pipeline(InputId::ONLY, keys(Predicate::point(uint(0))));
        let _ = producer.take_changes();
        let mut mirror = Mirror::of(&producer);
        producer.release(&Issued::test(), keys(Predicate::point(uint(7))));
        let changes = mirror.copy(&producer);
        let (changed, removed, unkeyed) = test_helpers::since(&changes);
        assert!(changed.is_empty() && removed.is_empty());
        assert!(unkeyed, "a release moves the unkeyed part");
    }
}
