//! A store detaches only changed positions while its group is reserved.
//! Each capture still walks the nested shape to preserve row order and empty enclosing rows.
use super::*;
use checkpoint::parts::{path, read};

type Writes = HashMap<Value, Change>;

#[derive(serde::Serialize, serde::Deserialize)]
pub(super) struct Frontier {
    pub(super) decided: Option<Position>,
    first: Option<Position>,
}

#[derive(serde::Serialize, serde::Deserialize)]
pub(super) enum Shape {
    Store(Option<Frontier>),
    Rows(Vec<(Value, Shape)>),
}

#[derive(Default)]
pub(super) struct Changes {
    seeds: Vec<(Vec<Value>, HashMap<Value, Value>)>,
    // A seed has no position. A live carry has an empty write set.
    stores: Vec<(Vec<Value>, Option<Position>, Option<Writes>)>,
    pub(super) replies: Vec<(usize, Value, Option<Value>)>,
}

impl Changes {
    pub(super) fn finish(self, header: checkpoint::Detached) -> checkpoint::Detached {
        Box::new(move || {
            let mut snapshot = header();
            for (row, seed) in self.seeds {
                let mut key = vec![Value::UInt(0)];
                key.extend(row);
                snapshot
                    .parts
                    .push((path(key), Some(checkpoint::encode("store seed", &seed))));
            }
            for (row, pos, writes) in self.stores {
                let mut key = vec![Value::UInt(u64::from(pos.is_some()))];
                key.extend(row);
                if let Some(p) = pos {
                    key.push(p.value().clone());
                }
                snapshot.parts.push((
                    path(key),
                    writes.map(|v| checkpoint::encode("store writes", &v)),
                ));
            }
            for (tap, item, value) in self.replies {
                snapshot.parts.push((
                    path(vec![Value::UInt(2), Value::UInt(tap as u64), item]),
                    value.map(|v| checkpoint::encode("reply", &v)),
                ));
            }
            snapshot
        })
    }

    pub(super) fn engine(&mut self, row: &[Value], engine: &mut CommitEngine) -> Frontier {
        let frontier = Frontier {
            decided: engine.decided.clone(),
            first: engine.decided_positions.first().cloned(),
        };
        if engine
            .dirty
            .as_mut()
            .is_none_or(|dirty| std::mem::take(&mut dirty.seed))
        {
            self.seeds.push((row.to_vec(), engine.seed.clone()));
        }
        if let Some(dirty) = &mut engine.dirty {
            for pos in dirty.positions.drain() {
                let writes: Writes = engine
                    .changes
                    .iter()
                    .filter_map(|(k, log)| log.get(&pos).map(|v| (k.clone(), v.clone())))
                    .collect();
                let keep =
                    !writes.is_empty() || engine.decided_positions.binary_search(&pos).is_ok();
                self.stores
                    .push((row.to_vec(), Some(pos), keep.then_some(writes)));
            }
        } else {
            engine.dirty = Some(Box::default());
            let mut positions: BTreeMap<Position, Writes> = engine
                .decided_positions
                .iter()
                .cloned()
                .map(|p| (p, Writes::new()))
                .collect();
            for (key, log) in &engine.changes {
                for (p, value) in log {
                    positions
                        .entry(p.clone())
                        .or_default()
                        .insert(key.clone(), value.clone());
                }
            }
            self.stores.extend(
                positions
                    .into_iter()
                    .map(|(p, w)| (row.to_vec(), Some(p), Some(w))),
            );
        }
        frontier
    }

    pub(super) fn shape(&mut self, row: &mut Vec<Value>, engines: &mut Engines) -> Shape {
        match engines {
            Engines::Store(engine) => Shape::Store(engine.as_mut().map(|e| self.engine(row, e))),
            Engines::Rows(rows) => Shape::Rows(
                rows.iter_mut()
                    .map(|(key, child)| {
                        row.push(key.clone());
                        let shape = self.shape(row, child);
                        row.pop();
                        (key.clone(), shape)
                    })
                    .collect(),
            ),
        }
    }

    // A removed row never reopens. Include pending removals from earlier GC.
    pub(super) fn forget(&mut self, row: &[Value], engine: &mut CommitEngine) {
        let Some(dirty) = engine.dirty.take() else {
            return;
        };
        let mut keys = dirty.positions;
        keys.extend(engine.decided_positions.iter().cloned());
        for log in engine.changes.values() {
            keys.extend(log.keys().cloned());
        }
        self.stores.push((row.to_vec(), None, None));
        self.stores
            .extend(keys.into_iter().map(|p| (row.to_vec(), Some(p), None)));
    }
}

#[derive(Default)]
struct Row {
    seed: Option<HashMap<Value, Value>>,
    positions: Vec<(Position, Writes)>,
}
pub(super) struct Restored {
    rows: HashMap<Vec<Value>, Row>,
    pub(super) replies: Vec<replies::Saved>,
}
impl Restored {
    pub(super) fn read(parts: Vec<(Vec<u8>, Vec<u8>)>, taps: usize) -> Result<Self, String> {
        let mut data = Self {
            rows: HashMap::new(),
            replies: vec![HashMap::new(); taps],
        };
        for (key, bytes) in parts {
            let key = read(&key)?;
            match key.as_slice() {
                [Value::UInt(0), row @ ..] => {
                    let seed = checkpoint::try_decode("store seed", &bytes)?;
                    if data
                        .rows
                        .entry(row.to_vec())
                        .or_default()
                        .seed
                        .replace(seed)
                        .is_some()
                    {
                        return Err("duplicate store seed".into());
                    }
                }
                [Value::UInt(1), row @ .., position] => {
                    let writes = checkpoint::try_decode("store position", &bytes)?;
                    data.rows
                        .entry(row.to_vec())
                        .or_default()
                        .positions
                        .push((Position::new(position.clone()), writes));
                }
                [Value::UInt(2), Value::UInt(tap), item] => {
                    let replies = data
                        .replies
                        .get_mut(usize::try_from(*tap).map_err(|e| e.to_string())?)
                        .ok_or("unknown reply tap")?;
                    if replies
                        .insert(item.clone(), checkpoint::try_decode("reply", &bytes)?)
                        .is_some()
                    {
                        return Err("duplicate reply key".into());
                    }
                }
                _ => return Err("invalid store checkpoint key".into()),
            }
        }
        Ok(data)
    }

    pub(super) fn transaction(&mut self, f: Frontier) -> Result<CommitEngine, String> {
        if !matches!(
            f.decided.as_ref().map(Position::value),
            Some(Value::UInt(_))
        ) {
            return Err("a transaction store has a UInt frontier".into());
        }
        let e = self.engine(&[], f)?;
        for pair in e.decided_positions.windows(2) {
            if next_commit_tick(&pair[0]) != pair[1] {
                return Err("missing live transaction tick".into());
            }
        }
        Ok(e)
    }

    fn engine(&mut self, row: &[Value], f: Frontier) -> Result<CommitEngine, String> {
        let mut data = self.rows.remove(row).ok_or("missing engine row")?;
        // Compare decoded values fallibly before inserting any into an ordered
        // engine log. Postcard bytes do not give the logical position order.
        let mut incomparable = false;
        data.positions.sort_unstable_by(|(a, _), (b, _)| {
            a.value().partial_cmp(b.value()).unwrap_or_else(|| {
                incomparable = true;
                std::cmp::Ordering::Equal
            })
        });
        if incomparable || data.positions.windows(2).any(|p| p[0].0 == p[1].0) {
            return Err("mixed or duplicate store positions".into());
        }
        let mut e = CommitEngine::seeded_at(f.decided, data.seed.ok_or("missing engine seed")?);
        for (pos, writes) in data.positions {
            if e.decided.as_ref().is_none_or(|last| {
                !matches!(
                    last.value().partial_cmp(pos.value()),
                    Some(std::cmp::Ordering::Greater | std::cmp::Ordering::Equal)
                )
            }) {
                return Err("position beyond the decided frontier".into());
            }
            if f.first.as_ref().is_some_and(|first| {
                first
                    .value()
                    .partial_cmp(pos.value())
                    .is_some_and(|ord| ord.is_le())
            }) {
                e.decided_positions.push(pos.clone());
            } else if writes.is_empty() {
                return Err("a reclaimed position must supply a carry".into());
            }
            e.write_at(&pos, writes);
        }
        if e.decided_positions.first() != f.first.as_ref()
            || (f.first.is_some() && e.decided_positions.last() != e.decided.as_ref())
        {
            return Err("restored domain disagrees with engine frontier".into());
        }
        e.dirty = Some(Box::default());
        e.debug_check();
        Ok(e)
    }

    pub(super) fn shape(&mut self, row: &mut Vec<Value>, shape: Shape) -> Result<Engines, String> {
        match shape {
            Shape::Store(f) => Ok(Engines::Store(f.map(|f| self.engine(row, f)).transpose()?)),
            Shape::Rows(rows) => Ok(Engines::Rows(
                rows.into_iter()
                    .map(|(key, child)| {
                        row.push(key.clone());
                        let engine = self.shape(row, child)?;
                        row.pop();
                        Ok((key, engine))
                    })
                    .collect::<Result<_, String>>()?,
            )),
        }
    }
    pub(super) fn check(&self) -> Result<(), String> {
        if self.rows.is_empty() {
            Ok(())
        } else {
            Err("unexpected store checkpoint row".into())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn a_recovered_record_assignment_retries_after_a_whole_read_conflict() {
        let key = store_key(&Label::fixed("account"));
        let keys = std::slice::from_ref(&key);
        let row = |tax, balance| {
            Value::Record(HashMap::from([
                ("tax".into(), Value::int(tax)),
                ("balance".into(), Value::int(balance)),
            ]))
        };
        let int = Extent::Base(BaseType::Int);
        let record = Extent::Record(HashMap::from([
            ("tax".into(), int.clone()),
            ("balance".into(), int),
        ]));
        let slots = HashMap::from([(key.clone(), record)]);
        let mut engine = CommitEngine::new(HashMap::from([(key.clone(), row(1, 2))]));
        let proposal = |tick| {
            let change = Change::Fields([("tax".into(), Change::Replace(Value::int(1)))].into());
            let decision = EntryDecision {
                edits: HashMap::from([(key.clone(), change)]),
                ..Default::default()
            };
            InFlightProposal {
                writes: HashMap::new(),
                entry_accesses: Some(decision.into_value(&slots, [key.clone()])),
                attempt: AttemptKey {
                    step: tick,
                    item: at(42),
                    tick,
                },
            }
        };
        let writer = TransactWriterCheckpoint {
            last_decided_step: Some(0),
            complete: attempt_prefix(0),
            emitted: vec![proposal(0)],
        };
        commit(&mut engine, HashMap::from([(key.clone(), row(3, 4))]));
        let mut changes = Changes::default();
        let frontier = changes.engine(&[], &mut engine);
        let bytes = checkpoint::encode("pending field change", &(writer, frontier));
        let mut rows = BTreeMap::new();
        apply(&mut rows, changes);
        let (mut writer, frontier): (TransactWriterCheckpoint, Frontier) =
            checkpoint::decode("pending field change", &bytes);
        let mut engine = Restored::read(rows.into_iter().collect(), 0)
            .unwrap()
            .transaction(frontier)
            .unwrap();
        let attempt = |engine: &mut CommitEngine, p: InFlightProposal| {
            let decision = EntryDecision::from_value(p.entry_accesses.unwrap());
            assert!(
                matches!(&decision.edits[&key], Change::Fields(fields) if fields.len()==1 && fields.contains_key("tax")),
                "an explicit same-value assignment survives the proposal"
            );
            engine.attempt_static(
                keys,
                Effect {
                    snapshot: at(p.attempt.tick),
                    writes: p.writes,
                },
                Some(decision),
            )
        };
        assert_eq!(
            attempt(&mut engine, writer.emitted.pop().unwrap()),
            CommitOutcome::Stale
        );
        assert_eq!(engine.read_as_of(&at(1), &key), Some(row(3, 4)));
        assert_eq!(
            attempt(&mut engine, proposal(1)),
            CommitOutcome::Committed { ts: at(2) }
        );
        assert_eq!(engine.read_as_of(&at(2), &key), Some(row(1, 4)));
    }

    #[test]
    fn sibling_edits_survive_reclaim_and_two_reopens() {
        let map = store_key(&Label::fixed("accounts"));
        let account = Value::int(42);
        let row = |tax, balance| {
            Value::Record(HashMap::from([
                ("tax".into(), Value::int(tax)),
                ("balance".into(), Value::int(balance)),
            ]))
        };
        let accounts = |tax, balance| {
            Value::Function(vec![crate::interpreter::FuncBinding {
                input: account.clone(),
                output: row(tax, balance),
            }])
        };
        let int = Extent::Base(BaseType::Int);
        let record = Extent::Record(HashMap::from([
            ("tax".into(), int.clone()),
            ("balance".into(), int.clone()),
        ]));
        let extent = map_extent(&int, &record);
        let mut engine = CommitEngine::new(HashMap::from([(map.clone(), accounts(1, 2))]));
        let mut rows = BTreeMap::new();
        for (tick, field, value) in [(1, "tax", 3), (2, "balance", 4)] {
            let edit = Change::Fields([(field.into(), Change::Replace(Value::int(value)))].into());
            let change = Change::Entries([(account.clone(), edit)].into());
            let column = Tile::from_values(vec![change.to_tile(&extent)], &Change::extent(&extent));
            let change = Change::from_tile(column.index_at(0));
            let decision = EntryDecision {
                edits: HashMap::from([(map.clone(), change)]),
                ..Default::default()
            };
            let effect = Effect {
                snapshot: engine.watermark().clone(),
                writes: HashMap::new(),
            };
            assert_eq!(
                engine.attempt_static(std::slice::from_ref(&map), effect, Some(decision)),
                CommitOutcome::Committed { ts: at(tick) }
            );
        }
        for through in [0, 1] {
            engine.gc_released_prefix(&at(through));
            let mut delta = Changes::default();
            let frontier = delta.engine(&[], &mut engine);
            apply(&mut rows, delta);
            engine = Restored::read(rows.clone().into_iter().collect(), 0)
                .unwrap()
                .transaction(frontier)
                .unwrap();
            let history = &engine.changes[&map];
            assert!(
                matches!(&history[&at(2)],Change::Entries(edits) if matches!(&edits[&account],Change::Fields(fields) if fields.len()==1 && fields.contains_key("balance"))),
                "the unreleased suffix retains just the changed field"
            );
            if through == 0 {
                assert_eq!(engine.read_as_of(&at(1), &map), Some(accounts(3, 2)));
            } else {
                assert!(
                    matches!(&history[&at(1)],Change::Replace(value) if *value == accounts(3,2)),
                    "the reclaimed prefix persists its folded replacement"
                );
            }
            assert_eq!(engine.read_as_of(&at(2), &map), Some(accounts(3, 4)));
            assert_eq!(
                Change::lookup(history.values().rev(), engine.seed.get(&map), &account),
                Some(row(3, 4))
            );
        }
    }

    fn at(i: u64) -> Position {
        Position::new(Value::UInt(i))
    }
    fn apply(rows: &mut BTreeMap<Vec<u8>, Vec<u8>>, delta: Changes) {
        let changes = delta.finish(checkpoint::detach("test".into(), (), vec![]))();
        for (k, v) in changes.parts {
            if let Some(value) = v {
                rows.insert(k, value);
            } else {
                rows.remove(&k);
            }
        }
    }

    fn commit(engine: &mut CommitEngine, writes: HashMap<Value, Value>) {
        let snapshot = engine.watermark().clone();
        engine.attempt(Proposal {
            snapshot,
            reads: HashMap::new(),
            writes,
        });
    }

    #[test]
    fn recovered_absent_entry_conflicts_only_with_an_insertion_at_that_key() {
        let map = store_key(&Label::fixed("map"));
        let int = Extent::Base(BaseType::Int);
        let slots = HashMap::from([(map.clone(), map_extent(&int, &int))]);
        let keys = std::slice::from_ref(&map);
        let observation = |value| EntryDecision {
            observed: HashMap::from([(map.clone(), vec![(Value::int(1), value)])]),
            ..Default::default()
        };
        for inserted in [1, 2] {
            let mut engine =
                CommitEngine::new(HashMap::from([(map.clone(), Value::Function(vec![]))]));
            let pending = TransactWriterCheckpoint {
                last_decided_step: Some(0),
                complete: attempt_prefix(0),
                emitted: vec![InFlightProposal {
                    writes: HashMap::new(),
                    entry_accesses: Some(observation(None).into_value(&slots, [])),
                    attempt: AttemptKey {
                        step: 0,
                        item: at(7),
                        tick: engine.watermark().value().as_uint(),
                    },
                }],
            };
            let insertion = EntryDecision {
                edits: HashMap::from([(
                    map.clone(),
                    Change::bindings(vec![(Value::int(inserted), Some(Value::int(10)))]),
                )]),
                ..Default::default()
            };
            let effect = |snapshot| Effect {
                snapshot,
                writes: HashMap::new(),
            };
            let result = engine.attempt_static(keys, effect(at(0)), Some(insertion));
            assert!(
                matches!(result, CommitOutcome::Committed { .. }),
                "the other writer inserts at tick one"
            );
            let mut changes = Changes::default();
            let frontier = changes.engine(&[], &mut engine);
            let bytes = checkpoint::encode("pending writer", &(pending, frontier));
            let mut rows = BTreeMap::new();
            apply(&mut rows, changes);
            let (mut writer, frontier): (TransactWriterCheckpoint, Frontier) =
                checkpoint::decode("pending writer", &bytes);
            let mut engine = Restored::read(rows.into_iter().collect(), 0)
                .unwrap()
                .transaction(frontier)
                .unwrap();
            let p = writer.emitted.pop().unwrap();
            let decision = p.entry_accesses.map(EntryDecision::from_value);
            let result = engine.attempt_static(
                keys,
                Effect {
                    snapshot: at(p.attempt.tick),
                    writes: p.writes,
                },
                decision,
            );
            if inserted == 1 {
                assert!(
                    matches!(result, CommitOutcome::Stale),
                    "inserting the absent key invalidates the recovered read"
                );
                assert_eq!(
                    engine.watermark(),
                    &at(1),
                    "a stale attempt consumes no tick"
                );
                let retry = engine.attempt_static(
                    keys,
                    effect(at(1)),
                    Some(observation(Some(Value::int(10)))),
                );
                assert!(
                    matches!(retry, CommitOutcome::Committed { .. }),
                    "retry sees the covered insertion"
                );
            } else {
                assert!(
                    matches!(result, CommitOutcome::Committed { .. }),
                    "an unrelated insertion preserves absence"
                );
            }
            assert_eq!(
                engine.watermark(),
                &at(2),
                "exactly one observation commits after the insertion"
            );
        }
    }

    #[test]
    fn entry_removal_and_insertion_survive_reclaim_and_a_second_reopen() {
        let map = Value::Unit;
        let row = |n| crate::interpreter::FuncBinding {
            input: Value::UInt(n),
            output: Value::UInt(n),
        };
        let mut engine = CommitEngine::new(HashMap::from([(
            map.clone(),
            Value::Function(vec![row(1), row(2)]),
        )]));
        let mut rows = BTreeMap::new();
        let edits = vec![
            (Value::UInt(1), None),
            (Value::UInt(3), Some(Value::UInt(3))),
        ];
        let decision = EntryDecision {
            edits: HashMap::from([(map.clone(), Change::bindings(edits))]),
            ..Default::default()
        };
        let outcome = engine.attempt_static(
            std::slice::from_ref(&map),
            Effect {
                snapshot: engine.watermark().clone(),
                writes: HashMap::new(),
            },
            Some(decision),
        );
        assert!(
            matches!(outcome, CommitOutcome::Committed { .. }),
            "the first change commits at tick one"
        );
        for reclaim in [false, true] {
            if reclaim {
                engine.gc_released_prefix(&at(1));
            }
            let mut delta = Changes::default();
            let frontier = delta.engine(&[], &mut engine);
            apply(&mut rows, delta);
            engine = Restored::read(rows.clone().into_iter().collect(), 0)
                .unwrap()
                .transaction(frontier)
                .unwrap();
            assert_eq!(
                engine.read_as_of(&at(1), &map),
                Some(Value::Function(vec![row(2), row(3)])),
                "the carry preserves deletion, surviving order and the appended binding"
            );
        }
        assert!(
            matches!(engine.changes[&map][&at(1)], Change::Replace(_)),
            "recovery keeps the folded carry"
        );
        commit(
            &mut engine,
            HashMap::from([(Value::UInt(9), Value::UInt(10))]),
        );
        engine.gc_released_prefix(&at(2));
        let mut delta = Changes::default();
        delta.engine(&[], &mut engine);
        assert!(
            delta
                .stores
                .iter()
                .all(|(_, p, _)| p.as_ref() != Some(&at(1))),
            "reclaiming another variable leaves the existing map carry untouched"
        );
    }

    #[test]
    fn successive_reclaims_keep_the_live_map_suffix_sparse_after_restart() {
        let map = Value::Unit;
        let mut engine = CommitEngine::new(HashMap::from([(map.clone(), Value::Function(vec![]))]));
        let mut rows = BTreeMap::new();
        let mut expected = Vec::new();
        for tick in 1..=6 {
            let input = Value::UInt(tick % 3);
            let output = Value::UInt(tick);
            let effect = Effect {
                snapshot: engine.watermark().clone(),
                writes: HashMap::new(),
            };
            let decision = EntryDecision {
                edits: HashMap::from([(
                    map.clone(),
                    Change::bindings(vec![(input, Some(output))]),
                )]),
                ..Default::default()
            };
            assert_eq!(
                engine.attempt_static(std::slice::from_ref(&map), effect, Some(decision)),
                CommitOutcome::Committed { ts: at(tick) },
                "each edit commits at its own tick"
            );
            let value = Value::Function(
                (1..=tick.min(3))
                    .map(|first| crate::interpreter::FuncBinding {
                        input: Value::UInt(first % 3),
                        output: Value::UInt(first + 3 * ((tick - first) / 3)),
                    })
                    .collect(),
            );
            expected.push(value);
        }
        for through in [0, 2, 4, 5] {
            engine.gc_released_prefix(&at(through));
            let mut delta = Changes::default();
            let frontier = delta.engine(&[], &mut engine);
            apply(&mut rows, delta);
            engine = Restored::read(rows.clone().into_iter().collect(), 0)
                .unwrap()
                .transaction(frontier)
                .unwrap();
            for tick in through + 1..=6 {
                assert!(
                    matches!(&engine.changes[&map][&at(tick)], Change::Entries(edits) if edits.len() == 1),
                    "a retained tick stores just its changed binding"
                );
                assert_eq!(
                    engine.read_as_of(&at(tick), &map).as_ref(),
                    Some(&expected[tick as usize - 1]),
                    "the restored carry and suffix reproduce every live version in insertion order"
                );
            }
        }
    }

    #[test]
    fn a_late_seed_survives_without_another_commit() {
        let key = Value::UInt(1);
        let mut engine = CommitEngine::new(HashMap::from([(Value::Unit, Value::UInt(0))]));
        commit(&mut engine, HashMap::from([(Value::Unit, Value::UInt(7))]));
        let mut rows = BTreeMap::new();
        let mut first = Changes::default();
        let frontier = first.engine(&[], &mut engine);
        apply(&mut rows, first);
        let mut restored = Restored::read(rows.clone().into_iter().collect(), 0)
            .unwrap()
            .transaction(frontier)
            .unwrap();
        assert!(
            !restored.seed.contains_key(&key),
            "a commit on another cell leaves the missing seed unresolved"
        );
        restored.seed.insert(key.clone(), Value::UInt(100));
        restored.dirty.as_mut().unwrap().seed = true;
        let mut second = Changes::default();
        let frontier = second.engine(&[], &mut restored);
        assert!(
            second.stores.is_empty(),
            "a late seed rewrites no positions"
        );
        apply(&mut rows, second);
        let restored = Restored::read(rows.into_iter().collect(), 0)
            .unwrap()
            .transaction(frontier)
            .unwrap();
        assert_eq!(restored.read_as_of(&at(0), &key), Some(Value::UInt(100)));
        assert_eq!(
            restored.read_as_of(&at(1), &Value::Unit),
            Some(Value::UInt(7))
        );
    }

    #[test]
    fn carry_and_final_empty_step_survive_prefix_reclamation() {
        let mut engine =
            CommitEngine::seeded_at(None, HashMap::from([(Value::Unit, Value::UInt(0))]));
        engine.step(at(2), Some(HashMap::from([(Value::Unit, Value::UInt(3))])));
        engine.step(at(8), None);
        let mut rows = BTreeMap::new();
        let mut first = Changes::default();
        let before = first.engine(&[], &mut engine);
        engine.gc_released_prefix(&at(8));
        apply(&mut rows, first);
        let mut saved = Restored::read(rows.clone().into_iter().rev().collect(), 0).unwrap();
        let prior = saved.engine(&[], before).unwrap();
        assert_eq!(
            prior.decided_positions,
            vec![at(2), at(8)],
            "a later release cannot change a detached domain"
        );
        let mut second = Changes::default();
        let after = second.engine(&[], &mut engine);
        apply(&mut rows, second);
        let mut saved = Restored::read(rows.into_iter().collect(), 0).unwrap();
        let mut reopened = saved.engine(&[], after).unwrap();
        assert!(
            reopened.decided_positions.is_empty(),
            "a fully reclaimed domain stays empty"
        );
        assert_eq!(
            reopened.decided,
            Some(at(8)),
            "an idle decision survives removal of the final live row"
        );
        assert!(
            matches!(
                reopened.changes[&Value::Unit][&at(2)],
                Change::Replace(Value::UInt(3))
            ),
            "the latest carry source survives reclamation"
        );
        let mut next = Changes::default();
        next.engine(&[], &mut reopened);
        assert!(
            next.stores.is_empty(),
            "an unchanged restored engine rewrites no parts"
        );
    }

    #[test]
    fn mixed_position_domains_are_rejected_before_rendering() {
        let mut engine = CommitEngine::new(HashMap::new());
        let mut delta = Changes::default();
        let f = delta.engine(&[], &mut engine);
        let mut rows = BTreeMap::new();
        apply(&mut rows, delta);
        rows.insert(
            path(vec![Value::UInt(1), Value::int(1)]),
            checkpoint::encode("bad row", &Writes::new()),
        );
        let mut saved = Restored::read(rows.into_iter().collect(), 0).unwrap();
        assert!(
            saved.transaction(f).is_err(),
            "an Int cannot be a transaction tick"
        );
    }

    #[test]
    fn only_a_transaction_requires_consecutive_ticks() {
        let mut engine = CommitEngine::new(HashMap::new());
        commit(&mut engine, HashMap::new());
        commit(&mut engine, HashMap::new());
        let mut first = Changes::default();
        let f = first.engine(&[], &mut engine);
        let mut rows = BTreeMap::new();
        apply(&mut rows, first);
        rows.remove(&path(vec![Value::UInt(1), Value::UInt(1)]));
        let mut saved = Restored::read(rows.into_iter().collect(), 0).unwrap();
        assert!(
            saved.transaction(f).is_err(),
            "an absent interior commit tick cannot be inferred as a carry"
        );
    }

    #[test]
    fn a_reclaimed_position_keeps_only_the_surviving_carry() {
        let mut engine = CommitEngine::new(HashMap::new());
        commit(
            &mut engine,
            HashMap::from([
                (Value::UInt(0), Value::UInt(1)),
                (Value::UInt(1), Value::UInt(2)),
            ]),
        );
        let mut first = Changes::default();
        first.engine(&[], &mut engine);
        let mut rows = BTreeMap::new();
        apply(&mut rows, first);
        commit(
            &mut engine,
            HashMap::from([(Value::UInt(0), Value::UInt(3))]),
        );
        engine.gc_released_prefix(&at(2));
        let mut second = Changes::default();
        let f = second.engine(&[], &mut engine);
        apply(&mut rows, second);
        let reopened = Restored::read(rows.into_iter().collect(), 0)
            .unwrap()
            .transaction(f)
            .unwrap();
        assert_eq!(reopened.changes.len(), 2);
        for (key, tick, value) in [(0, 2, 3), (1, 1, 2)] {
            let history = &reopened.changes[&Value::UInt(key)];
            assert_eq!(
                history.len(),
                1,
                "a shared carry loses only the superseded variable"
            );
            assert!(matches!(history[&at(tick)],Change::Replace(Value::UInt(n)) if n==value));
        }
        assert!(!reopened.changes[&Value::UInt(0)].contains_key(&at(1)));
    }

    #[test]
    fn pruning_a_parent_preserves_its_sibling_and_an_empty_branch() {
        let mut tree = Engines::Rows(vec![(Value::UInt(0), Engines::Rows(Vec::new()))]);
        for parent in [1, 2] {
            for child in [1, 2] {
                tree.store_at(
                    &[Value::UInt(parent), Value::UInt(child)],
                    &mut CommitEngine::unopened,
                )
                .step(at(3), None);
            }
        }
        let mut rows = BTreeMap::new();
        let mut first = Changes::default();
        first.shape(&mut vec![], &mut tree);
        apply(&mut rows, first);
        let mut second = Changes::default();
        tree.reclaim_into(
            &TileGuard::Function(FunctionGuard::Domain(Predicate::point(Value::UInt(1)))),
            &mut second,
        );
        let shape = second.shape(&mut vec![], &mut tree);
        apply(&mut rows, second);
        let mut saved = Restored::read(rows.into_iter().collect(), 0).unwrap();
        let result = saved.shape(&mut vec![], shape).unwrap();
        saved.check().unwrap();
        assert_eq!(
            result.rows().len(),
            2,
            "only the released branch leaves the restored tree"
        );
        assert!(result.rows()[0].1.rows().is_empty());
        assert_eq!(result.rows()[1].1.rows().len(), 2);
    }

    #[test]
    fn removing_a_nested_row_includes_pending_position_deletions() {
        let mut engine = CommitEngine::seeded_at(None, HashMap::new());
        engine.step(at(1), None);
        engine.step(at(9), None);
        let row = [Value::UInt(3), Value::UInt(4)];
        let mut rows = BTreeMap::new();
        let mut first = Changes::default();
        first.engine(&row, &mut engine);
        apply(&mut rows, first);
        engine.gc_released_prefix(&at(1));
        let mut removed = Changes::default();
        removed.forget(&row, &mut engine);
        apply(&mut rows, removed);
        assert!(
            rows.is_empty(),
            "dropping an engine deletes its seed and every previously saved position"
        );
    }
}
