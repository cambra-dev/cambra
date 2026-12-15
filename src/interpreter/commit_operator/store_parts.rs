//! A store detaches only changed positions while its group is reserved.
//! Each capture still walks the nested shape to preserve row order and empty enclosing rows.
use super::*;
use checkpoint::parts::{path, read};
use std::collections::HashSet;

type Writes = HashMap<Value, Change>;
fn replacements(values: HashMap<Value, Value>) -> Writes {
    values
        .into_iter()
        .map(|(k, v)| (k, Change::Replace(v)))
        .collect()
}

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
    // A seed has no position. A live carry has an empty write set.
    stores: Vec<(Vec<Value>, Option<Position>, Option<Writes>)>,
    pub(super) replies: Vec<(usize, Value, Option<Value>)>,
}

impl Changes {
    pub(super) fn finish(
        self,
        header: checkpoint::Detached,
        transaction: bool,
    ) -> checkpoint::Detached {
        Box::new(move || {
            let mut snapshot = header();
            for (row, pos, writes) in self.stores {
                let mut key = vec![Value::UInt(u64::from(pos.is_some()))];
                key.extend(row);
                let structural = transaction && pos.is_some();
                if let Some(p) = pos {
                    key.push(p.value().clone());
                }
                snapshot.parts.push((
                    path(key),
                    writes.map(|v| {
                        if structural {
                            checkpoint::encode("transaction edits", &v)
                        } else {
                            // Induction positions and seeds keep their value encoding.
                            let values: HashMap<_, _> = v
                                .into_iter()
                                .map(|(key, change)| {
                                    let Change::Replace(value) = change else {
                                        unreachable!("induction and seeds only replace values")
                                    };
                                    (key, value)
                                })
                                .collect();
                            checkpoint::encode("store writes", &values)
                        }
                    }),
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
        if let Some(dirty) = engine.dirty.replace(HashSet::new()) {
            for pos in dirty {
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
            self.stores
                .push((row.to_vec(), None, Some(replacements(engine.seed.clone()))));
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
        let Some(mut keys) = engine.dirty.take() else {
            return;
        };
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
        Self::decode(parts, taps, true)
    }
    pub(super) fn decode(
        parts: Vec<(Vec<u8>, Vec<u8>)>,
        taps: usize,
        transaction: bool,
    ) -> Result<Self, String> {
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
                    let writes = if transaction {
                        checkpoint::try_decode("transaction edits", &bytes)?
                    } else {
                        replacements(checkpoint::try_decode("store position", &bytes)?)
                    };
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
        // Whole replacements need no replay. Only a later projection needs
        // the earlier value to check that intermediate entries exist.
        let projected: HashSet<_> = data
            .positions
            .iter()
            .flat_map(|(_, writes)| writes.iter())
            .filter(|(_, change)| !matches!(change, Change::Replace(_)))
            .map(|(key, _)| key.clone())
            .collect();
        let mut current = HashMap::new();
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
            for (key, change) in &writes {
                if !projected.contains(key) {
                    continue;
                }
                let base = match change {
                    Change::Replace(_) => None,
                    _ => current.remove(key).or_else(|| e.seed.get(key).cloned()),
                };
                let value = change
                    .clone()
                    .apply(base)
                    .map_err(|why| format!("invalid stored edit: {why}"))?;
                current.insert(key.clone(), value);
            }
            e.write_changes(&pos, writes);
        }
        if e.decided_positions.first() != f.first.as_ref()
            || (f.first.is_some() && e.decided_positions.last() != e.decided.as_ref())
        {
            return Err("restored domain disagrees with engine frontier".into());
        }
        e.dirty = Some(HashSet::new());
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
    fn at(i: u64) -> Position {
        Position::new(Value::UInt(i))
    }
    fn apply(rows: &mut BTreeMap<Vec<u8>, Vec<u8>>, delta: Changes) {
        let changes = delta.finish(checkpoint::detach("test".into(), (), vec![]), true)();
        for (k, v) in changes.parts {
            if let Some(value) = v {
                rows.insert(k, value);
            } else {
                rows.remove(&k);
            }
        }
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
        assert_eq!(
            reopened.changes[&Value::Unit][&at(2)],
            Change::Replace(Value::UInt(3)),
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
    fn surviving_edit_rewrites_its_checkpoint_after_each_reclaim() {
        let key = Value::Unit;
        let mut engine =
            CommitEngine::new(HashMap::from([(key.clone(), Value::Function(Vec::new()))]));
        for (i, n) in [(3, 10), (1, 20), (3, 30), (4, 40)] {
            engine.commit_changes([(
                key.clone(),
                Change::Entries([(Value::Int(i), Change::Replace(Value::Int(n)))].into()),
            )]);
        }
        let mut rows = BTreeMap::new();
        let mut first = Changes::default();
        first.engine(&[], &mut engine);
        apply(&mut rows, first);
        let expected = (1..=4)
            .map(|p| engine.read_as_of(&at(p), &key))
            .collect::<Vec<_>>();
        for through in 1..=3 {
            engine.gc_released_prefix(&at(through));
            let mut delta = Changes::default();
            let frontier = delta.engine(&[], &mut engine);
            assert!(
                delta
                    .stores
                    .iter()
                    .any(|(_, p, w)| p.as_ref() == Some(&at(through + 1)) && w.is_some()),
                "the surviving edit that absorbed its predecessor must be rewritten"
            );
            apply(&mut rows, delta);
            engine = Restored::read(rows.clone().into_iter().collect(), 0)
                .unwrap()
                .transaction(frontier)
                .unwrap();
            let Some(Value::Function(rows)) = engine.read_as_of(&at(4), &key) else {
                panic!("expected map")
            };
            assert_eq!(
                rows.iter().map(|row| row.input.clone()).collect::<Vec<_>>(),
                [Value::Int(3), Value::Int(1), Value::Int(4)],
                "recovery preserves first insertion order after every reclamation"
            );
            for p in through + 1..=4 {
                assert_eq!(
                    engine.read_as_of(&at(p), &key),
                    expected[(p - 1) as usize],
                    "the restored edit at {p} preserves every prior insertion after reclaim through {through}"
                );
            }
        }
    }

    #[test]
    fn a_stored_edit_cannot_descend_through_a_missing_entry() {
        let mut engine =
            CommitEngine::new(HashMap::from([(Value::Unit, Value::Function(Vec::new()))]));
        engine.commit_changes([(
            Value::Unit,
            Change::Entries(
                [(
                    Value::Int(7),
                    Change::Fields([("x".into(), Change::Replace(Value::Unit))].into()),
                )]
                .into(),
            ),
        )]);
        let mut delta = Changes::default();
        let f = delta.engine(&[], &mut engine);
        let mut rows = BTreeMap::new();
        apply(&mut rows, delta);
        let mut saved = Restored::read(rows.into_iter().collect(), 0).unwrap();
        assert!(
            saved.transaction(f).is_err(),
            "an absent entry can only be created by a replacement"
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
            path(vec![Value::UInt(1), Value::Int(1)]),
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
        engine.commit_writes(HashMap::new());
        engine.commit_writes(HashMap::new());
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
        engine.commit_writes(HashMap::from([
            (Value::UInt(0), Value::Int(1)),
            (Value::UInt(1), Value::Int(2)),
        ]));
        let mut first = Changes::default();
        first.engine(&[], &mut engine);
        let mut rows = BTreeMap::new();
        apply(&mut rows, first);
        engine.commit_writes(HashMap::from([(Value::UInt(0), Value::Int(3))]));
        engine.gc_released_prefix(&at(2));
        let mut second = Changes::default();
        let f = second.engine(&[], &mut engine);
        apply(&mut rows, second);
        let reopened = Restored::read(rows.into_iter().collect(), 0)
            .unwrap()
            .transaction(f)
            .unwrap();
        assert_eq!(
            reopened.changes, engine.changes,
            "a shared carry loses only the superseded variable"
        );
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
