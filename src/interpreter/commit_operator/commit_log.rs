//! One dense transaction queue owns all variable edits. Validation outlives the released edits.
use super::*;
use std::collections::{HashSet, VecDeque};
use std::sync::Arc;

pub(super) struct Write {
    key: Value,
    change: Change,
    before: Option<Arc<Before>>,
}

#[derive(Default)]
pub(super) struct CommitLog {
    pub(super) cells: HashMap<Value, CellHistory>,
    pub(super) floor: u64,
    first_tick: u64,
    /// Only a delayed reader asks for these. Each stamp retires with the row it dates.
    pub(super) date_commits: Arc<std::sync::atomic::AtomicBool>,
    dates: VecDeque<(u64, std::time::Instant)>,
    pub(super) commits: VecDeque<Vec<Write>>,
    observed: HashSet<Value>,
}

/// A cell can have a write in the base and a newer one in the queue.
/// Map versions track conflicts independently of which writes remain queued.
#[derive(Default)]
pub(super) struct CellHistory {
    pub(super) base: Option<Position>,
    retained: Option<Position>,
    map: Option<Box<Versions>>,
}

#[derive(Default)]
pub(super) struct Versions {
    current: Option<MapRoot>,
    pub(super) last: HashMap<Value, u64>,
    replacement: u64,
}

impl CommitLog {
    /// An already decided prefix contributes to the watermark, with no retained
    /// positions. Only a fresh log publishes the initial snapshot at zero.
    pub(super) fn new(previous: u64) -> Self {
        if previous == 0 {
            return Self {
                commits: VecDeque::from([Vec::new()]),
                ..Self::default()
            };
        }
        Self {
            floor: previous,
            first_tick: previous
                .checked_add(1)
                .expect("the next tick fits the commit clock"),
            ..Self::default()
        }
    }

    pub(super) fn watermark(&self) -> Position {
        let t = match self.commits.len().checked_sub(1) {
            Some(last) => self.first_tick + last as u64,
            None => self
                .first_tick
                .checked_sub(1)
                .expect("tick zero is retained until its release"),
        };
        Position::new(Value::UInt(t))
    }
    pub(super) fn positions(
        &self,
    ) -> impl DoubleEndedIterator<Item = Position> + ExactSizeIterator + '_ {
        (0..self.commits.len()).map(|i| Position::new(Value::UInt(self.first_tick + i as u64)))
    }
    pub(super) fn current(&self, key: &Value) -> Option<&MapRoot> {
        self.versions(key)?.current.as_ref()
    }
    pub(super) fn committed_at(&self, tick: u64) -> Option<std::time::Instant> {
        let first = self.dates.front()?.0;
        self.dates
            .get(tick.checked_sub(first)? as usize)
            .map(|entry| entry.1)
    }
    /// Replanning can attach the first observer to a live map. Reconstruct its images
    /// once from the same checkpoint used by ordinary reads. A second observer shares
    /// the images. Dropping the last one releases them even if another cell pins the log.
    pub(super) fn observe(
        &mut self,
        keys: HashSet<Value>,
        base: &HashMap<Value, CellValue>,
    ) -> bool {
        if self.observed == keys {
            return false;
        }
        let mut roots = HashMap::new();
        let mut changed = false;
        for write in self.commits.iter_mut().flatten() {
            if !keys.contains(&write.key) {
                changed |= write.before.take().is_some();
            } else if !self.observed.contains(&write.key) {
                let root = roots
                    .entry(&write.key)
                    .or_insert_with(|| match base.get(&write.key) {
                        Some(CellValue::Map(root)) => root.clone(),
                        _ => MapRoot::from(Vec::new()),
                    });
                write.before = Some(Before::apply(root, &write.change));
                changed = true;
            }
        }
        self.observed = keys;
        changed
    }

    pub(super) fn append(
        &mut self,
        p: &Position,
        writes: impl IntoIterator<Item = (Value, Change)>,
        base: &HashMap<Value, CellValue>,
    ) {
        let t = p.value().as_uint();
        assert_eq!(
            t,
            self.first_tick + self.commits.len() as u64,
            "every successful transaction advances the dense clock once"
        );
        // The proposal's iterator knows its length. Reserve the exact number of writes
        // once, even for the common single-key transaction.
        let input = writes.into_iter();
        let mut writes = Vec::with_capacity(input.size_hint().0);
        writes.extend(input.map(|(key, change)| Write {
            key,
            change,
            before: None,
        }));
        for Write {
            key,
            change,
            before,
        } in &mut writes
        {
            let cell = self.cells.entry(key.clone()).or_default();
            cell.retained = Some(p.clone());
            if matches!(
                change,
                Change::Entries(_) | Change::Replace(Value::Function(_))
            ) {
                let versions = cell.map.get_or_insert_default();
                let root = versions.current.get_or_insert_with(|| match base.get(key) {
                    Some(CellValue::Map(base)) => base.clone(),
                    _ => MapRoot::from(Vec::new()),
                });
                if self.observed.contains(key) {
                    *before = Some(Before::apply(root, change));
                } else {
                    root.apply(change);
                }
                if t <= self.floor {
                    continue;
                }
                match change {
                    Change::Replace(_) => {
                        versions.last.clear();
                        versions.replacement = t;
                    }
                    Change::Entries(edits) => {
                        for input in edits.keys() {
                            versions.last.insert(input.clone(), t);
                        }
                    }
                    _ => unreachable!(),
                }
            }
        }
        if self.date_commits.load(std::sync::atomic::Ordering::Relaxed) {
            self.dates.push_back((t, std::time::Instant::now()));
        }
        self.commits.push_back(writes);
    }
    pub(super) fn held_values(&self) -> usize {
        self.commits.len()
            + self
                .commits
                .iter()
                .flatten()
                .map(|write| {
                    1 + match write.before.as_deref() {
                        Some(Before::Entries(values)) => values.len(),
                        Some(Before::Whole(_)) => 1,
                        None => 0,
                    }
                })
                .sum::<usize>()
    }

    pub(super) fn changed_keys(&self) -> impl Iterator<Item = &Value> {
        self.cells
            .iter()
            .filter_map(|(k, c)| c.retained.as_ref().map(|_| k))
    }
    pub(super) fn latest_write(&self, key: &Value) -> Option<&Position> {
        let cell = self.cells.get(key)?;
        cell.retained.as_ref().or(cell.base.as_ref())
    }
    fn versions(&self, key: &Value) -> Option<&Versions> {
        self.cells.get(key)?.map.as_deref()
    }
    pub(super) fn through<'a>(
        &'a self,
        key: &'a Value,
        tick: u64,
    ) -> impl DoubleEndedIterator<Item = (u64, &'a Change)> {
        self.rows(key, tick).map(|(t, change, _)| (t, change))
    }
    pub(super) fn rows<'a>(
        &'a self,
        key: &'a Value,
        tick: u64,
    ) -> impl DoubleEndedIterator<Item = (u64, &'a Change, Option<&'a Arc<Before>>)> {
        let count = tick.checked_sub(self.first_tick).map_or(0, |index| {
            index.saturating_add(1).min(self.commits.len() as u64) as usize
        });
        self.commits
            .range(..count)
            .enumerate()
            .filter_map(move |(i, w)| {
                w.iter().find(|write| &write.key == key).map(|write| {
                    (
                        self.first_tick + i as u64,
                        &write.change,
                        write.before.as_ref(),
                    )
                })
            })
    }
    /// Every retained write advances its version, including a removal or an
    /// assignment of the same value. A replacement also covers absent keys.
    pub(super) fn changed_since(&self, key: &Value, input: &Value, snapshot: u64) -> bool {
        snapshot < self.floor
            || self.versions(key).is_some_and(|map| {
                map.replacement > snapshot || map.last.get(input).is_some_and(|t| *t > snapshot)
            })
    }
    pub(super) fn retire(&mut self, floor: u64) {
        if floor <= self.floor {
            return;
        }
        self.floor = floor;
        let all = floor >= self.first_tick + self.commits.len() as u64 - 1;
        for map in self.cells.values_mut().filter_map(|c| c.map.as_deref_mut()) {
            if all {
                map.last = HashMap::new()
            } else {
                map.last.retain(|_, t| *t > floor)
            }
            if map.replacement <= floor {
                map.replacement = 0;
            }
        }
    }
    #[cfg(test)]
    pub(super) fn lookup(
        &self,
        e: &CommitEngine,
        key: &Value,
        input: &Value,
        tick: u64,
    ) -> Option<Value> {
        assert!(
            tick >= self.first_tick.saturating_sub(1),
            "a live map reference reads at or after the moving base"
        );
        Change::lookup(
            self.through(key, tick).rev().map(|(_, change)| change),
            e.base.get(key).and_then(|cell| cell.binding(input)),
            input,
        )
    }
    pub(super) fn batch(&mut self, through: &Position, base: &mut HashMap<Value, CellValue>) {
        let end = through.value().as_uint();
        if end < self.first_tick {
            return;
        }
        let n = (end - self.first_tick + 1) as usize;
        assert!(
            n <= self.commits.len(),
            "a released prefix consists of committed ticks"
        );
        if n != self.commits.len()
            || self
                .cells
                .values()
                .any(|c| c.retained.is_some() && c.map.is_none())
        {
            self.release(through, base);
            return;
        }
        for (key, cell) in &mut self.cells {
            let Some(t) = cell.retained.take() else {
                continue;
            };
            let root = cell
                .map
                .as_ref()
                .expect("full release shares only map roots")
                .current
                .as_ref()
                .expect("each written map has a current root");
            base.insert(key.clone(), CellValue::Map(root.clone()));
            cell.base = Some(t);
        }
        self.commits.clear();
        self.dates.clear();
        self.first_tick = end
            .checked_add(1)
            .expect("the next tick fits the commit clock");
    }
    fn release(&mut self, through: &Position, base: &mut HashMap<Value, CellValue>) {
        while self.first_tick <= through.value().as_uint() {
            let row = self
                .commits
                .pop_front()
                .expect("a release covers only committed ticks");
            let tick = self.first_tick;
            if self.dates.front().is_some_and(|entry| entry.0 == tick) {
                self.dates.pop_front();
            }
            self.first_tick = tick
                .checked_add(1)
                .expect("the next tick fits the commit clock");
            for Write { key, change, .. } in row {
                let p = Position::new(Value::UInt(tick));
                let cell = self
                    .cells
                    .get_mut(&key)
                    .expect("a queued write has cell history");
                if cell.retained.as_ref() == Some(&p) {
                    cell.retained = None;
                }
                cell.base = Some(p);
                match change {
                    Change::Entries(edits) => {
                        let Some(CellValue::Map(map)) = base.get_mut(&key) else {
                            panic!("an entry edit has a map base")
                        };

                        for (input, edit) in edits {
                            let old = map.remove(&input);
                            if !matches!(edit, Change::Remove) {
                                map.insert(
                                    input,
                                    edit.apply(old).expect("a nested edit has a parent"),
                                );
                            }
                        }
                    }
                    Change::Replace(value) => {
                        let next = CellValue::transaction(value);
                        base.insert(key, next);
                    }
                    edit => {
                        let old = base.remove(&key).map(|v| v.value());
                        base.insert(
                            key,
                            CellValue::Whole(edit.apply(old).expect("a nested edit has a parent")),
                        );
                    }
                }
            }
        }
    }
}

#[cfg(test)]
impl CommitLog {
    pub(super) fn validation_size(&self, key: &Value) -> (u64, usize) {
        (
            self.floor,
            self.versions(key).map_or(0, |map| map.last.len()),
        )
    }
}
