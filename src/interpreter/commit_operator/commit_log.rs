//! One dense transaction queue owns all variable edits. Validation outlives the released edits.
use super::*;
use std::collections::VecDeque;
use std::sync::Arc;
type Values = HashMap<Value, Arc<CellValue>>;

#[derive(Default)]
pub(super) struct CommitLog {
    pub(super) values: Arc<Values>,
    pub(super) cells: HashMap<Value, CellHistory>,
    pub(super) floor: u64,
    first_tick: u64,
    pub(super) commits: VecDeque<Vec<(Value, Change)>>,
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
    pub(super) last: HashMap<Value, u64>,
    replacement: u64,
}

impl CommitLog {
    pub(super) fn new() -> Self {
        Self {
            commits: VecDeque::from([Vec::new()]),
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
        match self.values.get(key)?.as_ref() {
            CellValue::Map(map) => Some(map),
            CellValue::Whole(_) => None,
        }
    }
    pub(super) fn seed(&mut self, key: Value, cell: CellValue) {
        let prior = Arc::make_mut(&mut self.values).insert(key, Arc::new(cell));
        assert!(prior.is_none(), "each cell installs its initial value once");
    }
    pub(super) fn append(&mut self, p: &Position, writes: Vec<(Value, Change)>) {
        let t = p.value().as_uint();
        assert_eq!(
            t,
            self.first_tick + self.commits.len() as u64,
            "every successful transaction advances the dense clock once"
        );
        for (key, change) in &writes {
            let values = Arc::make_mut(&mut self.values);
            match change {
                Change::Replace(value) => {
                    values.insert(key.clone(), Arc::new(CellValue::transaction(value.clone())));
                }
                Change::Entries(_) => {
                    let entry = values
                        .entry(key.clone())
                        .or_insert_with(|| Arc::new(CellValue::Map(MapRoot::from(Vec::new()))));
                    let CellValue::Map(map) = Arc::make_mut(entry) else {
                        unreachable!("entry edits require a map cell")
                    };
                    map.apply(change);
                }
                _ => {
                    let old = values.get(key).map(|v| v.value());
                    let value = change
                        .clone()
                        .apply(old)
                        .expect("a nested edit has a parent");
                    values.insert(key.clone(), Arc::new(CellValue::Whole(value)));
                }
            }
            let cell = self.cells.entry(key.clone()).or_default();
            cell.retained = Some(p.clone());
            if matches!(
                change,
                Change::Entries(_) | Change::Replace(Value::Function(_))
            ) {
                let versions = cell.map.get_or_insert_default();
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
        self.commits.push_back(writes);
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
    #[cfg(test)]
    pub(super) fn iter<'a>(
        &'a self,
        key: &'a Value,
    ) -> impl DoubleEndedIterator<Item = (u64, &'a Change)> {
        self.through(key, u64::MAX)
    }
    pub(super) fn through<'a>(
        &'a self,
        key: &'a Value,
        tick: u64,
    ) -> impl DoubleEndedIterator<Item = (u64, &'a Change)> {
        let count = tick.checked_sub(self.first_tick).map_or(0, |index| {
            index.saturating_add(1).min(self.commits.len() as u64) as usize
        });
        self.commits
            .range(..count)
            .enumerate()
            .filter_map(move |(i, w)| {
                w.iter()
                    .find(|(k, _)| k == key)
                    .map(|(_, v)| (self.first_tick + i as u64, v))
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
        if n != self.commits.len() {
            self.release(through, base);
            return;
        }
        for (key, cell) in &mut self.cells {
            let Some(t) = cell.retained.take() else {
                continue;
            };
            base.insert(key.clone(), self.values[key].as_ref().clone());
            cell.base = Some(t);
        }
        self.commits.clear();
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
            self.first_tick = tick
                .checked_add(1)
                .expect("the next tick fits the commit clock");
            for (key, change) in row {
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
