//! One dense transaction queue owns all variable edits. Validation outlives the released edits.
use super::*;
use std::collections::VecDeque;

#[derive(Default, Clone, serde::Serialize, serde::Deserialize)]
pub(super) struct CommitLog {
    pub(super) base_writes: BaseWrites,
    pub(super) maps: HashMap<Value, Versions>,
    pub(super) floor: u64,
    first_tick: u64,
    pub(super) commits: VecDeque<Vec<(Value, Change)>>,
    pub(super) latest: HashMap<Value, Position>,
}

#[derive(Default, Clone, serde::Serialize, serde::Deserialize)]
pub(super) struct Versions {
    current: Option<MapRoot>,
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
    pub(super) fn reclaimed_before(&self) -> u64 {
        self.first_tick
    }
    pub(super) fn positions(
        &self,
    ) -> impl DoubleEndedIterator<Item = Position> + ExactSizeIterator + '_ {
        (0..self.commits.len()).map(|i| Position::new(Value::UInt(self.first_tick + i as u64)))
    }
    pub(super) fn current(&self, key: &Value) -> Option<&MapRoot> {
        self.maps.get(key)?.current.as_ref()
    }
    pub(super) fn append(
        &mut self,
        p: &Position,
        writes: Vec<(Value, Change)>,
        base: &HashMap<Value, CellValue>,
    ) {
        let t = p.value().as_uint();
        assert_eq!(
            t,
            self.first_tick + self.commits.len() as u64,
            "every successful transaction advances the dense clock once"
        );
        for (key, change) in &writes {
            self.latest.insert(key.clone(), p.clone());
            if matches!(
                change,
                Change::Entries(_) | Change::Replace(Value::Function(_))
            ) {
                let versions = self.maps.entry(key.clone()).or_default();
                let root = versions.current.get_or_insert_with(|| match base.get(key) {
                    Some(CellValue::Map(base)) => base.clone(),
                    _ => MapRoot::from(Vec::new()),
                });
                root.apply(change);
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
    pub(super) fn latest(&self, key: &Value) -> Option<&Position> {
        self.latest.get(key)
    }
    pub(super) fn from<'a>(
        &'a self,
        key: &'a Value,
        skip: usize,
    ) -> impl Iterator<Item = (u64, &'a Change)> {
        self.commits
            .range(skip..)
            .enumerate()
            .filter_map(move |(i, w)| {
                w.iter()
                    .find(|(k, _)| k == key)
                    .map(|(_, v)| (self.first_tick + (skip + i) as u64, v))
            })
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
            || self.maps.get(key).is_some_and(|map| {
                map.replacement > snapshot || map.last.get(input).is_some_and(|t| *t > snapshot)
            })
    }
    pub(super) fn retire(&mut self, floor: u64) {
        if floor <= self.floor {
            return;
        }
        self.floor = floor;
        let all = floor >= self.first_tick + self.commits.len() as u64 - 1;
        for map in self.maps.values_mut() {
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
        if n != self.commits.len() || !self.latest.keys().all(|k| self.maps.contains_key(k)) {
            self.release(through, base);
            return;
        }
        let writes = &mut self.base_writes;
        for (key, t) in self.latest.drain() {
            let root = self.maps[&key]
                .current
                .as_ref()
                .expect("each written map has a current root");
            base.insert(key.clone(), CellValue::Map(root.clone()));
            writes.ticks.insert(key, t);
        }
        self.commits.clear();
        self.first_tick = end
            .checked_add(1)
            .expect("the next tick fits the commit clock");
    }
    fn release(&mut self, through: &Position, base: &mut HashMap<Value, CellValue>) {
        let writes = &mut self.base_writes;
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
                if self.latest.get(&key) == Some(&p) {
                    self.latest.remove(&key);
                }
                writes.ticks.insert(key.clone(), p);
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
            self.maps.get(key).map_or(0, |map| map.last.len()),
        )
    }
}
