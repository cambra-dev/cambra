//! One dense transaction queue owns all variable edits. Released ticks fold into the base in commit order.
use super::*;
use std::collections::VecDeque;

#[derive(Default)]
pub(super) struct CommitLog {
    pub(super) cells: HashMap<Value, CellHistory>,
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
struct Versions {
    entries: HashMap<Value, u64>,
    replacement: u64,
}

impl CommitLog {
    pub(super) fn new() -> Self {
        Self {
            commits: VecDeque::from([Vec::new()]),
            ..Self::default()
        }
    }

    /// The empty queue retains the last reclaimed tick as its frontier.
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
    pub(super) fn append(&mut self, p: &Position, writes: Vec<(Value, Change)>) {
        let t = p.value().as_uint();
        assert_eq!(
            t,
            self.first_tick + self.commits.len() as u64,
            "every successful transaction advances the dense clock once"
        );
        for (key, change) in &writes {
            let cell = self.cells.entry(key.clone()).or_default();
            cell.retained = Some(p.clone());
            match change {
                Change::Entries(edits) => {
                    let versions = cell.map.get_or_insert_default();
                    for input in edits.keys() {
                        versions.entries.insert(input.clone(), t);
                    }
                }
                Change::Replace(Value::Function(_)) => {
                    // The replacement covers every input, including absent entries.
                    cell.map = Some(Box::new(Versions {
                        replacement: t,
                        ..Versions::default()
                    }));
                }
                _ => {}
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
        if snapshot < self.first_tick.saturating_sub(1) {
            // No live attempt can release past its snapshot. Reject a stale
            // external proposal if its evidence has already been reclaimed.
            return true;
        }
        self.versions(key).is_some_and(|map| {
            map.replacement > snapshot
                || map.entries.get(input).is_some_and(|&tick| tick > snapshot)
        })
    }

    #[cfg(test)]
    pub(super) fn lookup(
        &self,
        e: &CommitEngine,
        key: &Value,
        input: &Value,
        tick: u64,
    ) -> Option<Value> {
        Change::lookup(
            self.through(key, tick).rev().map(|(_, change)| change),
            e.base.get(key).and_then(|cell| cell.binding(input)),
            input,
        )
    }

    pub(super) fn release(&mut self, through: &Position, base: &mut HashMap<Value, CellValue>) {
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
                        let versions = cell
                            .map
                            .as_mut()
                            .expect("a committed map edit has versions");
                        for (input, edit) in edits {
                            // A later retained write can already own this entry's version.
                            if versions.entries.get(&input) == Some(&tick) {
                                versions.entries.remove(&input);
                            }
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
