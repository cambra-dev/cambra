//! One dense transaction queue owns all variable edits. Offsets survive prefix removal.
use super::*;
use std::collections::VecDeque;

#[derive(Default)]
pub(super) struct CommitLog {
    pub(super) base_writes: BaseWrites,
    maps: HashMap<Value, Versions>,
    first_tick: u64,
    pub(super) commits: VecDeque<Vec<(Value, Change)>>,
    pub(super) latest: HashMap<Value, Position>,
}

#[derive(Clone, Copy)]
struct ChangeLocation {
    tick: u64,
    slot: usize,
    offset: usize,
}

#[derive(Default)]
struct Versions {
    entries: HashMap<Value, VecDeque<ChangeLocation>>,
    replacements: VecDeque<u64>,
}

impl Versions {
    // The log owns each immutable edit. Offsets refer to its original binding order.
    #[cfg(test)]
    fn lookup(
        &self,
        log: &CommitLog,
        base: Option<&CellValue>,
        input: &Value,
        tick: u64,
    ) -> Option<Value> {
        let reset = self
            .replacements
            .partition_point(|t| *t <= tick)
            .checked_sub(1)
            .map(|i| self.replacements[i]);
        let seed = || {
            if reset.is_some() {
                None
            } else {
                base?.binding(input).cloned()
            }
        };
        let Some(chain) = self.entries.get(input) else {
            return seed();
        };
        let end = chain.partition_point(|location| location.tick <= tick);
        let mut pending = Vec::new();
        let mut initial = None;
        for &ChangeLocation {
            tick: t,
            slot,
            offset,
        } in chain.range(..end).rev()
        {
            if reset.is_some_and(|r| t < r) {
                break;
            }
            match &log.commit(t)[slot].1 {
                Change::Replace(Value::Function(rows)) => {
                    debug_assert_eq!(
                        &rows[offset].input, input,
                        "a replacement offset names the indexed input"
                    );
                    initial = Some(rows[offset].output.clone());
                    break;
                }
                Change::Entries(edits) => {
                    let (key, edit) = edits
                        .get_index(offset)
                        .expect("an indexed edit stays in its tick");
                    debug_assert_eq!(key, input, "an edit offset names the indexed input");
                    match edit {
                        Change::Remove => return None,
                        Change::Replace(v) => {
                            initial = Some(v.clone());
                            break;
                        }
                        edit => pending.push(edit),
                    }
                }
                _ => unreachable!("a map reference names a map edit"),
            }
        }
        let mut value = initial.or_else(seed);
        for edit in pending.into_iter().rev() {
            value = Some(
                edit.clone()
                    .apply(value)
                    .expect("a nested edit has an existing parent"),
            );
        }
        value
    }

    fn append(&mut self, tick: u64, slot: usize, change: &Change) {
        let mut add = |offset, input: &Value| {
            let chain = self
                .entries
                .entry(input.clone())
                .or_insert_with(|| VecDeque::with_capacity(1));
            assert!(
                chain.back().is_none_or(|location| location.tick < tick),
                "a key has at most one version per commit"
            );
            chain.push_back(ChangeLocation { tick, slot, offset });
        };
        match change {
            Change::Replace(Value::Function(rows)) => {
                self.replacements.push_back(tick);
                for (i, b) in rows.iter().enumerate() {
                    add(i, &b.input);
                }
            }
            Change::Entries(edits) => {
                for (i, k) in edits.keys().enumerate() {
                    add(i, k);
                }
            }
            _ => unreachable!("map histories contain only replacements and entry changes"),
        }
    }
}

impl CommitLog {
    pub(super) fn new() -> Self {
        Self {
            commits: VecDeque::from([Vec::new()]),
            ..Self::default()
        }
    }

    pub(super) fn restored(first_tick: u64, len: usize, base_writes: BaseWrites) -> Self {
        Self {
            first_tick,
            commits: VecDeque::with_capacity(len),
            base_writes,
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
    #[cfg(test)]
    fn commit(&self, t: u64) -> &[(Value, Change)] {
        &self.commits[(t - self.first_tick) as usize]
    }
    pub(super) fn writes(&self, p: &Position) -> Option<HashMap<Value, Change>> {
        let i = p.value().as_uint().checked_sub(self.first_tick)?;
        Some(self.commits.get(i as usize)?.iter().cloned().collect())
    }
    pub(super) fn append(&mut self, p: &Position, writes: Vec<(Value, Change)>) {
        let t = p.value().as_uint();
        assert_eq!(
            t,
            self.first_tick + self.commits.len() as u64,
            "every successful transaction advances the dense clock once"
        );
        for (slot, (key, change)) in writes.iter().enumerate() {
            self.latest.insert(key.clone(), p.clone());
            if matches!(
                change,
                Change::Entries(_) | Change::Replace(Value::Function(_))
            ) {
                self.maps
                    .entry(key.clone())
                    .or_default()
                    .append(t, slot, change);
            }
        }
        self.commits.push_back(writes);
    }
    pub(super) fn latest(&self, key: &Value) -> Option<&Position> {
        self.latest.get(key)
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
        self.maps.get(key).is_some_and(|map| {
            map.replacements.back().is_some_and(|&tick| tick > snapshot)
                || map
                    .entries
                    .get(input)
                    .and_then(|chain| chain.back())
                    .is_some_and(|location| location.tick > snapshot)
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
        match self.maps.get(key) {
            Some(map) => map.lookup(self, e.base.get(key), input, tick),
            None => e.base.get(key)?.binding(input).cloned(),
        }
    }
    pub(super) fn batch(
        &mut self,
        through: &Position,
        base: &mut HashMap<Value, CellValue>,
        dirty: bool,
    ) {
        let end = through.value().as_uint();
        if end < self.first_tick {
            return;
        }
        let n = (end - self.first_tick + 1) as usize;
        assert!(
            n <= self.commits.len(),
            "a released prefix consists of committed ticks"
        );
        // A short prefix must not scan an arbitrarily large live index.
        if n < self.commits.len()
            && self
                .maps
                .values()
                .map(|m| m.entries.capacity())
                .sum::<usize>()
                > n
        {
            self.release(through, base, dirty);
            return;
        }
        let writes = &mut self.base_writes;
        let mut last = HashMap::new();
        if n == self.commits.len() && self.latest.keys().all(|k| self.maps.contains_key(k)) {
            last = std::mem::take(&mut self.latest);
        } else {
            for (i, row) in self.commits.iter_mut().take(n).enumerate() {
                for (k, v) in row {
                    let t = self.first_tick + i as u64;
                    last.insert(k.clone(), Position::new(Value::UInt(t)));
                    if !self.maps.contains_key(k) {
                        let edit = std::mem::replace(v, Change::Remove);
                        let old = base.remove(k).map(|v| v.value());
                        base.insert(
                            k.clone(),
                            CellValue::Whole(
                                edit.apply(old).expect("a committed cell edit has a parent"),
                            ),
                        );
                    }
                }
            }
        }
        for (k, t) in last {
            if self.latest.get(&k) == Some(&t) {
                self.latest.remove(&k);
            }
            writes.ticks.insert(k.clone(), t);
            if dirty {
                writes.dirty.insert(k.clone());
            }
            let Some(versions) = self.maps.get_mut(&k) else {
                continue;
            };
            let CellValue::Map(map) = base
                .entry(k.clone())
                .or_insert_with(|| CellValue::Map(HashMap::new()))
            else {
                panic!("a map replacement preserves the cell type")
            };
            let mut keys = dirty.then(|| writes.edits.entry(k).or_default());
            let resets = versions.replacements.partition_point(|t| *t <= end);
            let reset = versions.replacements.drain(..resets).next_back();
            if reset.is_some() {
                if let Some(keys) = keys.as_deref_mut() {
                    keys.extend(map.keys().cloned());
                }
                map.clear();
            }
            versions.entries.retain(|input, chain| {
                let count = if chain.back().unwrap().tick <= end {
                    chain.len()
                } else {
                    chain.partition_point(|location| location.tick <= end)
                };
                if count == 0 {
                    return true;
                }
                let mut pending = Vec::new();
                let mut initial = None;
                let mut changed = false;
                for &ChangeLocation { tick, slot, offset } in chain.range(..count).rev() {
                    if reset.is_some_and(|r| tick < r) {
                        break;
                    }
                    changed = true;
                    let change = &mut self.commits[(tick - self.first_tick) as usize][slot].1;
                    let edit = match change {
                        Change::Entries(edits) => {
                            let (key, v) = edits
                                .get_index_mut(offset)
                                .expect("each offset belongs to its tick");
                            debug_assert_eq!(
                                input, key,
                                "a released offset names the indexed entry"
                            );
                            std::mem::replace(v, Change::Remove)
                        }
                        Change::Replace(Value::Function(rows)) => Change::Replace(
                            std::mem::replace(&mut rows[offset].output, Value::Unit),
                        ),
                        _ => unreachable!("map versions refer to maps"),
                    };
                    match edit {
                        Change::Remove => break,
                        Change::Replace(value) => {
                            initial = Some(value);
                            break;
                        }
                        edit => pending.push(edit),
                    }
                }
                if changed {
                    if let Some(keys) = keys.as_deref_mut() {
                        keys.insert(input.clone());
                    }
                    if !pending.is_empty() {
                        let mut value = initial.or_else(|| map.remove(input));
                        for edit in pending.into_iter().rev() {
                            value = Some(edit.apply(value).expect("a nested change has a parent"));
                        }
                        initial = value;
                    }
                    match initial {
                        Some(v) => {
                            map.insert(input.clone(), v);
                        }
                        None => {
                            map.remove(input);
                        }
                    }
                }
                if count == chain.len() {
                    false
                } else {
                    chain.drain(..count);
                    true
                }
            });
            if versions.entries.is_empty() {
                versions.entries = HashMap::new();
            }
        }
        self.commits.drain(..n);
        self.first_tick = end
            .checked_add(1)
            .expect("the next tick fits the commit clock");
    }
    fn release(&mut self, through: &Position, base: &mut HashMap<Value, CellValue>, dirty: bool) {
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
                if dirty {
                    writes.dirty.insert(key.clone());
                }
                let mut touched = dirty.then(|| writes.edits.entry(key.clone()).or_default());
                match change {
                    Change::Entries(edits) => {
                        let Some(CellValue::Map(map)) = base.get_mut(&key) else {
                            panic!("an entry edit has a map base")
                        };
                        let versions = self.maps.get_mut(&key).unwrap();
                        for (input, edit) in edits {
                            versions.pop(&input, tick);
                            if let Some(keys) = touched.as_deref_mut() {
                                keys.insert(input.clone());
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
                        if let Value::Function(rows) = &value {
                            let versions = self.maps.get_mut(&key).unwrap();
                            assert_eq!(
                                versions.replacements.pop_front(),
                                Some(tick),
                                "a fold consumes the earliest reset"
                            );
                            for b in rows {
                                versions.pop(&b.input, tick);
                            }
                        }
                        let next = CellValue::transaction(value);
                        if let Some(keys) = touched {
                            if let Some(CellValue::Map(old)) = base.get(&key) {
                                keys.extend(old.keys().cloned());
                            }
                            if let CellValue::Map(new) = &next {
                                keys.extend(new.keys().cloned());
                            }
                        }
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
impl Versions {
    fn pop(&mut self, input: &Value, tick: u64) {
        let chain = self.entries.get_mut(input).unwrap();
        assert_eq!(
            chain.pop_front().unwrap().tick,
            tick,
            "each reclaimed offset belongs to the released tick"
        );
        if chain.is_empty() {
            self.entries.remove(input);
        }
    }
}
