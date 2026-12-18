//! A store detaches changed positions and base entries while its group is reserved.
//! Each enclosing row records its child count, including zero when the last child leaves.
use super::*;
#[cfg(test)]
use crate::interpreter::FuncBinding;
use checkpoint::parts::{path, read};

type Writes = HashMap<Value, Change>;
type CellBase = (Option<Position>, Base);

#[derive(serde::Serialize, serde::Deserialize)]
enum Base {
    Whole(Value),
    Map { count: usize },
}

#[derive(serde::Serialize, serde::Deserialize)]
struct SavedEntry {
    value: Value,
    tick: u64,
}

struct MapDelta {
    key: Value,
    entries: Vec<(Value, Option<SavedEntry>)>,
}

#[derive(serde::Serialize, serde::Deserialize)]
pub(super) struct TransactionFrontier {
    pub(super) decided: Option<Position>,
    first: Option<Position>,
    evidence: commit_log::Evidence,
}

/// Reclamation can remove the last decision while an earlier write still supplies a carry.
#[derive(serde::Serialize, serde::Deserialize)]
pub(super) struct InductionFrontier {
    decided: Option<Position>,
    first: Option<Position>,
}

#[derive(serde::Serialize, serde::Deserialize)]
pub(super) enum Shape {
    Store(Option<InductionFrontier>),
    Rows(usize),
}

/// The store owns one tree. Only shared access to its root escapes, so every
/// mutation passes through the same container that detaches changed rows.
pub(super) struct EngineTree {
    root: Engines,
    pending: Option<Changes>,
}

impl EngineTree {
    pub(super) fn new(root: Engines) -> Self {
        Self {
            root,
            pending: None,
        }
    }

    pub(super) fn root(&self) -> &Engines {
        &self.root
    }

    pub(super) fn open(&mut self, row: &[Value], seed: &mut dyn FnMut() -> CommitEngine) {
        let pending = &mut self.pending;
        self.root.store_at(row, &mut || {
            if let Some(changes) = pending {
                for depth in 1..=row.len() {
                    changes.nodes.insert(row[..depth].to_vec(), None);
                }
            }
            seed()
        });
    }

    pub(super) fn entry<'a>(&'a mut self, row: &'a [Value]) -> Option<EngineEntry<'a>> {
        let engine = self.root.get_mut(row)?;
        Some(EngineEntry {
            engine,
            row,
            pending: self.pending.as_mut(),
        })
    }

    pub(super) fn reclaim(&mut self, guard: &TileGuard) {
        self.root.reclaim_into(guard, self.pending.as_mut());
    }

    pub(super) fn capture(&mut self) -> (Shape, Changes) {
        if matches!(self.root, Engines::Store(_)) {
            let mut changes = Changes::default();
            return (changes.node(&[], &mut self.root), changes);
        }
        let Some(mut changes) = self.pending.replace(Changes::default()) else {
            let mut changes = Changes::default();
            return (changes.initial(&mut Vec::new(), &mut self.root), changes);
        };
        let mut nodes = std::mem::take(&mut changes.nodes);
        for (path, node) in &mut nodes {
            *node = self
                .root
                .node_mut(path)
                .map(|child| changes.node(path, child));
        }
        changes.nodes = nodes;
        (changes.node(&[], &mut self.root), changes)
    }
}

/// A replay can inspect the frontier without issuing a new decision.
/// Only a mutable borrow adds the row to the next checkpoint.
pub(super) struct EngineEntry<'a> {
    engine: &'a mut CommitEngine,
    row: &'a [Value],
    pending: Option<&'a mut Changes>,
}

impl std::ops::Deref for EngineEntry<'_> {
    type Target = CommitEngine;
    fn deref(&self) -> &CommitEngine {
        self.engine
    }
}

impl std::ops::DerefMut for EngineEntry<'_> {
    fn deref_mut(&mut self) -> &mut CommitEngine {
        if let Some(changes) = self.pending.take() {
            changes.nodes.insert(self.row.to_vec(), None);
        }
        self.engine
    }
}

impl Engines {
    pub(super) fn reclaim_into(
        &mut self,
        obsolete_guard: &TileGuard,
        mut pending: Option<&mut Changes>,
    ) {
        // A release names a region of the induction store, one arm per level ([`domain_prefix`]),
        // so the prefix each store may reclaim is its own: the positions of that store the
        // guard covers. Asked of the store's own decided positions rather than of the
        // predicate, because a qualified predicate answers about a **path** and a
        // watermark is a value — which is why [`Predicate::max_released_position`] declines
        // one. An induction store with no rows above it is the same walk over one store at the
        // empty path, where the guard is unqualified and every decided position it covers is a
        // prefix.
        let mut at: Vec<Value> = Vec::new();
        self.for_each_store_mut(&mut |rows, engine| {
            at.clear();
            at.extend_from_slice(rows);
            at.push(Value::Unit);
            // The reclaimable prefix ends at the first decided position the guard does not
            // cover: one past it is still read by someone, and so is its carry source, so a
            // position covered beyond it is not a prefix to reclaim through. The decided
            // positions ascend, so the walk is in order.
            let mut through: Option<Position> = None;
            for decided in &engine.induction().decided_positions {
                let last = at.len() - 1;
                at[last] = decided.value().clone();
                if !obsolete_guard.covers_path(&at) {
                    break;
                }
                through = Some(decided.clone());
            }
            if let Some(through) = through {
                EngineEntry {
                    engine,
                    row: rows,
                    pending: pending.as_deref_mut(),
                }
                .gc_released_prefix(&through);
            }
        });
        // A row the guard names whole is released outright, not reclaimed position by
        // position: nothing under it can be asked for again, so it leaves the tree and
        // the render together.
        self.prune(obsolete_guard, pending);
    }

    pub(super) fn prune(&mut self, guard: &TileGuard, pending: Option<&mut Changes>) {
        fn walk(
            at: &mut Engines,
            path: &mut Vec<Value>,
            guard: &TileGuard,
            mut pending: Option<&mut Changes>,
        ) {
            let Engines::Rows(rows) = at else { return };
            rows.retain_mut(|(row, below)| {
                path.push(row.clone());
                let covered = guard.covers_path(path);
                if covered {
                    if let Some(changes) = pending.as_deref_mut() {
                        changes.forget_branch(path, below);
                        if path.len() > 1 {
                            changes.nodes.insert(path[..path.len() - 1].to_vec(), None);
                        }
                    }
                } else {
                    walk(below, path, guard, pending.as_deref_mut());
                }
                path.pop();
                !covered
            });
        }
        walk(self, &mut Vec::new(), guard, pending);
    }
}

// Each pack links to its predecessor so recovery detects gaps above the release floor.
#[derive(serde::Serialize, serde::Deserialize)]
struct Deletions {
    previous: u64,
    items: Vec<(u64, Value, Value)>,
}
fn deletion_key(tick: u64) -> Vec<u8> {
    path(vec![Value::UInt(5), Value::UInt(tick)])
}

#[derive(Default)]
pub(super) struct Changes {
    // Until capture, the keys name touched rows. Capture fills each value from
    // the tree, leaving None for a row that was removed.
    nodes: HashMap<Vec<Value>, Option<Shape>>,
    expire: Option<u64>,
    fresh: Vec<(u64, Value, Value)>,
    updates: Vec<(u64, Deletions)>,
    bases: Vec<(Value, CellBase)>,
    maps: Vec<MapDelta>,
    seeds: Vec<(Vec<Value>, HashMap<Value, Value>)>,
    // A seed has no position. A live carry has an empty write set.
    stores: Vec<(Vec<Value>, Option<Position>, Option<Writes>)>,
    pub(super) replies: Vec<(usize, Value, Option<Value>)>,
}

impl Changes {
    pub(super) fn finish(self, header: checkpoint::Detached) -> checkpoint::Detached {
        Box::new(move || {
            let mut snapshot = header();
            if let Some(end) = self.expire {
                snapshot.ranges.push(deletion_key(0)..=deletion_key(end));
            }
            for (end, record) in self.updates {
                snapshot.parts.push((
                    deletion_key(end),
                    Some(checkpoint::encode("map deletions", &record)),
                ));
            }
            for (key, base) in self.bases {
                snapshot.parts.push((
                    path(vec![Value::UInt(3), key]),
                    Some(checkpoint::encode("transaction base", &base)),
                ));
            }
            for map in self.maps {
                for (input, entry) in map.entries {
                    snapshot.parts.push((
                        path(vec![Value::UInt(4), map.key.clone(), input]),
                        entry.map(|e| checkpoint::encode("map entry", &e)),
                    ));
                }
            }
            for (row, node) in self.nodes {
                let mut key = vec![Value::UInt(6)];
                key.extend(row);
                snapshot.parts.push((
                    path(key),
                    node.map(|n| checkpoint::encode("induction row", &n)),
                ));
            }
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

    fn pack(&mut self, log: &mut CommitLog) {
        if self.fresh.is_empty() {
            return;
        }
        self.fresh.sort_unstable_by_key(|r| r.0);
        let width = 256u64;
        let mut next = std::mem::take(&mut self.fresh).into_iter().peekable();
        while let Some(&(start, _, _)) = next.peek() {
            let mut items = Vec::new();
            while next.peek().is_some_and(|r| r.0 - start < width) {
                items.push(next.next().unwrap());
            }
            let end = items.last().unwrap().0;
            debug_assert!(
                log.last_pack < start,
                "new deletion intervals follow captured ticks"
            );
            self.updates.push((
                end,
                Deletions {
                    previous: log.last_pack,
                    items,
                },
            ));
            log.last_pack = end;
        }
    }

    pub(super) fn transaction(&mut self, engine: &mut CommitEngine) -> TransactionFrontier {
        let History::Transaction(log) = &mut engine.history else {
            unreachable!("a transaction checkpoint captures a commit log")
        };
        if log.last_pack != 0 && log.floor > log.saved_floor {
            self.expire = Some(log.floor);
            if log.last_pack <= log.floor {
                log.last_pack = 0;
            }
        }
        log.saved_floor = log.floor;
        let first = log.reclaimed_before();
        let writes = &mut log.base_writes;
        let mut capture = |key: &Value| {
            let base = match &engine.base[key] {
                CellValue::Whole(v) => Base::Whole(v.clone()),
                CellValue::Map(map) => {
                    let versions = log
                        .cells
                        .entry(key.clone())
                        .or_default()
                        .map
                        .get_or_insert_default();
                    let mut save = |input: Value, value: Option<Value>| {
                        let tick = versions
                            .last
                            .get(&input)
                            .copied()
                            .filter(|t| *t < first)
                            .unwrap_or(0);
                        if value.is_none() && tick != 0 {
                            self.fresh.push((tick, key.clone(), input.clone()));
                        }
                        (input, value.map(|value| SavedEntry { value, tick }))
                    };
                    let entries = match writes.edits.remove(key) {
                        None => {
                            let mut entries: Vec<_> = map
                                .iter()
                                .map(|(k, v)| save(k.clone(), Some(v.clone())))
                                .collect();
                            for (input, t) in &versions.last {
                                if *t < first && map.get(input).is_none() {
                                    entries.push(save(input.clone(), None));
                                }
                            }
                            entries
                        }
                        Some(keys) => keys
                            .into_iter()
                            .map(|k| {
                                let v = map.get(&k).cloned();
                                save(k, v)
                            })
                            .collect(),
                    };
                    self.maps.push(MapDelta {
                        key: key.clone(),
                        entries,
                    });
                    Base::Map { count: map.len() }
                }
            };
            self.bases.push((
                key.clone(),
                (log.cells.get(key).and_then(|cell| cell.base.clone()), base),
            ));
        };
        if engine.dirty.is_some() {
            for key in writes.dirty.drain() {
                capture(&key);
            }
        } else {
            for key in engine.base.keys() {
                capture(key);
            }
        }
        if let Some(dirty) = &mut engine.dirty {
            for pos in dirty.positions.drain() {
                let writes = log.writes(&pos);
                self.stores.push((Vec::new(), Some(pos), writes));
            }
        } else {
            engine.dirty = Some(Box::default());
            for pos in log.positions() {
                let writes = log.writes(&pos);
                self.stores.push((Vec::new(), Some(pos), writes));
            }
        }
        self.pack(log);
        TransactionFrontier {
            decided: Some(log.watermark()),
            first: log.positions().next(),
            evidence: log.evidence(),
        }
    }

    fn induction(&mut self, row: &[Value], engine: &mut CommitEngine) -> InductionFrontier {
        let History::Induction(h) = &engine.history else {
            unreachable!("an induction checkpoint captures sparse positions")
        };
        if engine.dirty.is_none() {
            self.seeds.push((
                row.to_vec(),
                engine
                    .base
                    .iter()
                    .map(|(k, v)| (k.clone(), v.materialize()))
                    .collect(),
            ));
        }
        if let Some(dirty) = &mut engine.dirty {
            for pos in dirty.positions.drain() {
                let writes: Writes = h
                    .changes
                    .iter()
                    .filter_map(|(k, log)| log.get(&pos).map(|v| (k.clone(), v.clone())))
                    .collect();
                let keep = !writes.is_empty() || h.decided_positions.binary_search(&pos).is_ok();
                self.stores
                    .push((row.to_vec(), Some(pos), keep.then_some(writes)));
            }
        } else {
            engine.dirty = Some(Box::default());
            let mut positions: BTreeMap<Position, Writes> = h
                .decided_positions
                .iter()
                .cloned()
                .map(|p| (p, Writes::new()))
                .collect();
            for (key, log) in &h.changes {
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
        InductionFrontier {
            decided: h.decided.clone(),
            first: h.decided_positions.first().cloned(),
        }
    }

    fn node(&mut self, row: &[Value], engines: &mut Engines) -> Shape {
        match engines {
            Engines::Store(engine) => Shape::Store(engine.as_mut().map(|e| self.induction(row, e))),
            Engines::Rows(rows) => Shape::Rows(rows.len()),
        }
    }

    fn initial(&mut self, row: &mut Vec<Value>, engines: &mut Engines) -> Shape {
        if let Engines::Rows(rows) = engines {
            for (key, child) in rows {
                row.push(key.clone());
                let node = self.initial(row, child);
                self.nodes.insert(row.clone(), Some(node));
                row.pop();
            }
        }
        self.node(row, engines)
    }

    fn forget_branch(&mut self, path: &mut Vec<Value>, tree: &mut Engines) {
        self.nodes.insert(path.clone(), None);
        match tree {
            Engines::Store(Some(engine)) => self.forget(path, engine),
            Engines::Store(None) => {}
            Engines::Rows(rows) => {
                for (key, child) in rows {
                    path.push(key.clone());
                    self.forget_branch(path, child);
                    path.pop();
                }
            }
        }
    }

    // A removed row never reopens. Include pending removals from earlier GC.
    fn forget(&mut self, row: &[Value], engine: &mut CommitEngine) {
        let Some(dirty) = engine.dirty.take() else {
            return;
        };
        let mut keys = dirty.positions;
        keys.extend(engine.positions());
        for log in engine.induction().changes.values() {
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
    children: HashMap<Vec<Value>, Vec<(Value, Shape)>>,
    deletions: HashMap<u64, Vec<u8>>,
    entries: HashMap<Value, HashMap<Value, SavedEntry>>,
    bases: HashMap<Value, CellBase>,
    rows: HashMap<Vec<Value>, Row>,
    pub(super) replies: Vec<replies::Saved>,
}
impl Restored {
    pub(super) fn read(parts: Vec<(Vec<u8>, Vec<u8>)>, taps: usize) -> Result<Self, String> {
        let mut data = Self {
            children: HashMap::new(),
            bases: HashMap::new(),
            deletions: HashMap::new(),
            entries: HashMap::new(),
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
                [Value::UInt(3), key] => {
                    let base = checkpoint::try_decode("transaction base", &bytes)?;
                    if data.bases.insert(key.clone(), base).is_some() {
                        return Err("duplicate transaction base".into());
                    }
                }
                [Value::UInt(4), key, input] => {
                    let output = checkpoint::try_decode("map entry", &bytes)?;
                    if data
                        .entries
                        .entry(key.clone())
                        .or_default()
                        .insert(input.clone(), output)
                        .is_some()
                    {
                        return Err("duplicate map entry".into());
                    }
                }
                [Value::UInt(5), Value::UInt(end)] => {
                    if data.deletions.insert(*end, bytes).is_some() {
                        return Err("duplicate deletion tick".into());
                    }
                }
                [Value::UInt(6), parent @ .., child] => {
                    let node = checkpoint::try_decode("induction row", &bytes)?;
                    data.children
                        .entry(parent.to_vec())
                        .or_default()
                        .push((child.clone(), node));
                }
                _ => return Err("invalid store checkpoint key".into()),
            }
        }
        Ok(data)
    }

    pub(super) fn transaction(&mut self, f: TransactionFrontier) -> Result<CommitEngine, String> {
        if !matches!(
            f.decided.as_ref().map(Position::value),
            Some(Value::UInt(_))
        ) {
            return Err("a transaction store has a UInt frontier".into());
        }
        let mut row = self.rows.remove(&[][..]).unwrap_or_default();
        if row.seed.is_some() {
            return Err("unexpected induction seed in transaction store".into());
        }
        let mut ticks = Vec::new();
        let mut cells = HashMap::<Value, commit_log::CellHistory>::new();
        let mut base = HashMap::new();
        for (key, (tick, value)) in self.bases.drain() {
            if let Some(tick) = tick {
                if !matches!(tick.value(), Value::UInt(1..))
                    || Some(&tick) > f.decided.as_ref()
                    || f.first.as_ref().is_some_and(|first| {
                        !matches!(first.value(), Value::UInt(_)) || tick >= *first
                    })
                {
                    return Err("transaction base write outside the reclaimed prefix".into());
                }
                cells.entry(key.clone()).or_default().base = Some(tick);
            }
            let value = match value {
                Base::Whole(Value::Function(_)) => {
                    return Err("a transaction map requires an entry header".into());
                }
                Base::Whole(value) => CellValue::Whole(value),
                Base::Map { count } => {
                    let entries = self.entries.remove(&key).unwrap_or_default();
                    if count != entries.len() {
                        return Err("map base count disagrees with its entries".into());
                    }
                    let mut live = Vec::with_capacity(count);
                    for (input, SavedEntry { value, tick }) in entries {
                        if tick != 0 {
                            ticks.push((key.clone(), input.clone(), tick, false));
                        }
                        live.push((input, value));
                    }
                    CellValue::Map(live.into_iter().collect())
                }
            };
            base.insert(key, value);
        }
        if !self.entries.is_empty() {
            return Err("map entries without a map header".into());
        }
        let head = f.decided.as_ref().unwrap().value().as_uint();
        let first = match f.first.as_ref().map(Position::value) {
            Some(Value::UInt(t)) if *t <= head => Some(*t),
            None => None,
            _ => return Err("invalid first transaction tick".into()),
        };
        for (p, w) in &row.positions {
            if !matches!(p.value(), Value::UInt(_)) || (p.value().as_uint() == 0 && !w.is_empty()) {
                return Err("invalid transaction tick or nonempty seed tick".into());
            }
            for change in w.values() {
                if let Change::Replace(Value::Function(bindings)) = change {
                    let mut inputs = std::collections::HashSet::with_capacity(bindings.len());
                    if bindings
                        .iter()
                        .any(|binding| !inputs.insert(&binding.input))
                    {
                        return Err("duplicate map input in a transaction replacement".into());
                    }
                }
            }
        }
        row.positions
            .sort_unstable_by_key(|(p, _)| p.value().as_uint());
        if row.positions.first().map(|(p, _)| p.value().as_uint()) != first
            || (first.is_some() && row.positions.last().unwrap().0.value().as_uint() != head)
            || row
                .positions
                .windows(2)
                .any(|w| w[0].0.value().as_uint().checked_add(1) != Some(w[1].0.value().as_uint()))
        {
            return Err("missing or duplicate transaction tick".into());
        }
        let first_tick = match first {
            Some(t) => t,
            None => head.checked_add(1).ok_or("commit clock exhausted")?,
        };
        let mut log = CommitLog::restored(first_tick, row.positions.len(), cells);
        log.restore_evidence(f.evidence, head, &base)?;
        let mut end = log.last_pack;
        while end > log.floor {
            let bytes = self.deletions.remove(&end).ok_or("missing deletion pack")?;
            let record: Deletions = checkpoint::try_decode("map deletions", &bytes)?;
            if end >= log.reclaimed_before() || record.items.last().map(|r| r.0) != Some(end) {
                return Err("invalid deletion interval".into());
            }
            for (tick, key, input) in record.items {
                if tick <= record.previous
                    || tick > end
                    || !matches!(base.get(&key), Some(CellValue::Map(_)))
                {
                    return Err("invalid deletion tick or cell".into());
                }
                log.restore_tick(&key, input, tick, true)?;
            }
            end = record.previous;
        }
        if !self.deletions.is_empty() {
            return Err("unlinked deletion pack".into());
        }
        for (key, input, t, removed) in ticks {
            log.restore_tick(&key, input, t, removed)?;
        }
        for (p, w) in row.positions {
            log.append(&p, w.into_iter().collect(), &base);
        }
        Ok(CommitEngine {
            base,
            dirty: Some(Box::default()),
            history: History::Transaction(Box::new(log)),
        })
    }

    fn induction(&mut self, row: &[Value], f: InductionFrontier) -> Result<CommitEngine, String> {
        let data = self.rows.remove(row).ok_or("missing engine row")?;
        Self::restore_row(data, f)
    }

    fn restore_row(mut data: Row, f: InductionFrontier) -> Result<CommitEngine, String> {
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
        let History::Induction(h) = &mut e.history else {
            unreachable!()
        };
        for (pos, writes) in data.positions {
            if h.decided.as_ref().is_none_or(|last| {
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
                h.decided_positions.push(pos.clone());
            } else if writes.is_empty() {
                return Err("a reclaimed position must supply a carry".into());
            }
            for (k, v) in writes {
                h.changes.entry(k).or_default().insert(pos.clone(), v);
            }
        }
        if h.decided_positions.first() != f.first.as_ref()
            || (f.first.is_some() && h.decided_positions.last() != h.decided.as_ref())
        {
            return Err("restored domain disagrees with engine frontier".into());
        }
        e.dirty = Some(Box::default());
        e.debug_check();
        Ok(e)
    }

    pub(super) fn tree(&mut self, shape: Shape, depth: usize) -> Result<EngineTree, String> {
        let root = self.shape(&mut Vec::new(), shape, depth)?;
        self.check()?;
        Ok(EngineTree {
            root,
            pending: (depth > 0).then(Changes::default),
        })
    }

    fn shape(
        &mut self,
        row: &mut Vec<Value>,
        shape: Shape,
        depth: usize,
    ) -> Result<Engines, String> {
        match shape {
            Shape::Store(f) if depth == 0 => Ok(Engines::Store(
                f.map(|f| self.induction(row, f)).transpose()?,
            )),
            Shape::Rows(count) if depth > 0 => {
                let mut rows = self.children.remove(row.as_slice()).unwrap_or_default();
                if rows.len() != count {
                    return Err("induction row count differs from checkpoint".into());
                }
                // A database key orders encoded bytes. The driver visits Cambra positions.
                let mut mixed = false;
                rows.sort_unstable_by(|(a, _), (b, _)| {
                    a.partial_cmp(b).unwrap_or_else(|| {
                        mixed = true;
                        std::cmp::Ordering::Equal
                    })
                });
                if mixed || rows.windows(2).any(|p| p[0].0 == p[1].0) {
                    return Err("mixed or duplicate induction rows".into());
                }
                let mut children = Vec::with_capacity(count);
                for (key, node) in rows {
                    row.push(key.clone());
                    let child = self.shape(row, node, depth - 1)?;
                    row.pop();
                    children.push((key, child));
                }
                Ok(Engines::Rows(children))
            }
            _ => Err("induction row depth differs from the store".into()),
        }
    }
    pub(super) fn check(&self) -> Result<(), String> {
        if self.children.is_empty()
            && self.rows.is_empty()
            && self.bases.is_empty()
            && self.entries.is_empty()
            && self.deletions.is_empty()
        {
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
    fn a_recovered_base_supplies_live_reads_and_conflict_detection() {
        let x = Value::UInt(1);
        let y = Value::UInt(2);
        let mut engine = CommitEngine::new(HashMap::from([
            (x.clone(), Value::UInt(10)),
            (y.clone(), Value::UInt(7)),
        ]));
        let mut rows = BTreeMap::new();
        let checkpoint = |rows: &mut BTreeMap<Vec<u8>, Vec<u8>>, engine: &mut CommitEngine| {
            let mut delta = Changes::default();
            let frontier = delta.transaction(engine);
            apply(rows, delta);
            let frontier =
                checkpoint::decode("frontier", &checkpoint::encode("frontier", &frontier));
            Restored::read(rows.clone().into_iter().collect(), 0)
                .unwrap()
                .transaction(frontier)
                .unwrap()
        };
        commit(&mut engine, HashMap::from([(x.clone(), Value::UInt(20))]));
        commit(&mut engine, HashMap::from([(y.clone(), Value::UInt(8))]));
        engine = checkpoint(&mut rows, &mut engine);
        engine.gc_released_prefix(&at(1));
        engine = checkpoint(&mut rows, &mut engine);
        assert_eq!(engine.base[&x].materialize(), Value::UInt(20));
        assert_eq!(engine.base[&y].materialize(), Value::UInt(7));
        assert_eq!(engine.read_as_of(&at(2), &x), Some(Value::UInt(20)));
        assert_eq!(engine.read_as_of(&at(2), &y), Some(Value::UInt(8)));
        engine.gc_released_prefix(&at(2));
        engine = checkpoint(&mut rows, &mut engine);
        assert!(engine.transactions().commits.is_empty());
        assert_eq!(rows.len(), 2);
        let read = |key, snapshot, observed| Proposal {
            snapshot: at(snapshot),
            reads: HashMap::from([(key, Value::UInt(observed))]),
            writes: HashMap::new(),
        };
        assert_eq!(engine.attempt(read(x.clone(), 0, 10)), CommitOutcome::Stale);
        assert_eq!(engine.attempt(read(y, 1, 7)), CommitOutcome::Stale);
        assert_eq!(
            engine.attempt(read(x, 1, 20)),
            CommitOutcome::Committed { ts: at(3) }
        );
    }

    #[test]
    fn returning_to_the_initializer_does_not_restore_the_original_version() {
        let key = Value::Unit;
        let initial = HashMap::from([(key.clone(), Value::UInt(10))]);
        let mut engine = CommitEngine::new(initial.clone());
        commit(&mut engine, HashMap::from([(key.clone(), Value::UInt(9))]));
        commit(&mut engine, initial.clone());
        engine.gc_released_prefix(&at(2));
        let mut rows = BTreeMap::new();
        let mut delta = Changes::default();
        let frontier = delta.transaction(&mut engine);
        apply(&mut rows, delta);
        let mut engine = Restored::read(rows.into_iter().collect(), 0)
            .unwrap()
            .transaction(frontier)
            .unwrap();
        assert_eq!(engine.base[&key].materialize(), initial[&key]);
        assert!(engine.transactions().commits.is_empty());
        assert_eq!(
            engine.attempt(Proposal {
                snapshot: at(0),
                reads: initial,
                writes: HashMap::new()
            }),
            CommitOutcome::Stale
        );
    }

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
        let mut engine = CommitEngine::new(HashMap::from([(key.clone(), row(1, 2))]));
        let proposal = |tick| {
            let change = Change::Fields([("tax".into(), Change::Replace(Value::int(1)))].into());
            InFlightProposal {
                writes: HashMap::from([(key.clone(), change)]),
                entry_accesses: None,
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
        let frontier = changes.transaction(&mut engine);
        let bytes = checkpoint::encode("pending field change", &(writer, frontier));
        let mut rows = BTreeMap::new();
        apply(&mut rows, changes);
        let (mut writer, frontier): (TransactWriterCheckpoint, TransactionFrontier) =
            checkpoint::decode("pending field change", &bytes);
        let mut engine = Restored::read(rows.into_iter().collect(), 0)
            .unwrap()
            .transaction(frontier)
            .unwrap();
        let attempt = |engine: &mut CommitEngine, p: InFlightProposal| {
            let effect = Effect {
                snapshot: at(p.attempt.tick),
                writes: p.writes,
            };
            assert!(
                matches!(&effect.writes[&key], Change::Fields(fields) if fields.len()==1 && fields.contains_key("tax")),
                "an explicit same-value assignment survives the proposal"
            );
            engine.attempt_static(keys, effect, None)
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
            Value::Function(vec![FuncBinding {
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
                snapshot: engine.watermark(),
                writes: decision.edits,
            };
            assert_eq!(
                engine.attempt_static(std::slice::from_ref(&map), effect, None),
                CommitOutcome::Committed { ts: at(tick) }
            );
        }
        for through in [0, 1] {
            engine.gc_released_prefix(&at(through));
            let mut delta = Changes::default();
            let frontier = delta.transaction(&mut engine);
            apply(&mut rows, delta);
            engine = Restored::read(rows.clone().into_iter().collect(), 0)
                .unwrap()
                .transaction(frontier)
                .unwrap();
            let history = &engine.records(&map);
            assert!(
                matches!(&history[&at(2)],Change::Entries(edits) if matches!(&edits[&account],Change::Fields(fields) if fields.len()==1 && fields.contains_key("balance"))),
                "the unreleased suffix retains just the changed field"
            );
            if through == 0 {
                assert_eq!(engine.read_as_of(&at(1), &map), Some(accounts(3, 2)));
            } else {
                assert!(
                    !history.contains_key(&at(1))
                        && engine.base[&map].materialize() == accounts(3, 2),
                    "the base contains the reclaimed edit"
                );
            }
            assert_eq!(engine.read_as_of(&at(2), &map), Some(accounts(3, 4)));
            assert_eq!(
                engine.transactions().lookup(&engine, &map, &account, 2),
                Some(row(3, 4))
            );
            assert_eq!(
                Change::lookup(
                    history.values().copied().rev(),
                    engine.base[&map].binding(&account),
                    &account
                ),
                Some(row(3, 4))
            );
        }
    }

    fn at(i: u64) -> Position {
        Position::new(Value::UInt(i))
    }
    fn apply(rows: &mut BTreeMap<Vec<u8>, Vec<u8>>, delta: Changes) {
        let changes = delta.finish(checkpoint::detach("test".into(), (), vec![]))();
        for r in changes.ranges {
            rows.retain(|k, _| !r.contains(k));
        }
        for (k, v) in changes.parts {
            if let Some(value) = v {
                rows.insert(k, value);
            } else {
                rows.remove(&k);
            }
        }
    }

    fn commit(engine: &mut CommitEngine, writes: HashMap<Value, Value>) {
        let snapshot = engine.watermark();
        engine.attempt(Proposal {
            snapshot,
            reads: HashMap::new(),
            writes,
        });
    }

    #[test]
    fn recovered_versions_require_a_unique_map_and_a_covering_base_write() {
        let map = Value::Unit;
        let scalar = Value::UInt(7);
        let mut engine = CommitEngine::new(HashMap::from([
            (map.clone(), map_of(&[1])),
            (scalar.clone(), Value::UInt(2)),
        ]));
        let mut rows = BTreeMap::new();
        let mut initial = Changes::default();
        initial.transaction(&mut engine);
        apply(&mut rows, initial);
        commit(&mut engine, HashMap::from([(map.clone(), map_of(&[2]))]));
        commit(
            &mut engine,
            HashMap::from([(scalar.clone(), Value::UInt(3))]),
        );
        engine.gc_released_prefix(&at(2));
        let mut update = Changes::default();
        let mut header = update.transaction(&mut engine);
        apply(&mut rows, update);
        let open = |h: &TransactionFrontier| {
            Restored::read(rows.clone().into_iter().collect(), 0)
                .unwrap()
                .transaction(checkpoint::decode(
                    "frontier",
                    &checkpoint::encode("frontier", h),
                ))
        };
        assert!(open(&header).is_ok());
        for evidence in [
            vec![(map.clone(), 1), (map.clone(), 1)],
            vec![(map, 2)],
            vec![(scalar, 2)],
            vec![(Value::UInt(99), 1)],
        ] {
            header.evidence.maps = evidence;
            assert!(open(&header).is_err());
        }
    }

    #[test]
    fn a_mixed_tick_recovers_after_later_assignments() {
        let map = Value::Unit;
        let mut engine =
            CommitEngine::new(HashMap::from([(map.clone(), map_of(&[1, 2, 3, 4, 5, 6]))]));
        let mut rows = BTreeMap::new();
        let checkpoint = |e: &mut CommitEngine, rows: &mut BTreeMap<Vec<u8>, Vec<u8>>| {
            let mut delta = Changes::default();
            let frontier = delta.transaction(e);
            apply(rows, delta);
            Restored::read(rows.clone().into_iter().collect(), 0)
                .unwrap()
                .transaction(frontier)
                .unwrap()
        };
        engine = checkpoint(&mut engine, &mut rows);
        let change = Change::bindings(
            (1..=6)
                .map(|k| (Value::UInt(k), (k > 4).then_some(Value::UInt(100 + k))))
                .collect(),
        );
        let effect = Effect {
            snapshot: at(0),
            writes: HashMap::from([(map.clone(), change)]),
        };
        assert!(matches!(
            engine.attempt_static(&[], effect, None),
            CommitOutcome::Committed { .. }
        ));
        engine.gc_released_prefix(&at(1));
        engine = checkpoint(&mut engine, &mut rows);
        let original = rows[&deletion_key(1)].clone();
        for k in 5..=6 {
            edit_map(&mut engine, k, Some(300 + k));
        }
        edit_map(&mut engine, 1, Some(101));
        edit_map(&mut engine, 2, Some(102));
        // Reclamation stops before the reinsertions. Both already supersede deletions.
        engine.gc_released_prefix(&at(3));
        engine = checkpoint(&mut engine, &mut rows);
        assert_eq!(rows[&deletion_key(1)], original);
        edit_map(&mut engine, 3, Some(103));
        edit_map(&mut engine, 4, Some(104));
        engine = checkpoint(&mut engine, &mut rows);
        assert_eq!(rows[&deletion_key(1)], original);
        for (key, tick) in [(1, 4), (2, 5), (3, 6), (4, 7), (5, 2), (6, 3)] {
            assert!(
                engine
                    .transactions()
                    .changed_since(&map, &Value::UInt(key), tick - 1)
            );
            assert!(
                !engine
                    .transactions()
                    .changed_since(&map, &Value::UInt(key), tick)
            );
        }
    }

    #[test]
    fn reinsertion_preserves_the_pack_and_restores_the_latest_tick() {
        let map = Value::Unit;
        let mut engine = CommitEngine::new(HashMap::from([(map.clone(), map_of(&[1, 2, 3, 4]))]));
        let mut rows = BTreeMap::new();
        let checkpoint = |e: &mut CommitEngine, rows: &mut BTreeMap<Vec<u8>, Vec<u8>>| {
            let mut delta = Changes::default();
            let frontier = delta.transaction(e);
            apply(rows, delta);
            Restored::read(rows.clone().into_iter().collect(), 0)
                .unwrap()
                .transaction(frontier)
                .unwrap()
        };
        engine = checkpoint(&mut engine, &mut rows);
        // All four deletions occur at the same tick.
        let change = Change::bindings((1..=4).map(|k| (Value::UInt(k), None)).collect());
        let effect = Effect {
            snapshot: at(0),
            writes: HashMap::from([(map.clone(), change)]),
        };
        assert!(matches!(
            engine.attempt_static(&[], effect, None),
            CommitOutcome::Committed { .. }
        ));
        engine.gc_released_prefix(&at(1));
        engine = checkpoint(&mut engine, &mut rows);
        let before = rows[&deletion_key(1)].clone();
        edit_map(&mut engine, 1, Some(101));
        engine.gc_released_prefix(&at(2));
        engine = checkpoint(&mut engine, &mut rows);
        assert_eq!(
            rows[&deletion_key(1)],
            before,
            "one obsolete item does not rewrite four"
        );
        edit_map(&mut engine, 2, Some(102));
        engine.gc_released_prefix(&at(3));
        engine = checkpoint(&mut engine, &mut rows);
        assert_eq!(rows[&deletion_key(1)], before);
        assert_eq!(engine.transactions().validation_size(&map), (0, 4));
        for (k, t) in [(1, 2), (2, 3), (3, 1), (4, 1)] {
            assert!(
                engine
                    .transactions()
                    .changed_since(&map, &Value::UInt(k), t - 1)
            );
            assert!(
                !engine
                    .transactions()
                    .changed_since(&map, &Value::UInt(k), t)
            );
        }
    }

    #[test]
    fn a_reinserted_middle_pack_leaves_its_neighbors_and_their_ranges_intact() {
        let map = Value::Unit;
        let mut engine = CommitEngine::new(HashMap::from([(map.clone(), map_of(&[1, 2, 3, 4]))]));
        let mut rows = BTreeMap::new();
        let save = |e: &mut CommitEngine, rows: &mut BTreeMap<Vec<u8>, Vec<u8>>| {
            let mut delta = Changes::default();
            let frontier = delta.transaction(e);
            apply(rows, delta);
            checkpoint::encode("frontier", &frontier)
        };
        let open = |rows: &BTreeMap<Vec<u8>, Vec<u8>>, header: &[u8]| {
            Restored::read(rows.clone().into_iter().rev().collect(), 0)?
                .transaction(checkpoint::decode("frontier", header))
        };
        save(&mut engine, &mut rows);
        for k in 1..=3 {
            edit_map(&mut engine, k, None);
            engine.gc_released_prefix(&at(k));
            save(&mut engine, &mut rows);
        }
        let left = rows[&deletion_key(1)].clone();
        let right = rows[&deletion_key(3)].clone();
        edit_map(&mut engine, 2, Some(12));
        // The newer value still lives in the suffix, in the same checkpoint.
        let header = save(&mut engine, &mut rows);
        assert!(
            rows.contains_key(&deletion_key(2)),
            "reinsertion leaves the deletion evidence until retirement"
        );
        assert_eq!(rows[&deletion_key(1)], left);
        assert_eq!(rows[&deletion_key(3)], right);
        let mut corrupt = rows.clone();
        corrupt.remove(&deletion_key(1));
        assert!(
            open(&corrupt, &header).is_err(),
            "a missing surviving pack fails recovery"
        );
        engine = open(&rows, &header).unwrap();
        assert_eq!(
            engine.read_as_of(&at(4), &map),
            Some(Value::Function(vec![
                FuncBinding {
                    input: Value::UInt(2),
                    output: Value::UInt(12)
                },
                FuncBinding {
                    input: Value::UInt(4),
                    output: Value::UInt(4)
                }
            ]))
        );
        for (k, tick) in [(1, 1), (2, 4), (3, 3)] {
            assert!(
                engine
                    .transactions()
                    .changed_since(&map, &Value::UInt(k), tick - 1)
            );
            assert!(
                !engine
                    .transactions()
                    .changed_since(&map, &Value::UInt(k), tick)
            );
        }
        engine.retire_validation(2);
        engine.gc_released_prefix(&at(4));
        let header = save(&mut engine, &mut rows);
        assert!(!rows.contains_key(&deletion_key(1)));
        assert_eq!(rows[&deletion_key(3)], right);
        engine = open(&rows, &header).unwrap();
        assert_eq!(engine.transactions().validation_size(&map), (2, 2));
        edit_map(&mut engine, 2, None);
        engine.gc_released_prefix(&at(5));
        engine.retire_validation(3);
        let header = save(&mut engine, &mut rows);
        assert!(!rows.contains_key(&deletion_key(3)));
        assert!(rows.contains_key(&deletion_key(5)));
        let recovered = open(&rows, &header).unwrap();
        assert!(
            recovered
                .transactions()
                .changed_since(&map, &Value::UInt(2), 4)
        );
    }
    #[test]
    fn deletion_intervals_validate_the_latest_write_after_reinsertion() {
        let map = Value::Unit;
        let mut e = CommitEngine::new(HashMap::from([(map.clone(), map_of(&[1, 2, 3]))]));
        let mut rows = BTreeMap::new();
        let save = |e: &mut CommitEngine, rows: &mut BTreeMap<Vec<u8>, Vec<u8>>| {
            let mut delta = Changes::default();
            let frontier = delta.transaction(e);
            apply(rows, delta);
            checkpoint::encode("frontier", &frontier)
        };
        let open = |rows: &BTreeMap<Vec<u8>, Vec<u8>>, header: &[u8]| {
            Restored::read(rows.clone().into_iter().rev().collect(), 0)?
                .transaction(checkpoint::decode("frontier", header))
        };
        save(&mut e, &mut rows);
        let change = Change::bindings(vec![(Value::UInt(1), None), (Value::UInt(2), None)]);
        let effect = Effect {
            snapshot: at(0),
            writes: HashMap::from([(map.clone(), change)]),
        };
        assert!(matches!(
            e.attempt_static(&[], effect, None),
            CommitOutcome::Committed { .. }
        ));
        e.gc_released_prefix(&at(1));
        let header = save(&mut e, &mut rows);
        e = open(&rows, &header).unwrap();
        for k in [1, 2] {
            assert!(
                e.transactions().changed_since(&map, &Value::UInt(k), 0),
                "one tick retains both deletions"
            );
        }
        edit_map(&mut e, 1, Some(11));
        e.gc_released_prefix(&at(2));
        let header = save(&mut e, &mut rows);
        e = open(&rows, &header).unwrap();
        assert!(
            e.transactions().changed_since(&map, &Value::UInt(1), 1),
            "the newer live entry wins over its deletion"
        );
        edit_map(&mut e, 1, None);
        e.gc_released_prefix(&at(3));
        let header = save(&mut e, &mut rows);
        let mut missing = rows.clone();
        missing.remove(&deletion_key(1)).unwrap();
        assert!(
            open(&missing, &header).is_err(),
            "an unexpired deletion interval cannot be missing"
        );
        e = open(&rows, &header).unwrap();
        assert!(
            e.transactions().changed_since(&map, &Value::UInt(1), 2),
            "the second deletion supersedes the first"
        );
        e.retire_validation(1);
        let header = save(&mut e, &mut rows);
        assert!(!rows.contains_key(&deletion_key(1)));
        assert!(rows.contains_key(&deletion_key(3)));
        e = open(&rows, &header).unwrap();
        assert!(e.transactions().changed_since(&map, &Value::UInt(1), 2));
        assert!(!e.transactions().changed_since(&map, &Value::UInt(2), 1));
        assert_eq!(e.base[&map].binding(&Value::UInt(3)), Some(&Value::UInt(3)));
        e.retire_validation(3);
        let header = save(&mut e, &mut rows);
        assert_eq!(
            rows.len(),
            2,
            "only the map header and untouched key survive full retirement"
        );
        e = open(&rows, &header).unwrap();
        assert_eq!(e.transactions().validation_size(&map), (3, 0));
    }
    #[test]
    fn a_retained_reinsertion_supersedes_an_expired_deletion() {
        let map = Value::Unit;
        let mut engine = CommitEngine::new(HashMap::from([(map.clone(), map_of(&[1, 2]))]));
        let mut rows = BTreeMap::new();
        let reopen = |e: &mut CommitEngine, rows: &mut BTreeMap<Vec<u8>, Vec<u8>>| {
            let mut delta = Changes::default();
            let frontier = delta.transaction(e);
            apply(rows, delta);
            let f = checkpoint::decode("frontier", &checkpoint::encode("frontier", &frontier));
            Restored::read(rows.clone().into_iter().collect(), 0)
                .unwrap()
                .transaction(f)
                .unwrap()
        };
        engine = reopen(&mut engine, &mut rows);
        edit_map(&mut engine, 1, None);
        engine.gc_released_prefix(&at(1));
        engine = reopen(&mut engine, &mut rows);
        assert!(
            engine
                .transactions()
                .changed_since(&map, &Value::UInt(1), 0)
        );
        edit_map(&mut engine, 2, Some(12));
        edit_map(&mut engine, 1, Some(13));
        engine.retire_validation(1);
        engine = reopen(&mut engine, &mut rows);
        engine.gc_released_prefix(&at(2));
        engine = reopen(&mut engine, &mut rows);
        assert!(
            engine
                .transactions()
                .changed_since(&map, &Value::UInt(1), 2)
        );
        assert!(
            !engine
                .transactions()
                .changed_since(&map, &Value::UInt(2), 2)
        );
        engine.gc_released_prefix(&at(3));
        engine = reopen(&mut engine, &mut rows);
        assert_eq!(
            engine.base[&map].binding(&Value::UInt(1)),
            Some(&Value::UInt(13))
        );
        assert_eq!(
            rows.len(),
            3,
            "the expired deletion is gone and both bindings survive"
        );
    }

    #[test]
    fn sparse_validation_keeps_the_header_small_and_retires_deletions() {
        let map = Value::Unit;
        let mut e = CommitEngine::new(HashMap::from([(
            map.clone(),
            map_of(&(0..128).collect::<Vec<_>>()),
        )]));
        let mut rows = BTreeMap::new();
        let mut seed = Changes::default();
        seed.transaction(&mut e);
        apply(&mut rows, seed);
        for k in 0..128 {
            edit_map(&mut e, k, (k % 2 == 0).then_some(k));
        }
        e.gc_released_prefix(&at(128));
        let mut delta = Changes::default();
        let f = delta.transaction(&mut e);
        apply(&mut rows, delta);
        e = Restored::read(rows.clone().into_iter().collect(), 0)
            .unwrap()
            .transaction(f)
            .unwrap();
        edit_map(&mut e, 0, Some(7));
        e.gc_released_prefix(&at(129));
        let mut delta = Changes::default();
        let f = delta.transaction(&mut e);
        assert_eq!(
            delta.maps[0].entries.len(),
            1,
            "a sparse checkpoint touches only the changed binding"
        );
        assert!(
            checkpoint::encode("frontier", &f).len() < 32,
            "entry ticks do not grow the checkpoint header"
        );
        apply(&mut rows, delta);
        e = Restored::read(rows.clone().into_iter().collect(), 0)
            .unwrap()
            .transaction(f)
            .unwrap();
        e.retire_validation(64);
        let mut delta = Changes::default();
        let f = delta.transaction(&mut e);
        assert_eq!(
            delta.expire,
            Some(64),
            "one range covers the expired deletion prefix"
        );
        assert!(
            delta.maps.is_empty(),
            "advancing the floor leaves live entries alone"
        );
        apply(&mut rows, delta);
        e = Restored::read(rows.clone().into_iter().collect(), 0)
            .unwrap()
            .transaction(f)
            .unwrap();
        assert_eq!(
            e.transactions().validation_size(&map),
            (64, 65),
            "recovery discards physical ticks covered by the saved floor"
        );
        for k in 0..128 {
            assert_eq!(
                e.transactions().changed_since(&map, &Value::UInt(k), 64),
                k == 0 || k >= 64
            );
        }
        commit(&mut e, HashMap::from([(map.clone(), map_of(&[0]))]));
        e.gc_released_prefix(&at(130));
        let mut delta = Changes::default();
        let f = delta.transaction(&mut e);
        apply(&mut rows, delta);
        assert_eq!(
            rows.keys()
                .filter(|k| read(k).unwrap()[0] != Value::UInt(5))
                .count(),
            2,
            "a whole replacement removes omitted bindings"
        );
        let e = Restored::read(rows.into_iter().collect(), 0)
            .unwrap()
            .transaction(f)
            .unwrap();
        assert!(
            e.transactions()
                .changed_since(&map, &Value::UInt(5000), 129)
        );
    }
    #[test]
    fn recovered_validation_distinguishes_sibling_writes_after_collection() {
        let map = store_key(&Label::fixed("map"));
        for absent in [false, true] {
            for cut in 0..=if absent { 2 } else { 1 } {
                let mut records = vec![];
                for target in [1, 2] {
                    let seed = if absent {
                        vec![]
                    } else {
                        [1, 2]
                            .into_iter()
                            .map(|k| FuncBinding {
                                input: Value::int(k),
                                output: Value::int(10),
                            })
                            .collect()
                    };
                    let mut e =
                        CommitEngine::new(HashMap::from([(map.clone(), Value::Function(seed))]));
                    for val in
                        [Some(Value::int(10)), None]
                            .into_iter()
                            .take(if absent { 2 } else { 1 })
                    {
                        let change = Change::bindings(vec![(Value::int(target), val)]);
                        let effect = Effect {
                            snapshot: e.watermark(),
                            writes: HashMap::from([(map.clone(), change)]),
                        };
                        assert!(matches!(
                            e.attempt_static(&[], effect, None),
                            CommitOutcome::Committed { .. }
                        ));
                    }
                    if cut > 0 {
                        e.gc_released_prefix(&at(cut));
                    }
                    let mut changes = Changes::default();
                    let frontier = changes.transaction(&mut e);
                    let mut rows = BTreeMap::new();
                    apply(&mut rows, changes);
                    records.push((checkpoint::encode("frontier", &frontier), rows.clone()));
                    let mut restored = Restored::read(rows.into_iter().collect(), 0)
                        .unwrap()
                        .transaction(frontier)
                        .unwrap();
                    for state in [&mut e, &mut restored] {
                        let observed = HashMap::from([(
                            map.clone(),
                            vec![(Value::int(1), (!absent).then(|| Value::int(10)))],
                        )]);
                        let result = state.attempt_static(
                            std::slice::from_ref(&map),
                            Effect {
                                snapshot: at(0),
                                writes: HashMap::new(),
                            },
                            Some(observed),
                        );
                        let accepted = matches!(result, CommitOutcome::Committed { .. });
                        assert_eq!(accepted, target == 2);
                    }
                }
                let identical = records[0] == records[1];
                assert!(!identical);
            }
        }
    }
    #[rstest::rstest]
    fn recovered_absent_entry_conflicts_only_with_an_insertion_at_that_key(
        #[values(false, true)] reclaimed: bool,
    ) {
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
            let initial = Value::Function(vec![FuncBinding {
                input: Value::int(8),
                output: Value::int(80),
            }]);
            commit(&mut engine, HashMap::from([(map.clone(), initial.clone())]));
            commit(&mut engine, HashMap::new());
            let pending = TransactWriterCheckpoint {
                last_decided_step: Some(0),
                complete: attempt_prefix(0),
                emitted: vec![InFlightProposal {
                    writes: HashMap::new(),
                    entry_accesses: Some(observation(None).observations(&slots)),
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
                writes: insertion.edits,
            };
            let result = engine.attempt_static(keys, effect(at(2)), None);
            assert!(
                matches!(result, CommitOutcome::Committed { .. }),
                "the other writer inserts after the pinned snapshot"
            );
            if reclaimed {
                // The first write moves into the base while the attempt pins tick two.
                engine.gc_released_prefix(&at(1));
            }
            let mut changes = Changes::default();
            let frontier = changes.transaction(&mut engine);
            let bytes = checkpoint::encode("pending writer", &(pending, frontier));
            let mut rows = BTreeMap::new();
            apply(&mut rows, changes);
            let (mut writer, frontier): (TransactWriterCheckpoint, TransactionFrontier) =
                checkpoint::decode("pending writer", &bytes);
            let mut engine = Restored::read(rows.into_iter().collect(), 0)
                .unwrap()
                .transaction(frontier)
                .unwrap();
            assert_eq!(
                engine.read_as_of(&at(2), &map),
                Some(initial),
                "the recovered snapshot includes the write before the pinned tick"
            );
            let p = writer.emitted.pop().unwrap();
            let decision = p.entry_accesses.map(EntryDecision::decode);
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
                    at(3),
                    "a stale attempt consumes no tick"
                );
                let retry = engine.attempt_static(
                    keys,
                    Effect {
                        snapshot: at(3),
                        writes: HashMap::new(),
                    },
                    Some(observation(Some(Value::int(10))).observed),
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
                at(4),
                "exactly one observation commits after the insertion"
            );
        }
    }

    fn map_of(keys: &[u64]) -> Value {
        Value::Function(
            keys.iter()
                .map(|&k| FuncBinding {
                    input: Value::UInt(k),
                    output: Value::UInt(k),
                })
                .collect(),
        )
    }

    fn edit_map(engine: &mut CommitEngine, k: u64, v: Option<u64>) {
        let snapshot = engine.watermark();
        let change = Change::bindings(vec![(Value::UInt(k), v.map(Value::UInt))]);
        let edits = HashMap::from([(Value::Unit, change)]);
        assert!(
            matches!(
                engine.attempt_static(
                    &[Value::Unit],
                    Effect {
                        snapshot,
                        writes: edits
                    },
                    None
                ),
                CommitOutcome::Committed { .. }
            ),
            "a fresh entry change commits"
        );
    }

    #[test]
    fn rendered_map_hash_survives_reclamation_and_recovery() {
        let key = store_key(&Label::new("map"));
        let uint = Extent::Base(BaseType::UInt);
        let tiling = full_store_tiling(
            commit_clock_domain(),
            HashMap::from([(
                "map".into(),
                Tiling::Scalar(Extent::Function {
                    domain: Box::new(uint.clone()),
                    codomain: Box::new(uint),
                }),
            )]),
        );
        let mut engine = CommitEngine::new(HashMap::from([(key.clone(), map_of(&[42, 7]))]));
        let edits = HashMap::from([(
            key.clone(),
            Change::bindings(vec![(Value::UInt(1), Some(Value::UInt(1)))]),
        )]);
        let result = engine.attempt_static(
            std::slice::from_ref(&key),
            Effect {
                snapshot: at(0),
                writes: edits,
            },
            None,
        );
        assert_eq!(result, CommitOutcome::Committed { ts: at(1) });
        commit(&mut engine, HashMap::new());
        let expected = engine.read_as_of(&at(2), &key).unwrap();
        assert_eq!(expected, map_of(&[1, 7, 42]));
        let read = |engine: &CommitEngine| {
            let tile = engine.render_full_store_tile(&tiling);
            let value = store_value_at(&tile, &at(2), &key).unwrap();
            assert_eq!(value, expected);
            assert_eq!(
                fold_changelog_key_ascending(&tile, [at(2)], &key, true),
                [Some(expected.clone())]
            );
            value
        };
        let mut rows = BTreeMap::new();
        for through in [0, 1] {
            engine.gc_released_prefix(&at(through));
            let before = read(&engine);
            let mut delta = Changes::default();
            let f = delta.transaction(&mut engine);
            apply(&mut rows, delta);
            engine = Restored::read(rows.clone().into_iter().rev().collect(), 0)
                .unwrap()
                .transaction(f)
                .unwrap();
            let after = read(&engine);
            assert_eq!(before, after);
            assert!(
                HashMap::from([(before, ())]).contains_key(&after),
                "a recovered tile resolves the original hash key"
            );
        }
    }

    #[test]
    fn record_inputs_and_nested_outputs_survive_unordered_recovery() {
        let row = |i| FuncBinding {
            input: Value::Record(HashMap::from([
                ("a".into(), Value::UInt(i)),
                ("b".into(), Value::UInt(0)),
            ])),
            output: map_of(&[42, i]),
        };
        let key = Value::Unit;
        let mut engine = CommitEngine::new(HashMap::from([(
            key.clone(),
            Value::Function(vec![row(7), row(3)]),
        )]));
        let before = engine.read_as_of(&at(0), &key).unwrap();
        let mut delta = Changes::default();
        let f = delta.transaction(&mut engine);
        let mut rows = BTreeMap::new();
        apply(&mut rows, delta);
        let engine = Restored::read(rows.into_iter().rev().collect(), 0)
            .unwrap()
            .transaction(f)
            .unwrap();
        let after = engine.read_as_of(&at(0), &key).unwrap();
        assert_eq!(before, after);
        assert!(
            HashMap::from([(before, ())]).contains_key(&after),
            "a restored nested map keeps its hash and equality"
        );
    }

    #[test]
    fn late_map_seed_and_first_edit_share_one_checkpoint() {
        let mut engine = CommitEngine::new(HashMap::new());
        let mut rows = BTreeMap::new();
        let mut initial = Changes::default();
        initial.transaction(&mut engine);
        apply(&mut rows, initial);
        engine.install_seed(Value::Unit, map_of(&[42, 7]));
        edit_map(&mut engine, 42, Some(130));
        engine.gc_released_prefix(&at(1));
        let mut delta = Changes::default();
        let f = delta.transaction(&mut engine);
        apply(&mut rows, delta);
        let reopened = Restored::read(rows.into_iter().collect(), 0)
            .unwrap()
            .transaction(f)
            .unwrap();
        assert_eq!(
            reopened.base[&Value::Unit].binding(&Value::UInt(7)),
            Some(&Value::UInt(7))
        );
        assert_eq!(
            reopened.base[&Value::Unit].binding(&Value::UInt(42)),
            Some(&Value::UInt(130))
        );
    }

    #[test]
    fn collection_keys_keep_their_order_across_reclamation_and_recovery() {
        let binding = |k| FuncBinding {
            input: Value::Record(HashMap::from([("key".into(), map_of(&[k]))])),
            output: Value::UInt(k),
        };
        let expected = Value::Function(vec![binding(1), binding(2)]);
        let mut engine = CommitEngine::new(HashMap::from([(
            Value::Unit,
            Value::Function(vec![binding(2), binding(1)]),
        )]));
        commit(&mut engine, HashMap::new());
        assert_eq!(
            engine.read_as_of(&at(1), &Value::Unit),
            Some(expected.clone())
        );
        engine.gc_released_prefix(&at(1));
        let mut delta = Changes::default();
        let frontier = delta.transaction(&mut engine);
        let mut rows = BTreeMap::new();
        apply(&mut rows, delta);
        let reopened = Restored::read(rows.into_iter().rev().collect(), 0)
            .unwrap()
            .transaction(frontier)
            .unwrap();
        assert_eq!(reopened.read_as_of(&at(1), &Value::Unit), Some(expected));
    }

    #[test]
    fn map_equality_and_hash_survive_reclaim_and_reversed_checkpoint_delivery() {
        use std::hash::{DefaultHasher, Hash, Hasher};
        let hash = |v: &Value| {
            let mut h = DefaultHasher::new();
            v.hash(&mut h);
            h.finish()
        };
        let mut engine = CommitEngine::new(HashMap::from([(Value::Unit, map_of(&[42, 7]))]));
        edit_map(&mut engine, 1, Some(1));
        let expected = map_of(&[1, 7, 42]);
        let mut rows = BTreeMap::new();
        for tick in [0, 1] {
            let check = |engine: &CommitEngine| {
                let v = engine.read_as_of(&at(1), &Value::Unit).unwrap();
                assert_eq!(v, expected);
                assert_eq!(hash(&v), hash(&expected));
                assert_eq!(HashMap::from([(expected.clone(), 1)]).get(&v), Some(&1));
            };
            check(&engine);
            engine.gc_released_prefix(&at(tick));
            check(&engine);
            let mut delta = Changes::default();
            let f = delta.transaction(&mut engine);
            apply(&mut rows, delta);
            engine = Restored::read(rows.clone().into_iter().rev().collect(), 0)
                .unwrap()
                .transaction(f)
                .unwrap();
            check(&engine);
        }
    }

    #[test]
    fn one_checkpoint_covers_repeated_edits_and_reinsertion_without_rewriting_siblings() {
        let mut engine = CommitEngine::new(HashMap::from([(Value::Unit, map_of(&[3, 1, 2]))]));
        let mut rows = BTreeMap::new();
        let mut initial = Changes::default();
        initial.transaction(&mut engine);
        apply(&mut rows, initial);
        let entry = |k| path(vec![Value::UInt(4), Value::Unit, Value::UInt(k)]);
        let untouched = rows[&entry(2)].clone();
        edit_map(&mut engine, 3, None);
        edit_map(&mut engine, 1, Some(12));
        engine.gc_released_prefix(&at(2));
        edit_map(&mut engine, 3, Some(3));
        edit_map(&mut engine, 1, Some(1));
        engine.gc_released_prefix(&at(4));
        let mut delta = Changes::default();
        let frontier = delta.transaction(&mut engine);
        assert_eq!(delta.maps.len(), 1);
        assert_eq!(delta.maps[0].entries.len(), 2, "one part per touched entry");
        assert!(
            delta.maps[0]
                .entries
                .iter()
                .all(|(k, _)| *k != Value::UInt(2)),
            "a deletion leaves untouched bindings intact"
        );
        edit_map(&mut engine, 2, None);
        engine.gc_released_prefix(&at(5));
        apply(&mut rows, delta);
        assert_eq!(rows[&entry(2)], untouched);
        let reopened = Restored::read(rows.clone().into_iter().rev().collect(), 0)
            .unwrap()
            .transaction(frontier)
            .unwrap();
        assert_eq!(
            reopened.base[&Value::Unit].materialize(),
            map_of(&[1, 2, 3])
        );
        engine.retire_validation(5);
        let mut deletion = Changes::default();
        let frontier = deletion.transaction(&mut engine);
        assert!(matches!(
            deletion.maps[0].entries.as_slice(),
            [(Value::UInt(2), None)]
        ));
        apply(&mut rows, deletion);
        assert!(!rows.contains_key(&entry(2)));
        let mut reopened = Restored::read(rows.clone().into_iter().collect(), 0)
            .unwrap()
            .transaction(frontier)
            .unwrap();
        assert_eq!(reopened.base[&Value::Unit].materialize(), map_of(&[1, 3]));
        edit_map(&mut reopened, 2, Some(2));
        reopened.gc_released_prefix(&at(6));
        let mut insertion = Changes::default();
        let frontier = insertion.transaction(&mut reopened);
        apply(&mut rows, insertion);
        let after = Restored::read(rows.into_iter().collect(), 0)
            .unwrap()
            .transaction(frontier)
            .unwrap();
        assert_eq!(after.base[&Value::Unit].materialize(), map_of(&[1, 2, 3]));
    }

    #[test]
    fn a_replacement_drops_omitted_entries_and_distinguishes_empty_from_uninitialized() {
        let mut engine = CommitEngine::new(HashMap::from([(Value::Unit, map_of(&[3, 1, 2]))]));
        let mut rows = BTreeMap::new();
        let mut initial = Changes::default();
        initial.transaction(&mut engine);
        apply(&mut rows, initial);
        for keys in [&[2, 1, 4][..], &[], &[9, 7]] {
            commit(&mut engine, HashMap::from([(Value::Unit, map_of(keys))]));
            engine.gc_released_prefix(&engine.watermark());
            let mut delta = Changes::default();
            let frontier = delta.transaction(&mut engine);
            apply(&mut rows, delta);
            assert_eq!(
                rows.len(),
                keys.len() + 1,
                "one header and one record per surviving entry"
            );
            engine = Restored::read(rows.clone().into_iter().rev().collect(), 0)
                .unwrap()
                .transaction(frontier)
                .unwrap();
            assert_eq!(
                engine.base[&Value::Unit].materialize(),
                ordered_map(map_of(keys))
            );
        }
    }

    #[test]
    fn a_map_rejects_missing_entries_and_duplicate_inputs() {
        let mut engine = CommitEngine::new(HashMap::from([(Value::Unit, map_of(&[1, 2]))]));
        let mut delta = Changes::default();
        let frontier = delta.transaction(&mut engine);
        let mut rows = BTreeMap::new();
        apply(&mut rows, delta);
        let item = rows
            .remove_entry(&path(vec![Value::UInt(4), Value::Unit, Value::UInt(2)]))
            .unwrap();
        assert!(
            Restored::read(vec![item.clone(), item], 0).is_err(),
            "recovery rejects duplicate map inputs"
        );
        assert!(
            Restored::read(rows.into_iter().collect(), 0)
                .unwrap()
                .transaction(frontier)
                .is_err(),
            "recovery requires every map binding"
        );
    }

    #[test]
    fn entry_removal_and_insertion_survive_reclaim_and_a_second_reopen() {
        let map = Value::Unit;
        let row = |n| FuncBinding {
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
                snapshot: engine.watermark(),
                writes: decision.edits,
            },
            None,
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
            let frontier = delta.transaction(&mut engine);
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
            engine.transactions().commits.is_empty()
                && engine.base[&map].materialize() == Value::Function(vec![row(2), row(3)]),
            "recovery keeps the folded base"
        );
        commit(
            &mut engine,
            HashMap::from([(Value::UInt(9), Value::UInt(10))]),
        );
        engine.gc_released_prefix(&at(2));
        let mut delta = Changes::default();
        delta.transaction(&mut engine);
        assert!(
            delta.bases.iter().all(|(key, _)| key != &map),
            "reclaiming another variable leaves the map base untouched"
        );
        assert!(
            delta
                .stores
                .iter()
                .all(|(_, p, _)| p.as_ref() != Some(&at(1))),
            "reclaiming another variable leaves the existing map history untouched"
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
            let decision = EntryDecision {
                edits: HashMap::from([(
                    map.clone(),
                    Change::bindings(vec![(input, Some(output))]),
                )]),
                ..Default::default()
            };
            let effect = Effect {
                snapshot: engine.watermark(),
                writes: decision.edits,
            };
            assert_eq!(
                engine.attempt_static(std::slice::from_ref(&map), effect, None),
                CommitOutcome::Committed { ts: at(tick) },
                "each edit commits at its own tick"
            );
            let value = Value::Function(
                (1..=tick.min(3))
                    .map(|first| FuncBinding {
                        input: Value::UInt(first % 3),
                        output: Value::UInt(first + 3 * ((tick - first) / 3)),
                    })
                    .collect(),
            );
            expected.push(ordered_map(value));
        }
        for through in [0, 2, 4, 5] {
            engine.gc_released_prefix(&at(through));
            let mut delta = Changes::default();
            let frontier = delta.transaction(&mut engine);
            apply(&mut rows, delta);
            engine = Restored::read(rows.clone().into_iter().collect(), 0)
                .unwrap()
                .transaction(frontier)
                .unwrap();
            for tick in through + 1..=6 {
                assert!(
                    matches!(&engine.records(&map)[&at(tick)], Change::Entries(edits) if edits.len() == 1),
                    "a retained tick stores just its changed binding"
                );
                assert_eq!(
                    engine.read_as_of(&at(tick), &map).as_ref(),
                    Some(&expected[tick as usize - 1]),
                    "the restored base and suffix reproduce every live version in canonical order"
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
        let frontier = first.transaction(&mut engine);
        apply(&mut rows, first);
        let mut restored = Restored::read(rows.clone().into_iter().collect(), 0)
            .unwrap()
            .transaction(frontier)
            .unwrap();
        assert!(
            !restored.base.contains_key(&key),
            "a commit on another cell leaves the missing seed unresolved"
        );
        restored.install_seed(key.clone(), Value::UInt(100));
        let mut second = Changes::default();
        let frontier = second.transaction(&mut restored);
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
        let before = first.induction(&[], &mut engine);
        assert_eq!(
            checkpoint::encode("induction frontier", &before),
            checkpoint::encode("decided and first retained", &(Some(at(8)), Some(at(2)))),
            "an induction frontier encodes only the last decision and first retained position"
        );
        engine.gc_released_prefix(&at(8));
        apply(&mut rows, first);
        let mut saved = Restored::read(rows.clone().into_iter().rev().collect(), 0).unwrap();
        let prior = saved.induction(&[], before).unwrap();
        assert_eq!(
            prior.induction().decided_positions,
            vec![at(2), at(8)],
            "a later release cannot change a detached domain"
        );
        let mut second = Changes::default();
        let after = second.induction(&[], &mut engine);
        apply(&mut rows, second);
        let mut saved = Restored::read(rows.into_iter().collect(), 0).unwrap();
        let mut reopened = saved.induction(&[], after).unwrap();
        assert!(
            reopened.induction().decided_positions.is_empty(),
            "a fully reclaimed domain stays empty"
        );
        assert_eq!(
            reopened.induction().decided,
            Some(at(8)),
            "an idle decision survives removal of the final live row"
        );
        assert!(
            matches!(
                reopened.induction().changes[&Value::Unit][&at(2)],
                Change::Replace(Value::UInt(3))
            ),
            "the latest carry source survives reclamation"
        );
        let mut next = Changes::default();
        next.induction(&[], &mut reopened);
        assert!(
            next.stores.is_empty(),
            "an unchanged restored engine rewrites no parts"
        );
    }

    #[test]
    fn mixed_position_domains_are_rejected_before_rendering() {
        let mut engine = CommitEngine::new(HashMap::new());
        let mut delta = Changes::default();
        let f = delta.transaction(&mut engine);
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
    fn first_whole_map_write_installs_a_reclaimed_base() {
        let mut engine = CommitEngine::new(HashMap::new());
        commit(&mut engine, HashMap::from([(Value::Unit, map_of(&[1, 2]))]));
        engine.gc_released_prefix(&at(1));
        let mut capture = Changes::default();
        let frontier = capture.transaction(&mut engine);
        let mut rows = BTreeMap::new();
        apply(&mut rows, capture);
        let engine = Restored::read(rows.into_iter().collect(), 0)
            .unwrap()
            .transaction(frontier)
            .unwrap();
        assert_eq!(
            engine.read_as_of(&at(1), &Value::Unit),
            Some(map_of(&[1, 2]))
        );
    }

    #[test]
    fn retained_ticks_include_the_seed_until_its_release() {
        for head in 0..=8u64 {
            for first in 0..=head + 1 {
                let mut e = CommitEngine::new(HashMap::new());
                let mut rows = BTreeMap::new();
                for tick in 1..=head {
                    let writes = if tick % 2 == 0 {
                        HashMap::new()
                    } else {
                        HashMap::from([(Value::UInt(1), Value::UInt(tick))])
                    };
                    commit(&mut e, writes);
                }
                let mut initial = Changes::default();
                initial.transaction(&mut e);
                apply(&mut rows, initial);
                if first > 0 {
                    e.gc_released_prefix(&at(first - 1));
                }
                for phase in 0..3 {
                    let last = head + phase;
                    let expected = (first..=last).map(at).collect::<Vec<_>>();
                    assert_eq!(
                        e.positions().collect::<Vec<_>>(),
                        expected,
                        "the queue holds exactly the unreleased ticks"
                    );
                    let mut delta = Changes::default();
                    let f = delta.transaction(&mut e);
                    apply(&mut rows, delta);
                    e = Restored::read(rows.clone().into_iter().rev().collect(), 0)
                        .unwrap()
                        .transaction(f)
                        .unwrap();
                    assert_eq!(
                        e.watermark(),
                        at(last),
                        "a fully reclaimed log retains its frontier"
                    );
                    assert_eq!(
                        e.positions().collect::<Vec<_>>(),
                        expected,
                        "the recovered domain contains empty commits and excludes released ticks"
                    );
                    commit(&mut e, HashMap::new());
                }
            }
        }
    }

    #[test]
    fn only_a_transaction_requires_consecutive_ticks() {
        let mut engine = CommitEngine::new(HashMap::new());
        commit(&mut engine, HashMap::new());
        commit(&mut engine, HashMap::new());
        let mut first = Changes::default();
        let f = first.transaction(&mut engine);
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
    fn a_shared_write_reclaims_each_cell_at_its_own_latest_tick() {
        let mut engine = CommitEngine::new(HashMap::new());
        commit(
            &mut engine,
            HashMap::from([
                (Value::UInt(0), Value::UInt(1)),
                (Value::UInt(1), Value::UInt(2)),
            ]),
        );
        let mut first = Changes::default();
        first.transaction(&mut engine);
        let mut rows = BTreeMap::new();
        apply(&mut rows, first);
        commit(
            &mut engine,
            HashMap::from([(Value::UInt(0), Value::UInt(3))]),
        );
        engine.gc_released_prefix(&at(2));
        let mut second = Changes::default();
        let f = second.transaction(&mut engine);
        apply(&mut rows, second);
        let reopened = Restored::read(rows.into_iter().collect(), 0)
            .unwrap()
            .transaction(f)
            .unwrap();
        assert!(reopened.transactions().commits.is_empty());
        for (key, tick, value) in [(0, 2, 3), (1, 1, 2)] {
            assert_eq!(
                reopened.base[&Value::UInt(key)].materialize(),
                Value::UInt(value)
            );
            assert_eq!(reopened.latest_write(&Value::UInt(key)), Some(&at(tick)));
        }
    }

    #[test]
    fn only_a_changed_row_writes_a_frontier_across_restarts() {
        let mut tree = EngineTree::new(Engines::Rows(Vec::new()));
        let mut parts = BTreeMap::new();
        let mut reopen = |root, changes| {
            apply(&mut parts, changes);
            let mut saved = Restored::read(parts.clone().into_iter().rev().collect(), 0).unwrap();
            saved.tree(root, 1).unwrap()
        };
        for key in [256, 1, 128] {
            tree.open(&[Value::UInt(key)], &mut CommitEngine::unopened);
        }
        assert!(
            tree.pending.is_none(),
            "a tree that never checkpoints tracks no changes"
        );
        let (root, first) = tree.capture();
        assert_eq!(first.nodes.len(), 3, "the first capture includes every row");
        let mut tree = reopen(root, first);
        let active = [Value::UInt(128)];
        for i in [3, 5] {
            tree.entry(&active).unwrap().step(at(i), None);
        }
        let (root, delta) = tree.capture();
        assert_eq!(delta.nodes.len(), 1, "two carries update one frontier");
        assert!(
            delta.nodes.contains_key(active.as_slice()),
            "the active engine owns the update"
        );
        let mut tree = reopen(root, delta);
        assert_eq!(
            tree.root().rows()[0].0,
            Value::UInt(1),
            "recovery orders rows by value"
        );
        assert_eq!(
            tree.root().rows()[2].0,
            Value::UInt(256),
            "the last row has the greatest position"
        );
        assert_eq!(
            tree.root().get(&active).unwrap().decided_watermark(),
            Some(at(5)),
            "the last carry advances the frontier"
        );
        assert_eq!(
            tree.entry(&active).unwrap().decided_watermark(),
            Some(at(5)),
            "a replay can inspect an entry without changing it"
        );
        tree.open(&active, &mut || {
            panic!("a second open keeps the existing seed")
        });
        tree.reclaim(&TileGuard::Function(FunctionGuard::Domain(
            Predicate::False,
        )));
        let (_, idle) = tree.capture();
        assert!(
            idle.nodes.is_empty() && idle.stores.is_empty() && idle.seeds.is_empty(),
            "a recovered tree stays clean until it changes"
        );
        let positions = Predicate::qualified(
            Predicate::exactly(&active),
            Predicate::point(Value::UInt(3)),
        );
        tree.reclaim(
            &CurryLevel::new(1).wrap_guard(TileGuard::Function(FunctionGuard::Domain(positions))),
        );
        let (root, delta) = tree.capture();
        assert_eq!(
            delta.nodes.len(),
            1,
            "reclaiming a position updates its engine's first live position"
        );
        let tree = reopen(root, delta);
        assert_eq!(
            tree.root()
                .get(&active)
                .unwrap()
                .induction()
                .decided_positions,
            vec![at(5)],
            "only the released position leaves the restored engine"
        );
    }

    #[test]
    fn a_flat_engine_keeps_its_frontier_in_the_header() {
        let mut tree = EngineTree::new(Engines::Store(None));
        tree.open(&[], &mut CommitEngine::unopened);
        let _ = tree.capture();
        tree.entry(&[]).unwrap().step(at(7), None);
        let (root, delta) = tree.capture();
        assert!(
            tree.pending.is_none() && delta.nodes.is_empty(),
            "a flat engine never tracks row paths"
        );
        let Shape::Store(Some(frontier)) = root else {
            panic!("a seeded flat engine has a frontier")
        };
        assert_eq!(
            frontier.decided,
            Some(at(7)),
            "the header advances on a carry"
        );
        assert_eq!(delta.stores.len(), 1, "the carry has a position record");
    }

    #[test]
    fn a_late_branch_survives_removal_of_its_last_child() {
        let mut tree = EngineTree::new(Engines::Rows(vec![]));
        let mut parts = BTreeMap::new();
        let (_, first) = tree.capture();
        apply(&mut parts, first);
        let path = [Value::UInt(2), Value::UInt(7)];
        tree.open(&path, &mut CommitEngine::unopened);
        let (_, insert) = tree.capture();
        assert_eq!(
            insert.nodes.len(),
            2,
            "opening a branch persists both levels"
        );
        apply(&mut parts, insert);
        tree.reclaim(
            &CurryLevel::new(1).wrap_guard(TileGuard::Function(FunctionGuard::Domain(
                Predicate::exactly(&path),
            ))),
        );
        let (root, removal) = tree.capture();
        apply(&mut parts, removal);
        assert_eq!(parts.len(), 1, "only the empty parent record remains");
        let mut restored = Restored::read(parts.into_iter().collect(), 0).unwrap();
        let result = restored.shape(&mut vec![], root, 2).unwrap();
        restored.check().unwrap();
        assert!(
            matches!(result.rows(), [(Value::UInt(2), Engines::Rows(children))] if children.is_empty()),
            "an empty parent remains present after recovery"
        );
    }

    #[test]
    fn recovery_checks_the_children_of_each_induction_row() {
        let row = (
            path(vec![Value::UInt(6), Value::UInt(7)]),
            checkpoint::encode("row", &Shape::Rows(0)),
        );
        let mut missing = Restored::read(vec![], 0).unwrap();
        assert!(
            missing.shape(&mut vec![], Shape::Rows(1), 2).is_err(),
            "a parent requires every child"
        );
        let mut duplicate = Restored::read(vec![row.clone(), row.clone()], 0).unwrap();
        assert!(
            duplicate.shape(&mut vec![], Shape::Rows(2), 2).is_err(),
            "two children cannot occupy one key"
        );
        let mut shallow = Restored::read(vec![row], 0).unwrap();
        assert!(
            shallow.shape(&mut vec![], Shape::Rows(1), 1).is_err(),
            "the last level holds stores"
        );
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
        let mut tree = EngineTree::new(tree);
        let mut rows = BTreeMap::new();
        let (_, first) = tree.capture();
        apply(&mut rows, first);
        tree.reclaim(&TileGuard::Function(FunctionGuard::Domain(
            Predicate::point(Value::UInt(1)),
        )));
        let (shape, second) = tree.capture();
        apply(&mut rows, second);
        let mut saved = Restored::read(rows.into_iter().collect(), 0).unwrap();
        let result = saved.shape(&mut vec![], shape, 2).unwrap();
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
        first.induction(&row, &mut engine);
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
    #[test]
    fn recovery_rejects_duplicate_bindings_in_a_live_replacement() {
        let mut r = Restored::read(vec![], 0).unwrap();
        let duplicates = Writes::from([(Value::Unit, Change::Replace(map_of(&[2, 2])))]);
        r.rows.insert(
            vec![],
            Row {
                seed: None,
                positions: vec![(at(1), duplicates)],
            },
        );
        assert!(
            r.transaction(TransactionFrontier {
                evidence: Default::default(),
                first: Some(at(1)),
                decided: Some(at(1))
            })
            .is_err(),
            "a map replacement has one value per input"
        );
    }
    #[test]
    fn direct_transaction_restore_checks_the_tick_interval_before_installation() {
        for ticks in [
            vec![1, 3],
            vec![1, 2, 2, 3],
            vec![2, 3],
            vec![1, 2],
            vec![0, 1, 2, 3],
        ] {
            let mut r = Restored::read(vec![], 0).unwrap();
            let positions = ticks.into_iter().map(|t| (at(t), Writes::new())).collect();
            r.rows.insert(
                vec![],
                Row {
                    positions,
                    seed: None,
                },
            );
            assert!(
                r.transaction(TransactionFrontier {
                    evidence: Default::default(),
                    first: Some(at(1)),
                    decided: Some(at(3))
                },)
                    .is_err(),
                "the recovered tick interval has no gaps, duplicates or outside ticks"
            );
        }
    }
}
