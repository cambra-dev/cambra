//! The commit operator: a transaction engine as a tile operator.
//!
//! Implements the transactional time-domain machinery from
//! `src/ccl/design/mutability.md` ("The runtime engines"): concurrent
//! writers propose transactions against a shared variable, and this operator
//! serializes them onto one commit-time clock, validating read sets
//! and emitting the store with a watermark.
//!
//! # Structure
//!
//! The design splits into two layers:
//! - [`CommitEngine`] — the pure serialization logic (allocate a tick, validate,
//!   commit-or-abort, advance the watermark), with no tiles; directly testable.
//! - [`CommitOperator`] / `CommitProducer` — the tile adapter: it subscribes to a *writer input* (a
//!   stream of proposals), which the dispatcher queues as morsels. Each morsel it consumes
//!   steps the engine (`consume_impl`), and `get` answers the published store tile without
//!   advancing a writer. The writer input is wired through a `writer_input_setter` so that, in a
//!   cyclic graph, the driver can sample the store through its cyclic fan-out.
//!   The writer reports the timestamp the driver observed as its proposal's snapshot.
//!
//! Both the **engine** and the **operator** are multi-key. The store is
//! `Position ⇀ {key: value}`, held in commit order for transactions. The in-engine
//! read is `read_as_of(t, key)` (the key's latest change at or below `t`), and the
//! whole-store render is
//! [`CommitEngine::render_full_store_tile`]. Disjoint write sets never conflict;
//! decided-absence is where a tick that wrote other keys is absent for this key,
//! though decided — its value holding from the latest earlier change.
//!
//! The operator's output is the full store as a [`Tile::Store`]: one **changelog per
//! key**, holding the ticks that wrote it against the values written. The writers *fold*
//! a changelog ([`store_current`] / [`store_value_at`]) when they read the store back
//! through the cycle — the step function, never mistaken for a directly-indexed
//! `DataFunction`. A tick's write set spanning several keys is one tick in each of their
//! changelogs, so heterogeneity across ticks needs no encoding of its own.
//!
//! Each writer has a fixed read footprint. Its proposal carries the snapshot tick,
//! a single map of changes and the source position. Entry plans add observed bindings.
//! The store validates each whole key by tick and each selected entry by value.
//!
//! Writers compute proposals concurrently. A store validates them serially against its clock.

#[cfg(test)]
use crate::interpreter::tile_operators::test_helpers::ConsumeInPipeline as _;
use crate::interpreter::types::StoreRow;
use bit_set::BitSet;
pub(crate) mod ahead;
mod change;
mod commit_log;
pub(crate) mod map_pages;
use map_pages::{MapRoot, MapSeed};
mod replies;
mod store_parts;
use crate::interpreter::types::Change;
use commit_log::CommitLog;
pub(crate) use replies::{TransactionReplies, WriterProgress};
use smol_str::SmolStr;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ops::Bound::{Excluded, Unbounded};

use crate::ccl::{F_ENTRY_ACCESSES, F_ENTRY_READS, F_ENTRY_WRITES, F_WRITES, Label};
use crate::interpreter::{
    BaseType, ColumnValue, Consumer, CurryLevel, Extent, FunctionGuard, Path, Position, Predicate,
    Projection, Restates, SharedConsumer, SubscribeContext, Tile, TileGuard, Tiling, Value,
    forwarding_consumer_keeping_keys, shared_consumer,
    tile_operators::{
        Breaker, BreakingProducer, Checkpointed, Cycle, OperatorSlot, ProducerBase, TileOperator,
        TileProducer, guard_minus, materialize_collections, materialized_row,
        subscribe_forwarding_keeping_keys, try_unpoison,
    },
    tuple_field, uint_of_row,
};

use crate::interpreter::operator_conversion::{store_key, store_key_name};
use crate::interpreter::operator_graph::{EdgeRole, InputEdgeSpec, value, value_keyed, value_late};
use crate::interpreter::tile_operators::{InputId, checkpoint};
use crate::interpreter::tile_operators::{
    OperatorBase, ProducerStateInfo, column_of_rows, impl_operator_base, impl_producer_base,
    stored_value_tile, with_values_at,
};
use crate::interpreter::tiling::{domain_prefix_over, row_watermark, store_frontier_rows};
#[cfg(any(test, debug_assertions))]
use crate::interpreter::types::map_entry;

/// The domains of `tiling`'s levels, outermost first, down to and including a store's
/// positions: what a path through an induction store or its source runs through.
fn path_levels(tiling: &Tiling) -> Vec<Extent> {
    let mut levels = Vec::new();
    let mut at = tiling;
    loop {
        match at {
            Tiling::DataFunction { domain, codomain } => {
                levels.push(domain.clone());
                at = codomain;
            }
            Tiling::Store { domain, .. } => {
                levels.push(domain.clone());
                return levels;
            }
            _ => return levels,
        }
    }
}

struct Effect {
    snapshot: Position,
    writes: HashMap<Value, Change>,
}

impl Effect {
    fn replacements(snapshot: Position, writes: HashMap<Value, Value>) -> Self {
        Self {
            snapshot,
            writes: writes
                .into_iter()
                .map(|(key, value)| (key, Change::Replace(value)))
                .collect(),
        }
    }
}

/// A transaction proposal, evaluated against a snapshot.
///
/// A writer produces one of these by reading some keys at a decided snapshot and
/// deciding what to write. `reads`/`writes` are the read set and write set. Every
/// transaction proposes, a deny and a grant that writes nothing included, so `writes` may
/// be empty: such a tick is a decided position no key's changelog holds
/// (`src/ccl/design/mutability.md`, "Every transaction takes a tick").
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proposal {
    /// The committed prefix the writer read — a decided timestamp.
    pub snapshot: Position,
    /// Keys observed at `snapshot`, with the values seen (the read set).
    pub reads: HashMap<Value, Value>,
    /// Keys to update, with their new values (the write set).
    pub writes: HashMap<Value, Value>,
}

#[derive(Default)]
struct EntryAccesses {
    reads: HashMap<Value, Vec<Value>>,
    writes: HashMap<Value, Vec<Value>>,
}

impl EntryAccesses {
    /// The body pairs each possible key with its binding at the original tick.
    /// A missing binding is an observation too. The same key can occur on both paths.
    fn from_value(value: Value) -> (Self, EntryBindings) {
        use crate::ccl::{FieldKey, V_NONE, V_SOME};
        let Value::Record(mut fields) = value else {
            unreachable!("entry accesses form a record");
        };
        let mut originals = EntryBindings::new();
        let mut take = |label: Label| {
            let Some(region) = fields.remove(&label.runtime_key()) else {
                return HashMap::new();
            };
            let Value::Record(maps) = region else {
                unreachable!("entry regions name each planned map")
            };
            maps.into_iter()
                .map(|(label, entries)| {
                    let key = store_key(&Label::from_runtime_key(&label));
                    let bindings = originals.entry(key.clone()).or_default();
                    let mut fields = match entries {
                        Value::Unit => return (key, Vec::new()),
                        Value::Record(fields) => fields,
                        _ => unreachable!("planned entries form a tuple"),
                    };
                    let mut keys = Vec::with_capacity(fields.len());
                    for i in 0..fields.len() {
                        let Some(Value::Record(mut pair)) = fields.remove(&tuple_field(i)) else {
                            unreachable!("each planned key carries a checked lookup")
                        };
                        let input = pair
                            .remove(&tuple_field(0))
                            .expect("an observation includes its key");
                        let Some(Value::Union {
                            tag: FieldKey::Name(tag),
                            inner,
                        }) = pair.remove(&tuple_field(1))
                        else {
                            unreachable!("a checked lookup reports presence or absence")
                        };
                        let observed = match tag {
                            t if t == V_SOME => Some(*inner),
                            t if t == V_NONE => None,
                            _ => unreachable!("a checked lookup reports presence or absence"),
                        };
                        if let Some((_, prior)) = bindings.iter().find(|(k, _)| k == &input) {
                            debug_assert_eq!(
                                prior, &observed,
                                "a snapshot has one binding per map key"
                            );
                        } else {
                            bindings.push((input.clone(), observed));
                        }
                        keys.push(input);
                    }
                    (key, keys)
                })
                .collect()
        };
        (
            Self {
                reads: take(F_ENTRY_READS),
                writes: take(F_ENTRY_WRITES),
            },
            originals,
        )
    }

    /// Candidate writes include entries carried by a branch that did not fire.
    /// Their observed values participate in validation even when they produce no edit.
    fn project(
        &self,
        writes: &mut HashMap<Value, Value>,
        mut decision: EntryDecision,
        lookup: impl Fn(&Value, &Value) -> Option<Value>,
    ) -> EntryDecision {
        for (key, keys) in &self.writes {
            if let Some(candidate) = writes.remove(key) {
                let Value::Function(entries) = candidate else {
                    unreachable!("planned entries belong to maps")
                };
                let mut edits = Vec::new();
                for entry in keys {
                    if !entries.iter().any(|binding| binding.input == *entry)
                        && lookup(key, entry).is_some()
                    {
                        edits.push((entry.clone(), None));
                    }
                }
                for binding in entries {
                    if keys.contains(&binding.input)
                        && lookup(key, &binding.input).as_ref() != Some(&binding.output)
                    {
                        edits.push((binding.input, Some(binding.output)));
                    }
                }
                decision.edits.insert(key.clone(), Change::bindings(edits));
            }
        }
        for (key, reads) in &self.reads {
            let mut observed = Vec::new();
            // A fired map validates all candidates, including unfired branches.
            let candidates = self
                .writes
                .get(key)
                .filter(|_| decision.edits.contains_key(key));
            for entry in reads.iter().chain(candidates.into_iter().flatten()) {
                if !observed.iter().any(|(k, _)| k == entry) {
                    observed.push((entry.clone(), lookup(key, entry)));
                }
            }
            decision.observed.insert(key.clone(), observed);
        }

        decision
    }

    #[cfg(test)]
    fn project_values(
        &self,
        writes: &mut HashMap<Value, Value>,
        snapshot: impl Fn(&Value) -> Value,
    ) -> EntryDecision {
        self.project(writes, EntryDecision::default(), |key, entry| {
            map_entry(&snapshot(key), entry).cloned()
        })
    }
}

type EntryBindings = HashMap<Value, Vec<(Value, Option<Value>)>>;

/// Each observed key maps to the value at the snapshot or to absence.
/// A missing map in `observed` leaves the whole-key check in force.
#[derive(Default)]
struct EntryDecision {
    observed: EntryBindings,
    edits: HashMap<Value, Change>,
}

impl EntryDecision {
    fn observations(&self, slots: &HashMap<Value, Extent>) -> Value {
        Value::Record(
            self.observed
                .iter()
                .map(|(key, bindings)| {
                    (
                        store_key_name(key).unwrap(),
                        Change::bindings(bindings.clone()).to_tile(&slots[key]),
                    )
                })
                .collect(),
        )
    }

    fn decode(value: Value) -> EntryBindings {
        let Value::Record(maps) = value else {
            unreachable!("each observed map has one decision field")
        };
        maps.into_iter()
            .map(|(name, value)| {
                let Change::Entries(entries) = Change::from_tile(value) else {
                    unreachable!("observations name map entries")
                };
                let bindings = entries
                    .into_iter()
                    .map(|(input, edit)| {
                        (
                            input,
                            match edit {
                                Change::Replace(value) => Some(value),
                                Change::Remove => None,
                                _ => {
                                    unreachable!("observations hold the original value or absence")
                                }
                            },
                        )
                    })
                    .collect();
                (store_key(&Label::from_runtime_key(&name)), bindings)
            })
            .collect()
    }
}

/// The outcome of a commit attempt under **allocate-on-validate**: a valid
/// proposal consumes the next tick and writes; a stale one consumes nothing and
/// the writer retries by re-reading and re-proposing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CommitOutcome {
    Committed { ts: Position },
    Stale,
}

/// Allocated only for engines participating in incremental checkpoints.
#[derive(Default)]
struct DirtyStore {
    positions: std::collections::HashSet<Position>,
}

/// A transaction map owns one binding per input. The ordered vector exists only
/// when a reader asks for a complete value. Induction keeps its original seed.
enum CellValue {
    Whole(Value),
    Map(MapRoot),
}

impl CellValue {
    fn transaction(value: Value) -> Self {
        match value {
            Value::Function(rows) => {
                let map = MapRoot::from(rows);
                Self::Map(map)
            }
            value => Self::Whole(value),
        }
    }

    #[cfg(test)]
    fn binding(&self, key: &Value) -> Option<&Value> {
        match self {
            Self::Map(map) => map.get(key),
            Self::Whole(_) => None,
        }
    }

    fn value(&self) -> Value {
        match self {
            Self::Whole(value) => value.clone(),
            Self::Map(map) => Value::Function(map.bindings()),
        }
    }

    fn materialize(&self) -> Value {
        match self {
            Self::Whole(v) => v.clone(),
            Self::Map(_) => ordered_map(self.value()),
        }
    }
}

/// A stored collection can itself be a key. Its binding sequence determines its
/// identity. Records within the same domain compare in field order.
fn binding_order(a: &Value, b: &Value) -> std::cmp::Ordering {
    use crate::interpreter::types::ValueOrder;
    use std::cmp::Ordering;
    fn payload(order: &ValueOrder, a: &Value, b: &Value) -> Ordering {
        match (order, a, b) {
            (ValueOrder::Fields(fields), Value::Record(x), Value::Record(y)) => fields
                .iter()
                .map(|(k, o)| payload(o, &x[k], &y[k]))
                .find(|o| *o != Ordering::Equal)
                .unwrap_or(Ordering::Equal),
            _ => binding_order(a, b),
        }
    }
    match (a, b) {
        (Value::Function(x), Value::Function(y)) => x
            .iter()
            .zip(y)
            .map(|(a, b)| {
                binding_order(&a.input, &b.input).then_with(|| binding_order(&a.output, &b.output))
            })
            .find(|o| *o != Ordering::Equal)
            .unwrap_or_else(|| x.len().cmp(&y.len())),
        (Value::Record(x), Value::Record(y)) => crate::interpreter::fields_in_order(x.keys())
            .into_iter()
            .map(|k| binding_order(&x[k], &y[k]))
            .find(|o| *o != Ordering::Equal)
            .unwrap_or(Ordering::Equal),
        (
            Value::Union { tag, inner: x },
            Value::Union {
                tag: other,
                inner: y,
            },
        ) => tag.cmp(other).then_with(|| match tag {
            crate::ccl::FieldKey::Name(label) if let Some(order) = label.payload_order() => {
                payload(order, x, y)
            }
            _ => binding_order(x, y),
        }),
        _ => a
            .partial_cmp(b)
            .expect("stored map keys belong to one materialized domain"),
    }
}

/// Binding vectors compare and hash in sequence. Both live and reclaimed
/// versions use a deterministic order, including when keys lack a CHL order.
fn ordered_map(mut value: Value) -> Value {
    if let Value::Function(rows) = &mut value {
        if rows.iter().all(|b| matches!(b.input, Value::UInt(_))) {
            rows.sort_unstable_by_key(|b| match b.input {
                Value::UInt(k) => k,
                _ => unreachable!(),
            });
        } else {
            rows.sort_by(|a, b| binding_order(&a.input, &b.input));
        }
    }
    value
}
/// Only transaction stores maintain a moving base. Induction rows pay no allocation
/// for the last write ticks or the set of cells changed since capture.
#[derive(Default)]
struct BaseWrites {
    edits: HashMap<Value, std::collections::HashSet<Value>>,
    dirty: std::collections::HashSet<Value>,
}

/// The pure serialization engine: no tiles, directly unit-testable.
///
/// **Allocate-on-validate**: a tick is consumed only by a valid proposal, whatever it
/// writes, so the timestamp domain is dense and a stale proposal leaves no trace. Validates
/// the read set with backward validation against each key's changelog.
pub struct CommitEngine {
    // Track mutations only after the first durable capture.
    dirty: Option<Box<DirtyStore>>,
    /// Each fold starts from this value. An induction row keeps its initializer.
    /// A transaction cell advances through the ticks all readers have released.
    base: HashMap<Value, CellValue>,
    history: History,
}

enum History {
    Transaction(Box<CommitLog>),
    Induction(InductionHistory),
}

#[derive(Default)]
struct InductionHistory {
    changes: HashMap<Value, BTreeMap<Position, Change>>,
    /// The decided frontier: every position `≤ decided` is decided. `None` before
    /// anything is decided.
    ///
    /// Bounds [`decided_positions`](Self::decided_positions) without being one of them: a
    /// store resuming its predecessor's run is decided through positions it never ran, and
    /// a reclaim trims the domain while the frontier stays.
    decided: Option<Position>,
    /// The positions this engine has decided, ascending — the store's **domain**, the
    /// set `changes` is sparse against. A position it holds that `changes` omits is
    /// a **carry**: decided, holding the latest earlier value, and recorded nowhere
    /// else. The frontier bounds this set but cannot enumerate it, and a domain whose
    /// positions are not a dense integer range cannot be enumerated from its type at
    /// all, so the engine records what it was driven at rather than leaving a reader
    /// to reconstruct it.
    ///
    /// Reclaimed with the changelog by [`gc_released_prefix`](CommitEngine::gc_released_prefix).
    /// The watermark is `decided`, which a reclaim leaves alone, so trimming this loses no
    /// bound.
    decided_positions: Vec<Position>,
}

impl CommitEngine {
    /// The values this engine holds: each key's base, every change it keeps, and the
    /// positions it decided.
    pub fn held_values(&self) -> usize {
        self.base.len()
            + match &self.history {
                History::Transaction(log) => {
                    log.commits.len() + log.commits.iter().map(Vec::len).sum::<usize>()
                }
                History::Induction(h) => {
                    h.decided_positions.len() + h.changes.values().map(BTreeMap::len).sum::<usize>()
                }
            }
    }

    fn changed_keys(&self) -> impl Iterator<Item = &Value> {
        let (dense, sparse) = match &self.history {
            History::Transaction(log) => (Some(log.changed_keys()), None),
            History::Induction(h) => (None, Some(h.changes.keys())),
        };
        dense
            .into_iter()
            .flatten()
            .chain(sparse.into_iter().flatten())
    }
    pub(crate) fn retire_validation(&mut self, floor: u64) {
        if let History::Transaction(log) = &mut self.history {
            log.retire(floor)
        }
    }
    fn transactions(&self) -> &CommitLog {
        let History::Transaction(log) = &self.history else {
            panic!("only transactions use the commit clock")
        };
        log
    }
    fn induction(&self) -> &InductionHistory {
        let History::Induction(h) = &self.history else {
            panic!("only induction stores have sparse positions")
        };
        h
    }
    fn positions(&self) -> impl DoubleEndedIterator<Item = Position> + '_ {
        let (dense, sparse) = match &self.history {
            History::Transaction(log) => (Some(log.positions()), None),
            History::Induction(h) => (None, Some(h.decided_positions.iter().cloned())),
        };
        dense
            .into_iter()
            .flatten()
            .chain(sparse.into_iter().flatten())
    }
    #[cfg(test)]
    fn records<'a>(&'a self, key: &'a Value) -> BTreeMap<Position, &'a Change> {
        self.transactions()
            .through(key, u64::MAX)
            .map(|(t, c)| (Position::new(Value::UInt(t)), c))
            .collect()
    }
    fn install_seed(&mut self, key: Value, value: Value) {
        let cell = CellValue::transaction(value);
        if self.dirty.is_some() {
            let History::Transaction(log) = &mut self.history else {
                unreachable!("only transaction stores install seeds")
            };
            let writes = &mut log.base_writes;
            writes.dirty.insert(key.clone());
            if let CellValue::Map(map) = &cell {
                writes
                    .edits
                    .insert(key.clone(), map.keys().cloned().collect());
            }
        }
        let prior = self.base.insert(key, cell);
        assert!(
            prior.is_none(),
            "each transaction cell installs its seed once"
        );
    }

    /// Create a **transactional** engine holding `init` before any commit.
    ///
    /// The commit clock's least tick is `0` — the state after no transaction — and
    /// it is decided from the start, so a writer reads the seed at a snapshot of `0`
    /// and the first commit allocates tick `1`.
    pub fn new(init: HashMap<Value, Value>) -> Self {
        Self {
            dirty: None,
            base: init
                .into_iter()
                .map(|(k, v)| (k, CellValue::transaction(v)))
                .collect(),
            history: History::Transaction(Box::new(CommitLog::new())),
        }
    }

    /// Create an **induction** engine holding `init` before any position, decided
    /// through `resumed_after` — the last position a predecessor store reached, or
    /// `None` for one starting from the beginning.
    ///
    /// A store replacing one in a running program starts where its predecessor had
    /// reached, so everything up to `resumed_after` is already decided. This store has
    /// no record of what those positions held, so they are not its domain: a read of the
    /// store as it stands folds to the seed, which is the value the predecessor handed
    /// over.
    pub fn seeded_at(resumed_after: Option<Position>, init: HashMap<Value, Value>) -> Self {
        Self {
            history: History::Induction(InductionHistory {
                decided: resumed_after,
                ..Default::default()
            }),
            base: init
                .into_iter()
                .map(|(k, v)| (k, CellValue::Whole(v)))
                .collect(),
            // The predecessor's positions are decided but this store holds no record of
            // them, so they are not its domain: a reader is offered what this store ran,
            // and the positions it inherited are ones its consumers have already taken.
            dirty: None,
        }
    }

    /// An engine holding nothing: no value before any position, no change, undecided.
    ///
    /// What a store that is waiting for its seed renders as, and the state the `step`/carry
    /// unit tests exercise directly. A store that has a seed opens at it through
    /// [`seeded_at`](Self::seeded_at) instead.
    pub fn unopened() -> Self {
        Self {
            dirty: None,
            base: HashMap::new(),
            history: History::Induction(InductionHistory::default()),
        }
    }

    /// The watermark frontier: all ticks `≤ watermark()` are decided. `None`
    /// before anything is decided (an induction engine before its first
    /// [`step`](Self::step); a transactional engine is decided at tick `0` from
    /// the start).
    pub fn decided_watermark(&self) -> Option<Position> {
        match &self.history {
            History::Transaction(log) => Some(log.watermark()),
            History::Induction(h) => h.decided.clone(),
        }
    }
    fn watermark(&self) -> Position {
        self.transactions().watermark()
    }

    /// Position-driven induction step (the sequential, no-conflict dual of
    /// [`attempt`](Self::attempt)): advance the decided frontier to `position`
    /// **unconditionally** — every iteration position is decided — and record a
    /// write there iff `writes` is `Some`. A `None` is a **carry**: no change, the
    /// accumulator holds from the latest earlier write or from the seed. The
    /// changelog is therefore sparse in position space while the frontier tracks the
    /// whole extent — so a store with a trailing run of carries still reports the
    /// right decided region. There is no conflict/retry: a single writer visits each
    /// position once in order.
    pub fn step(&mut self, position: Position, writes: Option<HashMap<Value, Value>>) {
        let History::Induction(h) = &mut self.history else {
            panic!("only induction stores step at explicit positions")
        };
        debug_assert!(
            h.decided.as_ref().is_none_or(|w| position > *w),
            "induction positions advance strictly monotonically (got {position}, watermark {:?})",
            h.decided
        );
        h.decided = Some(position.clone());
        h.decided_positions.push(position.clone());
        if let Some(dirty) = &mut self.dirty {
            dirty.positions.insert(position.clone());
        }
        if let Some(w) = writes {
            debug_assert!(
                !w.is_empty(),
                "an induction write writes at least one key; a position that writes nothing \
                 is a carry, `None`"
            );
            self.write_at(
                &position,
                w.into_iter()
                    .map(|(key, value)| (key, Change::Replace(value))),
            );
        }
        self.debug_check();
    }

    /// Land `writes` at `position`, one entry in each key's changelog.
    fn write_at(&mut self, position: &Position, writes: impl IntoIterator<Item = (Value, Change)>) {
        match &mut self.history {
            History::Induction(h) => {
                for (key, value) in writes {
                    h.changes
                        .entry(key)
                        .or_default()
                        .insert(position.clone(), value);
                }
            }
            History::Transaction(log) => {
                let mut it = writes.into_iter();
                let mut row = Vec::new();
                if let Some(first) = it.next() {
                    row.reserve_exact(1 + it.size_hint().0);
                    row.push(first);
                    row.extend(it);
                }
                log.append(position, row, &self.base);
            }
        }
    }

    /// The position `key` was last written at, or `None` where it stands at its seed.
    fn latest_write(&self, key: &Value) -> Option<&Position> {
        let log = self.transactions();
        log.latest_write(key)
    }

    /// The invariants no type holds: the domain ascends, it lies within the frontier, and
    /// no change lands above the frontier.
    fn debug_check(&self) {
        let History::Induction(h) = &self.history else {
            return;
        };
        debug_assert!(
            h.decided_positions.windows(2).all(|w| w[0] < w[1]),
            "a store's decided positions ascend: {:?}",
            h.decided_positions
        );
        debug_assert!(
            h.decided_positions
                .last()
                .is_none_or(|last| h.decided.as_ref().is_some_and(|w| last <= w)),
            "a store's decided positions lie within its frontier {:?}: {:?}",
            h.decided,
            h.decided_positions
        );
        debug_assert!(
            h.changes.values().all(|log| log
                .last_key_value()
                .is_none_or(|(p, _)| h.decided.as_ref().is_some_and(|w| p <= w))),
            "no change lands above a store's frontier {:?}",
            h.decided
        );
        // A change is made at a position the store decided. A reclaim drops positions from
        // the domain but keeps, per key, the latest change at or before the earliest live
        // one, since a live position folds to it: that one carry source may lie below
        // the domain, and nothing else outside it.
        #[cfg(debug_assertions)]
        {
            let stray: Vec<(&Value, Vec<&Position>)> = h
                .changes
                .iter()
                .map(|(key, log)| {
                    let outside: Vec<&Position> = log
                        .keys()
                        .filter(|p| h.decided_positions.binary_search(p).is_err())
                        .collect();
                    (key, outside)
                })
                .filter(|(_, outside)| {
                    outside.len() > 1
                        || outside
                            .iter()
                            .any(|p| h.decided_positions.first().is_some_and(|first| *p > first))
                })
                .collect();
            debug_assert!(
                stray.is_empty(),
                "a store's changes lie at its decided positions, bar one carry source per key \
                 below them: {stray:?} outside {:?}",
                h.decided_positions
            );
        }
    }

    /// Validate and (if valid) commit one proposal. Allocate-on-validate: a valid
    /// proposal consumes the next tick and applies its write set; a stale one
    /// consumes no tick and returns [`CommitOutcome::Stale`], leaving the writer
    /// to retry.
    pub fn attempt(&mut self, p: Proposal) -> CommitOutcome {
        let keys = p.reads.keys().cloned().collect::<Vec<_>>();
        self.attempt_static(&keys, Effect::replacements(p.snapshot, p.writes), None)
    }

    #[cfg(test)]
    fn attempt_with_entry_accesses(
        &mut self,
        mut p: Proposal,
        plan: &EntryAccesses,
    ) -> CommitOutcome {
        let mut keys = p.reads.keys().cloned().collect::<Vec<_>>();
        for k in plan.reads.keys() {
            if !keys.contains(k) {
                keys.push(k.clone());
            }
        }
        let entries = plan.project_values(&mut p.writes, |key| {
            p.reads
                .get(key)
                .cloned()
                .unwrap_or_else(|| Value::Function(vec![]))
        });
        let mut effect = Effect::replacements(p.snapshot, p.writes);
        effect.writes.extend(entries.edits);
        self.attempt_static(&keys, effect, Some(entries.observed))
    }

    /// The latest write survives collection. A whole read conflicts with every later
    /// write. An entry read conflicts when a binding has changed, including its presence.
    fn attempt_static(
        &mut self,
        keys: &[Value],
        p: Effect,
        entries: Option<EntryBindings>,
    ) -> CommitOutcome {
        debug_assert!(
            p.snapshot <= self.watermark(),
            "a writer reads an available snapshot"
        );
        debug_assert!(
            entries
                .as_ref()
                .is_none_or(|observed| observed.keys().all(|key| keys.contains(key))),
            "each observation belongs to the read footprint"
        );
        for key in keys {
            if self
                .latest_write(key)
                .is_none_or(|tick| tick <= &p.snapshot)
            {
                #[cfg(debug_assertions)]
                if let Some(observed) = entries.as_ref().and_then(|e| e.get(key)) {
                    let map = self.read_as_of(&p.snapshot, key);
                    for (entry, expected) in observed {
                        debug_assert_eq!(
                            map.as_ref().and_then(|value| map_entry(value, entry)),
                            expected.as_ref(),
                            "an unchanged map agrees with the writer's snapshot at each observed entry"
                        );
                    }
                }
                continue;
            }
            let Some(observed) = entries.as_ref().and_then(|e| e.get(key)) else {
                return CommitOutcome::Stale;
            };
            if observed.iter().any(|(entry, _)| {
                self.transactions()
                    .changed_since(key, entry, p.snapshot.value().as_uint())
            }) {
                return CommitOutcome::Stale;
            }
        }
        let writes = p.writes;
        // Allocate-on-validate on a dense clock: the watermark is the last allocated
        // tick, so the next one follows it.
        let c = next_commit_tick(&self.watermark());
        if let Some(dirty) = &mut self.dirty {
            dirty.positions.insert(c.clone());
        }
        self.write_at(&c, writes);
        self.debug_check();
        CommitOutcome::Committed { ts: c }
    }

    /// The value of `key` as of timestamp `t` — the latest write to `key` at a
    /// tick `≤ t`, folding past ticks that wrote other keys, and the seed where
    /// there is none — or `None` if `t` is beyond the watermark or `key` has
    /// neither a write at or below `t` nor a seed.
    pub fn read_as_of(&self, t: &Position, key: &Value) -> Option<Value> {
        if self.decided_watermark().as_ref().is_none_or(|w| t > w) {
            return None;
        }
        let seed = || self.base.get(key).map(CellValue::value);
        match &self.history {
            History::Transaction(log) => Change::fold(
                log.through(key, t.value().as_uint())
                    .rev()
                    .map(|(_, edit)| Cow::Borrowed(edit)),
                seed,
            )
            .map(ordered_map),
            History::Induction(h) => Change::fold(
                h.changes
                    .get(key)
                    .into_iter()
                    .flat_map(|log| log.range(..=t).rev().map(|(_, edit)| Cow::Borrowed(edit))),
                seed,
            ),
        }
    }

    /// Reclaims a prefix released by every reader. Transaction stores fold the prefix
    /// into each changed cell's base. Induction stores retain a replacement at the last
    /// write that can supply a live position or the frontier.
    pub fn gc_released_prefix(&mut self, through: &Position) {
        #[cfg(debug_assertions)]
        let (keys, live) = (
            self.changed_keys()
                .chain(self.base.keys())
                .cloned()
                .collect::<Vec<_>>(),
            self.positions()
                .filter(|p| p > through)
                .chain(self.decided_watermark())
                .collect::<Vec<_>>(),
        );
        #[cfg(debug_assertions)]
        let before = self.folds_at(&keys, &live);
        if let Some(dirty) = &mut self.dirty {
            match &self.history {
                History::Transaction(log) => dirty
                    .positions
                    .extend(log.positions().take_while(|p| p <= through)),
                History::Induction(h) => dirty.positions.extend(
                    h.decided_positions
                        .iter()
                        .take_while(|p| *p <= through)
                        .cloned(),
                ),
            }
        }
        match &mut self.history {
            History::Transaction(log) => log.batch(through, &mut self.base, self.dirty.is_some()),
            History::Induction(h) => {
                h.decided_positions.retain(|p| p > through);
                let earliest_live = h.decided_positions.first().cloned();
                for (key, log) in &mut h.changes {
                    let reachable = match log.range((Excluded(through), Unbounded)).next() {
                        Some((next, Change::Replace(_))) => {
                            earliest_live.as_ref().is_some_and(|live| live < next)
                        }
                        _ => true,
                    };
                    let carry_source = reachable
                        .then(|| {
                            let mut prefix = log.range(..=through).rev().peekable();
                            let position = prefix.peek()?.0.clone();
                            let value = Change::fold(
                                prefix.map(|(_, change)| Cow::Borrowed(change)),
                                || self.base.get(key).map(CellValue::materialize),
                            )
                            .expect("a committed change has a value");
                            Some((position, Change::Replace(value)))
                        })
                        .flatten();
                    if let Some(dirty) = &mut self.dirty {
                        // A surviving carry may now contain a folded entry update.
                        dirty.positions.extend(
                            log.range(..=through)
                                .filter(|(p, change)| {
                                    carry_source.as_ref().is_none_or(|(carry, _)| carry != *p)
                                        || !matches!(change, Change::Replace(_))
                                })
                                .map(|(p, _)| p.clone()),
                        );
                    }
                    log.retain(|p, _| p > through);
                    if let Some((p, v)) = carry_source {
                        log.insert(p, v);
                    }
                }
                h.changes.retain(|_, log| !log.is_empty());
            }
        }
        self.debug_check();
        #[cfg(debug_assertions)]
        debug_assert!(
            self.folds_at(&keys, &live) == before,
            "a reclaim changes no fold still reachable: reclaiming through {through} changed \
             the value of some key at a live position or the frontier ({live:?})"
        );
    }

    /// Every key's value at every one of `positions`, for the check that a reclaim leaves
    /// each reachable fold as it was.
    #[cfg(debug_assertions)]
    fn folds_at(&self, keys: &[Value], positions: &[Position]) -> Vec<Option<Value>> {
        keys.iter()
            .flat_map(|key| positions.iter().map(|p| self.read_as_of(p, key)))
            .collect()
    }

    /// Render one changelog per key and the engine's frontier as a [`Tile::Store`].
    /// Consumers recover a value at a tick by folding the changelog through that tick.
    /// See [`store_value_at`] and [`store_snapshot_at`].
    ///
    /// The key space comes from `tiling` rather than from the commits, so a key the
    /// engine has never written is present with an empty changelog. That is what a fold
    /// needs to distinguish "written nothing yet" from "not a key of this store".
    pub fn render_full_store_tile(&self, tiling: &Tiling) -> Tile {
        store_tile(&[(Vec::new(), self)], tiling, false, None)
    }

    /// The decided frontier as a predicate: the watermark, or `False` for an induction
    /// engine that has not stepped yet. It is `at_or_below(w)` even when the latest
    /// position(s) carried no write, so a trailing run of carries stays decided — a
    /// changelog is sparse but the frontier is not.
    fn frontier_predicate(&self, domain: &Extent) -> Predicate {
        match self.decided_watermark() {
            Some(w) => Predicate::at_or_below_in(w.value().clone(), domain),
            None => Predicate::False,
        }
    }
}

/// A recurrence as a tile: one [`Tile::Store`] per open store, under one collection level
/// per row level above it.
///
/// Walks the nesting rather than reconstructing it. Each store's changelog, seed and
/// decided set come from its own engine, so the rendered tile is the engine structure with
/// its levels vectorized — the two shapes agree by construction instead of by a
/// partitioning step that has to agree with them both.
///
/// `complete` is one predicate per level of the body's decision stream, outermost first:
/// the row levels above the stores, then the positions within one. That is the drive's to
/// say, from its source, because a row has to be answerable while it is still the one being
/// run, and every level answers for its own rows. An induction store with no rows above it has one
/// level and one store.
fn render_engines(engines: &Engines, tiling: &Tiling, complete: &[Predicate]) -> Tile {
    // A level's predicate means complete at every depth beneath it, so the outermost
    // saying `True` says the whole induction store is done: every level below is complete too, and
    // every store in the render is terminal. Spread here rather than at each level, so a
    // consumer reading one level does not have to re-derive it from the level above.
    let done = complete.first().is_some_and(Predicate::is_true);
    let spread;
    let complete = if done {
        spread = vec![Predicate::True; complete.len()];
        &spread[..]
    } else {
        complete
    };
    render_engines_level(engines, tiling, complete, done, &[])
}

/// One level of [`render_engines`]'s walk, with `terminal` the whole induction store's and
/// `above` the path of the row this level stands under.
fn render_engines_level(
    engines: &Engines,
    tiling: &Tiling,
    complete: &[Predicate],
    terminal: bool,
    above: &[Value],
) -> Tile {
    let (level_complete, beneath) = complete.split_first().unwrap_or_else(|| {
        unreachable!("an induction store states completion at every level of its decision stream")
    });
    let Tiling::DataFunction {
        domain: enclosing,
        codomain: store_tiling,
    } = tiling
    else {
        // No rows above, so the whole tile is the one store and `level_complete` is the
        // positions within it — the degenerate case of the level below, reached directly
        // because there is no level above it to be reached from.
        debug_assert!(
            beneath.is_empty(),
            "an induction store with no rows above it states completion once, got {complete:?}"
        );
        let Engines::Store(engine) = engines else {
            panic!("an induction store with no rows above it holds one store, got a level")
        };
        // One store, whether or not its seed has arrived: there is no level above to key it
        // by, so the node exists from the start and an unopened one renders as what it
        // holds — an undecided frontier, no change, no value before any position.
        // Terminal only once open: a store's value before any position is its seed, so a
        // loop that ran no position answers with it, and a store without one has not
        // answered yet.
        let unopened = CommitEngine::unopened();
        return store_tile(
            &[(above.to_vec(), engine.as_ref().unwrap_or(&unopened))],
            tiling,
            terminal && engine.is_some(),
            None,
        );
    };
    let Engines::Rows(rows) = engines else {
        panic!("an induction store with rows above it holds one engine per row, got a bare store")
    };
    // A **standing** level: each of its rows holds the engines of the levels beneath it,
    // rendered by the same walk and answering for its own rows out of the same per-level
    // statement. A level called complete is complete at every depth beneath it, which is why
    // the level below can state its own for the running row alone.
    if store_tiling.is_data_function() {
        let mut starts = Vec::with_capacity(rows.len());
        let mut merged: Option<Tile> = None;
        for (row, below) in rows {
            let path = [above, std::slice::from_ref(row)].concat();
            let piece = render_engines_level(below, store_tiling, beneath, terminal, &path);
            starts.push(merged.as_ref().map_or(0, |t| match t {
                Tile::DataFunction { domain, .. } => domain.len(),
                _ => 0,
            }));
            match &mut merged {
                None => merged = Some(piece),
                // One standing row's induction store follows the previous one's rather than
                // describing the same rows: two standing rows key their induction stores
                // independently, so running them together makes one row whose keys
                // descend where the second restarts.
                Some(acc) => acc.merge_rows(piece),
            }
        }
        let enclosing_rows: Vec<Value> = rows.iter().map(|(row, _)| row.clone()).collect();
        let Some(Tile::DataFunction {
            domain: below_keys,
            codomain: below_values,
            domain_predicate: below_pred,
            deleted: below_deleted,
            ..
        }) = merged
        else {
            // No enclosing position opened yet, so there is nothing beneath to assemble. The
            // whole tiling's empty tile, not the level below's: a standing level short
            // here is a tile that does not match what it declares.
            //
            // It still carries what every level calls complete. An induction store that opened no
            // row has still been told which rows will gain no position — the source put
            // none under them — and `empty_tile` says `False` at every level, which is the
            // other thing: a level that has delivered nothing and may yet. Dropped, the
            // reduction above never answers a row and the loop around it waits forever.
            return empty_engines_tile(tiling, complete, terminal);
        };
        return Tile::data_function(
            Tile::from_values(enclosing_rows, enclosing),
            Box::new(Tile::grouped(
                starts,
                *below_keys,
                below_values,
                below_pred,
                below_deleted,
            )),
            level_complete.clone(),
            BitSet::new(),
        );
    }
    let per_row: Vec<(Vec<Value>, &CommitEngine)> = rows
        .iter()
        .map(|(row, at)| match at {
            Engines::Store(Some(engine)) => ([above, std::slice::from_ref(row)].concat(), engine),
            Engines::Store(None) => {
                unreachable!("a row exists once its store is opened, so row {row} holds one")
            }
            Engines::Rows(_) => {
                unreachable!("a standing level is rendered above, so these rows hold stores")
            }
        })
        .collect();
    Tile::data_function(
        Tile::from_values(rows.iter().map(|(row, _)| row.clone()).collect(), enclosing),
        Box::new(store_tile(&per_row, store_tiling, terminal, None)),
        level_complete.clone(),
        BitSet::new(),
    )
}

/// Render the engines as a [`Tile::Store`] with one changelog per key and each row's frontier.
///
/// `engines` are the stores this node stands over — one per row of the level above it, or
/// the single store of an induction store with no rows above it — each with the path of the row it
/// stands at, which the empty path is for a lone store. Their changelogs run together
/// CSR-wise under one node per key, because a changelog is a collection whose rows are the
/// stores; a lone store is the one-row case of that and needs no separate shape.
///
/// The key space comes from `tiling` rather than from the commits, so a key no engine has
/// written is present with an empty changelog. That is what a fold needs to distinguish
/// "written nothing yet" from "not a key of this store".
fn store_tile(
    engines: &[(Vec<Value>, &CommitEngine)],
    tiling: &Tiling,
    terminal: bool,
    live: Option<&LiveBase>,
) -> Tile {
    let Tiling::Store { codomain, .. } = tiling else {
        unreachable!("a store renders to its store tiling");
    };
    let Tiling::Record(value_tilings) = codomain.as_ref() else {
        unreachable!("a store's codomain names its value tilings");
    };
    let Tiling::Record(logs) = tiling.store_state() else {
        unreachable!("a store's state tiling is a record of per-key changelogs")
    };
    let domain = tiling
        .domain_extent()
        .expect("a store tiling names its domain");
    debug_assert!(
        engines
            .iter()
            .flat_map(|(_, e)| e.changed_keys().chain(e.base.keys()))
            .all(|key| { store_key_name(key).is_some_and(|name| logs.contains_key(&name)) }),
        "a write or base names a key outside the store's declared key space, so \
         rendering would drop it: declared {:?}",
        logs.keys().collect::<Vec<_>>(),
    );
    // What the changelogs and the decided set call complete: under each store's own row,
    // the positions at or below its watermark, where no later commit lands. The rows restart
    // their positions, so a statement naming positions alone would say one row's watermark
    // of every row, including one whose positions are still to be decided. A terminal store
    // decides nothing more anywhere.
    let decided_through = match terminal {
        true => Predicate::True,
        false => engines
            .iter()
            .map(|(row, engine)| {
                Predicate::qualified(Predicate::exactly(row), engine.frontier_predicate(&domain))
            })
            .collect::<Predicate>(),
    };
    let skip = live.map_or(0, |base| {
        let [(_, engine)] = engines else {
            unreachable!("a live base belongs to a single transaction engine")
        };
        (base.next - engine.transactions().reclaimed_before()) as usize
    });
    let mut base_fields = HashMap::with_capacity(logs.len());
    let state = logs
        .into_iter()
        .map(|(key, log)| {
            let Tiling::DataFunction { .. } = log else {
                unreachable!("a store key's changelog tiling is a collection")
            };
            let value_extent = value_tilings[&key].extent();
            let runtime = store_key(&Label::from_runtime_key(&key));
            let mut starts = Vec::with_capacity(engines.len());
            let mut positions: Vec<Value> = Vec::new();
            let mut written = Vec::new();
            for (_, engine) in engines {
                starts.push(positions.len());
                if let History::Transaction(log) = &engine.history {
                    for (t, v) in log.from(&runtime, skip) {
                        positions.push(Value::UInt(t));
                        written.push(v);
                    }
                    continue;
                }
                for (pos, v) in engine
                    .induction()
                    .changes
                    .get(&runtime)
                    .into_iter()
                    .flatten()
                {
                    positions.push(pos.value().clone());
                    written.push(v);
                }
            }
            // A base column is read **per row**, so it holds one value per row — or none
            // at all, which is how a key the base omits (a collection-valued one, whose
            // log starts empty) is spelled. Anything between attributes every base past
            // the gap to the wrong row, which is a wrong answer rather than a crash: the
            // column carries no keys of its own to disagree with.
            if let [(_, engine)] = engines
                && let History::Transaction(log) = &engine.history
                && let Some(CellValue::Map(base)) = live
                    .and_then(|b| b.values.get(&runtime))
                    .or_else(|| engine.base.get(&runtime))
            {
                let current = log.current(&runtime).unwrap_or(base);
                let published = MapSeed {
                    base: base.clone(),
                    current: current.clone(),
                };
                base_fields.insert(key.clone(), StoreRow::tile(vec![StoreRow::Map(published)]));
            } else {
                let bases: Vec<Value> = engines
                    .iter()
                    .filter_map(|(_, engine)| {
                        live.and_then(|b| b.values.get(&runtime))
                            .or_else(|| engine.base.get(&runtime))
                            .map(CellValue::materialize)
                    })
                    .collect();
                assert!(
                    bases.is_empty() || bases.len() == engines.len(),
                    "a store key's base is one value per row or none at all: `{key}` has {} \
                 over {} rows",
                    bases.len(),
                    engines.len()
                );
                base_fields.insert(key.clone(), Tile::from_values(bases, &value_extent));
            }
            let changes = match &value_extent {
                Extent::Function { .. } | Extent::Union(_) | Extent::Record(_) => {
                    StoreRow::tile(written.into_iter().cloned().map(StoreRow::Edit))
                }
                _ => Tile::from_values(
                    written
                        .into_iter()
                        .map(|edit| edit.to_tile(&value_extent))
                        .collect(),
                    &value_extent,
                ),
            };
            let tile = Tile::grouped(
                starts,
                Tile::from_values(positions, &domain),
                Box::new(changes),
                // A changelog holds every write its engine has committed, so it is complete
                // exactly where that store has decided.
                decided_through.clone(),
                BitSet::new(),
            );
            (key, tile)
        })
        .collect();
    let decided: Vec<Vec<Position>> = engines
        .iter()
        .map(|(_, engine)| match &engine.history {
            History::Transaction(log) => log.positions().skip(skip).collect(),
            History::Induction(_) => engine.positions().collect(),
        })
        .collect();
    Tile::Store {
        state: Box::new(Tile::record(state)),
        base: Box::new(Tile::record(base_fields)),
        base_tick: engines.first().and_then(|(_, e)| match &e.history {
            History::Transaction(log) => Some(
                log.cells
                    .values()
                    .filter_map(|cell| cell.base.as_ref())
                    .chain(live.and_then(|b| b.last.as_ref()))
                    .max()
                    .cloned()
                    .unwrap_or_else(commit_clock_start),
            ),
            _ => None,
        }),
        decided: Box::new(decided_positions_tile(&decided, &domain, decided_through)),
        frontier: Box::new(store_frontier_rows(
            engines
                .iter()
                .map(|(_, engine)| engine.decided_watermark().map(|w| w.value().clone())),
            &domain,
            match terminal {
                true => Predicate::True,
                false => Predicate::False,
            },
        )),
        closures: crate::interpreter::StoreClosures::uniform(terminal),
        attempts: Vec::new(),
    }
}

/// `tiling`'s empty tile, carrying `complete` — one predicate per level, outermost first —
/// and `terminal` on the store beneath them.
///
/// [`Tiling::empty_tile`] states `False` at every level, which says a level has delivered
/// nothing and may yet. An induction store that opened no row says something else at the levels its
/// drive has heard about: those rows will gain no position at all.
fn empty_engines_tile(tiling: &Tiling, complete: &[Predicate], terminal: bool) -> Tile {
    let mut tile = tiling.empty_tile();
    for (level, pred) in complete.iter().enumerate() {
        if let Tile::DataFunction {
            domain_predicate, ..
        } = tile.values_at_mut(CurryLevel::new(level))
        {
            *domain_predicate = pred.clone();
        }
    }
    if let Tile::Store { closures, .. } = tile.values_at_mut(CurryLevel::values_of(tiling)) {
        *closures = crate::interpreter::StoreClosures::uniform(terminal);
    }
    tile
}

/// What a store keeps to run as a pipeline breaker: the handle on its cyclic fan-out, whether a
/// dispatcher drives it, and the store as it last published it.
/// See `src/interpreter/design-operators.md`, "A store as a breaker".
#[derive(Default)]
struct BreakerState {
    /// The handle on the cyclic fan-out the store is the input of, whose cycle a consume has read
    /// again before each step and which it publishes each step's snapshot through.
    cycle: Option<Cycle>,
    /// The store as it was last published to its cycle, which a pull answers.
    snapshot: Option<Tile>,
}

impl BreakerState {
    fn enter_cycle(&mut self, cycle: Cycle) {
        debug_assert!(
            self.cycle.is_none(),
            "a store is the input of one cyclic fan-out, which hands it its cycle once"
        );
        if let Some(tile) = &self.snapshot {
            cycle.publish(tile);
        }
        self.cycle = Some(cycle);
    }

    /// Publish `tile` to the store's cycle where it has one, and keep it as the store's snapshot.
    ///
    /// Every tile a store publishes is its snapshot. A re-entrant pull of the fan-out is answered
    /// from the published tile (`Cycle::publish`), and a direct pull of the store from the
    /// snapshot ([`Self::offer`]). Both answer the same tile, except that a nested induction
    /// store's direct pull leaves out the rows it has released
    /// (`InductionStoreProducer::get_impl`).
    ///
    /// A caller that requires a cycle asserts it, and `publish_commits` then has the operators
    /// inside the cycle read again.
    fn publish(&mut self, tile: Tile) {
        if let Some(cycle) = &self.cycle {
            cycle.publish(&tile);
        }
        self.snapshot = Some(tile);
    }

    fn terminal(&self) -> bool {
        self.snapshot.as_ref().is_some_and(Tile::is_terminal)
    }

    fn offer(&self) -> Tile {
        self.snapshot
            .clone()
            .expect("a consuming store's first consume renders it")
    }
}

/// An induction store consumes the decisions its body publishes, in position order.
impl Breaker for InductionStoreProducer {
    /// A store steps its positions in order.
    fn consumes_concurrently(&self) -> bool {
        false
    }

    fn input_tiling(&self, _: InputId) -> Tiling {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;

        state.body_producer.tiling().clone()
    }

    fn input_released(&self, _: InputId) -> TileGuard {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;

        state.body_producer.obsolete_guard().clone()
    }

    fn as_producer(&self) -> Option<&dyn BreakingProducer> {
        Some(self)
    }

    /// Finish the store after its body has supplied the final decision.
    fn finish(&self, _input: InputId, pushes: &mut crate::interpreter::dispatcher::Pushes<'_>) {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;
        assert!(
            state.breaker.terminal(),
            "an induction store finishes the run terminal"
        );
        drop(state_guard);
        for placement in &self.seed_placements {
            placement.set(None);
        }
        self.push_output(pushes);
    }

    /// Re-read all dependencies on a change to the body or a seed. A seed can settle
    /// after the body has released the entire region named by the wake.
    fn consume_impl(&self, _: InputId, _: TileGuard) {
        let mut state = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let tile = self.step(&mut state);
        state.breaker.publish(tile);
    }
}
impl BreakingProducer for InductionStoreProducer {
    fn outputs(&self) -> Vec<crate::interpreter::dispatcher::Output> {
        let Some(downstream) = &self.base.downstream else {
            return Vec::new();
        };
        let seed = path_levels(self.tiling())
            .into_iter()
            .rev()
            .skip(1)
            .fold(seed_input_tiling(), |v, k| Tiling::data_function(k, v));
        let tiling = Tiling::Record(HashMap::from([
            ("seed".into(), seed),
            ("positions".into(), self.tiling().clone()),
        ]));
        // Opening a row can change its initial value even when there is no position.
        let downstream = shared_consumer(crate::interpreter::notifications::restating(
            Box::new(|region| region.field("seed").union(&region.field("positions"))),
            forwarding_consumer_keeping_keys(downstream),
        ));
        vec![crate::interpreter::dispatcher::Output { tiling, downstream }]
    }

    fn push_output(&self, pushes: &mut crate::interpreter::dispatcher::Pushes<'_>) {
        if !pushes.has_readers() || self.base.downstream.is_none() {
            return;
        }
        let progress = self.progress();
        pushes.publish(0, &progress, None, |delta, _| vec![delta.clone()]);
    }

    fn retires_on_complete(&self) -> bool {
        true
    }

    fn seed_placements(&self) -> Vec<crate::interpreter::dispatcher::Placement> {
        self.seed_placements.clone()
    }

    /// Payload releases and retirement use the store's source-position domain.
    fn complete(&self) -> TileGuard {
        let state = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        self.positions(&state)
    }
}

impl InductionStoreProducer {
    fn positions(&self, state: &InductionState) -> TileGuard {
        state
            .breaker
            .snapshot
            .as_ref()
            .map_or_else(|| self.tiling().empty_guard(), Tile::induction_completion)
    }

    /// Repeated reads of one snapshot give the same guard. The dispatcher
    /// subtracts earlier announcements, so opening a row leaves source key zero available.
    pub(crate) fn progress(&self) -> TileGuard {
        let state = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let positions = self.positions(&state);
        let seed = match state.engines.root() {
            Engines::Store(engine) => TileGuard::Scalar(TileGuard::leaf(engine.is_some())),
            Engines::Rows(_) => {
                let level = CurryLevel::new(self.tiling().levels() - 1);
                let keys = state
                    .breaker
                    .snapshot
                    .as_ref()
                    .map_or(Predicate::False, |tile| seed_rows(tile, level));
                level.wrap_guard(TileGuard::Function(FunctionGuard::Domain(keys)))
            }
        };
        TileGuard::Record(HashMap::from([
            ("seed".into(), seed),
            ("positions".into(), positions),
        ]))
    }
}

/// Each held row has all its seeds. A closed row stays settled after its
/// engine is reclaimed, including when a whole ancestor closes.
fn seed_rows(tile: &Tile, level: CurryLevel) -> Predicate {
    tile.completion_at(level)
        .union(&tile.paths_predicate(level))
}

impl Checkpointed for InductionStoreProducer {
    /// The body release and engine changes belong to the same checkpoint.
    fn reserve_checkpoint(
        &self,
        mode: checkpoint::Reservation,
    ) -> Option<checkpoint::Reserved<'_>> {
        let mut state = mode.lock(&self.state)?;
        Some(Box::new(move || {
            let mut guards = Vec::new();
            self.visit_inputs_in_state(&state, &mut |_, p| guards.push(p.obsolete_guard()));
            let (engines, changes) = state.engines.capture();
            let header = checkpoint::detach(
                self.name(),
                InductionStoreCheckpoint {
                    engines,

                    #[cfg(debug_assertions)]
                    stepped_through: state.stepped_through.clone(),
                },
                guards,
            );
            changes.finish(header)
        }))
    }

    /// The cycle reads the restored store before another input can wake it.
    fn restore(&self, state: &[u8], guards: &[TileGuard]) {
        self.restore_parts(state, Vec::new(), guards)
            .expect("a store restores all its keyed state");
    }
    fn restore_parts(
        &self,
        state: &[u8],
        parts: Vec<(Vec<u8>, Vec<u8>)>,
        guards: &[TileGuard],
    ) -> Result<(), String> {
        let saved = checkpoint::try_decode::<InductionStoreCheckpoint>(&self.name(), state)?;
        let mut restored = store_parts::Restored::read(parts, 0)?;
        let engines = restored.tree(saved.engines, self.tiling().levels())?;
        let body = guards.first().ok_or("missing induction body release")?;
        let complete_rows = released_completion(body, self.tiling().levels())?;
        let mut guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *guard;
        state.complete_rows = complete_rows;
        state.engines = engines;

        #[cfg(debug_assertions)]
        {
            state.stepped_through = saved.stepped_through;
        }
        let tile = self.render_store(state);
        state.breaker.publish(tile);
        Ok(())
    }
}

/// An induction store releases consumed body positions and a driver releases consumed
/// source positions. A partial prefix settles its keys but leaves its enclosing row open.
fn released_completion(guard: &TileGuard, depth: usize) -> Result<Vec<Predicate>, String> {
    let released = Projection::of(guard)?;
    Ok((0..=depth)
        .map(|i| released.whole_keys_at(CurryLevel::new(i)))
        .collect())
}

/// The tiling of a store's seed input: one value, since the store reads every seed whole when it
/// opens, so a push of any seed names the input whole.
fn seed_input_tiling() -> Tiling {
    Tiling::cells(Extent::Base(BaseType::Unit))
}

/// `op`, a store's seed, subscribed in front of `consumer` behind an unplaced entry of the seed
/// input's tiling, and the entry's placement, which a planner sets to the pipeline that reads the
/// store's seeds. A push of the seed names the input whole ([`seed_input_tiling`]).
fn subscribe_seed(
    op: &std::sync::Arc<dyn TileOperator>,
    cx: &mut SubscribeContext,
) -> (
    Box<dyn TileProducer>,
    crate::interpreter::dispatcher::Placement,
) {
    let (entry, placement) = crate::interpreter::dispatcher::Entry::unplaced(seed_input_tiling());
    let seed = op.clone().subscribe(
        op.tiling().universal_guard(),
        crate::interpreter::notifications::widening(Box::new(entry)),
        cx,
    );
    (seed, placement)
}

/// Each position names a writer whose proposal stream the store can read.
fn proposal_input_tiling(writers: usize) -> Tiling {
    Tiling::data_function(
        Extent::uint_range(uint_of_row(writers)),
        seed_input_tiling(),
    )
}

/// Seed and writer deliveries wake the store. Every validation releases its proposal step
/// immediately. A checkpointed store publishes the attempt's outcome when its
/// storage subscription covers that decision.
impl Breaker for CommitProducer {
    /// Commits are decided in transaction order.
    fn consumes_concurrently(&self) -> bool {
        false
    }

    fn input_tiling(&self, _: InputId) -> Tiling {
        proposal_input_tiling(
            self.writer_placements.len() + usize::from(self.checkpoint.get().is_some()),
        )
    }

    fn input_released(&self, _: InputId) -> TileGuard {
        let state = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if state.breaker.terminal() {
            proposal_input_tiling(
                self.writer_placements.len() + usize::from(self.checkpoint.get().is_some()),
            )
            .universal_guard()
        } else {
            proposal_input_tiling(
                self.writer_placements.len() + usize::from(self.checkpoint.get().is_some()),
            )
            .empty_guard()
        }
    }

    fn as_producer(&self) -> Option<&dyn BreakingProducer> {
        Some(self)
    }

    fn finish(&self, _: InputId, pushes: &mut crate::interpreter::dispatcher::Pushes<'_>) {
        debug_assert!(
            self.complete().is_universal(),
            "the transaction store finishes after every proposal stream closes"
        );
        self.push_output(pushes);
    }

    fn consume_impl(&self, _: InputId, guard: TileGuard) {
        if let Some(group) = self.checkpoint.get() {
            group.consume(self, &guard);
        } else {
            self.validate_ready(&guard);
        }
    }
}

/// Selects which changes wake a reader. All views read the same store tile.
#[derive(PartialEq)]
pub enum StoreView {
    /// Position zero announces the initial snapshot. Each transaction attempt
    /// advances the prefix, including rejected proposals.
    Decisions(usize),
    /// The final value of one key when it closes.
    Final(Value),
}

/// The decision position for the initial snapshot (`None`) or a proposal step.
fn decision_position(step: Option<u64>) -> u64 {
    step.map_or(0, |s| s.checked_add(1).expect("a proposal has a successor"))
}

impl StoreView {
    pub(crate) fn tiling(&self) -> Tiling {
        match self {
            Self::Final(_) => seed_input_tiling(),
            Self::Decisions(_) => Tiling::data_function(commit_clock_domain(), seed_input_tiling()),
        }
    }

    fn complete(&self, store: &CommitProducer, state: &CommitState) -> TileGuard {
        let tiling = self.tiling();
        let Some(
            snapshot @ Tile::Store {
                closures, attempts, ..
            },
        ) = &state.breaker.snapshot
        else {
            return tiling.empty_guard();
        };
        let end = closures.at(0);
        // Availability follows the covered prefix, even when a later
        // seed or replacement has already been validated.
        let published_seed = |key: &Value| {
            store_key_name(key).is_some_and(|name| snapshot.store_base(&name).is_some())
        };
        match self {
            Self::Decisions(writer) if !end.terminal && !state.published_terminal[*writer] => {
                if !store.ready(*writer, published_seed) {
                    return tiling.empty_guard();
                }
                // Zero makes the initial snapshot available. Each proposal step
                // advances this prefix once, including retries with no commit tick.
                let last = decision_position(attempts[*writer].as_ref().map(|a| a.step));
                TileGuard::Function(FunctionGuard::Domain(Predicate::at_or_below(Value::UInt(
                    last,
                ))))
            }
            Self::Final(key) if !end.terminal && !end.closed_keys.contains(key) => {
                tiling.empty_guard()
            }
            _ => tiling.universal_guard(),
        }
    }
}

impl BreakingProducer for CommitProducer {
    fn outputs(&self) -> Vec<crate::interpreter::dispatcher::Output> {
        let mut outputs: Vec<_> = crate::interpreter::dispatcher::Output::from_producer(self)
            .into_iter()
            .chain(self.outputs.iter().cloned())
            .collect();
        let state = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if let Some(cycle) = &state.breaker.cycle {
            outputs.extend(cycle.view_outputs());
        }
        outputs
    }

    /// A key can close without a commit. Its final reader wakes even if the clock stands still.
    fn push_output(&self, pushes: &mut crate::interpreter::dispatcher::Pushes<'_>) {
        // Every open store publishes tick zero. The first publication in a new plan also
        // announces keys closed before its readers were placed.
        for (port, tap) in self.taps.iter().enumerate() {
            tap.push(
                port + usize::from(self.base().downstream.is_some()),
                pushes,
                &self.outputs[port].tiling,
            );
        }
        pushes.push_final(self);
        if !pushes.has_readers() {
            return;
        }
        let first = self.taps.len() + usize::from(self.base().downstream.is_some());
        let regions: Vec<_> = {
            let state = self
                .state
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            let Some(cycle) = &state.breaker.cycle else {
                return;
            };
            cycle.views(|views| {
                views
                    .iter()
                    .take(pushes.output_count() - first)
                    .map(|view| view.complete(self, &state))
                    .collect()
            })
        };
        for (port, region) in regions.iter().enumerate() {
            pushes.publish(first + port, region, None, |delta, _| vec![delta.clone()]);
        }
    }

    /// The commit ticks the store has decided, through its watermark, and everything once it is
    /// terminal.
    fn complete(&self) -> TileGuard {
        let state = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        self.complete_in_state(&state)
    }

    /// The store pushes the ticks each consume decides.
    fn pushes_while_consuming(&self) -> bool {
        true
    }

    fn entry_placements(&self, _: InputId) -> Vec<crate::interpreter::dispatcher::Placement> {
        self.writer_placements.clone()
    }

    fn seed_placements(&self) -> Vec<crate::interpreter::dispatcher::Placement> {
        self.seed_placements.clone()
    }
}

impl Checkpointed for CommitProducer {
    /// The engine, its replies and the last outcome and terminal flag of each writer.
    fn reserve_checkpoint(
        &self,
        mode: checkpoint::Reservation,
    ) -> Option<checkpoint::Reserved<'_>> {
        let state = mode.lock(&self.state)?;
        Some(Box::new(move || {
            let mut guards = Vec::new();
            self.visit_inputs_in_state(&state, &mut |_, p| guards.push(p.obsolete_guard()));
            let mut changes = store_parts::Changes::default();
            for (index, tap) in self.taps.iter().enumerate() {
                tap.detach(index, &mut changes);
            }
            let mut engine = state.engine.write().unwrap();
            let header = checkpoint::detach(
                self.name(),
                CommitCheckpoint {
                    attempts: state.attempts.clone(),
                    writer_terminal: state.writer_terminal.clone(),
                    reply_progress: self
                        .writer_write_keys
                        .iter()
                        .enumerate()
                        .filter_map(|(writer, keys)| {
                            self.taps
                                .iter()
                                .find(|tap| keys.contains(&tap.key))
                                .map(|tap| (writer, tap.progress.staged()))
                        })
                        .collect(),
                    base_count: engine.base.len(),
                    engine: changes.transaction(&mut engine),

                    #[cfg(debug_assertions)]
                    reported_closed: state.reported_closed.clone(),
                },
                guards,
            );
            changes.finish(header)
        }))
    }

    /// Restores the bases and retained edits. The store publishes after release replay.
    fn restore(&self, state: &[u8], guards: &[TileGuard]) {
        self.restore_parts(state, Vec::new(), guards)
            .expect("a store restores all its keyed state");
    }
    fn restore_parts(
        &self,
        state: &[u8],
        parts: Vec<(Vec<u8>, Vec<u8>)>,
        _: &[TileGuard],
    ) -> Result<(), String> {
        let saved = checkpoint::try_decode::<CommitCheckpoint>(&self.name(), state)?;
        let mut restored = store_parts::Restored::read(parts, self.taps.len())?;
        let engine = restored.transaction(saved.engine)?;
        if engine.base.len() != saved.base_count {
            return Err("transaction base count disagrees with the checkpoint".into());
        }
        log::debug!(
            "restored transaction store at commit tick {}",
            engine.watermark()
        );
        restored.check()?;
        let mut guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *guard;
        assert_eq!(
            saved.attempts.len(),
            state.consumed.len(),
            "one outcome slot per compiled writer"
        );
        assert_eq!(
            saved.writer_terminal.len(),
            state.consumed.len(),
            "one closure flag per compiled writer"
        );
        for (tap, saved) in self.taps.iter().zip(restored.replies) {
            tap.restore(saved);
        }
        // Every validation consumes one proposal step, including a rejected attempt.
        // Only successful validations advance the store tick.
        for (cursor, attempt) in state.consumed.iter_mut().zip(&saved.attempts) {
            *cursor = attempt.as_ref().map_or(0, |last| {
                last.step
                    .checked_add(1)
                    .expect("the next proposal step fits the writer cursor")
            });
        }
        state.attempts = saved.attempts;
        state.writer_terminal = saved.writer_terminal;
        state.published_terminal.clone_from(&state.writer_terminal);
        for (writer, items) in saved.reply_progress {
            self.taps
                .iter()
                .find(|tap| self.writer_write_keys[writer].contains(&tap.key))
                .expect("each checkpointed reply writer has a tap")
                .progress
                .include(&items);
        }
        *state.engine.write().unwrap() = engine;

        #[cfg(debug_assertions)]
        {
            state.reported_closed = saved.reported_closed;
        }
        // A driver can restore after the store. Its release determines the first visible tick.
        state.restore_pending = true;
        state.breaker.snapshot = None;
        Ok(())
    }
    fn recovered(&self) {
        let mut state = self.state.lock().unwrap();
        if std::mem::take(&mut state.restore_pending) {
            if let Some(cycle) = &state.breaker.cycle {
                let released = cycle.restored_release();
                let CommitState { live, engine, .. } = &mut *state;
                live.advance(&engine.read().unwrap(), &released);
            }
            state.breaker.snapshot = Some(self.render_store(&mut state));
        }
        if let (Some(cycle), Some(tile)) = (&state.breaker.cycle, &state.breaker.snapshot) {
            cycle.publish(tile);
        }
        self.publish_replies(&state);
    }
}
impl CommitProducer {
    /// The group restores every member before it replays any input release.
    pub(crate) fn restore_attempt_rows(
        &self,
        members: &[crate::interpreter::dispatcher::BreakerHandle],
    ) {
        let state = self.state.lock().unwrap();
        let engine = state.engine.read().unwrap();
        for member in members {
            member.restore_attempts(&engine);
        }
    }

    /// Whether every cell that `writer` reads or writes has its seed. A reply tap needs no seed.
    ///
    /// At startup, decision position zero and the first attempt in
    /// [`TransactDriverProducer::advance`] require the same cells. The driver reads
    /// each snapshot value and checks the seeds of its write-only targets separately.
    fn ready(&self, writer: usize, seeded: impl Fn(&Value) -> bool) -> bool {
        self.writer_reads[writer]
            .iter()
            .chain(&self.writer_write_keys[writer])
            .all(|key| seeded(key) || self.taps.iter().any(|tap| &tap.key == key))
    }

    /// Validate each new proposal once, against the snapshot its writer actually read.
    fn validate_ready(&self, guard: &TileGuard) -> bool {
        let mut state = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let mut changed = state.breaker.snapshot.is_none() && state.unpublished.is_empty();
        let before = state.engine.read().unwrap().base.len();
        state.install_seeds();
        changed |= state.engine.read().unwrap().base.len() != before;
        {
            let TileGuard::Function(FunctionGuard::Domain(keys)) = guard else {
                unreachable!("the store's input guard names writer indices")
            };
            let n = uint_of_row(state.writer_producers.len());
            let bounds = keys.as_uint_range();
            let first = bounds.as_ref().map_or(0, |r| *r.start());
            let end = bounds
                .as_ref()
                .map_or(n, |r| r.end().saturating_add(1).min(n));
            for writer in (first..end).filter(|k| keys.contains(&Value::index(*k))) {
                let writer = usize::try_from(writer).expect("a writer index fits usize");
                let old = state.writer_terminal[writer];
                let decisions = self.take(&mut state, writer, &mut changed);
                changed |= !decisions.is_empty() || old != state.writer_terminal[writer];
                if !decisions.is_empty() {
                    self.commit_ready(&mut state, writer, decisions);
                }
            }
            if self.checkpoint.get().is_some() {
                return changed;
            }
            let tile = self.render_store(&mut state);
            let current = &mut *state;
            current
                .published_terminal
                .clone_from(&current.writer_terminal);
            state.breaker.publish(tile);
            self.publish_replies(&state);
            changed
        }
    }

    fn complete_in_state(&self, state: &CommitState) -> TileGuard {
        if state.breaker.terminal() {
            return self.tiling().universal_guard();
        }
        match state.breaker.snapshot.as_ref().and_then(store_frontier) {
            Some(watermark) => TileGuard::Function(FunctionGuard::Domain(Predicate::at_or_below(
                watermark.into_value(),
            ))),
            None => self.tiling().empty_guard(),
        }
    }
}

/// A recurrence's engines, nested one node per collection level above the store.
///
/// This is the shape of the tile it renders to — a [`Tile::Store`] under as many
/// [`Tile::DataFunction`] levels as the induction store has — so the two do not have to be held in
/// step by hand. A flat store is [`Engines::Store`] alone; a nested store is one
/// [`Engines::Rows`] over its enclosing positions; an induction store beneath a standing level is
/// two, and a third needs no arm added. That is what makes nesting unbounded here rather than
/// a depth the code counts.
///
/// **Positions are a store's own.** A composite `(enclosing, inner)` position exists only
/// to tell a flat map which nest a position belongs to; the nesting says it instead, and a
/// path is the row values down to a store plus a position inside it.
pub enum Engines {
    /// One store's state, `None` until its seed arrives.
    ///
    /// A store holds a value before any of its positions, so it cannot exist before that
    /// value does: a carry at its first position folds to the seed, and an engine opened
    /// without one answers a value the recurrence never held.
    Store(Option<CommitEngine>),
    /// One node per row of this level, in the order the drive opened them.
    ///
    /// A list rather than a map: the drive is sequential, so the row being added to is the
    /// last, and rendering wants them in that order anyway.
    Rows(Vec<(Value, Engines)>),
}

impl Engines {
    /// Reclaim the region `obsolete_guard` names. The guard is a release of the induction store
    /// these engines back; behind a `FanOut` it is the meet of the slots' releases. Each store
    /// reclaims its released prefix, and each row the guard names whole leaves the tree.
    pub fn reclaim_released(&mut self, obsolete_guard: &TileGuard) {
        self.reclaim_into(obsolete_guard, None);
    }

    /// The values every store in the tree holds ([`CommitEngine::held_values`]).
    pub fn held_values(&self) -> usize {
        match self {
            Engines::Store(engine) => engine.as_ref().map_or(0, CommitEngine::held_values),
            Engines::Rows(rows) => rows.iter().map(|(_, below)| below.held_values()).sum(),
        }
    }

    /// The tree an induction store of `tiling` starts with: a row set per collection level above
    /// its stores, and nothing opened.
    ///
    /// The shape is read off the tiling rather than off a depth the caller counts, so the
    /// tree and the tile it renders to cannot disagree.
    pub fn unopened(tiling: &Tiling) -> Engines {
        if tiling.is_data_function() {
            Engines::Rows(Vec::new())
        } else {
            Engines::Store(None)
        }
    }

    /// The rows of this level, or `&[]` at a store.
    pub fn rows(&self) -> &[(Value, Engines)] {
        match self {
            Engines::Store(_) => &[],
            Engines::Rows(rows) => rows,
        }
    }

    /// The store at `path`, opening the rows along the way where they do not exist yet and
    /// seeding the one at the end with `seed`.
    ///
    /// Each row opens once its seed is whole. Its first decision can come later.
    pub fn store_at(
        &mut self,
        path: &[Value],
        seed: &mut dyn FnMut() -> CommitEngine,
    ) -> &mut CommitEngine {
        let Some((row, rest)) = path.split_first() else {
            let Engines::Store(engine) = self else {
                panic!("a path that names no further row ends at a store, got a level")
            };
            return engine.get_or_insert_with(seed);
        };
        let Engines::Rows(rows) = self else {
            panic!("a path naming row {row} descends a level, got a store")
        };
        // Seeds can arrive in any order. Rendering and the frontier walk use path order.
        let key = Position::new(row.clone());
        let at = rows
            .binary_search_by(|(r, _)| Position::new(r.clone()).cmp(&key))
            .unwrap_or_else(|at| {
                let opened = if rest.is_empty() {
                    Engines::Store(None)
                } else {
                    Engines::Rows(Vec::new())
                };
                rows.insert(at, (row.clone(), opened));
                at
            });
        rows[at].1.store_at(rest, seed)
    }

    /// The store at `path`, or `None` where no row along it has been opened.
    pub fn get(&self, path: &[Value]) -> Option<&CommitEngine> {
        match (self, path.split_first()) {
            (Engines::Store(engine), None) => engine.as_ref(),
            (Engines::Rows(rows), Some((row, rest))) => {
                rows.iter().find(|(r, _)| r == row)?.1.get(rest)
            }
            _ => None,
        }
    }

    fn node_mut(&mut self, path: &[Value]) -> Option<&mut Self> {
        let Some((key, rest)) = path.split_first() else {
            return Some(self);
        };
        let Engines::Rows(rows) = self else {
            return None;
        };
        let key = Position::new(key.clone());
        let index = rows
            .binary_search_by(|(row, _)| Position::new(row.clone()).cmp(&key))
            .ok()?;
        rows[index].1.node_mut(rest)
    }

    fn get_mut(&mut self, path: &[Value]) -> Option<&mut CommitEngine> {
        let Engines::Store(engine) = self.node_mut(path)? else {
            return None;
        };
        engine.as_mut()
    }

    /// Every open store, with the path of rows that reaches it — the empty path for a
    /// induction store with no rows above it.
    ///
    /// A callback rather than an iterator: the path is rebuilt as the walk descends, so
    /// handing it out would mean allocating one per store.
    pub fn for_each_store_mut(&mut self, visit: &mut dyn FnMut(&[Value], &mut CommitEngine)) {
        fn walk(
            at: &mut Engines,
            path: &mut Vec<Value>,
            visit: &mut dyn FnMut(&[Value], &mut CommitEngine),
        ) {
            match at {
                Engines::Store(Some(engine)) => visit(path, engine),
                Engines::Store(None) => {}
                Engines::Rows(rows) => {
                    for (row, below) in rows {
                        path.push(row.clone());
                        walk(below, path, visit);
                        path.pop();
                    }
                }
            }
        }
        walk(self, &mut Vec::new(), visit);
    }

    /// Drop every row the guard covers whole, leaving the rest untouched.
    ///
    /// The render walks this tree, so a row the release names whole has to leave the tree in
    /// the same step: dropped from the render alone, the next render would rebuild it from
    /// the engine still holding it. A row is named whole once every slot of the induction store's
    /// `FanOut` names it — the drive for each row it has finished, a per-row reduction for
    /// each row its consumer has taken.
    pub fn remove_covered(&mut self, guard: &TileGuard) {
        self.prune(guard, None);
    }
}

/// The commit clock's least position — the state after no transaction, which is
/// decided from the moment a transactional store exists.
///
/// The `Txn` domain is the runtime's monotonic commit counter, so its positions are
/// `UInt` and its successor is the next integer. An induction store's domain is the
/// loop extent instead, whose positions come from the source, which is why these two
/// are the commit side's alone.
pub fn commit_clock_start() -> Position {
    Position::new(Value::UInt(0))
}

/// The commit clock tick after `t`, allocated by a successful commit.
fn next_commit_tick(t: &Position) -> Position {
    let Value::UInt(n) = t.value() else {
        panic!("the commit clock is a UInt counter, so its watermark is a UInt: {t}")
    };
    Position::new(Value::UInt(n + 1))
}

/// One pull of a seed stream as the value the store holds before any of its positions, or
/// `None` while the pull is not yet the whole of it.
///
/// A seed is one value per key however the producer that supplied it was shaped: a scalar, a
/// struct-of-arrays record, a variant whose payload is a tile, or a collection-valued variable's
/// whole map ([`materialized_row`] reads each as one). A one-row tile of one of these shapes is
/// the whole value when [`Tile::is_terminal`] holds of it. In a one-row record a released cell
/// leaves its field's column empty, and an empty column is not terminal. An open collection would
/// seed the store with whichever keys had arrived, which is a partial map presented as the value
/// before any position.
fn seed_value(tile: &Tile) -> Option<Value> {
    match tile {
        // A store or an aggregation is not something a store holds: whatever reduces it to a
        // value has not run yet.
        Tile::Aggregation { .. } | Tile::Store { .. } => None,
        _ => tile.is_terminal().then(|| materialized_row(tile.clone())),
    }
}

// ── Step-function reads over a `Tile::Store` changelog ────────────────────────
//
// A `Tile::Store` is its base and its changelogs: key `k`'s holds the positions that
// wrote `k`, strictly ascending, against the values written there, with `frontier` each
// row's decided watermark. These functions are the sanctioned way to read a store's value.
// A decided position without a write holds the latest earlier value or the base.
// Transaction drivers sample that value at their snapshot. Induction readers fold
// the same changelog across the loop positions they need.

/// The watermark of a store tile's running row, the last one. `None`
/// if `tile` is not a [`Tile::Store`] or that row is undecided. A store with no change at all is
/// decided wherever its frontier says: the changelog is sparse, so an empty one is a
/// run of carries over the base rather than an absence of decisions.
///
/// The watermark is read off the frontier's own entry rather than decoded from the predicate
/// `at_or_below(w)` would state: over a record or a union position that predicate is a
/// staircase, with no single bound to read back.
pub fn store_frontier(tile: &Tile) -> Option<Position> {
    let Tile::Store { frontier, .. } = tile else {
        return None;
    };
    match frontier.rows() {
        0 => None,
        rows => row_watermark(frontier, rows - 1).map(Position::new),
    }
}

/// The history of `store`, over `tiling`, that a reader of current values no longer needs, or
/// `None` where no running row has decided a position. A flat store releases through its frontier.
/// Under rows, each row still running releases its positions strictly below its frontier.
///
/// Neither release strands a fold at the frontier, because `CommitEngine::gc_released_prefix`
/// keeps each key's carry source (`src/interpreter/design-operators.md`, "Reclaiming the
/// changelog"). A row's release keeps the frontier position: a release that names every position
/// of a row releases the row whole, and the store then reclaims a row the per-row read has not
/// yet answered (`groups_read_at_the_keys_of_nested_for_loops`). Nor does it release a completed
/// row whole: the read answers a row once the row is complete, and the consumer releases the row
/// whole once it takes it.
///
/// A complete row names nothing further. It keeps what the publications while it ran left
/// unreleased until its consumer releases it whole, and the slot's release, which only grows,
/// keeps what they released. The frontier is read off the vectorized store per row, so a
/// publication costs one predicate arm per running row.
pub(crate) fn current_values_release(store: &Tile, tiling: &Tiling) -> Option<TileGuard> {
    let levels = path_levels(tiling);
    assert!(!levels.is_empty(), "a current-value slot reads a store");
    let above = levels.len() - 1;
    if above == 0 {
        return store_frontier(store)
            .map(|frontier| domain_prefix_over(vec![frontier.into_value()], &levels));
    }
    let rows = CurryLevel::new(above - 1);
    let complete = store.completion_at(rows);
    let paths = store.paths_at(rows);
    let Tile::DataFunction {
        codomain: stores, ..
    } = store.values_at(rows)
    else {
        unreachable!("a store under rows is a collection of stores: {store:?}")
    };
    let Tile::Store { frontier, .. } = &**stores else {
        unreachable!("the values beneath a store's rows are its stores: {store:?}")
    };
    debug_assert_eq!(
        frontier.rows(),
        paths.len(),
        "a vectorized store's frontier holds one row per store"
    );
    let running: Predicate = paths
        .iter()
        .enumerate()
        .filter(|(_, path)| !complete.contains_path(path))
        .filter_map(|(k, path)| {
            Some(Predicate::qualified(
                Predicate::exactly(path),
                Predicate::below_in(row_watermark(frontier, k)?, &levels[above]),
            ))
        })
        .collect();
    (!running.is_false()).then(|| {
        CurryLevel::new(above).wrap_guard(TileGuard::Function(FunctionGuard::Domain(running)))
    })
}

// An insertion appends to the live binding vector. Return the same order a
// reader will see once that insertion moves into the transaction base.
fn rendered_value(tile: &Tile, value: Value) -> Value {
    if matches!(
        tile,
        Tile::Store {
            base_tick: Some(_),
            ..
        }
    ) {
        ordered_map(value)
    } else {
        value
    }
}

/// `key`'s value as of position `t`, folding its changelog through `t` over the base.
/// `None` if `tile` is not a store or the key has no value at that position. The
/// tile-level analog of [`CommitEngine::read_as_of`] (which folds the engine's
/// history). This folds the rendered changelog a consumer holds.
pub fn store_value_at(tile: &Tile, t: &Position, key: &Value) -> Option<Value> {
    let (written, values) = changelog(tile, key)?;
    let changes = (0..written.len())
        .rev()
        .skip_while(|i| Position::new(written.index_at(*i)) > *t)
        .map(|i| changelog_change(values, i));
    Change::fold(changes, || store_base_value(tile, key)).map(|v| rendered_value(tile, v))
}

/// `key`'s value before the retained changes — the store's base. `None` if `tile` is not a
/// store, `key` is outside its key space, or the key has no value until its first
/// change (a collection-valued one, whose log starts empty).
pub fn store_base_value(tile: &Tile, key: &Value) -> Option<Value> {
    Some(tile.store_base(&store_key_name(key)?)?.index_at(0))
}

/// `key`'s value written **at exactly** tick `t` — the delta at tick `t` if it
/// names `key`, else `None`. Unlike [`store_value_at`] (which carries the latest
/// write ≤ `t` forward), this reads only the change *at* `t`: the per-position
/// event a reply tap is, so a position that did not fire the tap yields `None`
/// (and the dense read omits it).
pub fn store_delta_at(tile: &Tile, t: &Position, key: &Value) -> Option<Value> {
    let (written, values) = changelog(tile, key)?;
    let index = (0..written.len()).find(|i| &written.index_at(*i) == t.value())?;
    match changelog_change(values, index).into_owned() {
        Change::Replace(value) => Some(rendered_value(tile, value)),
        _ => store_value_at(tile, t, key),
    }
}

/// A store's decided positions at `row` of its enclosing level, ascending.
///
/// The positions are the collection's *keys*: a set is a collection holding nothing, so
/// the values are [`ColumnValue::Units`] and only the keys carry information.
pub fn store_decided_positions(decided: &Tile, row: usize) -> Vec<Position> {
    let Tile::DataFunction { domain, .. } = decided else {
        return Vec::new();
    };
    let (from, to) = decided.row_run(row);
    (from..to)
        .map(|i| Position::new(domain.index_at(i)))
        .collect()
}

/// The decided-position collection for a store over `rows.len()` enclosing positions, stating
/// `complete`: a row's decided set is final where the row has decided.
fn decided_positions_tile(rows: &[Vec<Position>], domain: &Extent, complete: Predicate) -> Tile {
    let mut starts = Vec::with_capacity(rows.len());
    let mut positions = Vec::new();
    for row in rows {
        starts.push(positions.len());
        positions.extend(row.iter().map(|p| p.value().clone()));
    }
    let len = positions.len();
    Tile::grouped(
        starts,
        Tile::from_values(positions, domain),
        Box::new(Tile::Scalar(ColumnValue::Units(len))),
        complete,
        BitSet::new(),
    )
}

/// Fold `key` over an **ascending** sequence of `query_positions` in a single
/// pass. Changes are visited once and the carried value is copied for each
/// answer.
///
/// Result element `i` is the fold at `query_positions[i]` under the carry policy: the
/// latest write ≤ the position (`carry_forward: true`, an accumulator carried across
/// positions that did not write `key`), or the exact-position delta (`carry_forward:
/// false`, a reply tap — `None` where the position did not write `key`). Requires
/// `changes` ascending (the render invariant) and `query_positions` ascending; the
/// cursor advances monotonically and never rewinds.
pub fn fold_changelog_key_ascending(
    tile: &Tile,
    query_positions: impl IntoIterator<Item = Position>,
    key: &Value,
    carry_forward: bool,
) -> Vec<Option<Value>> {
    let queries: Vec<Position> = query_positions.into_iter().collect();
    let Some((written, values)) = changelog(tile, key) else {
        return vec![None; queries.len()];
    };
    let n = written.len();
    let mut idx = 0usize; // next unprocessed change index (monotonic)
    // The running latest write ≤ the current query, starting at the store's base —
    // the value every key holds before its first change.
    let mut carry: Option<Value> = store_base_value(tile, key);
    let mut out = Vec::with_capacity(queries.len());
    for t in queries {
        let mut exact: Option<Value> = None;
        while idx < n {
            let position = Position::new(written.index_at(idx));
            if position > t {
                break;
            }
            carry = Some(
                changelog_change(values, idx)
                    .into_owned()
                    .apply(carry)
                    .expect("committed edits have a compatible carry"),
            );
            if !carry_forward && position == t {
                exact = carry.clone();
            }
            idx += 1;
        }
        let value = if carry_forward { carry.clone() } else { exact };
        out.push(value.map(|v| rendered_value(tile, v)));
    }
    out
}

/// The full snapshot record as of position `t`: every key's value there
/// ([`store_value_at`]), a key with neither a change `≤ t` nor a base omitted. Empty if
/// `tile` is not a store. This is the multi-key,
/// **snapshot-consistent** read — one fold yields a coherent record across all
/// keys at a single commit time, which a bank of independent per-key
/// `DataFunction` reads (the source of the read-skew divergence) cannot.
pub fn store_snapshot_at(tile: &Tile, t: &Position) -> HashMap<Value, Value> {
    tile.store_keys()
        .filter_map(|name| {
            let key = store_key(&Label::from_runtime_key(name));
            Some((key.clone(), store_value_at(tile, t, &key)?))
        })
        .collect()
}

/// `key`'s value as the store currently stands: its latest change at or below the
/// decided frontier, or the seed when the store has decided nothing. `None` only
/// where the store holds no value for `key` at all.
///
/// This is the read that asks what a variable *is*, as against
/// [`store_current`], which asks what it is at a position the store has decided.
/// A store that has decided nothing still holds its seed, and a store resumed from
/// a retired version holds that version's value there.
pub fn store_value_now(tile: &Tile, key: &Value) -> Option<Value> {
    match store_frontier(tile) {
        Some(f) => store_value_at(tile, &f, key),
        None => store_base_value(tile, key),
    }
}

/// The decided frontier and the value of `key` there. The value starts at the base
/// and includes every retained change through the frontier. Returns `None` if the
/// store has no frontier or the key has no value there ([`store_value_at`]).
/// Writers can read this snapshot while the store is still live.
pub fn store_current(tile: &Tile, key: &Value) -> Option<(Position, Value)> {
    let f = store_frontier(tile)?;
    store_value_at(tile, &f, key).map(|v| (f, v))
}

/// The tiling a store read hands out for `value_extent`, one level deeper when the value
/// is a collection.
///
/// A store holds one value per key per tick, so a collection-valued key is a map in a cell.
/// Handing its keys out as a level is what lets a consumer fold the elements directly,
/// rather than reading a column of maps something downstream has to open first.
pub(crate) fn read_tiling(position: Extent, value_extent: &Extent) -> Tiling {
    Tiling::data_function(position, Tiling::from_extent(value_extent))
}

/// The tile for [`read_tiling`]: one value per position, opened to match
/// [`Tiling::from_extent`].
pub(crate) fn read_tile(
    positions: Tile,
    values: Vec<Value>,
    value_extent: &Extent,
    domain_predicate: Predicate,
) -> Tile {
    let mut tile = Tile::data_function(
        positions,
        Box::new(stored_value_tile(values, value_extent)),
        domain_predicate,
        BitSet::new(),
    );
    tile.qualify_codomain_by_keys();
    tile
}

/// Encode a `Key ⇀ Value` map (a read set, write set, or store delta) as a
/// `Value::Function` — a collection of `key ↦ value` bindings. This is how a map
/// rides in a single tile cell: a column of these is a `Tile::Variants`
/// (row-wise, heterogeneous), so per-tick write sets and per-proposal write
/// sets can have *different* key sets without a fixed `Record` extent or a
/// `DataFunction` CSR layout. The multi-key operator and the E4 proposal
/// wrapper both use this encoding.
pub fn map_to_value(map: &HashMap<Value, Value>) -> Value {
    Value::Function(
        map.iter()
            .map(|(k, v)| crate::interpreter::FuncBinding {
                input: k.clone(),
                output: v.clone(),
            })
            .collect(),
    )
}

/// Decode a [`map_to_value`]-encoded map back to a `HashMap`.
///
/// A non-`Function` cell is `unreachable!`, not a runtime error: every map cell
/// this decodes rode a `ColumnValue::Variants` column whose extent is a
/// [`map_extent`] (`Key ⇀ Value`). The proposal tiling declares the writes field
/// as a map and the writer renders it via [`map_to_value`]. A value other
/// than a `Value::Function` would be a `Variants` cell holding something other than its
/// declared map extent — impossible by construction.
pub fn value_to_map(v: &Value) -> HashMap<Value, Value> {
    match v {
        Value::Function(bindings) => bindings
            .iter()
            .map(|b| (b.input.clone(), b.output.clone()))
            .collect(),
        other => unreachable!(
            "a Variants map cell is a Value::Function (its map_extent is Key ⇀ Value, \
             guaranteed by emit_transact_writer); got {other:?}"
        ),
    }
}

/// The extent of a `Key ⇀ Value` map cell — a [`map_to_value`] `Value::Function`
/// carried in a `Variants` column. This is a **proposal's** write set, whose keys
/// vary per decision; the store's own state is one changelog per key
/// ([`full_store_tiling`]).
fn map_extent(key_extent: &Extent, value_extent: &Extent) -> Extent {
    Extent::Function {
        domain: Box::new(key_extent.clone()),
        codomain: Box::new(value_extent.clone()),
    }
}

/// The full multi-key store tiling: a [`Tiling::Store`] step function
/// `Position ⇀ {key: value}`, whose codomain names every key the store holds
/// with that key's own value tiling. The `Store` tiling (not `DataFunction`) is what marks
/// the output as a changelog to be folded, not a function to be indexed.
///
/// `values` is one entry per store key — a mutable variable or a reply tap — under the
/// key's [`store_key`] name. Carrying each key's tiling is what lets the keys differ: a
/// single shared codomain could only describe a heterogeneous store as the union of its
/// keys' extents, which names what any key might hold rather than what each one does.
pub fn full_store_tiling(domain: Extent, values: HashMap<SmolStr, Tiling>) -> Tiling {
    Tiling::Store {
        domain,
        codomain: Box::new(Tiling::Record(values)),
    }
}

/// A **nested** induction store's store tiling: one store per enclosing position.
///
/// One store over `(enclosing, inner)` pairs does not work, for two reasons. A row's carry
/// starts at that row's seed, where one log over pairs carries the previous row's last write
/// into it, a different value whenever anything is written between the loops. And which rows
/// are complete is the collection level's own `domain_predicate`, which a predicate over pairs
/// cannot state.
pub fn nested_store_tiling(
    enclosing: Extent,
    inner: Extent,
    values: HashMap<SmolStr, Tiling>,
) -> Tiling {
    Tiling::data_function(enclosing, full_store_tiling(inner, values))
}

/// The enclosing and inner components of a pair position domain.
pub fn split_pair_domain(domain: &Extent) -> Option<(Extent, Extent)> {
    let Extent::Record(fields) = domain else {
        return None;
    };
    Some((
        fields.get(&tuple_field(0))?.clone(),
        fields.get(&tuple_field(1))?.clone(),
    ))
}

/// The accumulator at the selected row. A later row may already have its seed.
fn row_store(store: Tile, path: &[Value]) -> Option<Tile> {
    let Some((key, rest)) = path.split_first() else {
        return Some(store);
    };
    let Tile::DataFunction {
        domain, codomain, ..
    } = &store
    else {
        return None;
    };
    let row = (0..domain.len())
        .rev()
        .find(|&i| domain.index_at(i) == *key)?;
    if rest.is_empty() {
        Some(store_row(codomain, row, domain.len()))
    } else {
        row_store(last_row_group(&store, row), rest)
    }
}

/// Row `row`'s group of the level directly beneath `level`.
///
/// [`Tile::group_at`] states it for a tile read from the top; this is the same operation
/// one level down, which is how the store descent and the frontier walk step.
fn last_row_group(level: &Tile, row: usize) -> Tile {
    level
        .group_at(CurryLevel::new(1), row)
        .unwrap_or_else(|| unreachable!("row {row} is one this level holds: {level:?}"))
        .into_owned()
}

/// The last decided path across the rows, skipping rows that hold only a seed.
///
/// An induction store with no rows above it answers with a path of one component, its own frontier.
/// The path is the drive's cursor and nothing else's: it is not a tile key, so no predicate
/// is written over it.
pub fn frontier_path(store: &Tile) -> Option<Path> {
    let Tile::DataFunction {
        domain, codomain, ..
    } = store
    else {
        return Some(Path::from(vec![store_frontier(store)?.into_value()]));
    };
    let rows = domain.len();
    // Opening a row does not decide a position.
    (0..rows).rev().find_map(|i| {
        let below = if codomain.is_data_function() {
            frontier_path(&last_row_group(store, i))?.to_vec()
        } else {
            vec![store_frontier(&store_row(codomain, i, rows))?.into_value()]
        };
        Some(Path::from([vec![domain.index_at(i)], below].concat()))
    })
}

/// A source's items, keyed by the path that reaches each one.
///
/// The source arrives curried — one inner collection per row above it — which is the shape
/// that states per-row completeness. The path is rebuilt here only as the drive's own
/// cursor for picking what to run next; it is never a tile key.
///
/// `levels` is how long a path is: the row levels above the induction store's stores, then the
/// position within one. An induction store with no rows above it has one. It is the induction
/// store's own statement rather than a count of the source's levels, because an item that is itself
/// a collection carries its own levels beneath the positions, and counting those names a
/// path too deep.
///
/// Sorted, because an async source's domain arrives unordered and the drive takes
/// positions in path order. A row the source marks deleted is no item.
fn decode_source_paths(tile: &Tile, levels: usize) -> Vec<(Path, Tile)> {
    #[allow(clippy::too_many_arguments)]
    fn walk(
        level: &Tile,
        run: std::ops::Range<usize>,
        below: usize,
        complete_above: bool,
        prefix: &mut Vec<Value>,
        items: &Tile,
        out: &mut Vec<(Path, Tile)>,
    ) {
        let Tile::DataFunction {
            domain,
            codomain,
            domain_predicate,
            deleted,
            ..
        } = level
        else {
            return;
        };
        for k in run {
            // A restricted source still carries its extent's keys, the filtered ones
            // deleted. Reading them makes the drive run an item the source does not have.
            if deleted.contains(k) {
                continue;
            }
            prefix.push(domain.index_at(k));
            // Completeness is downward-closed: a path some level calls complete is
            // complete at every depth beneath it, whatever those levels state.
            let complete = complete_above || domain_predicate.contains_path(prefix);
            if below == 0 {
                // An item is a value in its own right, so its statements are restated over
                // its own paths ([`Predicate::within`]); whoever places it again qualifies
                // them by where it goes. One under a complete path is whole, and taken out
                // on its own it has no level above to read that from, so it says so itself,
                // as [`Tile::group_at`]'s group does.
                let mut item = items.select_rows(&[k]);
                item.map_level_predicates(&mut |depth, pred| match complete {
                    true => Predicate::True,
                    false => pred.within(prefix, depth),
                });
                out.push((Path::from(prefix.clone()), item));
            } else {
                let (from, to) = codomain.row_run(k);
                walk(codomain, from..to, below - 1, complete, prefix, items, out);
            }
            prefix.pop();
        }
    }
    assert!(levels > 0, "a source's path names at least a position");
    let Tile::DataFunction { domain, .. } = tile else {
        return Vec::new();
    };
    // The item column sits under the positions level, `levels` levels in. An item is one
    // row of it, and a row of a tile is a tile: an item holding a collection keeps its
    // levels rather than becoming a map in a cell, which is the shape the body's input
    // declares for it ([`body_input_tiling`]).
    let mut under = tile;
    for _ in 0..levels {
        let Tile::DataFunction { codomain, .. } = under else {
            return Vec::new();
        };
        under = codomain;
    }
    if matches!(under, Tile::Aggregation { .. } | Tile::Store { .. }) {
        return Vec::new();
    }
    let mut out = Vec::new();
    walk(
        tile,
        0..domain.len(),
        levels - 1,
        false,
        &mut Vec::new(),
        under,
        &mut out,
    );
    out.sort_by(|(a, _), (b, _)| a.cmp(b));
    // A path names one item. The two drivers resolve a repeated one differently (the
    // induction driver's map keeps the last, the transaction driver's search the first), so
    // a source delivering a surviving path twice has no single meaning here.
    debug_assert!(
        out.windows(2).all(|w| w[0].0 < w[1].0),
        "an iteration source delivered a surviving path twice: {:?}",
        out.iter().map(|(p, _)| p).collect::<Vec<_>>()
    );
    out
}

/// One enclosing position's store, projected out of a nested store's collection of them.
///
/// Every field of a vectorized store is per row the way every other tile's is, so this is
/// the ordinary row retain — which is what lets the fold, the frontier and the seed
/// machinery read a nested row with no second implementation of any of them.
pub fn store_row(store: &Tile, row: usize, rows: usize) -> Tile {
    assert!(matches!(store, Tile::Store { .. }) && row < rows && store.rows() == rows);
    store.select_rows(&[row])
}

/// The commit clock as a store domain: the `Txn` sequencing order, a `UInt` counter.
pub fn commit_clock_domain() -> Extent {
    Extent::UInt
}

/// The changelog of store key `key`: the commit ticks that wrote it, ascending, against
/// the values written there. `None` for a tile that is not a store, for a value that is
/// not a store key, and for a key outside this store's key space.
fn changelog<'a>(tile: &'a Tile, key: &Value) -> Option<(&'a Tile, &'a Tile)> {
    tile.store_changelog(&store_key_name(key)?)
}

fn changelog_change(values: &Tile, i: usize) -> Cow<'_, Change> {
    if let Some(row) = values.store_row(i) {
        let StoreRow::Edit(edit) = row else {
            unreachable!("a store history contains individual edits")
        };
        return Cow::Borrowed(edit);
    }
    Cow::Owned(Change::from_tile(values.index_at(i)))
}

/// A proposal keeps the attempt key and supplies the writes for that attempt.
pub fn proposal_stream_tiling(
    key_extent: &Extent,
    value_extent: &Extent,
    item_positions: &Extent,
) -> Tiling {
    let fields = HashMap::from([(
        F_WRITES.runtime_key(),
        Tiling::cells(map_extent(key_extent, value_extent)),
    )]);
    Tiling::data_function(attempt_domain(item_positions), Tiling::Record(fields))
}

/// The keys of one declared cell, each with its initializer or its subscription.
type CellSeed<T> = Vec<(Value, T)>;

/// A commit operator over a multi-key store `Position ⇀ (Key ⇀ Value)`,
/// fed by `n_writers` concurrent writers.
///
/// Each writer input — a proposal stream keyed by `(step, item, tick)` with
/// map-valued writes — is wired after construction via
/// [`CommitOperator::writer_input_setter`]. That ordering is what allows the
/// cycle. The driver reads the store and passes its snapshot to the body and writer.
///
/// Dispatcher morsels drive each writer. The store takes ready decisions and arbitrates their
/// proposals; a stale proposal consumes no tick and is retried against the current snapshot.
/// Reads return the published snapshot without advancing a writer.
pub struct CommitOperator {
    /// Per writer in the same slot order the driver uses to capture its snapshot.
    writer_reads: Vec<Vec<Value>>,
    taps: Vec<std::sync::Arc<TransactionReplies>>,
    outputs: Vec<crate::interpreter::dispatcher::Output>,
    /// The concrete part of the tick-0 store state (the [`Self::new`] seed, used
    /// by engine-level tests). Computed scalar keys are layered on top from
    /// `seed_ops`.
    seed: HashMap<Value, Value>,
    /// Each variable's tick-zero value is an ordinary dataflow input. A literal
    /// is constant. A computed initializer supplies its key once the value settles.
    seed_ops: Vec<CellSeed<std::sync::Arc<dyn TileOperator>>>,
    base: OperatorBase,
    writer_inputs: Vec<std::sync::Arc<OperatorSlot>>,
    /// Per writer, the keys it may write — its **static** footprint, so a
    /// conditionally-written key still counts. This is what lets the store close
    /// a key when the writers that can touch it finish, rather than only when
    /// every writer does: a key nobody can still write is final even while the
    /// store keeps committing other keys.
    writer_write_keys: Vec<Vec<Value>>,
    completion_keys: Option<Vec<Vec<Value>>>,
}

/// Graph edges for a store's per-key tick-0 operators, keyed by the store key.
impl CommitOperator {
    pub(crate) fn with_taps(
        mut self,
        taps: Vec<std::sync::Arc<TransactionReplies>>,
        outputs: Vec<crate::interpreter::dispatcher::Output>,
    ) -> Self {
        self.outputs = outputs;
        self.taps = taps;
        self
    }
    /// Create a commit operator whose store starts at `init` (the tick-0 state),
    /// holding the keys `values` names with the value tiling it gives each.
    ///
    /// `writer_write_keys[k]` is writer `k`'s **static** write footprint — every
    /// key that writer might write, whether or not it does on a given attempt.
    /// Its length is the writer count. See [`Self::writer_write_keys`].
    pub fn new(
        init: HashMap<Value, Value>,
        values: HashMap<SmolStr, Tiling>,
        writer_reads: Vec<Vec<Value>>,
        writer_write_keys: Vec<Vec<Value>>,
    ) -> Self {
        let mut op = Self::with_seed_ops(Vec::new(), values, writer_reads, writer_write_keys);
        op.seed = init;
        op
    }

    /// The driver and store use the same writer index. A read footprint is required
    /// even for a blind writer, whose list is empty. Collection initializers produce
    /// one value per variable, including for empty collections.
    pub fn with_seed_ops(
        seed_ops: Vec<(Value, std::sync::Arc<dyn TileOperator>)>,
        values: HashMap<SmolStr, Tiling>,
        writer_reads: Vec<Vec<Value>>,
        writer_write_keys: Vec<Vec<Value>>,
    ) -> Self {
        Self::with_seed_cells(
            seed_ops.into_iter().map(|seed| vec![seed]).collect(),
            values,
            writer_reads,
            writer_write_keys,
        )
    }

    pub(crate) fn with_seed_cells(
        seed_ops: Vec<CellSeed<std::sync::Arc<dyn TileOperator>>>,
        values: HashMap<SmolStr, Tiling>,
        writer_reads: Vec<Vec<Value>>,
        writer_write_keys: Vec<Vec<Value>>,
    ) -> Self {
        assert_eq!(
            writer_reads.len(),
            writer_write_keys.len(),
            "each writer has a static read footprint"
        );
        let output_tiling = full_store_tiling(commit_clock_domain(), values);
        Self {
            seed: HashMap::new(),
            seed_ops,
            base: OperatorBase::new(output_tiling),
            writer_inputs: (0..writer_write_keys.len())
                .map(|_| OperatorSlot::new())
                .collect(),
            taps: vec![],
            outputs: vec![],
            writer_reads,
            writer_write_keys,
            completion_keys: None,
        }
    }

    /// A cell's fields close together when all writers of the cell finish.
    pub(crate) fn with_completion_keys(mut self, keys: Option<Vec<Vec<Value>>>) -> Self {
        self.completion_keys = keys;
        self
    }

    /// Wire writer `k`'s input. Call after the operator is shared, so the writer
    /// can be built around a slot of the operator's store output (the cycle).
    pub fn writer_input_setter(
        &self,
        k: usize,
    ) -> impl FnOnce(std::sync::Arc<dyn TileOperator>) + use<> {
        self.writer_inputs[k].setter()
    }
}

impl TileOperator for CommitOperator {
    impl_operator_base!();

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        for (key, op) in self.seed_ops.iter().flatten() {
            visit(value_keyed(key.to_string(), &**op));
        }
        // A writer arrives through its slot after this store was built, which is
        // what makes its edge the deferred one and the cycle cuttable there.
        for (i, slot) in self.writer_inputs.iter().enumerate() {
            slot.peek(&mut |op| visit(value_late(EdgeRole::Positional(i), op)));
        }
    }

    fn subscribe(
        self: std::sync::Arc<Self>,
        _intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        let consumer = shared_consumer(consumer);

        // A missing provider is a malformed plan. A loop can take several pulls to settle
        // its value, so this store and InductionStore keep seed providers subscribed.
        // Each provider wakes the store through its seed entry when its value arrives.
        assert!(
            self.writer_reads
                .iter()
                .flatten()
                .all(|key| self.seed.contains_key(key)
                    || self.seed_ops.iter().flatten().any(|(k, _)| k == key)),
            "every static transaction read has a seed provider"
        );
        assert!(
            self.writer_write_keys.iter().flatten().all(|key| self
                .taps
                .iter()
                .any(|tap| &tap.key == key)
                || self.seed.contains_key(key)
                || self.seed_ops.iter().flatten().any(|(k, _)| k == key)),
            "every transaction write targets a cell with a seed provider or a reply tap"
        );
        let mut seed_placements = Vec::new();
        let seed_producers = self
            .seed_ops
            .iter()
            .map(|cell| {
                cell.iter()
                    .map(|(key, op)| {
                        let (seed, placement) = subscribe_seed(op, cx);
                        seed_placements.push(placement);
                        (key.clone(), seed)
                    })
                    .collect()
            })
            .collect();
        // A writer is the store's input as a pipeline breaker, so it is subscribed behind an
        // entry, as an induction store's body is: the entry stops every push from beneath before
        // a planner places the store's pipeline.
        let mut placements = Vec::new();
        let writer_producers = self
            .writer_inputs
            .iter()
            .enumerate()
            .map(|(k, slot)| {
                let input = slot.get().unwrap_or_else(|| {
                    panic!(
                        "CommitOperator: writer {k} is unwired at subscribe — either \
                         `writer_input_setter({k})` was never called"
                    )
                });
                let (entry, placement) = crate::interpreter::dispatcher::Entry::unplaced(
                    proposal_input_tiling(self.writer_inputs.len()),
                );
                let key = Projection::admitting(Predicate::point(Value::index(uint_of_row(k))));
                let consumer = crate::interpreter::notifications::restating(
                    Box::new(move |_| key.clone()),
                    Box::new(entry),
                );
                let guard = input.tiling().universal_guard();
                let producer = input.subscribe(guard, consumer, cx);
                placements.push(placement);
                producer
            })
            .collect::<Vec<_>>();
        let n = writer_producers.len();
        let base = ProducerBase::new(CommitProducer::alloc_id(), self.tiling(), self.clone(), cx);
        // Seed and writer entries all land on this store.
        let base = match placements.first() {
            Some(placement) => base.breaking(consumer, placement.clone()),
            None => base.leaf(consumer),
        };
        let producer = CommitProducer {
            checkpoint: Default::default(),
            taps: self.taps.clone(),
            outputs: self.outputs.clone(),
            base,
            seed_placements,
            writer_placements: placements,
            writer_reads: self.writer_reads.clone(),
            writer_write_keys: self.writer_write_keys.clone(),
            completion_keys: self.completion_keys.clone(),
            state: std::sync::Mutex::new(CommitState {
                live: LiveBase::default(),
                restore_pending: false,
                writer_producers,
                consumed: vec![0; n],
                writer_terminal: vec![false; n],
                published_terminal: vec![false; n],
                dirty: false,
                #[cfg(test)]
                dirty_since: None,
                unpublished: Default::default(),
                attempts: vec![None; n],
                engine: std::sync::Arc::new(std::sync::RwLock::new(CommitEngine::new(
                    self.seed.clone(),
                ))),
                seed_producers,
                breaker: BreakerState::default(),
                #[cfg(debug_assertions)]
                reported_closed: std::collections::HashSet::new(),
            }),
        };
        // A writer with no cell dependencies needs no seed delivery to start.
        if self.seed_ops.is_empty()
            || (0..n).any(|writer| producer.ready(writer, |key| self.seed.contains_key(key)))
        {
            let mut state = producer
                .state
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);

            let tile = producer.render_store(&mut state);
            state.breaker.publish(tile);
            producer.publish_replies(&state);
        }
        Box::new(producer)
    }
}

struct ReadyProposal {
    step: u64,
    item: Position,
    proposal: Effect,
    entry_accesses: Option<EntryBindings>,
}

/// The engine retains the subset of initializers that have completed.
#[derive(serde::Serialize, serde::Deserialize)]
struct CommitCheckpoint {
    attempts: Vec<Option<crate::interpreter::StoreAttempt>>,
    writer_terminal: Vec<bool>,
    // The writer can have completed more items than the store has pulled.
    // All reply taps of a writer share the same published positions.
    reply_progress: Vec<(usize, Predicate)>,
    base_count: usize,
    engine: store_parts::TransactionFrontier,
    #[cfg(debug_assertions)]
    reported_closed: std::collections::HashSet<Value>,
}

#[cfg(test)]
pub(crate) fn saved_frontier(bytes: &[u8]) -> Option<Position> {
    checkpoint::decode::<CommitCheckpoint>("store", bytes)
        .engine
        .decided
}

#[cfg(test)]
pub(crate) fn saved_attempts(bytes: &[u8]) -> Vec<Option<crate::interpreter::StoreAttempt>> {
    checkpoint::decode::<CommitCheckpoint>("store", bytes).attempts
}

#[doc(hidden)]
pub struct CommitProducer {
    checkpoint: std::sync::OnceLock<ahead::Group>,
    /// Per writer in the same slot order the driver uses to capture its snapshot.
    writer_reads: Vec<Vec<Value>>,
    taps: Vec<std::sync::Arc<TransactionReplies>>,
    outputs: Vec<crate::interpreter::dispatcher::Output>,
    base: ProducerBase,
    /// Entry placements of the seed and proposal subscriptions.
    seed_placements: Vec<crate::interpreter::dispatcher::Placement>,
    writer_placements: Vec<crate::interpreter::dispatcher::Placement>,
    /// Per writer, the keys it may write ([`CommitOperator::writer_write_keys`]),
    /// aligned with [`Self::writer_terminal`]. The two together give per-key
    /// closure: a key is closed once every writer listing it is terminal.
    writer_write_keys: Vec<Vec<Value>>,
    completion_keys: Option<Vec<Vec<Value>>>,
    state: std::sync::Mutex<CommitState>,
}
/// Each point reader owns the root at its published tick.
#[cfg(test)]
pub(crate) enum MapReference {
    Published(MapRoot),
}
#[cfg(test)]
impl MapReference {
    pub(crate) fn lookup(&self, input: &Value) -> Option<Value> {
        let Self::Published(root) = self;
        root.get(input).cloned()
    }
}

/// The tile starts at the first tick a reader still needs. Only cells changed between
/// the durable base and that tick need another value. No edit log is copied.
#[derive(Default)]
struct LiveBase {
    next: u64,
    last: Option<Position>,
    values: HashMap<Value, CellValue>,
}
impl LiveBase {
    fn advance(&mut self, engine: &CommitEngine, released: &Predicate) {
        let log = engine.transactions();
        let first = log.reclaimed_before();
        if self.next <= first {
            self.next = first;
            self.last = None;
            self.values.clear();
        }
        let offset = (self.next - first) as usize;
        for row in log.commits.range(offset..) {
            if !released.contains(&Value::UInt(self.next)) {
                break;
            }
            for (key, edit) in row {
                self.last = Some(Position::new(Value::UInt(self.next)));
                let value = match edit {
                    Change::Replace(value) => CellValue::transaction(value.clone()),
                    Change::Entries(_) => {
                        let Some(CellValue::Map(root)) =
                            self.values.get(key).or_else(|| engine.base.get(key))
                        else {
                            unreachable!("an entry edit has a map base")
                        };
                        let mut next = root.clone();
                        next.apply(edit);
                        CellValue::Map(next)
                    }
                    _ => {
                        let old = self
                            .values
                            .get(key)
                            .or_else(|| engine.base.get(key))
                            .map(CellValue::value);
                        CellValue::Whole(
                            edit.clone().apply(old).expect("a nested edit has a parent"),
                        )
                    }
                };
                self.values.insert(key.clone(), value);
            }
            self.next += 1;
        }
    }
}

struct CommitState {
    live: LiveBase,
    restore_pending: bool,
    writer_producers: Vec<Box<dyn TileProducer>>,
    /// Per writer, how many proposal-stream steps have already been processed.
    consumed: Vec<u64>,
    /// Per writer, whether its proposal stream is terminal (the writer has
    /// finished all its transactions). Store completion also requires all seeds.
    writer_terminal: Vec<bool>,
    published_terminal: Vec<bool>,
    dirty: bool,
    #[cfg(test)]
    dirty_since: Option<std::time::Instant>,
    unpublished: std::collections::VecDeque<ahead::Prefix>,
    attempts: Vec<Option<crate::interpreter::StoreAttempt>>,
    /// The projections of each cell stay subscribed until all of them have a value.
    seed_producers: Vec<CellSeed<Box<dyn TileProducer>>>,
    // shared-state-ok: the store commits writes. The fan-out retires validation ticks
    // under the engine lock once its readers have reported their pending attempts.
    engine: std::sync::Arc<std::sync::RwLock<CommitEngine>>,
    /// What the store keeps to run as a pipeline breaker.
    breaker: BreakerState,
    /// Every key a render has reported in `closed_keys`, for the check that no commit
    /// writes one afterwards.
    #[cfg(debug_assertions)]
    reported_closed: std::collections::HashSet<Value>,
}

/// Each proposal field supplies a complete column with one value per attempt.
/// The optional entry plan has one subrecord for each kind of access in the body.
fn record_field<'a>(fields: &'a HashMap<SmolStr, Tile>, name: &str) -> &'a Tile {
    match fields.get(name) {
        Some(cv) if cv.is_complete_column() => cv,
        other => unreachable!("proposal field {name} has a complete column, got {other:?}"),
    }
}

impl CommitState {
    fn install_seeds(&mut self) {
        for cell in &mut self.seed_producers {
            if cell
                .iter()
                .all(|(key, _)| self.engine.read().unwrap().base.contains_key(key))
            {
                continue;
            }
            // Keep each projection live until the whole cell can enter the snapshot.
            let values = cell
                .iter()
                .map(|(_, producer)| seed_value(&producer.get(producer.tiling().universal_guard())))
                .collect::<Option<Vec<_>>>();
            if let Some(values) = values {
                for ((key, producer), value) in cell.iter_mut().zip(values) {
                    self.engine
                        .write()
                        .unwrap()
                        .install_seed(key.clone(), value);
                    producer.release(producer.tiling().universal_guard());
                }
            }
        }
    }

    fn seeded(&self) -> bool {
        self.seed_producers
            .iter()
            .flatten()
            .all(|(key, _)| self.engine.read().unwrap().base.contains_key(key))
    }
}

impl TileProducer for CommitProducer {
    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        let state = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        self.visit_inputs_in_state(&state, visit);
    }

    fn visit_diagnostic_inputs(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) -> bool {
        let Ok(state) = try_unpoison(self.state.try_lock()) else {
            return false;
        };
        self.visit_inputs_in_state(&state, visit);
        true
    }

    fn state_info(&self) -> ProducerStateInfo {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;

        ProducerStateInfo::holding(
            state.engine.read().unwrap().held_values()
                + self.taps.iter().map(|tap| tap.held()).sum::<usize>(),
        )
    }

    fn answers_from_state(&self) -> bool {
        true
    }

    fn get_impl(&self, _projection_guard: TileGuard) -> Tile {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;

        if state.breaker.snapshot.is_none() {
            return CommitEngine::unopened().render_full_store_tile(self.tiling());
        }
        state.breaker.offer()
    }

    fn as_breaking(&self) -> Option<&dyn BreakingProducer> {
        Some(self)
    }

    fn enter_cycle(&mut self, cycle: Cycle) {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;

        cycle.bind_history(std::sync::Arc::downgrade(&state.engine));
        state.breaker.enter_cycle(cycle);
    }

    fn release_impl(&self, obsolete_guard: TileGuard) {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;

        // Read-side commit-log GC. The store sits behind a cyclic `FanOut`, so this guard is
        // the intersection of releases by drivers and other store readers. Validation
        // uses the latest tick and current entries, which survive reclamation. The reclaim
        // drops the committed versions through the last tick the meet covers from the start,
        // not through its highest point, since a tick the meet skips is still read, and so is
        // everything after it; it keeps the carry source a live position reads.
        //
        // A store's readers name its commit ticks, so a region of the store is a `Domain`
        // guard. Any other shape names nothing this store can reclaim, and ignoring it would
        // leave the store re-emitting what was released.
        let pred = match &obsolete_guard {
            TileGuard::Function(FunctionGuard::Domain(pred)) => pred,
            g if g.is_empty() => return,
            g if g.is_universal() => &Predicate::True,
            other => panic!(
                "a commit store is released by a region of its commit ticks, a `Domain` guard; \
                 got {other:?}"
            ),
        };
        let retained = state
            .breaker
            .cycle
            .as_ref()
            .and_then(|cycle| cycle.retained_tick());
        let mut engine = state.engine.write().unwrap();
        let through = engine
            .transactions()
            .positions()
            .take_while(|tick| {
                retained.is_none_or(|limit| tick.value().as_uint() <= limit)
                    && pred.contains(tick.value())
            })
            .last();
        if let Some(through) = through {
            engine.gc_released_prefix(&through);
        }
        state.live.advance(&engine, pred);
    }

    fn as_transaction_store(&self) -> Option<&CommitProducer> {
        Some(self)
    }
}
impl CommitProducer {
    fn visit_inputs_in_state(
        &self,
        state: &CommitState,
        visit: &mut dyn FnMut(&str, &dyn TileProducer),
    ) {
        for writer in &state.writer_producers {
            visit("writer", &**writer);
        }
        for (key, seed) in state.seed_producers.iter().flatten() {
            visit(&format!("seed {key}"), &**seed);
        }
    }
}

impl CommitProducer {
    /// Pull writer `k`, and answer the proposals it holds that the store has neither attempted
    /// nor taken, with the step of each and the source position of its item.
    fn new_proposals(
        &self,
        state: &mut CommitState,
        k: usize,
        changed: &mut bool,
    ) -> Vec<ReadyProposal> {
        let guard = state.writer_producers[k].tiling().universal_guard();
        let tile = state.writer_producers[k].get(guard);
        let Tile::DataFunction {
            domain,
            codomain,
            domain_predicate,
            ..
        } = tile
        else {
            return Vec::new();
        };
        // A writer is terminal once its proposal stream is — every transaction has been
        // emitted and (by the retry/advance protocol) committed. Monotonic: writers don't
        // un-finish, so latch with `|=` rather than `=` (a transient non-`True` pull after
        // terminality must not un-set it — the store's terminality gates output convergence).
        state.writer_terminal[k] |= domain_predicate.is_true();
        if let Some(tap) = self
            .taps
            .iter()
            .find(|tap| self.writer_write_keys[k].contains(&tap.key))
            && !state.writer_terminal[k]
        {
            *changed |= tap.progress.include(&finished_items(&domain_predicate));
        }
        // The optional column carries the map entries the writer observed.
        let Tile::Record { mut fields, absent } = *codomain else {
            unreachable!(
                "the proposal stream's codomain is a record of writes and optional entry accesses \
                 (proposal_stream_tiling); got a non-Record codomain"
            );
        };
        crate::interpreter::tile_operators::assert_no_absent_cells(&absent);

        let mut writes = fields
            .remove(&F_WRITES.runtime_key())
            .expect("a proposal has a writes field");

        let entries_name = F_ENTRY_ACCESSES.runtime_key();
        let entries = fields
            .contains_key(&entries_name)
            .then(|| record_field(&fields, &entries_name));
        // The proposal tile is an offset window: its domain carries the absolute step values
        // (the writer compacts its released prefix), so read the step from the domain column
        // and index the codomain by column position `j`. `consumed[k]` is the absolute count of
        // steps already attempted — a step value, not a column position.
        (0..domain.len())
            .filter_map(|j| {
                let AttemptKey { step, item, tick } = AttemptKey::at(&domain, j);
                if step < state.consumed[k] {
                    return None; // attempted on an earlier pull (below the live edge)
                }
                let snapshot = Position::new(Value::UInt(tick));
                Some(ReadyProposal {
                    step,
                    item,
                    proposal: {
                        let Tile::Scalar(ColumnValue::Variants(column)) = &mut writes else {
                            unreachable!("a nonempty proposal carries native writes")
                        };
                        let Value::Store(row) = &mut column[j] else {
                            unreachable!("a proposal has a store row")
                        };
                        let StoreRow::Writes(changes) = row.as_mut() else {
                            unreachable!("each proposal carries a write set")
                        };
                        Effect {
                            snapshot,
                            writes: std::mem::take(changes),
                        }
                    },
                    entry_accesses: entries.map(|column| EntryDecision::decode(column.index_at(j))),
                })
            })
            .collect()
    }

    /// Release validated proposals through step `step` of writer `k`.
    fn release_steps(&self, state: &mut CommitState, k: usize, step: u64) {
        state.writer_producers[k].release(TileGuard::Function(FunctionGuard::Domain(
            attempt_prefix(step),
        )));
    }

    /// Check a commit of writer `k`'s that wrote `written`.
    #[cfg(debug_assertions)]
    fn debug_assert_committed(&self, state: &CommitState, k: usize, written: &[Value]) {
        debug_assert!(
            written
                .iter()
                .all(|w| self.writer_write_keys[k].contains(w)),
            "a committed write stays inside its writer's declared footprint: writer {k} wrote \
             {written:?}, declaring {:?}",
            self.writer_write_keys[k]
        );
        debug_assert!(
            written.iter().all(|w| !state.reported_closed.contains(w)),
            "no commit writes a key the store has reported closed: writer {k} wrote \
             {written:?}, closed {:?}",
            state.reported_closed
        );
    }

    /// Expose staged item rows only after the corresponding store snapshot.
    fn publish_replies(&self, state: &CommitState) {
        if let Some(Tile::Store { closures, .. }) = &state.breaker.snapshot {
            let end = closures.at(0);
            for tap in &self.taps {
                tap.publish(end.terminal || end.closed_keys.contains(&tap.key));
            }
        }
    }

    /// A final value needs a current value and the end of every writer of the cell.
    /// The store also waits for seeds needed to reconstruct earlier ticks.
    fn render_store(&self, state: &mut CommitState) -> Tile {
        let mut store = {
            let engine = state.engine.read().unwrap();
            let live =
                (state.live.next > engine.transactions().reclaimed_before()).then_some(&state.live);
            store_tile(&[(Vec::new(), &engine)], self.tiling(), false, live)
        };
        let keys = store
            .store_keys()
            .map(|name| store_key(&Label::from_runtime_key(name)))
            .collect::<Vec<_>>();
        if let Tile::Store {
            closures, attempts, ..
        } = &mut store
        {
            attempts.clone_from(&state.attempts);
            let terminal = state.seeded() && state.writer_terminal.iter().all(|&t| t);
            // A cell closes once it has a value and all its writers have finished.
            // A reply tap has no seed and can close without a write.
            let mut closed: Vec<Value> = Vec::new();
            let completion_keys = self
                .completion_keys
                .as_ref()
                .unwrap_or(&self.writer_write_keys);
            for k in completion_keys.iter().flatten().chain(&keys) {
                let done = completion_keys
                    .iter()
                    .zip(&state.writer_terminal)
                    .all(|(keys, &t)| t || !keys.contains(k));
                if done
                    && (state.engine.read().unwrap().base.contains_key(k)
                        || self.taps.iter().any(|tap| &tap.key == k))
                    && !closed.contains(k)
                {
                    closed.push(k.clone());
                }
            }
            #[cfg(debug_assertions)]
            state.reported_closed.extend(closed.iter().cloned());

            *closures =
                crate::interpreter::StoreClosures::Uniform(crate::interpreter::StoreClosure {
                    terminal,
                    closed_keys: closed,
                });
        }
        debug_assert!(
            store.check_from(self.tiling()),
            "rendered store tile does not match the full-store tiling"
        );
        store
    }

    /// Pull writer `k` and answer each decision it brings that the store has not attempted, with
    /// its proposal step and its item's position, in step order. The store validates the writer's
    /// static reads even when the write set is empty. The take releases nothing.
    fn take(&self, state: &mut CommitState, k: usize, changed: &mut bool) -> Vec<ReadyProposal> {
        self.new_proposals(state, k, changed)
            .into_iter()
            .inspect(|ready| {
                debug_assert!(
                    state
                        .engine
                        .read()
                        .unwrap()
                        .decided_watermark()
                        .as_ref()
                        .is_some_and(|frontier| &ready.proposal.snapshot <= frontier),
                    "a dispatched proposal reads a published snapshot, never a future frontier"
                );
                state.consumed[k] = decision_position(Some(ready.step));
            })
            .collect()
    }

    /// Record every validation outcome and release its proposal step.
    fn commit_ready(&self, state: &mut CommitState, k: usize, decisions: Vec<ReadyProposal>) {
        debug_assert!(
            self.ready(k, |key| state.engine.read().unwrap().base.contains_key(key)),
            "a proposal requires every cell its writer reads or writes to be initialized"
        );
        #[cfg(debug_assertions)]
        {
            let mut items = std::collections::HashSet::new();
            for ReadyProposal { item, .. } in &decisions {
                debug_assert!(
                    items.insert(item),
                    "writer {k}'s attempt decides each item once: {item} is decided twice"
                );
            }
        }
        let mut stale = false;
        for ReadyProposal {
            step,
            item,
            mut proposal,
            entry_accesses,
        } in decisions
        {
            debug_assert!(
                !stale,
                "writer {k} submitted {item} before retrying its rejected proposal"
            );
            #[cfg(debug_assertions)]
            let written: Vec<Value> = proposal.writes.keys().cloned().collect();
            let snapshot = proposal.snapshot.clone();
            let replies: Vec<_> = self
                .taps
                .iter()
                .filter_map(|tap| {
                    proposal.writes.remove(&tap.key).map(|change| {
                        let Change::Replace(value) = change else {
                            unreachable!("a reply writes one value")
                        };
                        (tap, value)
                    })
                })
                .collect();
            let committed = matches!(
                state.engine.write().unwrap().attempt_static(
                    &self.writer_reads[k],
                    proposal,
                    entry_accesses
                ),
                CommitOutcome::Committed { .. }
            );
            #[cfg(debug_assertions)]
            if committed {
                self.debug_assert_committed(state, k, &written);
            }
            if committed {
                for (tap, value) in replies {
                    tap.stage(&item, value);
                }
                if let Some(tap) = self
                    .taps
                    .iter()
                    .find(|tap| self.writer_write_keys[k].contains(&tap.key))
                {
                    tap.progress.decide(&item);
                }
            }
            stale = !committed;
            state.attempts[k] = Some(crate::interpreter::StoreAttempt {
                step,
                item,
                snapshot,
                committed,
            });
            self.release_steps(state, k, step);
        }
    }
}

/// A seed stream's value for each row it seeds.
///
/// `levels_above` is how many collection levels stand above the induction store's stores, so it is
/// how many components of a path name a row. An induction store with none is one store over the
/// whole extent, and the whole tile is its one seed, at the empty path. An induction store with
/// rows has a seed that is a morphism of the enclosing position, compiled against the
/// enclosing positions, so its tile is keyed by those rows and every row has one whether or not
/// its inner loop runs a position.
///
/// A seed a pull does not carry is absent rather than reported: the row it would open
/// opens on a later pull instead, which is the same thing a row the drive has not reached
/// does.
fn decode_row_seeds(tile: &Tile, levels_above: usize) -> Vec<(Path, Value)> {
    if levels_above == 0 {
        return seed_value(tile)
            .map(|value| (Path::default(), value))
            .into_iter()
            .collect();
    }
    // A seed holding a collection still arriving is part of a value, not one: the row opens
    // once it is whole, as it does once a missing seed arrives.
    decode_source_paths(tile, levels_above)
        .into_iter()
        .filter_map(|(row, value)| seed_value(&value).map(|value| (row, value)))
        .collect()
}

/// A nested store's output tiling: one [`Tile::Store`] per row of `enclosing`, under the
/// levels `standing` leaves above it.
///
/// The standing levels stand above the induction store: a nest three deep is this same induction
/// store replicated per row of the loop around it, not an induction store that counts its own
/// depth. `pair_domain` is the `(enclosing, inner)` domain the driver sequences positions in; the
/// store splits it, keeping the enclosing component as the collection level above it.
pub fn nested_engines_tiling(
    standing: &Tiling,
    depth: usize,
    pair_domain: &Extent,
    values: HashMap<SmolStr, Tiling>,
) -> Tiling {
    let (enclosing, inner) = split_pair_domain(pair_domain).unwrap_or_else(|| {
        panic!("a nested store sequences its positions as pairs, got {pair_domain}")
    });
    with_values_at(
        standing,
        CurryLevel::new(depth),
        nested_store_tiling(enclosing, inner, values),
    )
}

/// A **position-driven induction store** (a `mut` loop accumulator, plain or with
/// a conditional write `if p: total += x`) built on the same [`CommitEngine`] +
/// [`Tile::Store`] changelog machinery as the concurrent [`CommitOperator`], but
/// driven by *iteration position* rather than by concurrent proposals.
///
/// There is exactly one writer, visiting each iteration position once in order: no proposals, no
/// conflicts, no retries. The store is the *consuming* half of the recurrence — it reads the body's
/// decision record `{writes, __to_<defer>*}` ([`decision_at_index`] decodes each write's `` `fired
/// ``/`` `idle `` tag) and [`step`](CommitEngine::step)s the engine, appending a change of the
/// writes that fire and **carrying** where none does (no change; each value inherits). Its cycle
/// partner [`InductionDriver`] produces the body's `(prev…, item)` input from the changelog this
/// store emits, read back through a `FanOut::new_cyclic` — so the accumulator crosses between them
/// as a tile, like every other operator-to-operator value.
///
/// A plain (unconditional) `mut` loop writes at every position (a dense changelog); a
/// conditional write is sparse in position space (a position where it is idle appends
/// nothing to its changelog) while the frontier still tracks the whole extent.
pub struct InductionStore {
    /// The writer body `` λ (prev…, item) → {writes(, __to_<defer>…)} ``,
    /// compiled around an [`InductionDriver`]. Filled after construction through
    /// [`body_input_setter`](Self::body_input_setter): the body reads the driver,
    /// which reads this store back through the cycle, so it cannot exist yet
    /// when the store is built.
    body_input: std::sync::Arc<OperatorSlot>,
    /// Keys written, in decision-`writes` order: the accumulator mutable variables, then
    /// any reply-tap (`__to_<defer>`) keys.
    write_keys: Vec<Value>,
    /// The last position a predecessor store reached, or `None` for one starting
    /// from the beginning of its source.
    resumed_after: Option<Position>,
    /// Reply-tap decision fields, appended to each write set (see
    /// [`body_decision_at`]). Empty for a store with no feed.
    tap_fields: Vec<SmolStr>,
    /// Each accumulator has one seed per enclosing row. A flat store opens at the empty
    /// path. The driver reads the initial value from the store, so a first iteration
    /// that writes nothing carries the same value the body read.
    seed_ops: Vec<(Value, std::sync::Arc<dyn TileOperator>)>,
    base: OperatorBase,
}

impl InductionStore {
    /// Assemble an induction store over `output_tiling` — a collection level per row above
    /// its stores, which [`full_store_tiling`] and [`nested_engines_tiling`] build.
    ///
    /// `seed_ops` gives each accumulator's value before any position, keyed by the row it
    /// opens; `write_keys` follows the commit store's writer convention, the accumulators
    /// followed by tap keys. `resumed_after` is where a predecessor store stopped, which
    /// only an induction store with no rows above it has.
    pub fn new(
        seed_ops: Vec<(Value, std::sync::Arc<dyn TileOperator>)>,
        write_keys: Vec<Value>,
        tap_fields: Vec<SmolStr>,
        output_tiling: Tiling,
        resumed_after: Option<Position>,
    ) -> Self {
        assert!(
            resumed_after.is_none() || !output_tiling.is_data_function(),
            "an induction store with rows above it does not resume: the store around it is what \
             hands its variables on"
        );
        Self {
            body_input: OperatorSlot::new(),
            write_keys,
            tap_fields,
            seed_ops,
            base: OperatorBase::new(output_tiling),
            resumed_after,
        }
    }

    /// Install the decision body, which reads this store back through the cyclic
    /// `FanOut` — the same late wiring [`CommitOperator::writer_input_setter`]
    /// performs, and for the same reason.
    pub fn body_input_setter(&self) -> impl FnOnce(std::sync::Arc<dyn TileOperator>) + use<> {
        self.body_input.setter()
    }
}

impl TileOperator for InductionStore {
    impl_operator_base!();

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        for (key, op) in &self.seed_ops {
            visit(value_keyed(key.to_string(), &**op));
        }
        self.body_input
            .peek(&mut |op| visit(value_late(EdgeRole::Named("body"), op)));
    }

    fn subscribe(
        self: std::sync::Arc<Self>,
        _intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        // Forward body progress to this store's consumer. The body's input is the driver,
        // which forwards the loop source's arrivals, so a downstream reader is notified of an
        // async source's incremental delivery and reads the store again.
        let consumer = shared_consumer(consumer);

        let body_op = self
            .body_input
            .get()
            .expect("InductionStore: the decision body must be wired before subscription");
        // The body is the store's input as a pipeline breaker: the entry in front of it queues
        // what a pipeline beneath pushes for the store's pipeline once a planner places it, and
        // stops every push before then.
        let (entry, placement) =
            crate::interpreter::dispatcher::Entry::unplaced(body_op.tiling().clone());
        let body_producer = body_op.clone().subscribe(
            body_op.tiling().universal_guard(),
            crate::interpreter::notifications::through_values(
                CurryLevel::new(body_op.tiling().levels()),
                Box::new(entry),
            ),
            cx,
        );
        // A seed stays subscribed rather than being drained here: it is ordinary dataflow, so a
        // seed computed from a loop settles over as many pulls as that loop takes, and the
        // pull it settles on is the one that opens the store. Draining at subscribe
        // instead bounds a seed by how many positions its input can deliver before the
        // runtime has started. The store reads a seed by pull at a step. Each seed is
        // subscribed behind an entry that wakes the store when its seed changes.
        let mut seed_placements = Vec::new();
        let seed_producers = self
            .seed_ops
            .iter()
            .map(|(key, op)| {
                let (seed, placement) = subscribe_seed(op, cx);
                seed_placements.push(placement);
                (key.clone(), seed)
            })
            .collect();
        let mut base = ProducerBase::new(
            InductionStoreProducer::alloc_id(),
            self.tiling(),
            self.clone(),
            cx,
        )
        .breaking(consumer, placement);
        if let Some(position) = &self.resumed_after {
            base.inherit_release(domain_prefix_over(
                vec![position.value().clone()],
                &path_levels(self.tiling()),
            ));
        }
        Box::new(InductionStoreProducer {
            base,
            seed_placements,
            resumed_after: self.resumed_after.clone(),
            write_keys: self.write_keys.clone(),
            tap_fields: self.tap_fields.clone(),
            state: std::sync::Mutex::new(InductionState {
                seed_producers,
                complete_rows: vec![Predicate::False; self.tiling().levels() + 1],
                // Each store holds its accumulators' seeds as its own, so the changelog is
                // self-describing: `read_as_of`/`store_value_at` fold to the seed below
                // the first change (a leading carry) without an external default. The
                // changelog is keyed by the iteration positions themselves — the seed is
                // its base, not a position of it. A store that resumes is decided
                // strictly below the position it resumes at; one that starts with its
                // source is decided nowhere.
                engines: store_parts::EngineTree::new(Engines::unopened(self.tiling())),
                body_producer,
                breaker: BreakerState::default(),
                #[cfg(debug_assertions)]
                stepped_through: None,
            }),
        })
    }
}

/// An [`InductionStoreProducer`]'s state as a checkpoint copies it out.
#[derive(serde::Serialize, serde::Deserialize)]
struct InductionStoreCheckpoint {
    engines: store_parts::Shape,
    #[cfg(debug_assertions)]
    stepped_through: Option<Path>,
}

/// An induction store with accumulator state and dispatcher-run control.
pub struct InductionStoreProducer {
    base: ProducerBase,
    /// Per seed stream, the placement of the entry it is subscribed behind, which a planner sets
    /// to this store's pipeline.
    seed_placements: Vec<crate::interpreter::dispatcher::Placement>,
    /// The last position a predecessor store reached, which this one's store is decided
    /// through from the moment it opens. Only an induction store with no rows above it resumes —
    /// a nested store opens each row undecided.
    resumed_after: Option<Position>,
    write_keys: Vec<Value>,
    tap_fields: Vec<SmolStr>,
    state: std::sync::Mutex<InductionState>,
}
struct InductionState {
    /// Per accumulator key, the per-row seed stream. An induction store with no rows above it has
    /// one row, the empty path, so its seed arrives there.
    seed_producers: Vec<(Value, Box<dyn TileProducer>)>,
    /// Completion at each level of the decision stream, outermost first. Stores
    /// retain the positions they stepped alongside the completion reported by the body.
    complete_rows: Vec<Predicate>,
    /// One engine per store, nested one level per collection level above it. An induction store
    /// with no rows above it is [`Engines::Store`]; a nested one is [`Engines::Rows`],
    /// each row holding its own seed and changelog rather than a share of one flat log.
    engines: store_parts::EngineTree,
    body_producer: Box<dyn TileProducer>,
    /// What the store keeps to run as a pipeline breaker.
    breaker: BreakerState,
    /// The highest path this induction store has stepped, for the check that rows open in
    /// ascending path order and never reopen. Survives [`Engines::remove_covered`], which
    /// moves [`decided_path`](InductionStoreProducer::decided_path) back when it drops the rows it names.
    #[cfg(debug_assertions)]
    stepped_through: Option<Path>,
}

impl InductionStoreProducer {
    /// The store at `row`, opened at `seed` if this is the pull that reaches it.
    ///
    /// Every store opens here, whatever its depth: `resumed_after` is a position of the one
    /// store at the empty path, and a store under a row does not resume, so it is `None`
    /// wherever `row` names one.
    fn open_at(&self, state: &mut InductionState, row: &Path, seed: &HashMap<Value, Value>) {
        debug_assert!(
            row.is_empty() || self.resumed_after.is_none(),
            "an induction store with rows above it does not resume, so its rows open undecided; \
             row {row:?} would open at {:?}",
            self.resumed_after
        );
        let resumed_after = self.resumed_after.clone();
        state.engines.open(row, &mut || {
            CommitEngine::seeded_at(resumed_after.clone(), seed.clone())
        })
    }

    /// The region of the body's decisions this store has consumed, as the guard that
    /// names it.
    ///
    /// A **prefix of the path**, because that is what a sequential drive delivers and so
    /// what has been consumed: the enclosing positions before the head entirely, and within the
    /// head row everything up to its last decided position. Saying it as a `Codomain`
    /// instead would claim that prefix in *every* row, including rows that have delivered
    /// nothing — and a release is a promise never to ask again.
    fn consumed_guard(&self, decided: &Path) -> TileGuard {
        domain_prefix_over(decided.to_vec(), &path_levels(self.tiling()))
    }

    /// Release the seed streams through `decided`, whose rows are open and so read no seed
    /// again.
    ///
    /// A nested store retains an opened row's seed in its engine. Once the driver
    /// reaches a row, it cannot need another seed at or before that row.
    fn release_seeds_through(&self, state: &mut InductionState, decided: &Path) {
        let Some((row, _)) = decided.split_position().filter(|(row, _)| !row.is_empty()) else {
            return;
        };
        for (_, producer) in &mut state.seed_producers {
            let levels = path_levels(producer.tiling());
            producer.release(domain_prefix_over(row.to_vec(), &levels));
        }
    }

    /// The last decided position across all rows, or `None` before the first decision.
    ///
    /// The driver advances in order. A later row can already hold its seed,
    /// but only a decided position advances the cursor.
    fn decided_path(&self, state: &InductionState) -> Option<Path> {
        fn walk(at: &Engines) -> Option<Vec<Value>> {
            match at {
                Engines::Store(engine) => {
                    Some(vec![engine.as_ref()?.decided_watermark()?.value().clone()])
                }
                Engines::Rows(rows) => rows.iter().rev().find_map(|(row, below)| {
                    let mut path = vec![row.clone()];
                    path.extend(walk(below)?);
                    Some(path)
                }),
            }
        }
        walk(state.engines.root()).map(Path::from)
    }

    /// Each row's value before any of its positions, read from the per-key seed streams.
    ///
    /// A flat store takes one seed at the empty path. A nested store takes one
    /// seed per enclosing row, including rows with no inner positions.
    ///
    /// All keys must have settled before a row opens. A literal can arrive before
    /// a second seed computed by a loop.
    fn row_seeds(
        &self,
        state: &mut InductionState,
        ready: &mut [Predicate],
    ) -> HashMap<Path, HashMap<Value, Value>> {
        let levels_above = self.tiling().levels();
        let keys = state.seed_producers.len();
        let mut seeds: HashMap<Path, HashMap<Value, Value>> = HashMap::new();
        for (key, producer) in &mut state.seed_producers {
            let tile = producer.get(producer.tiling().universal_guard());
            for (level, at) in ready.iter_mut().enumerate() {
                *at = at.intersect(&tile.completion_at(CurryLevel::new(level)));
            }
            for (row, value) in decode_row_seeds(&tile, levels_above) {
                let at = seeds.entry(row.clone()).or_default();
                match at.get(key) {
                    Some(first) => debug_assert_eq!(
                        *first, value,
                        "a row has one seed: every position under row {row:?} carries the \
                         same seed for {key}"
                    ),
                    None => {
                        at.insert(key.clone(), value);
                    }
                }
            }
        }
        seeds.retain(|_, at| at.len() == keys);
        seeds
    }

    /// The delta a decision applies: the writes and the taps that fire.
    ///
    /// An idle write or tap is omitted, so its per-position read skips that position; a
    /// position that fires nothing appends nothing at all, and each accumulator holds from
    /// the seed or its latest earlier change.
    fn write_set(&self, writes: Vec<Option<Value>>) -> Option<HashMap<Value, Value>> {
        debug_assert_eq!(
            writes.len(),
            self.write_keys.len(),
            "the decision's write set aligns with the store's write keys"
        );
        let delta: HashMap<Value, Value> = self
            .write_keys
            .iter()
            .cloned()
            .zip(writes)
            .filter_map(|(key, value)| value.map(|v| (key, v)))
            .collect();
        (!delta.is_empty()).then_some(delta)
    }

    /// One step of the store: read the seeds and the body, open the rows and decide the
    /// positions the body has decided, release what the store has consumed, and render the
    /// store. A dispatcher consume makes as many steps as its morsel requires.
    fn step(&self, state: &mut InductionState) -> Tile {
        // The flat store opens as soon as its seed is available. Enclosing positions
        // identify nested stores, so their seeds stay keyed by row.
        let mut seeds_ready = vec![Predicate::True; self.tiling().levels()];
        let row_seeds = match state.engines.root() {
            Engines::Store(Some(_)) => HashMap::new(),
            _ => self.row_seeds(state, &mut seeds_ready),
        };
        if let Some(seed) = row_seeds.get(&Path::default()) {
            let seed = seed.clone();
            self.open_at(state, &Path::default(), &seed);
            // The seed is read once, at the store's opening, so it is released there.
            for (_, producer) in &mut state.seed_producers {
                producer.release(producer.tiling().universal_guard());
            }
        }
        if matches!(state.engines.root(), Engines::Store(None)) {
            return self.render_store(state);
        }
        let body_tile = state
            .body_producer
            .get(state.body_producer.tiling().universal_guard());
        // The driver reads the first carry from the store. A complete seed opens
        // its row even before the body has produced its first decision.
        for (row, seed) in &row_seeds {
            if !row.is_empty() && state.engines.root().get(row).is_none() {
                self.open_at(state, row, seed);
            }
        }
        // Consume the body's decisions **in ascending position order**, starting past
        // the last position decided and stopping at the first the body has not
        // decided. The next position need not be the next integer: a restricted loop
        // source skips the extent positions its filter excluded, and the store
        // decides only the positions it iterates. The decision gates commit (append
        // the change) vs carry (`step(_, None)` — the value inherits from the seed
        // or the latest earlier change). The driver emits one position per pull, so
        // this normally steps once; consuming a run costs nothing extra and keeps
        // the store's rule independent of that rate.
        let started_at = self.decided_path(state);
        // A decision names the store it belongs to and the position within it, as the path
        // down the levels the recurrence is indexed by. An induction store with no rows above it
        // has paths of one component, which is the whole of that statement at depth zero:
        // one store, at the empty path.
        let Some((body_tile, decisions)) = whole_decisions(&body_tile) else {
            return self.render_store(state);
        };
        let mut waiting_for_seed = false;
        for (path, idx) in decided_paths(&body_tile) {
            let Some((rows, inner)) = path.split_position() else {
                unreachable!("a decision's path names a store and a position in it")
            };
            let (row, inner) = (Path::from(rows.to_vec()), Position::new(inner.clone()));
            let engine = state.engines.entry(&row);
            if engine
                .as_deref()
                .and_then(CommitEngine::decided_watermark)
                .is_some_and(|d| inner <= d)
            {
                continue;
            }
            // Carry writes lead, taps follow (the layout `build_induction_store_single`
            // sets). A position applies the writes and the taps that fire on its route; an
            // idle one is omitted from the delta, so its per-position read (`store_delta_at`)
            // skips this position. A position that fires nothing carries every accumulator.
            let Some(writes) =
                decision_at_index(&decisions, idx, &self.write_keys, &self.tap_fields)
            else {
                break;
            };
            // The seed pass opens every ready row. A first carry must wait for its seed.
            let Some(mut engine) = engine else {
                waiting_for_seed = true;
                break;
            };
            #[cfg(debug_assertions)]
            {
                debug_assert!(
                    state
                        .stepped_through
                        .as_ref()
                        .is_none_or(|high| path > *high),
                    "an induction store steps its decisions in ascending path order and never \
                     reopens a row: stepping {path:?} at or below {:?}, the highest path already \
                     stepped",
                    state.stepped_through
                );
                state.stepped_through = Some(path.clone());
            }
            let write_set = self.write_set(writes);
            engine.step(inner.clone(), write_set);
            debug_assert_eq!(
                engine.decided_watermark().as_ref(),
                Some(&inner),
                "a step at position {inner} advances the row's watermark to it"
            );
            // The body can omit the entire released prefix on the next pull, including
            // gaps before the first key. Keep the same prefix within this row so a later
            // statement about the suffix can close it.
            let Tiling::Store { domain, .. } = self.tiling().values_at(CurryLevel::new(row.len()))
            else {
                unreachable!("the enclosing row selects an induction store")
            };
            let levels = path_levels(self.tiling());
            let prefix = Predicate::qualified(
                Predicate::exactly(&row),
                Predicate::at_or_below_in(inner.value().clone(), domain),
            );
            let positions = state
                .complete_rows
                .last_mut()
                .expect("a store has positions");
            *positions = positions.union(&prefix);
            // The release names every row before this one whole at each level above, rows
            // before the first key included, because the drive is sequential and has run them
            // all ([`Self::decided_path`]). The body can then omit them, so they are complete
            // here for the same reason.
            for (level, key) in row.iter().enumerate() {
                let earlier = Predicate::qualified(
                    Predicate::exactly(&row[..level]),
                    Predicate::below_in(key.clone(), &levels[level]),
                );
                state.complete_rows[level] = state.complete_rows[level].union(&earlier);
            }
        }
        // Reclaim the decisions just consumed. This release travels back through
        // the body to the driver, which compacts its emitted window and releases
        // the loop source in turn — the whole reclamation chain, on ordinary
        // edges.
        // A consuming nested store also releases its body by whole rows (below).
        let by_rows = matches!(state.engines.root(), Engines::Rows(_));
        if let Some(decided) = self.decided_path(state)
            && Some(&decided) != started_at.as_ref()
        {
            state.body_producer.release(self.consumed_guard(&decided));
            self.release_seeds_through(state, &decided);
        }
        if waiting_for_seed {
            return self.render_store(state);
        }
        // The body says what is complete at every level of its decision stream, and the
        // store publishes each level on its own so a read can answer a row as a whole. Every
        // level is read: a standing level's rows are not the induction store's, the loop around a
        // standing level waits on that level's own last row, and the innermost level is the
        // positions a store will gain no more of.
        //
        // The outermost level saying `True` is what closes the store's domain (`terminal`),
        // so a settled read resolves: a level's predicate means complete at every depth
        // beneath it. Each row's watermark in `frontier` stays where it is, spanning a
        // trailing run of carries, so `store_frontier` does not undercount to the latest
        // change position when the tail is all carry. The driver closes its body-input domain
        // once a complete source has been fully emitted, and that rides the body chain down to
        // here.
        for level in 0..state.complete_rows.len() {
            let level_at = CurryLevel::new(level);
            if !matches!(body_tile.values_at(level_at), Tile::DataFunction { .. }) {
                continue;
            }
            let ready = seeds_ready.get(level).cloned().unwrap_or_else(|| {
                seeds_ready
                    .last()
                    .map_or(Predicate::True, |rows| rows.descend(1))
            });
            state.complete_rows[level] = state.complete_rows[level]
                .union(&body_tile.completion_at(level_at).intersect(&ready));
        }
        // A row whose keys the level beneath states complete in full is complete: the body states
        // a row's last position, and the level beneath it whole, before the level above learns
        // the row has ended, and a release of the row whole then leaves the store no step that
        // would read that.
        // A statement through a row's last position is not `True`: the stepped prefix
        // (`Predicate::at_or_below_in`) and the body's statement leave out the positions past the
        // level's extent. A row is therefore whole where its stated keys cover that extent.
        for level in (0..state.complete_rows.len().saturating_sub(1)).rev() {
            let extent = self
                .tiling()
                .values_at(CurryLevel::new(level + 1))
                .domain_extent();
            let whole = state.complete_rows[level + 1].rows_whole_beneath_in(extent.as_ref());
            state.complete_rows[level] = state.complete_rows[level].union(&whole);
        }
        state.complete_rows[0].close_over_tags(state.body_producer.tiling());
        // Reading a terminal body stream as "the whole extent is decided" rests on the loop
        // above having consumed all of it. That loop stops at the first position it cannot
        // decode as a decision, so a terminal stream with an undecodable row and decisions
        // past it would close the frontier early and drop them without a sound. The check
        // reads paths, since an inner position repeats across rows; `decided_paths` is in
        // drive order, so the first past the cursor is the lowest. It re-reads every decision,
        // and runs on each step while the body is terminal and not yet released whole, which is
        // one step once every decision is stepped.
        //
        // A terminal body whose every decision is stepped offers nothing more, so the store
        // releases it whole. Its release through the decided path alone never names a position
        // the loop's source filtered out, and a dispatcher's finish checks that the body has
        // released every morsel the store consumed.
        let seeds_complete = seeds_ready.first().is_none_or(Predicate::is_true);
        if seeds_complete
            && body_tile.is_terminal()
            && !state.body_producer.obsolete_guard().is_universal()
        {
            let through = self.decided_path(state);
            let undecided = decided_paths(&body_tile)
                .into_iter()
                .map(|(path, _)| path)
                .find(|path| through.as_ref().is_none_or(|d| path > d));
            debug_assert!(
                undecided.is_none(),
                "induction store: the body's decision stream is terminal but still decides \
                 {undecided:?}, past the watermark {through:?}"
            );
            if undecided.is_none() {
                state
                    .body_producer
                    .release(state.body_producer.tiling().universal_guard());
            }
        }
        // Release each complete enclosing row after consuming its decisions.
        if by_rows {
            let through = self.decided_path(state);
            let unstepped: Vec<Path> = decided_paths(&body_tile)
                .into_iter()
                .map(|(path, _)| path)
                .filter(|path| through.as_ref().is_none_or(|decided| path > decided))
                .collect();
            let rows: Vec<TileGuard> = (0..state.complete_rows.len() - 1)
                .filter_map(|level| {
                    let complete = &state.complete_rows[level];
                    debug_assert!(
                        unstepped
                            .iter()
                            .all(|path| !complete.contains_path(&path[..=level])),
                        "induction store: the body calls rows complete that still decide \
                         positions past the watermark {through:?}: {unstepped:?}"
                    );
                    let rows = unstepped.iter().fold(complete.clone(), |rows, path| {
                        match Projection::of_path(&path[..=level]) {
                            Projection::Keys { keys, .. } => rows.minus(&keys),
                            other => unreachable!("a path's projection names its keys: {other:?}"),
                        }
                    });
                    (!rows.is_false()).then(|| {
                        CurryLevel::new(level)
                            .wrap_guard(TileGuard::Function(FunctionGuard::Domain(rows)))
                    })
                })
                .collect();
            if !rows.is_empty() {
                state.body_producer.release(TileGuard::flatten_or(rows));
            }
        }
        // The body states complete positions that hold no decision: positions the loop's source
        // filtered out, and keys a live source calls complete and never delivers. Nothing is
        // left to decide there, so the store releases them as it releases a decided position,
        // whether or not a later position is decided; a position that still holds a decision
        // the store has not stepped stays held. A store with rows above it releases by rows
        // instead, while consuming (above), and its drive states read-past positions only where
        // it has none.
        if matches!(state.engines.root(), Engines::Store(_)) {
            let level = state.complete_rows.len() - 1;
            let through = self.decided_path(state);
            let empty = decided_paths(&body_tile)
                .into_iter()
                .map(|(path, _)| path)
                .filter(|path| through.as_ref().is_none_or(|decided| path > decided))
                .fold(
                    state.complete_rows[level].clone(),
                    |empty, path| match Projection::of_path(&path) {
                        Projection::Keys { keys, .. } => empty.minus(&keys),
                        other => unreachable!("a path's projection names its keys: {other:?}"),
                    },
                );
            if !empty.is_false() {
                state.body_producer.release(
                    CurryLevel::new(level)
                        .wrap_guard(TileGuard::Function(FunctionGuard::Domain(empty))),
                );
            }
        }
        // A row opens when its seeds arrive. A row without positions retains
        // its seed as its final value. Once every seed and the body are complete,
        // the engines hold everything the store still needs from the seed inputs.
        if seeds_complete
            && body_tile.is_terminal()
            && matches!(state.engines.root(), Engines::Rows(_))
        {
            for (_, producer) in &mut state.seed_producers {
                producer.release(producer.tiling().universal_guard());
            }
        }
        debug_assert!(
            !seeds_complete
                || !state.body_producer.obsolete_guard().is_universal()
                || state.complete_rows[0].covers_extent(self.tiling().domain_extent().as_ref()),
            "an induction store with complete seeds and a fully released body has settled every row"
        );
        self.render_store(state)
    }

    /// This induction store's engines as a tile, each store `terminal` once the recurrence is final
    /// (the accumulator can no longer change, so a downstream `StoreFinalRead` resolves).
    ///
    /// A store waiting for its seed contributes nothing: an undecided frontier, no change,
    /// and no value before any position. That is what it holds, and it is what the driver
    /// reads to know not to emit yet.
    fn render_store(&self, state: &InductionState) -> Tile {
        let store = render_engines(state.engines.root(), self.tiling(), &state.complete_rows);
        debug_assert!(
            store.check_from(self.tiling()),
            "rendered induction store tile does not match the induction store's tiling"
        );
        store
    }
}

impl TileProducer for InductionStoreProducer {
    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        let state = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        self.visit_inputs_in_state(&state, visit);
    }

    fn visit_diagnostic_inputs(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) -> bool {
        let Ok(state) = try_unpoison(self.state.try_lock()) else {
            return false;
        };
        self.visit_inputs_in_state(&state, visit);
        true
    }

    fn state_info(&self) -> ProducerStateInfo {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;

        ProducerStateInfo::holding(state.engines.root().held_values())
    }

    fn answers_from_state(&self) -> bool {
        true
    }

    fn get_impl(&self, _projection_guard: TileGuard) -> Tile {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;

        if state.breaker.snapshot.is_none() {
            return render_engines(
                &Engines::unopened(self.tiling()),
                self.tiling(),
                &state.complete_rows,
            );
        }
        let mut tile = state.breaker.offer();
        if matches!(state.engines.root(), Engines::Rows(_)) && !self.obsolete_guard().is_empty() {
            tile.remove_guarded(self.obsolete_guard().clone());
        }
        tile
    }

    fn as_breaking(&self) -> Option<&dyn BreakingProducer> {
        Some(self)
    }

    fn enter_cycle(&mut self, cycle: Cycle) {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;

        state.breaker.enter_cycle(cycle);
    }

    fn release_impl(&self, obsolete_guard: TileGuard) {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;

        // Changelog GC (mirrors [`CommitProducer::release_impl`]). The store sits behind a
        // `FanOut`, so this guard is the **meet** of what every slot has released — the
        // drive, the dense and tap reads, a settled read — and so the region safe to
        // reclaim. `gc_released_prefix` keeps the carry source a position can still fold
        // back to, including the one the drive folds at the frontier, so the GC never
        // strands the recurrence and a never-terminating loop's changelog stays at
        // O(keys) plus the slowest reader's lag.
        state.engines.reclaim(&obsolete_guard);
    }

    fn as_induction_store(&self) -> Option<&InductionStoreProducer> {
        Some(self)
    }
}
impl InductionStoreProducer {
    fn visit_inputs_in_state(
        &self,
        state: &InductionState,
        visit: &mut dyn FnMut(&str, &dyn TileProducer),
    ) {
        visit("body", &*state.body_producer);
        for (key, seed) in &state.seed_producers {
            visit(&format!("seed {key}"), &**seed);
        }
    }
}

/// The release a store read starts at. A read that replaces one across a reload starts at the
/// release its slot inherited from that read's slot ([`TileProducer::inherited_release`]), so the
/// slot alone decides where a replacement starts. A store read forwards its releases to its slot
/// unchanged, so that release is in the read's coordinates. A read that replaces none starts
/// empty: it emits every position the store still holds, including those above a hole in what
/// the other slots released.
fn inherited_release(store_producer: &dyn TileProducer, output: &Tiling) -> TileGuard {
    let Some(inherited) = store_producer.inherited_release() else {
        return output.empty_guard();
    };
    assert!(
        inherited.check_from(output),
        "a replaced read's release is a guard of the read's output: {inherited:?}"
    );
    inherited.clone()
}

/// The **terminal read** of a store key: `key`'s value where the store closes it — where
/// a root cell's own writers finish, or where an induction loop ends — or
/// the store's seed if nothing wrote it.
///
/// A Txn read samples the key's carried value; this one's position is where the key
/// closes, sampled through [`store_current`]. So it is neither a reduction nor a
/// projection of the history, and needs no seed operand, because the store holds its
/// seed beside its changelog.
///
/// **Under rows** — an inner loop's store, one per enclosing position — it is one such read
/// per row, `K₀ ⤇ … ⤇ Kₙ₋₁ ⤇ V`: each row's value once the induction store calls that row complete,
/// which is its seed where the row's inner loop ran no position.
pub struct StoreFinalRead {
    /// Output tiling [`Tiling::from_extent`] of `V` under the rows it reads one value for: a
    /// terminal read is one value per row, not a stream, and a collection-valued key's value
    /// is handed out as a level, the way every other store read hands it out ([`read_tiling`]).
    base: OperatorBase,
    /// The commit store (a [`Tile::Store`] fan slot).
    store_op: std::sync::Arc<dyn TileOperator>,
    /// The key whose settled value this reads.
    key: Value,
    value_extent: Extent,
    /// How many collection levels stand above the store, the rows it reads one value for.
    levels_above: usize,
}

impl StoreFinalRead {
    /// A flat read of `key` from `store_op`. A transaction store supplies a slot of
    /// `fan.view(StoreView::Final(key))` so closure alone wakes the read.
    ///
    /// The read releases nothing of the store before it retires. The store's history is released
    /// as it runs only where `store_op` is a current-value slot of the store's fan-out
    /// (`FanOut::current_slot`), whose release each publication of the store widens through the
    /// frontier (`Cycle::publish`). Over any other slot the read holds every version of the
    /// store until it retires.
    pub fn new(
        store_op: std::sync::Arc<dyn TileOperator>,
        key: Value,
        value_extent: Extent,
    ) -> Self {
        Self::per_row_at(store_op, key, value_extent, 0)
    }

    /// One read per row of the `levels_above` levels standing above the store. With
    /// `levels_above` zero this is [`Self::new`], under the same precondition on `store_op`.
    ///
    /// Under rows the read releases a row's store whole once its consumer releases the row, and
    /// nothing of a row before that. A row's history is released as the row runs only where
    /// `store_op` is a per-row current-value slot (`FanOut::current_slot_read_by`), whose release
    /// each publication of the store widens to the positions strictly below every row's frontier.
    /// Over any other slot the read holds every version of a row until its consumer releases the
    /// row.
    pub fn per_row_at(
        store_op: std::sync::Arc<dyn TileOperator>,
        key: Value,
        value_extent: Extent,
        levels_above: usize,
    ) -> Self {
        let tiling = with_values_at(
            store_op.tiling(),
            CurryLevel::new(levels_above),
            Tiling::from_extent(&value_extent),
        );
        Self {
            base: OperatorBase::new(tiling),
            store_op,
            key,
            value_extent,
            levels_above,
        }
    }
}

impl TileOperator for StoreFinalRead {
    impl_operator_base!();

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        visit(value("store_op", &*self.store_op));
    }
    fn subscribe(
        self: std::sync::Arc<Self>,
        _intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        let consumer = shared_consumer(consumer);

        let forward = forwarding_consumer_keeping_keys(&consumer);
        let forward = if self.levels_above == 0 {
            crate::interpreter::widening(forward)
        } else {
            crate::interpreter::notifications::through_values(
                CurryLevel::new(self.levels_above),
                forward,
            )
        };
        let store_producer =
            self.store_op
                .clone()
                .subscribe(self.store_op.tiling().universal_guard(), forward, cx);
        Box::new(StoreFinalReadProducer {
            base: ProducerBase::new(
                StoreFinalReadProducer::alloc_id(),
                self.tiling(),
                self.clone(),
                cx,
            ),
            store_producer,
            key: self.key.clone(),
            value_extent: self.value_extent.clone(),
            levels_above: self.levels_above,
        })
    }
}

struct StoreFinalReadProducer {
    base: ProducerBase,
    store_producer: Box<dyn TileProducer>,
    key: Value,
    value_extent: Extent,
    levels_above: usize,
}

impl TileProducer for StoreFinalReadProducer {
    fn restates(&self) -> Restates {
        Restates::Above(CurryLevel::new(self.levels_above))
    }

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("store", &*self.store_producer);
    }

    fn base(&self) -> &ProducerBase {
        &self.base
    }
    fn base_mut(&mut self) -> &mut ProducerBase {
        &mut self.base
    }
    fn input_level(&self, _: &str, _: CurryLevel) -> Option<CurryLevel> {
        None
    }
    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        if self.obsolete_guard().is_universal() {
            return self.tiling().empty_tile();
        }
        // A reader can pull some rows, as one that takes rows as they arrive does, so the answer
        // keeps the rows the pull names.
        if self.levels_above > 0 {
            let mut tile = self.per_row();
            tile.restrict_to(&projection_guard.projection_for(self), self.tiling());
            return tile;
        }
        let sg = self.store_producer.tiling().universal_guard();
        let store = self.store_producer.get(sg);
        let settled = match &store {
            Tile::Store { closures, .. } => {
                closures.at(0).terminal || closures.at(0).closed_keys.contains(&self.key)
            }
            _ => false,
        };
        if !settled {
            // A writer that can write `key` may still commit, so there is no settled
            // value to report. An empty scalar is non-terminal, so the consumer pulls
            // again. The per-key disjunct is what lets this read settle while a
            // store-mate's writer is still committing.
            return self.tiling().empty_tile();
        }
        // The key's value as the store stands: its latest change at or below the
        // decided frontier, or the seed where nothing wrote it — and, for an induction
        // store that ran no position at all, where nothing is decided either.
        let value = store_value_now(&store, &self.key);
        let mut tile = stored_value_tile(value.into_iter().collect(), &self.value_extent);
        tile.remove_guarded(self.obsolete_guard().clone());
        tile.restrict_to(&projection_guard.projection_for(self), self.tiling());
        tile
    }
    fn release_impl(&self, obsolete_guard: TileGuard) {
        // Under rows the output's levels are the store's, so a release of rows names the
        // same rows of the store, whose stores those rows' readers are then done with.
        // Beneath the rows the output holds a value where the store holds a store, so only a
        // release of a row's whole value reaches its store ([`through_shared_levels`]). A row's
        // history below its frontier is its slot's to release (`Self::per_row_at`).
        if self.levels_above > 0 {
            let input = self.store_producer.tiling().clone();
            self.store_producer
                .release(crate::interpreter::tiling::through_shared_levels(
                    obsolete_guard,
                    self.levels_above,
                    &input,
                ));
            return;
        }
        // The slot this read reads through releases the store's history as each publication
        // widens it (`Self::new`), so this read releases the store only when it retires.
        //
        // A universal release from the one consumer of a scalar retires this read, and
        // releasing the store slot with it is safe: every other reader of the store
        // holds its own guard through the fan, which the fan intersects, so the store
        // reclaims a version only once all of them have released it too.
        if obsolete_guard.is_universal() {
            self.store_producer
                .release(self.store_producer.tiling().universal_guard());
        }
    }
}

impl StoreFinalReadProducer {
    /// Each row's value once the induction store calls the row complete: the row's store as it
    /// stands, its seed where its inner loop ran no position. A row still running is left
    /// out, as a scalar read leaves out a store still running, and the induction store's statement
    /// of which rows are complete is the output's.
    fn per_row(&self) -> Tile {
        let tile = self
            .store_producer
            .get(self.store_producer.tiling().universal_guard());
        let rows = CurryLevel::new(self.levels_above - 1);
        let complete = tile.completion_at(rows);
        let paths = tile.paths_at(rows);
        let mut out = tile;
        let Tile::DataFunction {
            codomain: stores, ..
        } = out.values_at_mut(rows)
        else {
            unreachable!("an induction store with rows holds a collection of stores")
        };
        let n = paths.len();
        let values: Vec<Option<Value>> = (0..n)
            .map(|k| store_value_now(&store_row(stores, k, n), &self.key))
            .collect();
        // A row is answered once complete. One whose key has no value yet — a
        // collection-valued key its seed omits, before its first write — has none to give.
        let whole = (0..n)
            .map(|k| complete.contains_path(&paths[k]) && values[k].is_some())
            .collect::<Vec<bool>>();
        let answered: Vec<Value> = values
            .into_iter()
            .enumerate()
            .filter_map(|(k, v)| v.filter(|_| whole[k]))
            .collect();
        // The level keeps the rows answered, and the answers take their stores' place.
        let level = out.values_at_mut(rows);
        level.retain_keys(&whole);
        let mut values = stored_value_tile(answered, &self.value_extent);
        values.qualify_under_rows(&std::cell::LazyCell::new(|| out.paths_predicate(rows)));
        *out.values_at_mut(CurryLevel::new(self.levels_above)) = values;
        out
    }
}

/// A **dense** induction-store read: `key`'s value at every position the store decided,
/// folded from its [`Tile::Store`] changelog into `Fun(D, V)`.
///
/// The positions are the store's own domain rather than an enumeration of the loop extent,
/// so a restricted source's read spans exactly the positions the recurrence ran at, in
/// ascending order — which a co-iterated read (`for r in …: cnt += 1; with begin(): store :=
/// store + cnt`) needs to align with its source through `zip_arms_at`. The fold reads the
/// changelog rather than the frontier, so a carry position takes the latest earlier write and
/// a leading carry takes the seed.
///
/// Under rows the read carries the same levels the store does, and produces one history per
/// row, each folded against that row's own store. A loop's trailing read is
/// [`StoreFinalRead`], per row under rows, which samples the settled store and does not come
/// through here.
pub struct StoreDenseRead {
    /// Output tiling [`read_tiling`] over `D`.
    base: OperatorBase,
    /// The induction store (a [`Tile::Store`] fan slot).
    store_op: std::sync::Arc<dyn TileOperator>,
    /// The key to project.
    key: Value,
    value_extent: Extent,
    /// Whether the key carries its value forward across positions that do not
    /// write it. An **accumulator** (`true`) folds the latest write ≤ each
    /// position (`store_value_at`), so every decided position has a value. A
    /// **reply tap** (`false`) is a per-position event: it appears only at the
    /// position whose changelog delta actually wrote it (`store_delta_at`), so the
    /// dense read emits the fired subset of positions.
    carry_forward: bool,
    /// The loop extent, for the position column the read emits.
    domain: Extent,
    /// The collection levels standing above the store, outermost first — empty for a
    /// flat store, its enclosing positions for a nested one, and those rows under the levels
    /// they in turn stand beneath for an induction store inside a deeper nest.
    enclosing: Vec<Extent>,
    /// The level of histories this read rebuilds: the store's own rows. Stated here, where
    /// the levels above the store are counted, because the read's tiling carries the
    /// position level beneath them too — so this is not its innermost level.
    level: Option<CurryLevel>,
}

impl StoreDenseRead {
    pub fn new(
        store_op: std::sync::Arc<dyn TileOperator>,
        key: Value,
        value_extent: Extent,
        carry_forward: bool,
    ) -> Self {
        // A nested store is a store per enclosing position, so its read is one history per
        // row — the shape the enclosing body consumes it at, produced here rather than
        // regrouped afterwards. Recovering the rows from a flat pair-keyed read is not
        // possible: which rows are complete is not a fact about pairs.
        //
        // However many levels stand above the store, the read carries the same ones: a
        // flat store has none, a nested one its enclosing positions, and one beneath a
        // standing level those too.
        let mut enclosing: Vec<Extent> = Vec::new();
        let mut at = store_op.tiling();
        while let Tiling::DataFunction { domain, codomain } = at {
            enclosing.push(domain.clone());
            at = codomain;
        }
        let Tiling::Store { domain, .. } = at else {
            panic!(
                "StoreDenseRead reads a store, or a collection of them, got {}",
                store_op.tiling()
            )
        };
        let domain = domain.clone();
        let tiling = enclosing
            .iter()
            .rev()
            .fold(read_tiling(domain.clone(), &value_extent), |inner, keys| {
                Tiling::data_function(keys.clone(), inner)
            });
        let level = CurryLevel::new(enclosing.len()).enclosing();
        Self {
            base: OperatorBase::new(tiling),
            store_op,
            key,
            value_extent,
            carry_forward,
            domain,
            enclosing,
            level,
        }
    }
}

impl TileOperator for StoreDenseRead {
    impl_operator_base!();

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        visit(value("store_op", &*self.store_op));
    }
    fn subscribe(
        self: std::sync::Arc<Self>,
        _intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        // Forward store progress to the consumer: a newly decided position is both a position
        // to emit and the value to emit there, so it is the only news this read has.
        let consumer = shared_consumer(consumer);

        let store_producer = subscribe_forwarding_keeping_keys(&self.store_op, &consumer, cx);
        let mut base = ProducerBase::new(
            StoreDenseReadProducer::alloc_id(),
            self.tiling(),
            self.clone(),
            cx,
        );
        base.inherit_release(inherited_release(&*store_producer, self.tiling()));
        Box::new(StoreDenseReadProducer {
            base,
            store_producer,
            key: self.key.clone(),
            value_extent: self.value_extent.clone(),
            carry_forward: self.carry_forward,
            domain: self.domain.clone(),
            enclosing: self.enclosing.clone(),
            level: self.level,
        })
    }
}

struct StoreDenseReadProducer {
    base: ProducerBase,
    store_producer: Box<dyn TileProducer>,
    carry_forward: bool,
    key: Value,
    value_extent: Extent,
    /// The loop extent, for the position column this read emits.
    domain: Extent,
    /// The collection levels standing above the store, outermost first.
    enclosing: Vec<Extent>,
    /// The level of histories this read rebuilds — see [`StoreDenseRead::level`].
    level: Option<CurryLevel>,
}

impl StoreDenseReadProducer {
    /// A **nested** induction store's read: one inner history per enclosing position.
    ///
    /// Each row is folded against its own store — its own changelog and its own seed — so
    /// a position that writes nothing resolves to the value that row began with rather
    /// than to the previous row's last write. The enclosing level's `domain_predicate`
    /// comes straight from the store, which knows it because the drive is sequential: a
    /// row can gain no further position once the next row has one.
    fn read_per_row(&self, store: &Tile) -> Tile {
        // Standing levels stand above the induction store and are kept as they are; only the level
        // holding the stores becomes a level of histories. Beneath a standing level the
        // stores are one collection whose groups belong to different enclosing positions, and
        // folding across a group boundary would carry one row's last write into the
        // next — so each group is read on its own and the level put back together
        // by the shared group traversal.
        let level = self
            .level
            .unwrap_or_else(|| unreachable!("a per-row read has the store's own rows"));
        // The empty level carries what the store says about that level. An induction store that
        // opened no row has still been told which of its rows will gain no position, and
        // that statement is what a reader above needs to answer them from its own default.
        let mut empty_level = self.tiling().values_at(level).empty_at_no_rows();
        if let (
            Tile::DataFunction {
                domain_predicate: empty_pred,
                ..
            },
            Tile::DataFunction {
                domain_predicate: stored,
                ..
            },
        ) = (&mut empty_level, store.values_at(level))
        {
            *empty_pred = stored.clone();
        }
        let mut out = store.map_groups(level, empty_level, &mut |_, group| {
            self.read_one_level(&group)
        });
        // The read is re-derived from the store on every pull, so what a consumer has
        // released has to come back off each time: the store keeps a position until every
        // reader is done with it, and handing one back to a reader that already took it is
        // what the release contract forbids.
        out.remove_guarded(self.obsolete_guard().clone());
        out.compact();
        out
    }

    /// One induction store's worth: a history per enclosing position, from that row's own store.
    fn read_one_level(&self, store: &Tile) -> Tile {
        let Tile::DataFunction {
            domain: rows,
            codomain,
            domain_predicate,
            ..
        } = store
        else {
            unreachable!(
                "a nested store's read is entered only where the constructor found a \
                 collection of stores; got {store:?}"
            )
        };
        let n = rows.len();
        let mut starts = Vec::with_capacity(n);
        let mut positions: Vec<Value> = Vec::new();
        let mut folded_values: Vec<Value> = Vec::new();
        // A row's positions at or below its frontier are decided, so each is final: the
        // positions level is complete there under that row, and only there. Rows sharing
        // a frontier are stated together.
        let mut frontier_group: HashMap<Position, usize> = HashMap::new();
        let mut by_frontier: Vec<(Position, Vec<Value>)> = Vec::new();
        for row in 0..n {
            starts.push(positions.len());
            let row_store = store_row(codomain, row, n);
            if let Some(frontier) = store_frontier(&row_store) {
                let group = *frontier_group.entry(frontier.clone()).or_insert_with(|| {
                    by_frontier.push((frontier, Vec::new()));
                    by_frontier.len() - 1
                });
                by_frontier[group].1.push(rows.index_at(row));
            }
            let Tile::Store { decided, .. } = &row_store else {
                unreachable!("store_row answers with a store")
            };
            let decided = store_decided_positions(decided, 0);
            let folded = fold_changelog_key_ascending(
                &row_store,
                decided.iter().cloned(),
                &self.key,
                self.carry_forward,
            );
            for (p, v) in decided.iter().zip(folded) {
                if let Some(v) = v {
                    positions.push(p.value().clone());
                    folded_values.push(v);
                }
            }
        }
        let inner = Tile::grouped(
            starts,
            Tile::from_values(positions, &self.domain),
            // Opened into the shape `read_tiling` declares, as every store read is.
            Box::new(stored_value_tile(folded_values, &self.value_extent)),
            by_frontier
                .into_iter()
                .map(|(frontier, keys)| {
                    let rows = keys
                        .into_iter()
                        .map(Predicate::point)
                        .collect::<Predicate>();
                    Predicate::qualified(
                        rows,
                        Predicate::at_or_below_in(frontier.value().clone(), &self.domain),
                    )
                })
                .collect::<Predicate>(),
            BitSet::new(),
        );
        let mut tile = Tile::data_function(
            *rows.clone(),
            Box::new(inner),
            domain_predicate.clone(),
            BitSet::new(),
        );
        // A stored value arrives whole, so what a collection inside it states holds under the
        // path of the position holding it, which is what `read_tile`'s one-row qualification
        // says for a read with no rows above.
        let level = CurryLevel::new(2);
        let mut values = tile.values_at_mut(level).take();
        values.qualify_under_rows(&std::cell::LazyCell::new(|| {
            tile.paths_predicate(CurryLevel::new(1))
        }));
        *tile.values_at_mut(level) = values;
        tile
    }
}

impl TileProducer for StoreDenseReadProducer {
    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("store", &*self.store_producer);
    }

    impl_producer_base!();

    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        let projection = projection_guard.projection_for(self);
        // Sample the store (consumer-driven; no producer-side drive-to-fixpoint) and
        // fold `key` at each position it has decided. The cycle advances one position
        // per pull, so a batch source converges over several pulls rather than in one
        // sample — the read grows across pulls, and every position it emits is final,
        // because a decided position is one the recurrence has already run. Later
        // positions re-pull us through the store's own consumer.
        //
        // **The positions are the store's domain**, not a second enumeration of the
        // loop extent: the store was driven at exactly these, where the extent names
        // whatever its type admits — too many for a restricted source, and nothing at
        // all for a domain that is not a dense integer range.
        //
        // The changelog is keyed by those same positions, so position `p` reads at `p`
        // — the accumulator *after* iteration `p`. `store_value_at` scans changes ≤
        // `p`, so a carry position inherits the latest earlier write and a leading
        // carry folds to the store's seed: no external default, and never `None`. The read
        // states complete only what the store's guard (`Tile::to_guard`) names, so the
        // consumer re-pulls until the store is terminal.
        let sg = self.store_producer.tiling().universal_guard();
        let store = self.store_producer.get(sg);
        // The store is read whole, since a position's value folds the changelog below it, and
        // the answer is cut to the pull's positions.
        if !self.enclosing.is_empty() {
            let mut out = self.read_per_row(&store);
            out.restrict_to(&projection, self.tiling());
            return out;
        }
        let Tile::Store { decided, .. } = &store else {
            unreachable!(
                "a flat read is entered only where the constructor found a bare store; got \
                 {store:?}"
            )
        };
        // The store records its positions in the order it was driven, which is
        // ascending; a release compacts off the front and never reorders. Sorting is
        // therefore a no-op here and is asserted rather than performed — the output
        // domain must be position-ordered, because a co-iterated read aligns with its
        // source by domain value through `zip_arms_at`.
        let sorted: Vec<Position> = store_decided_positions(decided, 0);
        debug_assert!(
            sorted.windows(2).all(|w| w[0] < w[1]),
            "a store records its decided positions in the order it ran them: {sorted:?}"
        );
        // Fold `key` at every position in one ascending pass (the shared
        // [`fold_changelog_key_ascending`]): an accumulator carries the latest write
        // ≤ that position (every position resolves — the seed stands below the
        // first); a reply tap yields a value only where that position actually wrote
        // it, so a non-firing position is omitted (the feed's per-position stream
        // over exactly the fired positions). One O(changes + positions) pass, not an
        // O(changes)-per-position re-scan.
        let folded = fold_changelog_key_ascending(
            &store,
            sorted.iter().cloned(),
            &self.key,
            self.carry_forward,
        );
        debug_assert!(
            !self.carry_forward || folded.iter().all(Option::is_some),
            "the store's seed gives every accumulator a value, so the carry fold always resolves"
        );
        // The released positions are folded, so a carry is built across them, and dropped
        // here: a consumer that has taken a position must not be handed it again, and the
        // store keeps the position until *every* reader has released it. The release is
        // exact, so a position below a released one that the consumer has not taken stays.
        // A pull at a region of positions is answered there, less what the read released,
        // as every pull is (`Tile::within`).
        let obsolete = self.obsolete_guard();
        let released = obsolete.whole_keys();
        let pulled = match Projection::of(&projection_guard) {
            Ok(Projection::Keys { level, keys }) if level == CurryLevel::OUTERMOST => Some(keys),
            _ => None,
        };
        let mut kept: Vec<Position> = Vec::with_capacity(sorted.len());
        let mut values: Vec<Value> = Vec::with_capacity(sorted.len());
        for (p, v) in sorted.iter().zip(folded) {
            if released.contains(p.value())
                || pulled
                    .as_ref()
                    .is_some_and(|keys| !keys.contains(p.value()))
            {
                continue;
            }
            if let Some(v) = v {
                kept.push(p.clone());
                values.push(v);
            }
        }
        let positions = Tile::from_values(
            kept.into_iter().map(|p| p.into_value()).collect(),
            &self.domain,
        );
        // The read is decided where the store is: at every position its rounds have run, the
        // positions a round wrote no tap value at and those its source never delivered included
        // (`Tile::to_guard`), and everywhere once it is terminal. A consumer may take that prefix,
        // and a `Memo` may cache it, without waiting for the loop to end, and it releases what the
        // store pushed of it.
        let domain_predicate = match store.to_guard() {
            TileGuard::Function(FunctionGuard::Domain(decided)) => decided,
            other => unreachable!("a flat store's guard names its positions: {other:?}"),
        };
        // A pull at a region states completeness there alone: a position outside it is not read.
        let domain_predicate = match &pulled {
            Some(keys) => domain_predicate.intersect(keys),
            None => domain_predicate,
        };
        let mut out = read_tile(positions, values, &self.value_extent, domain_predicate);
        if !matches!(obsolete, TileGuard::Function(FunctionGuard::Domain(_))) {
            out.remove_guarded(obsolete);
        }
        out.restrict_to(&projection, self.tiling());
        out
    }

    fn release_impl(&self, obsolete_guard: TileGuard) {
        // A release of this read's output is a promise never to request it again, so
        // what the store no longer needs follows from the release alone — not from who
        // the consumer is, nor from which of the two shapes it reads. The iteration
        // source is not this read's to reclaim: the drive consumes it and releases it as
        // it folds each position in.
        //
        // A store may reclaim complete positions. A release inside the rendered value
        // belongs only to this reader, which reapplies it to each fresh rendering.
        // A domain guard already names exactly the positions the store can reclaim.
        if matches!(
            obsolete_guard,
            TileGuard::Function(FunctionGuard::Domain(_))
        ) {
            self.store_producer.release(obsolete_guard);
            return;
        }
        let store = self.store_producer.tiling();
        let positions = crate::interpreter::tiling::through_standing_levels(
            obsolete_guard,
            store.levels(),
            store,
            &mut |value| TileGuard::Function(FunctionGuard::Domain(value.whole_keys())),
        );
        self.store_producer.release(positions);
    }
}

/// Induction keeps the source position. A transaction gives each retry its own step.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
enum DriverKey {
    Induction(Position),
    Attempt(AttemptKey),
}

/// One emitted body-input row, with the key the body preserves.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
struct DriverRow {
    snapshot: Vec<Value>,
    /// This row's item, as the **one-row tile** the source delivered it in. An item that
    /// holds a collection is a level here and stays one all the way to the body, which is
    /// what lets the body iterate it; materializing it into a cell would only have to be undone
    /// by [`render`](DriverWindow::render).
    item: Tile,
    key: DriverKey,
}

impl DriverRow {
    fn attempt(&self) -> &AttemptKey {
        let DriverKey::Attempt(key) = &self.key else {
            unreachable!("every transaction driver row carries an attempt key")
        };
        key
    }

    /// The path this row stands at in the drive's output: the rows above it, then its
    /// position.
    fn path(&self, outer_row: &[Value]) -> Vec<Value> {
        let mut path = outer_row.to_vec();
        path.push(match &self.key {
            DriverKey::Induction(pos) => pos.value().clone(),
            DriverKey::Attempt(key) => key.value(),
        });
        path
    }
}

/// The inner rows of a driver window that sit under one outer row: the rows of positions,
/// and the enclosing row they are under.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
struct DriverGroup {
    /// One key per enclosing level.
    outer_row: Path,
    /// The enclosing value shared by this group's live positions. An empty group retains
    /// only its path.
    enclosing: Option<Box<Tile>>,
    /// The rows of positions under it, ascending. Empty once a release has named them all
    /// while the outer row is still live.
    inner_rows: Vec<DriverRow>,
}

/// The live window of emitted `(read…, item)` rows, and the body-input tile it
/// renders.
///
/// Both drivers own one. What differs between them is *which* position to emit
/// next — the induction driver takes it from its source's delivered positions,
/// the transaction driver counts attempts — not how a window of rows becomes the
/// body's input, how positions stay absolute across compaction, or what a release
/// reclaims. Those are here, once.
///
/// Positions are **absolute and ascending**, each carried on its row: released
/// rows compact off the front without renumbering the rest, because the body
/// identifies each induction row by source position and each transaction attempt by step.
/// A restricted induction source may skip positions.
struct DriverWindow {
    shared_maps: BitSet,
    /// The body-input domain — the loop extent for an induction drive, the
    /// attempt key for a transactional one — for the position column.
    domain: Extent,
    /// The enclosing position and parameter a **nested** writer's body takes, and `None` for
    /// a top-level one. See [`body_input_tiling`].
    nested: Option<NestedBody>,
    read_extents: Vec<Extent>,
    /// The item slot's tiling, which is the source's own ([`source_item_tiling`]). Held
    /// so an empty window can still render the slot: with no rows there is no slice to
    /// take the shape from.
    item: Tiling,
    /// Only transaction keys include a source position inside the attempt key.
    item_positions: Option<Extent>,
    /// The next attempt step survives compaction of every row in the window.
    /// The induction driver takes its positions from its source instead and never
    /// reads this.
    attempts: u64,
    /// The last induction row and position pushed, for the ascending check. A domain need carry no
    /// successor, so the window records what it has rather than what comes next, and it
    /// records the **row** beside it: a nested store restarts its positions at each
    /// enclosing position, so the check is per row and the window's own contents cannot say
    /// which row that is — compaction empties them.
    highest_pushed: Option<(Option<Path>, Position)>,
    rows: DriverRows,
}

/// A flat drive has no enclosing keys to retain after its positions are released.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
enum DriverRows {
    Flat(Vec<DriverRow>),
    Nested(Vec<DriverGroup>),
}

impl DriverWindow {
    fn held_values(&self) -> usize {
        let enclosing = match &self.rows {
            DriverRows::Flat(_) => 0,
            DriverRows::Nested(groups) => groups
                .iter()
                .filter_map(|g| g.enclosing.as_deref())
                .map(Tile::cell_count)
                .sum(),
        };
        enclosing
            + self
                .inner_rows()
                .map(|r| r.snapshot.len() + r.item.cell_count())
                .sum::<usize>()
    }

    /// How many collection levels stand above the positions, and 0 for a drive whose rows
    /// are its positions. The paths such a drive indexes by are one longer — the row
    /// levels, then the position within the innermost.
    fn levels_above(&self) -> usize {
        self.nested.as_ref().map_or(0, |n| n.rows.len())
    }

    /// The path above a flat position is empty.
    fn rows_with_path(&self) -> impl Iterator<Item = (&[Value], &DriverRow)> {
        match &self.rows {
            DriverRows::Flat(rows) => {
                itertools::Either::Left(rows.iter().map(|row| (&[][..], row)))
            }
            DriverRows::Nested(groups) => itertools::Either::Right(groups.iter().flat_map(|g| {
                g.inner_rows
                    .iter()
                    .map(move |row| (g.outer_row.as_ref(), row))
            })),
        }
    }

    fn inner_rows(&self) -> impl Iterator<Item = &DriverRow> {
        self.rows_with_path().map(|(_, row)| row)
    }

    fn attempt_rows(&self) -> &[DriverRow] {
        let DriverRows::Flat(rows) = &self.rows else {
            unreachable!("transaction attempts form a flat window")
        };
        rows
    }

    fn new(
        domain: Extent,
        nested: Option<NestedBody>,
        read_extents: Vec<Extent>,
        item: Tiling,
        item_positions: Option<Extent>,
    ) -> Self {
        Self {
            rows: if nested.is_some() {
                DriverRows::Nested(Vec::new())
            } else {
                DriverRows::Flat(Vec::new())
            },
            domain,
            nested,
            read_extents,
            item,
            item_positions,
            shared_maps: BitSet::new(),
            attempts: 0,
            highest_pushed: None,
        }
    }

    /// Appends a body row under its enclosing path.
    fn push(
        &mut self,
        snapshot: Vec<Value>,
        item: Tile,
        enclosing: Option<Tile>,
        outer_row: Option<Path>,
        key: DriverKey,
    ) {
        debug_assert_eq!(
            snapshot.len(),
            self.read_extents.len(),
            "a body-input row carries one snapshot value per read key"
        );
        match &key {
            DriverKey::Induction(position) => {
                debug_assert!(
                    self.highest_pushed
                        .as_ref()
                        .is_none_or(|(r, h)| *r != outer_row || position > h),
                    "induction positions ascend within each enclosing row"
                );
                self.highest_pushed = Some((outer_row.clone(), position.clone()));
            }
            DriverKey::Attempt(attempt) => {
                debug_assert_eq!(
                    attempt.step, self.attempts,
                    "attempt steps are contiguous across retries"
                );
                self.attempts = decision_position(Some(attempt.step));
            }
        }
        let row = DriverRow {
            snapshot,
            item,
            key,
        };
        match (&mut self.rows, outer_row, enclosing) {
            (DriverRows::Flat(rows), None, None) => rows.push(row),
            (DriverRows::Nested(groups), Some(outer_row), Some(value)) => {
                if groups.last().is_none_or(|g| g.outer_row != outer_row) {
                    groups.push(DriverGroup {
                        outer_row,
                        enclosing: None,
                        inner_rows: Vec::new(),
                    });
                }
                let group = groups.last_mut().expect("a group was just ensured");
                if group.inner_rows.is_empty() {
                    group.enclosing = Some(Box::new(value));
                } else {
                    debug_assert_eq!(
                        group.enclosing.as_deref(),
                        Some(&value),
                        "all positions of an induction row share one enclosing value"
                    );
                }
                group.inner_rows.push(row);
            }
            _ => unreachable!("only a nested position has an enclosing path and value"),
        }
    }

    /// A flat release names keys directly. Nested releases may also remove whole groups.
    fn reclaim(&mut self, guard: &TileGuard) {
        match &mut self.rows {
            DriverRows::Flat(rows) => rows.retain(|row| !match &row.key {
                DriverKey::Induction(pos) => guard.covers_path(std::slice::from_ref(pos.value())),
                DriverKey::Attempt(attempt) => guard.covers_path(&[attempt.value()]),
            }),
            DriverRows::Nested(groups) => groups.retain_mut(|group| {
                if guard.covers_path(&group.outer_row) {
                    return false;
                }
                group
                    .inner_rows
                    .retain(|r| !guard.covers_path(&r.path(&group.outer_row)));
                if group.inner_rows.is_empty() {
                    group.enclosing = None;
                }
                true
            }),
        }
    }

    /// Every position the drive has emitted, as the prefix through the last one pushed.
    ///
    /// Beneath an enclosing position the positions restart, so the prefix is a path's: every
    /// position under each enclosing position before the last one's, at every level, and the
    /// positions up to the last one under that row itself. Reading the position column
    /// alone would say the same of a row the drive has not reached — over a nest of two,
    /// `(0,0) (0,1) (1,0)` holds positions `0, 1, 0`, and the keys alone claim position
    /// `1` under enclosing position `1` as well.
    fn emitted_prefix(&self) -> Predicate {
        if self.item_positions.is_some() {
            return self
                .attempts
                .checked_sub(1)
                .map_or(Predicate::False, attempt_prefix);
        }
        let Some((row, position)) = &self.highest_pushed else {
            return Predicate::False;
        };
        let rows: &[Value] = row.as_ref().map_or(&[], |r| r.as_ref());
        self.path_prefix(rows, position.value(), true)
    }

    /// Every path ordered before the position `position` under the enclosing positions `rows`,
    /// and that path itself when `inclusive`, stated at the position level: every position
    /// under each enclosing position before the path's, at every level, then the positions under
    /// the path's own row up to its own.
    fn path_prefix(&self, rows: &[Value], position: &Value, inclusive: bool) -> Predicate {
        self.prefix_of_paths(rows, position, inclusive, |_, bound| bound)
    }

    /// The paths of [`path_prefix`](Self::path_prefix) that the domains hold: a range's
    /// domain holds only its positions ([`Predicate::of_extent`]), so no other path of it can
    /// arrive.
    fn held_path_prefix(&self, rows: &[Value], position: &Value, inclusive: bool) -> Predicate {
        self.prefix_of_paths(rows, position, inclusive, |domain, bound| {
            bound.intersect(&Predicate::of_extent(domain))
        })
    }

    /// [`path_prefix`](Self::path_prefix), with `bound` taking each level's region of the keys
    /// before the path's and the domain they are of.
    fn prefix_of_paths(
        &self,
        rows: &[Value],
        position: &Value,
        inclusive: bool,
        bound: impl Fn(&Extent, Predicate) -> Predicate,
    ) -> Predicate {
        let own = bound(
            &self.domain,
            match inclusive {
                true => Predicate::at_or_below_in(position.clone(), &self.domain),
                false => Predicate::below_in(position.clone(), &self.domain),
            },
        );
        (0..rows.len())
            .map(|level| {
                let row_domain = &self
                    .nested
                    .as_ref()
                    .expect("a window with rows above its positions is nested")
                    .rows[level];
                let earlier = Predicate::qualified(
                    Predicate::exactly(&rows[..level]),
                    bound(
                        row_domain,
                        Predicate::below_in(rows[level].clone(), row_domain),
                    ),
                );
                earlier.descend(rows.len() - level)
            })
            .chain(std::iter::once(Predicate::qualified(
                Predicate::exactly(rows),
                own,
            )))
            .reduce(|a, b| a.union(&b))
            .unwrap_or(Predicate::False)
    }

    /// The window as the body's input tile, terminal once `done`, with the rows the drive
    /// knows are complete — one predicate per row level above the positions, outermost
    /// first, and none for a body whose rows are its positions — and the positions it has read
    /// past without emitting, `read_past`.
    ///
    /// [`reclaim`](Self::reclaim) has already dropped what a release named, so every
    /// retained row is live: a re-pull within a round re-emits only what the body has not
    /// merged, and an already-released position cannot come back to duplicate a domain
    /// position in a `Memo` in the body.
    fn render(&self, done: bool, complete_rows: &[Predicate], read_past: &Predicate) -> Tile {
        // Column `i` is read key `i`'s snapshot, and the item's is the rows' own slices
        // run together. Same index that names the field, so the layout stays the tiling's.
        // Each row's item is a collection stated over its own paths, taken from the source
        // one position at a time, so its statements are qualified by that position's path as
        // the column stacks them ([`Predicate::beneath`]).
        let items = column_of_rows(
            self.rows_with_path().map(|(path, r)| {
                let path = std::cell::LazyCell::new(|| r.path(path));
                let mut item = r.item.clone();
                item.map_level_predicates(&mut |depth, pred| pred.beneath(&path, depth));
                item
            }),
            &self.item,
        );
        // The rows this window holds, by path: what a column of values built without its
        // keys ([`stored_value_tile`]) can be stating anything about.
        let held_rows = std::cell::LazyCell::new(|| {
            Predicate::union_all(
                self.rows_with_path()
                    .map(|(path, r)| Predicate::exactly(&r.path(path)))
                    .collect(),
            )
        });
        let fields = body_input_fields(&self.read_extents, items, |i, ext| {
            // A snapshot value comes from the store, which holds one value per key per
            // tick, so it is opened into the level the body reads it as. The column states
            // its values whole without knowing which rows it stands under, so it is qualified
            // by the rows it does.
            let values = self.inner_rows().map(|r| r.snapshot[i].clone()).collect();
            if self.shared_maps.contains(i) {
                return Tile::Scalar(ColumnValue::Variants(values));
            }
            let mut column = stored_value_tile(values, ext);
            column.qualify_under_rows(&held_rows);
            column
        });
        let slots = Tile::record(fields);
        let domain = if let Some(items) = &self.item_positions {
            AttemptKey::columns(self.inner_rows().map(DriverRow::attempt), items)
        } else {
            let positions = self
                .inner_rows()
                .map(|row| {
                    let DriverKey::Induction(pos) = &row.key else {
                        unreachable!("every induction row carries a source position")
                    };
                    pos.value().clone()
                })
                .collect();
            Tile::from_values(positions, &self.domain)
        };
        // A row is final once it is emitted: it was built from one `(item, frontier)` pair,
        // and a retry at a moved frontier is a fresh position. `push` asserts that by
        // checking each key against a cursor that survives compaction. Reporting the
        // emitted positions rather than `False` lets a fold over a field's own collection
        // settle per row. Waiting for the whole drive to finish would never end, since the
        // drive waits on the decision that fold feeds.
        //
        // The statement is the prefix through the last position pushed, not the positions
        // the window still holds: a release reclaims rows, and a completeness statement
        // read off what remains would take back what it had said. The drive is
        // sequential, so everything up to the last pushed path has been emitted.
        let complete_positions = if done {
            Predicate::True
        } else {
            self.emitted_prefix().union(read_past)
        };
        let DriverRows::Nested(groups) = &self.rows else {
            return Tile::data_function(domain, Box::new(slots), complete_positions, BitSet::new());
        };
        let nested = self
            .nested
            .as_ref()
            .expect("nested rows have an enclosing tiling");
        let values = column_of_rows(
            groups.iter().flat_map(|group| {
                group.inner_rows.iter().map(move |row| {
                    let mut value = group
                        .enclosing
                        .as_deref()
                        .expect("a live nested group holds its enclosing value")
                        .clone();
                    let path = row.path(&group.outer_row);
                    value.map_level_predicates(&mut |depth, pred| pred.beneath(&path, depth));
                    value
                })
            }),
            &nested.param,
        );
        let pair = Tile::record(HashMap::from([
            (tuple_field(0), values),
            (tuple_field(1), domain.clone()),
        ]));
        let codomain = Tile::record(HashMap::from([
            (tuple_field(0), pair),
            (tuple_field(1), slots),
        ]));
        // One run per level above the positions, contiguous because the drive is
        // sequential — order-dependent logic is what an induction store exists for, so there
        // is nothing to reorder. A level's key begins a new run wherever the path down to it
        // differs from the previous row's, so a nest of any depth is one walk.
        let depth = nested.rows.len();
        let mut keys: Vec<Vec<Value>> = vec![Vec::new(); depth];
        // `starts[d]` indexes `keys[d]`, one entry per key of the level above it; the top
        // level stands at the one row every tile has.
        let mut starts: Vec<Vec<usize>> = vec![Vec::new(); depth];
        starts[0].push(0);
        let mut position_starts: Vec<usize> = Vec::new();
        let mut prev: Option<&Path> = None;
        // A group stands until a release names its outer row whole, so an outer row whose
        // inner rows are all released is a key with no position under it.
        let mut at = 0;
        for group in groups {
            let path = &group.outer_row;
            for d in 0..depth {
                if prev.is_some_and(|q| q[..=d] == path[..=d]) {
                    continue;
                }
                match starts.get_mut(d + 1) {
                    Some(below) => below.push(keys[d + 1].len()),
                    None => position_starts.push(at),
                }
                keys[d].push(path[d].clone());
            }
            at += group.inner_rows.len();
            prev = Some(path);
        }
        // Which rows are complete is the drive's to say, from its source, at every level
        // it renders. Reading it off the window instead ("every row but the last") never
        // finishes the row being run, which is the one the enclosing body is waiting on —
        // and a standing level's last row is the one the loop around it waits for, so a
        // window-derived answer deadlocks the nest rather than merely lagging it.
        // A drive that is `done` says every level is complete, so it owes no per-level
        // statement — which is how the over-and-released end state renders without one.
        debug_assert!(
            done || complete_rows.len() == depth,
            "the drive states completion at each of the {depth} row levels it renders, got \
             {}",
            complete_rows.len()
        );
        let mut tile = Tile::grouped(
            position_starts,
            domain,
            Box::new(codomain),
            complete_positions,
            BitSet::new(),
        );
        for d in (0..depth).rev() {
            let level_complete = if done {
                Predicate::True
            } else {
                complete_rows[d].clone()
            };
            tile = Tile::grouped(
                std::mem::take(&mut starts[d]),
                Tile::from_values(std::mem::take(&mut keys[d]), &nested.rows[d]),
                Box::new(tile),
                level_complete,
                BitSet::new(),
            );
        }
        tile
    }
}

/// Store and source subscriptions that wake a transaction driver.
struct TransactionDriverInputs {
    consumer: SharedConsumer,
    /// Source deliveries land on the driver's pipeline.
    placement: crate::interpreter::dispatcher::Placement,
    store_producer: Box<dyn TileProducer>,
    source_producer: Box<dyn TileProducer>,
    /// Set by every notification the source sends, for a driver that pulls the source
    /// only when it has news ([`InductionDriverProducer`], [`TransactDriverProducer`]).
    source_news: crate::interpreter::tile_operators::Arrivals,
}

fn subscribe_transaction_driver_inputs(
    store_op: &std::sync::Arc<dyn TileOperator>,
    source_op: &std::sync::Arc<dyn TileOperator>,
    item_level: CurryLevel,
    consumer: Box<dyn Consumer>,
    cx: &mut SubscribeContext,
) -> TransactionDriverInputs {
    let consumer = shared_consumer(consumer);
    let source_news = crate::interpreter::tile_operators::Arrivals::new();
    let (entry, placement) =
        crate::interpreter::dispatcher::Entry::unplaced(source_op.tiling().clone());
    let entry = crate::interpreter::notifications::through_values(item_level, Box::new(entry));
    let source_producer = source_op.clone().subscribe(
        source_op.tiling().universal_guard(),
        source_news.consumer(entry),
        cx,
    );
    let store_entry =
        crate::interpreter::dispatcher::Entry::at(placement.clone(), source_op.tiling().clone());
    let wake = crate::interpreter::widening(Box::new(store_entry));
    let store_producer = store_op
        .clone()
        .subscribe(store_op.tiling().universal_guard(), wake, cx);
    TransactionDriverInputs {
        consumer,
        placement,
        store_producer,
        source_producer,
        source_news,
    }
}

/// What a **nested** drive carries and a top-level one does not.
///
/// Two facts, and nothing else: a nested body takes the enclosing parameter beside its
/// slots, and a nested accumulator restarts at each enclosing position. Everything else about
/// the drive is the same operation at a deeper path.
pub struct NestedDrive<T> {
    /// The enclosing positions and parameter the body input carries.
    pub body: NestedBody,
    /// One parameter per enclosing row, shared by every inner position.
    pub enclosing: T,
}

/// The induction body's input, produced from the store read back through the
/// cycle: `DataFunction(Pos → {_0: prev_{k₀}, …, _{r-1}: prev_{k_{r-1}}, _r: item})` — the
/// flat `(prev…, item)` tuple the body's `let kᵢ = p.i … let item = p.r` shape expects,
/// wrapped in the enclosing parameter where the body takes one.
///
/// The driver owns **no** part of the recurrence. The store's decided frontier
/// says which position to iterate next: [`CommitEngine::step`] advances the
/// watermark unconditionally (a carry decides its position without appending a
/// change), and the changelog is keyed by the positions themselves, so a frontier
/// of `w` means every position up to `w` is decided and the next delivered one may
/// go. The previous accumulator is that key's value *at* the frontier
/// ([`store_value_at`], one fold per read key), or the store's seed before the
/// first position. Folding at the frontier rather than taking the key's latest
/// write ([`store_current`]) is the honest read even though a contiguously driven
/// store makes the two agree: the position being fed *is* the frontier, so "as of
/// the position" is what the recurrence means. The emitted row is therefore a pure
/// function of the store tile and the source tile, with nothing cached that could
/// drift.
///
/// This is the [`InductionStore`]'s cycle partner: store → body → driver →
/// `FanOut::new_cyclic(store)`. Emitting only the frontier's position is what
/// makes the cycle well-founded — the body is never asked for a position whose
/// predecessor is undecided.
///
/// **A nested drive is this one at a deeper path.** Everything it indexes — the source's
/// items, the store's frontier, the window's rows, the region it has consumed — is named
/// by the path that reaches it, and a drive with no rows above it has paths of one
/// component. Its two additions ride [`NestedDrive`]:
///
/// - Each enclosing row starts with its store's seed and carries within that row.
/// - The nested body takes `((ᴘ, Pos), slots)`. The driver pairs the enclosing
///   parameter with the position column when it renders the window.
///
/// Over `for x in [1,2,3]: for y in [1,2]: total += x*y` each enclosing position's seed
/// equals the previous position's final, since the enclosing writer writes back exactly that.
/// An enclosing body that writes the accumulator between two runs of the inner loop makes
/// them differ.
pub struct InductionDriver {
    base: OperatorBase,
    /// The store read back through the cyclic `FanOut`.
    store_op: std::sync::Arc<dyn TileOperator>,
    /// The iteration source — the items of each row's extent, curried one level per row
    /// above the positions.
    source_op: std::sync::Arc<dyn TileOperator>,
    /// `None` for a drive whose body takes the position alone.
    nested: Option<NestedDrive<std::sync::Arc<dyn TileOperator>>>,
    /// Accumulator keys the body reads, in body-parameter order.
    read_keys: Vec<Value>,
    read_extents: Vec<Extent>,
    /// The item slot's tiling, taken from the source ([`source_item_tiling`]).
    item: Tiling,
    /// The positions within one row, which is the body input's domain.
    positions: Extent,
    /// The last position a predecessor driver emitted, or `None` for one starting
    /// with its source. Both of the producer's cursors are seeded from it, in
    /// [`subscribe`](TileOperator::subscribe). Only a drive with no rows above it resumes,
    /// its predecessor being a drive of the same loop rather than of the one around it.
    resumed_after: Option<Position>,
}

impl InductionDriver {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        store_op: std::sync::Arc<dyn TileOperator>,
        source_op: std::sync::Arc<dyn TileOperator>,
        nested: Option<NestedDrive<std::sync::Arc<dyn TileOperator>>>,
        read_keys: Vec<Value>,
        read_extents: Vec<Extent>,
        item_extent: Extent,
        positions: Extent,
        resumed_after: Option<Position>,
    ) -> Self {
        assert_eq!(
            read_keys.len(),
            read_extents.len(),
            "each read key carries its own value extent"
        );
        assert!(
            resumed_after.is_none() || nested.is_none(),
            "a drive with rows above it does not resume: its predecessor is the drive of \
             the loop around it, which resumes on its behalf"
        );
        let body = nested.as_ref().map(|n| &n.body);
        // The drive walks the rows above its positions and the positions themselves; the
        // item is what the source holds under all of those.
        let item = source_item_tiling(source_op.tiling(), body.map_or(0, |b| b.rows.len()) + 1);
        assert_eq!(
            item.extent(),
            item_extent,
            "the source delivers the items the drive was built for"
        );
        Self {
            base: OperatorBase::new(body_input_tiling(
                &positions,
                body,
                &read_extents,
                item.clone(),
            )),
            store_op,
            // **No `Memo` over the source.** This drive's release to it is its progress
            // record — `reclaim_consumed` reclaims the prefix it has emitted, and
            // [`FanOut::released_position_of`] reads that back to place a replacement drive
            // across a reload. A `Memo` releases what it has *cached* rather than what its
            // consumer has finished with, so one here reports the whole source consumed on
            // the first pull and the replacement starts past the end.
            source_op,
            nested,
            read_keys,
            read_extents,
            item,
            positions,
            resumed_after,
        }
    }

    /// A nested drive's own inputs, with the enclosing positions read off `pair_domain`.
    ///
    /// `standing` are the levels the induction store sits under and leaves standing; `pair_domain`
    /// is the `(enclosing, inner)` domain the writer sequences its positions in, whose
    /// enclosing component is the level of the induction store's rows.
    pub fn nested_parts(
        enclosing_op: std::sync::Arc<dyn TileOperator>,
        standing: Vec<Extent>,
        pair_domain: &Extent,
    ) -> (NestedDrive<std::sync::Arc<dyn TileOperator>>, Extent) {
        let (rows, inner) = split_pair_domain(pair_domain).unwrap_or_else(|| {
            panic!("a nested store sequences its positions as pairs, got {pair_domain}")
        });
        let nested = NestedDrive {
            body: NestedBody {
                rows: [standing.as_slice(), std::slice::from_ref(&rows)].concat(),
                param: source_item_tiling(enclosing_op.tiling(), standing.len() + 1),
            },
            enclosing: enclosing_op,
        };
        (nested, inner)
    }
}

impl TileOperator for InductionDriver {
    impl_operator_base!();

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        visit(value("store_op", &*self.store_op));
        visit(value("source_op", &*self.source_op));
        if let Some(nested) = &self.nested {
            visit(value("enclosing_op", &*nested.enclosing));
        }
    }

    fn subscribe(
        self: std::sync::Arc<Self>,
        _intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        let source_news = crate::interpreter::tile_operators::Arrivals::new();
        let (entry, placement) =
            crate::interpreter::dispatcher::Entry::unplaced(self.source_op.tiling().clone());
        let source_producer = self.source_op.clone().subscribe(
            self.source_op.tiling().universal_guard(),
            source_news.consumer(Box::new(entry)),
            cx,
        );
        // A seed can wake an enclosing row before any of its positions is decided.
        let entry = crate::interpreter::dispatcher::Entry::at(
            placement.clone(),
            self.source_op.tiling().clone(),
        );
        let store_producer = self.store_op.clone().subscribe(
            self.store_op.tiling().universal_guard(),
            crate::interpreter::notifications::through_values(
                CurryLevel::new(self.store_op.tiling().levels()),
                Box::new(entry),
            ),
            cx,
        );
        let nested = self.nested.as_ref().map(|n| NestedDrive {
            body: n.body.clone(),
            enclosing: n.enclosing.clone().subscribe(
                n.enclosing.tiling().universal_guard(),
                Box::new(crate::interpreter::dispatcher::Entry::at(
                    placement.clone(),
                    n.enclosing.tiling().clone(),
                )),
                cx,
            ),
        });
        let rendered = self.tiling().empty_tile();
        crate::interpreter::tile_operators::share_breaker(InductionDriverProducer {
            base: ProducerBase::new(
                InductionDriverProducer::alloc_id(),
                self.tiling(),
                self.clone(),
                cx,
            )
            .breaking(shared_consumer(consumer), placement),
            read_keys: self.read_keys.clone(),
            state: std::sync::Mutex::new(InductionDriverState {
                store_producer,
                source_producer,
                source_news,
                source: DecodedSource::default(),
                nested,
                window: DriverWindow::new(
                    self.positions.clone(),
                    self.nested.as_ref().map(|n| n.body.clone()),
                    self.read_extents.clone(),
                    self.item.clone(),
                    None,
                ),
                // A resuming driver has already emitted every position up to the one
                // its predecessor reached, whose rows are gone. The item cursor is where
                // that is said: it is what the next position to iterate is taken from,
                // and what the store's frontier is checked against. `None` for a driver
                // starting with its source, which has emitted nothing.
                emitted_through: self.resumed_after.clone().map(one_component),
                decided_through: self.resumed_after.clone().map(one_component),
                // And inherits the release cursor with it. A resuming driver has no
                // interest in the prefix below the position it starts at, which is
                // what this cursor records; leaving it empty would have this driver
                // re-release a prefix its predecessor already released, and would
                // read a position the source re-offers there as an out-of-order
                // arrival.
                source_released_through: self.resumed_after.clone().map(one_component),
                source_fully_released: false,
                // The predecessor settled this prefix before releasing it. The new reader can
                // receive just the next position, with no statement about those earlier keys.
                source_complete: self
                    .resumed_after
                    .iter()
                    .map(|position| {
                        Predicate::at_or_below_in(position.value().clone(), &self.positions)
                    })
                    .collect(),
                rendered,
            }),
        })
    }
}

/// A position of a drive with no rows above it, as the path that names it.
fn one_component(position: Position) -> Path {
    Path::from(vec![position.into_value()])
}

/// Both drivers retain pending items across source reads. Induction removes
/// an item when it emits the position. A transaction keeps it through retries
/// until the store confirms the commit.
#[derive(Default)]
struct DecodedSource {
    /// The items the source delivers, in drive order ([`decode_source_paths`]).
    items: BTreeMap<Path, Tile>,
    /// Induction tracks held paths, including deleted rows, until release.
    held: BTreeSet<Path>,
    /// Whether the source said it will add nothing more.
    terminal: bool,
}

impl DecodedSource {
    /// Each delivery replaces the items it names. Positions waiting beyond a gap
    /// stay in the map until the driver emits them.
    fn read_new(
        &mut self,
        source: &dyn TileProducer,
        levels_above: usize,
        news: Projection,
        known: Option<&Predicate>,
    ) -> Option<Tile> {
        if news == Projection::Nothing {
            return None;
        }
        // An update within an item requires that item's whole value.
        let positions = news.rows().above(CurryLevel::new(levels_above + 1));
        let fresh = match known {
            Some(known) => positions.minus(&Projection::keys_at(
                CurryLevel::new(levels_above),
                known.clone(),
            )),
            None => positions,
        };
        if fresh == Projection::Nothing {
            return None;
        }
        let src = source.get(fresh.guard(source.tiling()));
        self.items
            .extend(decode_source_paths(&src, levels_above + 1));
        self.terminal |= src.is_terminal();
        Some(src)
    }

    /// The smallest delivered path above `after`.
    fn next_delivered(&self, after: Option<&Path>) -> Option<&Path> {
        let from = after.map_or(Unbounded, Excluded);
        self.items
            .range::<Path, _>((from, Unbounded))
            .next()
            .map(|(p, _)| p)
    }

    /// Forget every path at or below `through`.
    fn forget_through(&mut self, through: &Path) {
        while let Some(entry) = self.items.first_entry()
            && entry.key() <= through
        {
            entry.remove();
        }
        while self.held.first().is_some_and(|p| p <= through) {
            self.held.pop_first();
        }
    }
}

/// An [`InductionDriverProducer`]'s state as a checkpoint copies it out.
#[derive(serde::Serialize, serde::Deserialize)]
struct InductionDriverCheckpoint {
    decided_through: Option<Path>,
    // Reload and replay can advance the cursor without pushing a body row.
    highest_pushed: Option<Path>,
    skipped_through: Option<Path>,
    rows: DriverRows,
    // Filtered positions can move the source release past the last emitted row.
    released_ahead: Option<Path>,
    // The window supplies the values. Its retained rows cannot prove which absent
    // positions or empty enclosing rows the body has already seen as complete.
    statements: Vec<Predicate>,
}

struct InductionDriverProducer {
    base: ProducerBase,
    read_keys: Vec<Value>,
    state: std::sync::Mutex<InductionDriverState>,
}
struct InductionDriverState {
    store_producer: Box<dyn TileProducer>,
    source_producer: Box<dyn TileProducer>,
    /// Regions the source has announced since the last pull.
    source_news: crate::interpreter::tile_operators::Arrivals,
    /// Pending items and held paths accumulated across source reads.
    source: DecodedSource,
    /// `None` for a drive whose body takes the position alone.
    nested: Option<NestedDrive<Box<dyn TileProducer>>>,
    /// The emitted rows and the body-input tile they render. This is the
    /// producer's own output, not recurrence state: a row is never read back to
    /// compute a later one.
    window: DriverWindow,
    /// The path of the highest position emitted, or `None` before the first. This is the
    /// item cursor, and it is not recoverable from the window, which a release compacts
    /// emitted rows away from.
    emitted_through: Option<Path>,
    /// The furthest frontier the store has shown. A row the store has decided whole and every
    /// reader has released leaves the store ([`Engines::remove_covered`]), and its frontier
    /// with it, so a store whose next row has not opened shows none. The store decides in
    /// drive order and never undoes a decision, so the frontier seen stands.
    decided_through: Option<Path>,
    /// Highest source path released back upstream. The driver never re-reads a position it
    /// has emitted and never reads a filtered one, so every emitted position, and every
    /// filtered one it has read past , is reclaimable; a co-iterated
    /// reader keeps its own positions live through the source's cross-producer release
    /// intersection.
    source_released_through: Option<Path>,
    /// Whether the whole source has been released (`True`) after the loop
    /// finished — the finite loop's `get_released_predicate() == True`
    /// end-state; issued once.
    source_fully_released: bool,
    /// What the source has called complete at each row level, accumulated across pulls.
    /// A complete path stays complete, but the source may stop saying so once this driver
    /// has released it, and the store can fold that row's last position after the
    /// release: the row's completeness is read here, not off the source's latest tile.
    source_complete: Vec<Predicate>,
    /// What the last consume rendered.
    rendered: Tile,
}

impl InductionDriverProducer {
    /// The window rendered, less every region released so far.
    ///
    /// [`DriverWindow::reclaim`] drops the rows a release covers whole, which is all a
    /// release naming positions asks. A release can also name part of a row's value — the
    /// items of a nest whose elements are collections are collections, and a `Memo` in
    /// front of this driver releases whatever it has cached — and a row it only partly
    /// covers stays in the window, so its released part is stripped here.
    fn render(
        &self,
        state: &InductionDriverState,
        done: bool,
        complete_rows: &[Predicate],
        read_past: &Predicate,
    ) -> Tile {
        let mut tile = state.window.render(done, complete_rows, read_past);
        tile.remove_guarded(self.obsolete_guard());
        tile
    }

    /// Reclaim the prefix this drive has consumed, in the store's changelog and in the
    /// source, and close the source once the drive is over.
    ///
    /// Both releases name a **path prefix** ([`domain_prefix`]) — the rows before the one
    /// being run entirely, and within that row everything up to the frontier — which is
    /// what a sequential drive has consumed at any depth. A drive with no rows above it
    /// has paths of one component, where that prefix is the watermark it always was.
    ///
    /// [`domain_prefix`]: crate::interpreter::tiling::domain_prefix
    fn reclaim_consumed(
        &self,
        state: &mut InductionDriverState,
        frontier: Option<&Path>,
        read_through: Option<Path>,
        done: bool,
    ) {
        // The drive only ever folds at the *frontier*, and the store's GC preserves the
        // carry source a live position reads inside a released prefix — so releasing
        // through the frontier never strands the fold, and without it the store's
        // `FanOut`-intersected release watermark could never advance past this cycle
        // slot and the changelog would grow with the loop.
        if let Some(frontier) = frontier {
            let levels = path_levels(state.store_producer.tiling());
            state
                .store_producer
                .release(domain_prefix_over(frontier.to_vec(), &levels));
        }
        // The source prefix this drive has consumed: what it has emitted, and the filtered
        // rows it has read past. It only ever reads the position it is about to emit and
        // never re-reads an earlier one.
        if let Some(through) = state.emitted_through.clone().max(read_through)
            && !state
                .source_released_through
                .as_ref()
                .is_some_and(|r| *r >= through)
        {
            let levels = path_levels(state.source_producer.tiling());
            state
                .source_producer
                .release(domain_prefix_over(through.to_vec(), &levels));
            state.source.forget_through(&through);
            state.source_released_through = Some(through);
        }
        if done && !state.source_fully_released {
            state
                .source_producer
                .release(TileGuard::Function(FunctionGuard::Domain(Predicate::True)));
            if let Some(nested) = state.nested.as_mut() {
                nested
                    .enclosing
                    .release(nested.enclosing.tiling().universal_guard());
            }
            state.source_fully_released = true;
        }
    }
}

impl InductionDriverProducer {
    fn visit_inputs_in_state(
        &self,
        state: &InductionDriverState,
        visit: &mut dyn FnMut(&str, &dyn TileProducer),
    ) {
        visit("store", &*state.store_producer);
        visit("source", &*state.source_producer);
        if let Some(nested) = &state.nested {
            visit("enclosing", &*nested.enclosing);
        }
    }
}

impl TileProducer for InductionDriverProducer {
    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        let state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        self.visit_inputs_in_state(&state_guard, visit);
    }

    fn visit_diagnostic_inputs(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) -> bool {
        let Ok(state) = try_unpoison(self.state.try_lock()) else {
            return false;
        };
        self.visit_inputs_in_state(&state, visit);
        true
    }

    fn state_info(&self) -> ProducerStateInfo {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;

        ProducerStateInfo::holding(state.window.held_values())
    }

    fn as_breaking(&self) -> Option<&dyn BreakingProducer> {
        Some(self)
    }

    /// A reader can pull any level of the emitted positions.
    fn restates(&self) -> Restates {
        Restates::Every
    }

    /// An output pull reads the rendered tile. Only a driver step pulls its inputs.
    fn input_level(&self, _role: &str, _level: CurryLevel) -> Option<CurryLevel> {
        None
    }

    fn answers_from_state(&self) -> bool {
        true
    }

    fn get_impl(&self, guard: TileGuard) -> Tile {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;

        state.rendered.restricted_after_release(
            &guard.projection_for(self),
            self.tiling(),
            self.obsolete_guard(),
        )
    }

    fn release_impl(&self, obsolete_guard: TileGuard) {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;

        // Retention only: this driver's cursor is the store's frontier, so a
        // release says nothing about progress — it only reclaims rows the body
        // has consumed and the store has decided.
        state.window.reclaim(&obsolete_guard);
    }
}

/// The source, enclosing parameter and store wake the driver.
impl Breaker for InductionDriverProducer {
    /// A loop drives its positions in order.
    fn consumes_concurrently(&self) -> bool {
        false
    }

    /// The source's tiling, which the entry in front of the source and the drive's release of the
    /// source are of. A morsel names one position's path, or nothing.
    fn input_tiling(&self, _: InputId) -> Tiling {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;

        state.source_producer.tiling().clone()
    }

    /// What the drive has released of its source: every position it has emitted or read past.
    fn input_released(&self, _: InputId) -> TileGuard {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;

        state.source_producer.obsolete_guard().clone()
    }

    fn as_producer(&self) -> Option<&dyn BreakingProducer> {
        Some(self)
    }

    fn consume_impl(&self, _: InputId, _: TileGuard) {
        let mut state = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        state.rendered = self.step(&mut state);
    }
}

impl BreakingProducer for InductionDriverProducer {
    fn retires_on_complete(&self) -> bool {
        true
    }

    /// The region the last step's rendering states.
    fn complete(&self) -> TileGuard {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;

        state.rendered.to_guard()
    }
}

impl InductionStoreProducer {
    pub(crate) fn settle_recovered_rows(&self, rows: &Projection) {
        let mut state = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        state
            .body_producer
            .release(rows.guard(state.body_producer.tiling()));
        for (_, seed) in &state.seed_producers {
            seed.release(rows.guard(seed.tiling()));
        }
        for (depth, complete) in state.complete_rows.iter_mut().enumerate() {
            *complete = complete.union(&rows.whole_keys_at(CurryLevel::new(depth)));
        }
        let tile = self.render_store(&state);
        state.breaker.publish(tile);
    }
}

impl Checkpointed for InductionDriverProducer {
    fn induction_recurrence(&self) -> Option<usize> {
        let state = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        state.store_producer.recurrence_of()
    }

    fn settle_recovered_rows(&self, rows: &Projection) {
        let mut state = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let depth = state.window.levels_above();
        let row_level = CurryLevel::new(depth - 1);
        let keys = rows.whole_keys_at(row_level);
        let guard = rows.guard(self.tiling());
        state.window.reclaim(&guard);
        state.rendered.remove_guarded(guard);
        if state
            .emitted_through
            .as_ref()
            .and_then(Path::split_position)
            .is_some_and(|(row, _)| keys.contains_path(row))
        {
            state.decided_through = state.emitted_through.clone();
        }
        let enclosing = &state
            .nested
            .as_ref()
            .expect("a recovered row has an enclosing parameter")
            .enclosing;
        for input in [&state.source_producer, &state.store_producer, enclosing] {
            input.release(rows.guard(input.tiling()));
        }
        if state.source_complete.len() <= depth {
            state.source_complete.resize(depth + 1, Predicate::False);
        }
        for (level, complete) in state.source_complete.iter_mut().enumerate() {
            *complete = complete.union(&rows.whole_keys_at(CurryLevel::new(level)));
        }
        state.source_fully_released |= keys.is_true();
    }

    /// The window holds each live value once. Its statements survive compaction.
    /// The source restates unreleased positions on the first pull after recovery.
    fn reserve_checkpoint(
        &self,
        mode: checkpoint::Reservation,
    ) -> Option<checkpoint::Reserved<'_>> {
        let state = mode.lock(&self.state)?;
        Some(Box::new(move || {
            let mut guards = Vec::new();
            self.visit_inputs_in_state(&state, &mut |_, p| guards.push(p.obsolete_guard()));
            let highest_pushed = state.window.highest_pushed.as_ref().map(|(row, pos)| {
                row.as_ref().map_or_else(
                    || one_component(pos.clone()),
                    |r| r.then(pos.value().clone()),
                )
            });
            assert!(
                highest_pushed <= state.emitted_through
                    && state.emitted_through <= state.source_released_through,
                "every pushed position is emitted and every emitted position has been released to the source"
            );
            let saved = InductionDriverCheckpoint {
                decided_through: state.decided_through.clone(),
                skipped_through: state
                    .emitted_through
                    .as_ref()
                    .filter(|p| Some(*p) != highest_pushed.as_ref())
                    .cloned(),
                highest_pushed,
                rows: state.window.rows.clone(),
                released_ahead: state
                    .source_released_through
                    .as_ref()
                    .filter(|p| Some(*p) > state.emitted_through.as_ref())
                    .cloned(),
                statements: state.rendered.chain_statements(),
            };
            checkpoint::detach(self.name(), saved, guards)
        }))
    }

    fn restore(&self, state: &[u8], guards: &[TileGuard]) {
        let saved = checkpoint::decode::<InductionDriverCheckpoint>(&self.name(), state);
        let mut state = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let [_, source, ..] = guards else {
            unreachable!("the induction driver subscribes to the store and source")
        };
        state.decided_through = saved.decided_through;
        assert_eq!(
            matches!(&saved.rows, DriverRows::Nested(_)),
            state.window.nested.is_some(),
            "a restored induction window has the compiled loop's nesting"
        );
        state.window.rows = saved.rows;
        state.window.highest_pushed = saved.highest_pushed.as_ref().map(|path| {
            let (rows, pos) = path
                .split_position()
                .expect("a pushed path names a position");
            (
                (!rows.is_empty()).then(|| Path::from(rows.to_vec())),
                Position::new(pos.clone()),
            )
        });
        state.emitted_through = saved.skipped_through.or(saved.highest_pushed);
        state.source_released_through = saved
            .released_ahead
            .or_else(|| state.emitted_through.clone());
        state.source_fully_released = source.is_universal();
        // A reloaded driver inherits its predecessor's consumed prefix without issuing
        // a release on the new subscription. The source must restate all other live keys.
        let mut released = source.clone();
        if let Some(through) = &state.source_released_through {
            let levels = path_levels(state.source_producer.tiling());
            released = released.union(&domain_prefix_over(through.to_vec(), &levels));
        }
        state.source_complete = released_completion(&released, state.window.levels_above())
            .expect("an induction driver releases whole source positions");
        let (positions, rows) = saved
            .statements
            .split_last()
            .expect("an induction output has a position level");
        assert_eq!(
            rows.len(),
            state.window.levels_above(),
            "a restored driver has one statement per enclosing level"
        );
        state.rendered = state.window.render(false, rows, positions);
    }

    fn recovered(&self) {
        let mut state = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        state.rendered.remove_guarded(self.obsolete_guard());
    }
}

impl InductionDriverProducer {
    /// A replayed decision can reach the store before the driver reaches its position.
    /// The body needs no new row in the skipped interval once every reader has released it.
    fn released_decision(&self, state: &InductionDriverState) -> Option<Path> {
        let through = state
            .decided_through
            .as_ref()
            .filter(|p| Some(*p) > state.emitted_through.as_ref())?;
        let levels = path_levels(self.tiling());
        let prefix = domain_prefix_over(through.to_vec(), &levels);
        let owed = match &state.emitted_through {
            Some(last) => guard_minus(&prefix, &domain_prefix_over(last.to_vec(), &levels)),
            None => prefix,
        };
        self.local_obsolete_guard()
            .subsumes(&owed)
            .then(|| through.clone())
    }

    /// Emit the next safe position when the store has decided its predecessor, then
    /// release the consumed inputs and render the body's input.
    fn step(&self, state: &mut InductionDriverState) -> Tile {
        // The driver is over once it has universally released the source: pulling it
        // again would break that release's promise, and every position has already
        // been emitted, so the live window is the whole remaining answer. The driver
        // owns the source, so the obligation is its to keep.
        if state.source_fully_released {
            return self.render(state, true, &[], &Predicate::False);
        }
        let levels_above = state.window.levels_above();
        let mut gaps = Predicate::False;
        if let Some(src) = state.source.read_new(
            &*state.source_producer,
            levels_above,
            state.source_news.take(),
            state.source_complete.get(levels_above),
        ) {
            state.source.held.extend(
                src.paths_at(CurryLevel::new(levels_above))
                    .into_iter()
                    .map(Path::from),
            );
            if levels_above == 0 {
                let Tile::DataFunction { domain, .. } = &src else {
                    unreachable!("a drive's source is a collection")
                };
                gaps = src
                    .level_statement()
                    .minus(&Predicate::from_column_value(domain));
            }
            // A held value can settle a path that no statement names. A later
            // pull can close the rest of the row without repeating that value.
            for level in 0..state.source_producer.tiling().levels() {
                let level_at = CurryLevel::new(level);
                if let Tile::DataFunction { .. } = src.values_at(level_at) {
                    let complete = src.complete_paths_at(level_at);
                    match state.source_complete.get_mut(level) {
                        Some(known) => *known = known.union(&complete),
                        None => state.source_complete.push(complete),
                    }
                }
            }
            // A whole child domain closes its enclosing row even when the source states
            // that completion only at the deeper level. Over a finite extent the source can
            // state a row through its last position without stating it `True`, so a row is
            // whole where its stated keys cover the level's extent.
            for level in (0..state.source_complete.len().saturating_sub(1)).rev() {
                let extent = state
                    .source_producer
                    .tiling()
                    .values_at(CurryLevel::new(level + 1))
                    .domain_extent();
                let whole = state.source_complete[level + 1].rows_whole_beneath_in(extent.as_ref());
                state.source_complete[level] = state.source_complete[level].union(&whole);
            }
            // Over a finite extent of rows, a statement of every row need not be `True`.
            let rows = state.source_producer.tiling().domain_extent();
            state.source.terminal |= state
                .source_complete
                .first()
                .is_some_and(|complete| complete.covers_extent(rows.as_ref()));
            // Invariant: no path at or below the cursor arrives after the drive has passed
            // it. The source may deliver in any order. The drive holds this by emitting a
            // position only once the source calls every path before it complete (`waits`
            // below), and nothing is added beneath a complete path. A path at or below the
            // cursor is still legitimate *here*: the release is what removes the consumed
            // prefix, and the source is free to honour it a pull late. The domain need not
            // be contiguous — a restricted source (`for l in [x for x in xs if p(x)]`)
            // delivers a subset of its extent's positions and the recurrence runs over
            // exactly those.
            debug_assert!(
                state.source.items.keys().all(|p| {
                    state.emitted_through.as_ref().is_none_or(|e| p > e)
                        || state
                            .source_released_through
                            .as_ref()
                            .is_some_and(|r| p <= r)
                }),
                "induction source delivered a position at or below the emitted cursor {:?} \
                 that was never released: {:?}",
                state.emitted_through,
                state.source.items.keys().collect::<Vec<_>>()
            );
        }
        let source_complete = state.source.terminal;
        let store = state
            .store_producer
            .get(state.store_producer.tiling().universal_guard());
        let frontier = frontier_path(&store).max(state.decided_through.clone());
        state.decided_through = frontier.clone();

        let known_complete = &state.source_complete;
        let source_complete_at = |level: CurryLevel| {
            known_complete
                .get(level.index())
                .cloned()
                .unwrap_or(Predicate::False)
        };
        if let Some(through) = self.released_decision(state) {
            state.emitted_through = Some(through);
        }
        // What the source calls complete, stated at the position level: each level's
        // statement read at the paths beneath it, completeness being downward-closed.
        let settled = (0..=levels_above)
            .map(|level| source_complete_at(CurryLevel::new(level)).descend(levels_above - level))
            .collect::<Predicate>();
        if frontier == state.emitted_through
            && let Some(pos) = state
                .source
                .next_delivered(state.emitted_through.as_ref())
                .cloned()
        {
            // The source can deliver positions out of order. Once the cursor passes
            // a position, the driver cannot return to it.
            let (rows, at) = pos
                .split_position()
                .expect("a delivered item has a position");
            let waits = !settled.subsumes(&state.window.held_path_prefix(rows, at, false));
            let carry = row_store(store, rows);
            let snapshot: Option<Vec<Value>> = self
                .read_keys
                .iter()
                .map(|k| store_value_now(carry.as_ref()?, k))
                .collect();
            let enclosing = match &state.nested {
                None => Some(None),
                Some(n) => {
                    let tile = n.enclosing.get(n.enclosing.tiling().universal_guard());
                    decode_source_paths(&tile, levels_above)
                        .into_iter()
                        .find(|(path, _)| &path[..] == rows)
                        .map(|(_, param)| Some(param))
                }
            };
            if !waits
                && let (Some(snapshot), Some(item), Some(enclosing)) =
                    (snapshot, state.source.items.get(&pos), enclosing)
            {
                let inner = Position::new(at.clone());
                let row = state.nested.is_some().then(|| Path::from(rows.to_vec()));
                state.window.push(
                    snapshot,
                    item.clone(),
                    enclosing,
                    row,
                    DriverKey::Induction(inner),
                );
                state.source.items.remove(&pos);
                state.emitted_through = Some(pos);
            }
        }

        // A driver's row is complete once its source has closed the row and its last
        // position has been emitted. The store decides that position when the body supplies
        // its value, just as it does for the final position of the whole source.
        // A flat loop has no enclosing row to close. Its next pending position
        // suffices to decide how far the driver can release.
        let pending_positions = if levels_above == 0 {
            Vec::new()
        } else {
            unissued_positions(state.source.items.keys(), state.emitted_through.as_ref())
        };
        let complete_rows: Vec<Predicate> = (0..levels_above)
            .map(|level| {
                source_complete_at(CurryLevel::new(level))
                    .intersect(&rows_without_pending_positions(level, &pending_positions))
            })
            .collect();

        // Every position of a complete source has been emitted: the body input is final,
        // and that terminality propagates through the body's decision stream to close the
        // induction store's frontier. A complete source holds every path it will ever deliver, so
        // "no delivered path above the cursor" means "there is no next" — the question a
        // restricted source needs asked, since the position one past the cursor may simply
        // not be in its domain.
        //
        // The last emitted position can still be passing through the body to the store.
        let pending = state
            .source
            .next_delivered(state.emitted_through.as_ref())
            .cloned();
        let done = source_complete && pending.is_none();
        // Before the lowest pending item, every decided key was emitted or holds no item.
        // Known-absent keys beyond that prefix are also finished; they emit no item and
        // need not wait for an intervening item to run.
        let read_past = match levels_above {
            0 => {
                let complete = source_complete_at(CurryLevel::OUTERMOST);
                let prefix = match &pending {
                    Some(next) => complete.intersect(&Predicate::below_in(
                        next[0].clone(),
                        &state
                            .source_producer
                            .tiling()
                            .domain_extent()
                            .expect("a drive's source is a collection"),
                    )),
                    None => complete,
                };
                // The previous output still states gaps beyond the prefix even after
                // the source has reclaimed them. Only new gaps need a release.
                prefix.union(&state.rendered.level_statement()).union(&gaps)
            }
            _ => Predicate::False,
        };
        // The filtered rows this drive has read past, at every depth: the highest path the
        // source holds, deleted rows included, below the next one to run, where the source
        // calls it complete along with every path before it (the source states
        // the rule for a drive with no rows above it).
        let read_through = state
            .source
            .held
            .range::<Path, _>((Unbounded, pending.as_ref().map_or(Unbounded, Excluded)))
            .rfind(|p| {
                let (rows, at) = p
                    .split_position()
                    .unwrap_or_else(|| unreachable!("a source path names a position"));
                settled.subsumes(&state.window.held_path_prefix(rows, at, true))
            })
            .cloned();
        self.reclaim_consumed(state, frontier.as_ref(), read_through, done);
        // Release each completed row from the source once all its positions are decided.
        let rows: Vec<TileGuard> = complete_rows
            .iter()
            .enumerate()
            .filter(|(_, rows)| !rows.is_false())
            .map(|(level, rows)| {
                CurryLevel::new(level)
                    .wrap_guard(TileGuard::Function(FunctionGuard::Domain(rows.clone())))
            })
            .collect();
        if !rows.is_empty() {
            let rows = TileGuard::flatten_or(rows);
            if let Some(n) = &state.nested {
                n.enclosing.release(rows.clone());
            }
            if !guard_minus(&rows, &state.source_producer.obsolete_guard()).is_empty() {
                state.source_producer.release(rows);
            }
        }
        if !gaps.is_false() {
            state
                .source_producer
                .release(TileGuard::Function(FunctionGuard::Domain(gaps)));
        }
        self.render(state, done, &complete_rows, &read_past)
    }
}

/// The transaction body's input, produced from the store read back through the
/// cycle: `DataFunction((step, item position, tick) → {_0: snap_{k₀}, …, _{r-1}: snap_{k_{r-1}}, _r:
/// item})` — the [`InductionDriver`]'s sibling, differing only in how the item
/// advances.
///
/// The store publishes the latest validation outcome for each writer. The driver reads the
/// outcome for its pending item and snapshot before taking another item or retrying the same
/// item. The writer releases validated attempt rows through its body.
pub struct TransactDriver {
    pub(crate) ordered: bool,
    /// These cells gate the first attempt but supply no snapshot slot.
    write_only: Vec<SmolStr>,
    base: OperatorBase,
    writer: usize,
    /// The source positions the retired drive this one replaces had released, exactly, or
    /// `None` for a fresh drive. Those items are finished, so this drive does not attempt them
    /// again, and the items between them are not, so it does.
    resumed_from: Option<Predicate>,
    /// The store read back through the cyclic `FanOut`.
    store_op: std::sync::Arc<dyn TileOperator>,
    /// The transaction source — one item per transaction to attempt.
    source_op: std::sync::Arc<dyn TileOperator>,
    /// Runtime keys the body reads a snapshot of, in body-parameter order.
    read_keys: Vec<Value>,
    read_extents: Vec<Extent>,
    /// The item slot's tiling, taken from the source ([`source_item_tiling`]).
    item: Tiling,
    /// The source position forms the second component of an attempt key.
    item_positions: Extent,
}

/// The step leads the key so a retry and an out-of-order item both advance it.
fn attempt_domain(items: &Extent) -> Extent {
    Extent::record(HashMap::from([
        (tuple_field(0), Extent::UInt),
        (tuple_field(1), items.clone()),
        (tuple_field(2), Extent::UInt),
    ]))
}

/// The driver assigns one step per attempt. Only the source position has a
/// program-dependent type. The body sees the same three columns as any tuple.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
struct AttemptKey {
    step: u64,
    item: Position,
    tick: u64,
}

impl AttemptKey {
    /// A path predicate takes a complete value, including the two non-ordering fields.
    fn value(&self) -> Value {
        Value::Record(HashMap::from([
            (tuple_field(0), Value::UInt(self.step)),
            (tuple_field(1), self.item.value().clone()),
            (tuple_field(2), Value::UInt(self.tick)),
        ]))
    }

    fn columns<'a>(keys: impl Iterator<Item = &'a Self>, extent: &Extent) -> Tile {
        let (mut steps, mut items, mut ticks) = (Vec::new(), Vec::new(), Vec::new());
        for key in keys {
            steps.push(key.step);
            items.push(key.item.value().clone());
            ticks.push(key.tick);
        }
        Tile::tuple(vec![
            Tile::from_uints(steps),
            Tile::from_values(items, extent),
            Tile::from_uints(ticks),
        ])
    }

    /// The body preserves the driver's domain. Step alone identifies a row within one writer.
    fn steps(domain: &Tile) -> &[u64] {
        let Tile::Record { fields, .. } = domain else {
            panic!("an attempt domain has three columns")
        };
        let Tile::Scalar(ColumnValue::UInts(steps)) = &fields[&tuple_field(0)] else {
            panic!("attempt steps are unsigned integers")
        };
        steps
    }

    fn at(domain: &Tile, row: usize) -> Self {
        let Tile::Record { fields, .. } = domain else {
            panic!("an attempt domain has three columns")
        };
        Self {
            step: Self::steps(domain)[row],
            item: Position::new(fields[&tuple_field(1)].index_at(row)),
            tick: fields[&tuple_field(2)].index_at(row).as_uint(),
        }
    }
}

/// Exactly one item and snapshot can occur at a given step. All other combinations
/// at that step are decided absent, even when source keys arrive out of order.
fn attempt_prefix(step: u64) -> Predicate {
    Predicate::record(HashMap::from([
        (tuple_field(0), Predicate::at_or_below(Value::UInt(step))),
        (tuple_field(1), Predicate::True),
        (tuple_field(2), Predicate::True),
    ]))
}

/// Every step and snapshot for the given source positions.
fn for_items(items: Predicate) -> Predicate {
    if items.is_false() {
        return Predicate::False;
    }
    Predicate::record(HashMap::from([
        (tuple_field(0), Predicate::True),
        (tuple_field(1), items),
        (tuple_field(2), Predicate::True),
    ]))
}

/// An item is finished when no open attempt key names it. Projecting each product of
/// the complement keeps correlations between steps, positions and snapshots intact.
pub(super) fn finished_items(statement: &Predicate) -> Predicate {
    use crate::interpreter::tiling::RecordPredicate;
    // A single product covers every attempt for an item exactly when it
    // admits every step and tick. Correlated products need the full projection.
    if let Predicate::Record(RecordPredicate::Factorized(fields)) = statement {
        return if fields[&tuple_field(0)].is_true() && fields[&tuple_field(2)].is_true() {
            fields[&tuple_field(1)].clone()
        } else {
            Predicate::False
        };
    }
    let open = Predicate::True.minus(statement);
    let fields = HashMap::from([
        (tuple_field(0), ()),
        (tuple_field(1), ()),
        (tuple_field(2), ()),
    ]);
    let missing = |arm: &Predicate| arm.split_record(&fields)[&tuple_field(1)].clone();
    let items = match open.alternatives() {
        Some(arms) => arms.iter().map(missing).collect::<Predicate>(),
        None => missing(&open),
    };
    Predicate::True.minus(&items)
}

impl TransactDriver {
    pub(crate) fn share_map(&mut self, i: usize) {
        let Tiling::DataFunction { codomain, .. } = &mut self.base.tiling else {
            unreachable!()
        };
        let Tiling::Record(fields) = codomain.as_mut() else {
            unreachable!()
        };
        fields.insert(tuple_field(i), Tiling::Scalar(self.read_extents[i].clone()));
    }

    /// Each attempt key carries the step, source position and snapshot tick.
    /// The store input reads `fan.view(StoreView::Decisions(writer))` through a recurrence
    /// slot so a rejection wakes the driver even when the clock stands still.
    /// `write_keys` names the cells the writer can update, excluding its reply taps.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        store_op: std::sync::Arc<dyn TileOperator>,
        writer: usize,
        source_op: std::sync::Arc<dyn TileOperator>,
        read_keys: Vec<Value>,
        write_keys: &[Value],
        read_extents: Vec<Extent>,
        item_extent: Extent,
        resumed_from: Option<Predicate>,
    ) -> Self {
        debug_assert_eq!(
            read_keys.len(),
            read_extents.len(),
            "each read key carries its own value extent"
        );
        let item = source_item_tiling(source_op.tiling(), 1);
        assert_eq!(
            item.extent(),
            item_extent,
            "the source delivers the items the drive was built for"
        );
        let Tiling::DataFunction {
            domain: item_positions,
            ..
        } = source_op.tiling()
        else {
            unreachable!("a transaction source is a collection of items")
        };
        let item_positions = item_positions.clone();
        Self {
            base: OperatorBase::new(body_input_tiling(
                &attempt_domain(&item_positions),
                None,
                &read_extents,
                item.clone(),
            )),
            store_op,
            writer,
            ordered: false,
            write_only: write_keys
                .iter()
                .filter(|key| !read_keys.contains(key))
                .map(|key| store_key_name(key).expect("a cell write names a store key"))
                .collect(),
            source_op,
            read_keys,
            read_extents,
            item,
            item_positions,
            resumed_from,
        }
    }
}

impl TileOperator for TransactDriver {
    impl_operator_base!();

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        visit(value("store_op", &*self.store_op));
        visit(value("source_op", &*self.source_op));
    }

    fn subscribe(
        self: std::sync::Arc<Self>,
        _intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        let inputs = subscribe_transaction_driver_inputs(
            &self.store_op,
            &self.source_op,
            CurryLevel::new(1),
            consumer,
            cx,
        );
        // The source producer is the entry in front of the source's slot, whose own release
        // record starts empty while the slot starts at the replaced drive's release. The record
        // takes that release exactly, the items between the released ones unfinished, so the
        // drive reads from it what is finished, a source released whole included.
        if let Some(released) = &self.resumed_from {
            inputs
                .source_producer
                .release(TileGuard::Function(FunctionGuard::Domain(released.clone())));
        }
        crate::interpreter::tile_operators::share_breaker(TransactDriverProducer {
            ordered: self.ordered,
            base: ProducerBase::new(
                TransactDriverProducer::alloc_id(),
                self.tiling(),
                self.clone(),
                cx,
            )
            .breaking(inputs.consumer, inputs.placement),
            writer: self.writer,
            read_keys: self.read_keys.clone(),
            write_only: self.write_only.clone(),
            state: std::sync::Mutex::new(TransactionDriverState {
                rendered: self.tiling().empty_tile(),
                store_producer: inputs.store_producer,
                past: self
                    .resumed_from
                    .clone()
                    .map_or(Predicate::False, for_items),
                source_producer: inputs.source_producer,
                source_news: inputs.source_news,
                source_complete: Predicate::False,
                source: DecodedSource::default(),
                // A retry takes a fresh step at the same source position.
                window: DriverWindow {
                    shared_maps: {
                        let Tiling::DataFunction { codomain, .. } = self.tiling() else {
                            unreachable!()
                        };
                        let Tiling::Record(fields) = codomain.as_ref() else {
                            unreachable!()
                        };
                        (0..self.read_extents.len())
                            .filter(|&i| {
                                matches!(
                                    &fields[&tuple_field(i)],
                                    Tiling::Scalar(Extent::Function { .. })
                                )
                            })
                            .collect()
                    },
                    ..DriverWindow::new(
                        attempt_domain(&self.item_positions),
                        None,
                        self.read_extents.clone(),
                        self.item.clone(),
                        Some(self.item_positions.clone()),
                    )
                },
                pending_attempt: None,
            }),
        })
    }
}

/// A [`TransactDriverProducer`]'s state as a checkpoint copies it out.
#[derive(serde::Serialize, serde::Deserialize)]
struct TransactDriverCheckpoint {
    attempts: u64,
    rows: Vec<DriverRow>,
    pending: PendingAttempt,
    progress: AttemptProgress,
}

/// Validation can release the newest row before the driver reads its outcome.
/// A retry still needs the original item while the source is offline.
#[derive(serde::Serialize, serde::Deserialize)]
enum PendingAttempt {
    None,
    Retained,
    Released {
        item: Position,
        tick: u64,
        value: Box<Tile>,
    },
}

/// The attempt count supplies the step prefix. A terminal source can settle absent
/// items outside its release, and an acknowledgment can advance the release alone.
#[derive(serde::Serialize, serde::Deserialize)]
enum AttemptProgress {
    Released,
    Items(Predicate),
    Exhausted,
}

struct TransactDriverProducer {
    ordered: bool,
    writer: usize,
    base: ProducerBase,
    write_only: Vec<SmolStr>,
    /// Keys captured in each attempt row, in body parameter order.
    read_keys: Vec<Value>,
    state: std::sync::Mutex<TransactionDriverState>,
}
struct TransactionDriverState {
    rendered: Tile,
    store_producer: Box<dyn TileProducer>,
    source_producer: Box<dyn TileProducer>,
    /// Positions announced since the last source pull.
    source_news: crate::interpreter::tile_operators::Arrivals,
    /// Decided positions include items still waiting for validation.
    source_complete: Predicate,
    /// Pending items stay available across source deliveries and retries.
    source: DecodedSource,
    /// Source positions known to have no future attempt, projected onto attempt keys.
    /// The store already decides committed items when it validates their proposals.
    past: Predicate,
    /// Attempt rows retained until their readers release them.
    window: DriverWindow,
    /// The source item and snapshot of the attempt awaiting an outcome.
    pending_attempt: Option<(Position, Position)>,
}

impl TransactionDriverState {
    // An earlier attempt can still have readers after validation has moved on.
    fn history_tick(&self) -> Option<u64> {
        self.window
            .attempt_rows()
            .iter()
            .map(|r| r.attempt().tick)
            .chain(
                self.pending_attempt
                    .iter()
                    .map(|(_, tick)| tick.value().as_uint()),
            )
            .min()
    }
}

/// A driver holds at most the pending attempt and one earlier row. A body can defer its
/// release while a consume is in flight. The next consume releases the older row again.
const MAX_LIVE_ATTEMPTS: usize = 2;

impl TransactDriverProducer {
    /// Release `region`. Product arrivals need not form a
    /// prefix, so completing one item releases no position other than that item.
    fn release_source_region(&self, state: &mut TransactionDriverState, region: Predicate) {
        if region
            .minus(&state.source_producer.obsolete_guard().whole_keys())
            .is_false()
        {
            return;
        }
        state
            .source_producer
            .release(TileGuard::Function(FunctionGuard::Domain(region)));
        // A live source can go silent after an absent key or the last ack.
        // Exhaustion on a closed source already notifies the store.
        if !state.source.terminal
            && let Some(gate) = state.source_producer.base().release_gate.get()
        {
            gate.request_checkpoint();
        }
    }

    /// The live window contains attempts for at most one source item. Validation releases
    /// each attempt row before the outcome lets the driver retry the item or advance. The
    /// writer can reclaim rows older than the newest attempt because they name the same item.
    /// Both a lone driver and one behind a fan-out keep the window within [`MAX_LIVE_ATTEMPTS`].
    fn debug_assert_window_invariants(&self, state: &TransactionDriverState) {
        let rows = state.window.attempt_rows();
        debug_assert!(
            rows.windows(2)
                .all(|pair| pair[0].attempt().item == pair[1].attempt().item),
            "the driver's live window spans more than one item: {:?}",
            rows.iter().map(|r| &r.attempt().item).collect::<Vec<_>>(),
        );
        debug_assert!(
            rows.len() <= MAX_LIVE_ATTEMPTS,
            "the driver's live window holds {} attempts (bound {MAX_LIVE_ATTEMPTS}) — a \
             superseded row is not being reclaimed, so a contended item costs O(retries) \
             rows retained and O(retries²) body rows evaluated",
            rows.len()
        );
    }
}

impl TransactDriverProducer {
    fn advance(&self, state: &mut TransactionDriverState) -> Tile {
        let news = state.source_news.take();
        if news != Projection::Nothing
            && !state.source.terminal
            && !state.source_producer.obsolete_guard().is_universal()
        {
            let released = state.source_producer.obsolete_guard().whole_keys();
            if state.source_complete.is_false() {
                // A reloaded driver starts at the release of its previous subscription.
                state.source_complete = released.clone();
            }
            if let Some(src) = state.source.read_new(
                &*state.source_producer,
                0,
                news,
                Some(&state.source_complete),
            ) {
                let statement = src.level_statement();
                state.source_complete = state.source_complete.union(&src.complete_keys());
                let extent = state.source_producer.tiling().domain_extent();
                state.source.terminal |= state.source_complete.covers_extent(extent.as_ref());
                // Only this pull's statement can introduce gaps. An older item
                // still awaiting validation can be absent from this pull.
                let present = src
                    .live_keys()
                    .expect("a transaction source is a collection")
                    .map(|(_, key)| Predicate::point(key))
                    .collect::<Predicate>();
                let gaps = statement.minus(&present);
                let release = if state.source.terminal {
                    // Reload distinguishes exhaustion from acknowledging the last
                    // item. Only held deletions are released before exhaustion.
                    state.past = for_items(released.union(&gaps));
                    let Tile::DataFunction { domain, .. } = &src else {
                        unreachable!()
                    };
                    Predicate::from_column_value(domain).minus(&present)
                } else {
                    gaps
                };
                if !release.is_false() {
                    self.release_source_region(state, release);
                    if !state.source.terminal {
                        state.past = for_items(state.source_producer.obsolete_guard().whole_keys());
                    }
                }
            }
        }
        let read = state.store_producer.snapshot_read();
        let store = state
            .store_producer
            .get(state.store_producer.tiling().universal_guard());
        let frontier = store_frontier(&store);
        let mut rejected = None;
        if let Some((item, snapshot)) = &state.pending_attempt
            && let Tile::Store { attempts, .. } = &store
            && let Some(Some(outcome)) = attempts.get(self.writer)
            && &outcome.item == item
            && &outcome.snapshot == snapshot
            && decision_position(Some(outcome.step)) == state.window.attempts
            && (outcome.committed || frontier.as_ref().is_some_and(|at| at > snapshot))
        {
            let item = item.clone();
            state.pending_attempt = None;
            if outcome.committed {
                let path = one_component(item.clone());
                state.source.items.remove(&path);
                self.release_source_region(state, Predicate::point(item.into_value()));
            } else {
                debug_assert!(
                    frontier.as_ref().is_some_and(|at| at > &outcome.snapshot),
                    "a rejected attempt has a newer published snapshot"
                );
                rejected = Some(item);
            }
        }

        if let Some(f) = &frontier {
            release_store_below(&mut *state.store_producer, f.value().as_uint());
        }
        let next_item = if state.pending_attempt.is_some() {
            None
        } else if let Some(item) = &rejected {
            Some(one_component(item.clone()))
        } else {
            state
                .source
                .next_delivered(None)
                .filter(|path| {
                    // In an ordered loop the source releases committed items and decided gaps.
                    // A later position can start once those releases cover every earlier key.
                    !self.ordered || state.source.terminal || {
                        let domain = state
                            .window
                            .item_positions
                            .as_ref()
                            .expect("a transaction attempt carries its item position");
                        state
                            .source_producer
                            .obsolete_guard()
                            .whole_keys()
                            .subsumes(&Predicate::below_in(path[0].clone(), domain))
                    }
                })
                .cloned()
        };

        // A source can wake the driver before decision zero, so it checks the same cells as
        // CommitProducer::ready on the published tile. Snapshot reads cover the read set, even
        // a map with a missing entry. Write-only seeds stay present after the first attempt.
        if let Some(path) = &next_item
            && let Some(frontier) = frontier
            && (state.window.attempts > 0
                || self
                    .write_only
                    .iter()
                    .all(|name| store.store_base(name).is_some()))
            && let Some(snap_in) = self
                .read_keys
                .iter()
                .enumerate()
                .map(|(i, key)| {
                    if state.window.shared_maps.contains(i) {
                        let base = store.store_base(&store_key_name(key)?)?;
                        let Some(c) = base.store_row(0) else {
                            unreachable!("a shared transaction map has a published root")
                        };
                        let StoreRow::Map(map) = c else {
                            unreachable!("a shared transaction map has one root per publication")
                        };
                        Some(Value::Store(Box::new(StoreRow::Snapshot(
                            map.current.clone(),
                        ))))
                    } else {
                        store_value_at(&store, &frontier, key)
                    }
                })
                .collect::<Option<Vec<_>>>()
        {
            let pos = Position::new(path[0].clone());
            let item = state.source.items[path].clone();
            // An attempt occupies the next contiguous position: a retried item
            // takes a fresh one, which is why a row's source position and its own
            // position are separate here.
            let attempt = AttemptKey {
                step: state.window.attempts,
                item: pos.clone(),
                tick: frontier.value().as_uint(),
            };
            state
                .window
                .push(snap_in, item, None, None, DriverKey::Attempt(attempt));
            state.pending_attempt = Some((pos, frontier));
        }
        if let Some(read) = read {
            if !state.window.shared_maps.is_empty() {
                read.retain_history(state.history_tick());
            }
            read.pending(
                state
                    .pending_attempt
                    .as_ref()
                    .map(|(_, tick)| tick.value().as_uint()),
            );
        }
        self.debug_assert_window_invariants(state);
        // Exhaustion requires every source item to have committed and the source to have closed.
        // Acknowledging the last tagged item can itself make the release
        // universal. No further store or source notification need follow.
        // A terminal tile or accumulated statements covering the source extent
        // close the source. An empty live batch alone leaves it open. A driver
        // that inherits a whole release on reload has nothing left to read.
        let source_complete =
            state.source.terminal || state.source_producer.obsolete_guard().is_universal();
        let exhausted = source_complete && next_item.is_none() && state.pending_attempt.is_none();
        debug_assert!(
            !exhausted || state.window.attempt_rows().is_empty(),
            "the last validation releases the last attempt before the drive closes"
        );
        // Terminal once every item has finished. This is the writer's completeness signal
        // too: it owns no source of its own, so "all transactions attempted" is exactly this
        // tile closing. A live window that is momentarily empty over an incomplete source
        // stays non-terminal — the drained-but-live case.
        let done = exhausted;
        // An exhausted drive reads nothing more of its source, since the source can deliver no
        // more. It releases the source whole, as an induction drive does, rather than through the
        // last item acked, which names positions and not the source.
        if exhausted && !state.source_producer.obsolete_guard().is_universal() {
            state
                .source_producer
                .release(state.source_producer.tiling().universal_guard());
        }
        let mut tile = state.window.render(done, &[], &state.past);
        tile.remove_guarded(self.obsolete_guard().clone());
        tile.compact();
        tile
    }
}

impl Breaker for TransactDriverProducer {
    /// Transaction attempts are driven in order.
    fn consumes_concurrently(&self) -> bool {
        false
    }

    fn input_tiling(&self, _: InputId) -> Tiling {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;

        state.source_producer.tiling().clone()
    }

    fn input_released(&self, _: InputId) -> TileGuard {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;

        state.source_producer.obsolete_guard().clone()
    }

    fn as_producer(&self) -> Option<&dyn BreakingProducer> {
        Some(self)
    }

    fn consume_impl(&self, _: InputId, _: TileGuard) {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;

        state.rendered = self.advance(state);
    }
}

impl BreakingProducer for TransactDriverProducer {
    fn retires_on_complete(&self) -> bool {
        true
    }

    fn complete(&self) -> TileGuard {
        let state = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        state.rendered.to_guard()
    }
}

impl Checkpointed for TransactDriverProducer {
    /// The pending item and its snapshot tick survive validation even after the writer
    /// releases the attempt. The store supplies shared map roots at that tick.
    fn reserve_checkpoint(
        &self,
        mode: checkpoint::Reservation,
    ) -> Option<checkpoint::Reserved<'_>> {
        let state = mode.lock(&self.state)?;
        Some(Box::new(move || {
            let mut guards = Vec::new();
            self.visit_inputs_in_state(&state, &mut |_, p| guards.push(p.obsolete_guard()));
            let pending = match &state.pending_attempt {
                None => PendingAttempt::None,
                Some((item, tick)) => {
                    let latest = state.window.attempt_rows().last().filter(|row| {
                        decision_position(Some(row.attempt().step)) == state.window.attempts
                    });
                    if let Some(row) = latest {
                        debug_assert!(
                            &row.attempt().item == item
                                && row.attempt().tick == tick.value().as_uint(),
                            "the latest retained attempt names the pending item and snapshot"
                        );
                        PendingAttempt::Retained
                    } else {
                        PendingAttempt::Released {
                            item: item.clone(),
                            tick: tick.value().as_uint(),
                            value: Box::new(
                                state.source.items[&one_component(item.clone())].clone(),
                            ),
                        }
                    }
                }
            };
            let progress = if state.rendered.level_statement().is_true() {
                AttemptProgress::Exhausted
            } else {
                let items = finished_items(&state.past);
                if items == guards[1].whole_keys() {
                    AttemptProgress::Released
                } else {
                    AttemptProgress::Items(items)
                }
            };
            checkpoint::detach(
                self.name(),
                TransactDriverCheckpoint {
                    pending,
                    progress,
                    attempts: state.window.attempts,
                    rows: {
                        let mut rows = state.window.attempt_rows().to_vec();
                        for row in &mut rows {
                            // Shared roots come from the store at the retained attempt tick.
                            row.snapshot.retain(|v| !matches!(v, Value::Store(row) if matches!(row.as_ref(), StoreRow::Snapshot(_))));
                        }
                        rows
                    },
                },
                guards,
            )
        }))
    }

    fn restore(&self, state: &[u8], guards: &[TileGuard]) {
        let saved = checkpoint::decode::<TransactDriverCheckpoint>(&self.name(), state);
        let mut state = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        state.source = DecodedSource::default();
        let pending = match saved.pending {
            PendingAttempt::None => None,
            PendingAttempt::Retained => {
                let row = saved
                    .rows
                    .last()
                    .expect("a retained pending attempt has a row");
                let key = row.attempt();
                assert_eq!(
                    decision_position(Some(key.step)),
                    saved.attempts,
                    "the retained pending attempt is the latest issued step"
                );
                Some((key.item.clone(), key.tick, row.item.clone()))
            }
            PendingAttempt::Released { item, tick, value } => Some((item, tick, *value)),
        };
        state.pending_attempt = pending.map(|(item, tick, value)| {
            let path = one_component(item.clone());
            state.source.items.insert(path, value);
            (item, Position::new(Value::UInt(tick)))
        });
        state.window.attempts = saved.attempts;
        state.window.rows = DriverRows::Flat(saved.rows);
        state.past = match saved.progress {
            AttemptProgress::Released => for_items(guards[1].whole_keys()),
            AttemptProgress::Items(items) => for_items(items),
            AttemptProgress::Exhausted => Predicate::True,
        };
        let complete = state.window.emitted_prefix().union(&state.past);
        if let Some(read) = state.store_producer.snapshot_read() {
            if let Some((_, tick)) = &state.pending_attempt {
                read.retain(tick.value().as_uint());
            }
            if !state.window.shared_maps.is_empty() {
                read.enable_history();
                read.retain_history(state.history_tick());
            }
        }
        let Tile::DataFunction {
            domain_predicate, ..
        } = &mut state.rendered
        else {
            unreachable!()
        };
        *domain_predicate = complete;
    }

    fn restore_attempts(&self, engine: &CommitEngine) {
        let mut state = self.state.lock().unwrap();
        let window = &mut state.window;
        if window.shared_maps.is_empty() {
            return;
        }
        let log = engine.transactions();
        let DriverRows::Flat(rows) = &mut window.rows else {
            unreachable!("transaction attempts form a flat window")
        };
        for row in rows {
            let tick = row.attempt().tick;
            assert!(
                log.reclaimed_before().saturating_sub(1) <= tick
                    && tick <= log.watermark().value().as_uint(),
                "retained map history covers the original attempt tick"
            );
            // Ascending slots restore the original positions after capture omitted the roots.
            for slot in window.shared_maps.iter() {
                let key = &self.read_keys[slot];
                let CellValue::Map(base) = &engine.base[key] else {
                    unreachable!("a shared root reads a map")
                };
                let mut map = base.clone();
                for (_, change) in log.through(key, tick) {
                    map.apply(change);
                }
                row.snapshot
                    .insert(slot, Value::Store(Box::new(StoreRow::Snapshot(map))));
            }
        }
    }
    fn recovered(&self) {
        let mut state = self.state.lock().unwrap();
        let TransactionDriverState {
            window,
            store_producer,
            rendered,
            past,
            ..
        } = &mut *state;
        if !window.shared_maps.is_empty() {
            let read = store_producer
                .snapshot_read()
                .expect("a map driver has a snapshot slot");
            read.enable_history();
            if window.attempt_rows().is_empty() {
                return;
            }
        }
        let complete = rendered.level_statement();
        *rendered = window.render(complete.is_true(), &[], past);
        if let Tile::DataFunction {
            domain_predicate, ..
        } = rendered
        {
            *domain_predicate = complete;
        }
        rendered.remove_guarded(self.obsolete_guard().clone());
    }
}

impl TransactDriverProducer {
    fn visit_inputs_in_state(
        &self,
        state: &TransactionDriverState,
        visit: &mut dyn FnMut(&str, &dyn TileProducer),
    ) {
        visit("store", &*state.store_producer);
        visit("source", &*state.source_producer);
    }
}

impl TileProducer for TransactDriverProducer {
    impl_producer_base!();

    fn as_breaking(&self) -> Option<&dyn BreakingProducer> {
        Some(self)
    }

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        let state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        self.visit_inputs_in_state(&state_guard, visit);
    }

    fn visit_diagnostic_inputs(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) -> bool {
        let Ok(state) = try_unpoison(self.state.try_lock()) else {
            return false;
        };
        self.visit_inputs_in_state(&state, visit);
        true
    }

    fn state_info(&self) -> ProducerStateInfo {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;

        ProducerStateInfo::holding(state.window.held_values())
    }

    fn get_impl(&self, guard: TileGuard) -> Tile {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;

        let mut tile = guard
            .projection(&self.name())
            .apply(&state.rendered, self.tiling());
        tile.remove_guarded(self.obsolete_guard().clone());
        tile.compact();
        tile
    }

    fn release_impl(&self, obsolete_guard: TileGuard) {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;

        // A release reclaims an attempt row. The store's published outcome determines
        // whether its source item can also be released.
        state.window.reclaim(&obsolete_guard);
        if !state.window.shared_maps.is_empty()
            && let Some(read) = state.store_producer.snapshot_read()
        {
            read.retain_history(state.history_tick());
        }
        self.debug_assert_window_invariants(state);
    }
}

/// The body-input tiling both writers' drivers produce: `domain → {_0…_{r-1}: read, _r:
/// item}`, where `domain` is the loop's positions for an induction drive and the attempt
/// key for a transactional one. A nested drive stands the rows above its positions over
/// that, one level each, and wraps the slots with the enclosing parameter
/// ([`wrap_enclosing_tiling`]).
///
/// A read slot is opened the way every other store read is ([`Tiling::from_extent`]), so a
/// collection-valued read reaches the body as a level rather than as a map in a cell — which
/// is what lets the body iterate it. A write goes the other way: a store write is one value
/// per key, so what the body computes materializes where it becomes the decision's payload.
///
/// The item slot is the source's own, [`source_item_tiling`] taking it from there rather
/// than re-deriving it from the item's extent — which would call a record of columns one
/// column of records, and leave the drive converting between the two on every pull.
fn body_input_tiling(
    domain: &Extent,
    nested: Option<&NestedBody>,
    read_extents: &[Extent],
    item: Tiling,
) -> Tiling {
    let fields = body_input_fields(read_extents, item, |_, ext| Tiling::from_extent(ext));
    let slots = Tiling::Record(fields);
    let per_position = Tiling::data_function(
        domain.clone(),
        wrap_enclosing_tiling(nested.map(|n| &n.param), domain, slots),
    );
    match nested {
        None => per_position,
        // A nested store's body runs over a **path** — the rows above it, then the
        // position within the last — and the path is one level per component rather than
        // one encoded key.
        // Encoding it as a record position instead is what puts a product domain's
        // predicate on a sequenced one; a level is what the guards are already built for.
        Some(n) => n.rows.iter().rev().fold(per_position, |inner, rows| {
            Tiling::data_function(rows.clone(), inner)
        }),
    }
}

/// What a **nested** writer's body input carries beyond a flat one's.
#[derive(Clone, Debug)]
pub struct NestedBody {
    /// The collection levels above the positions, outermost first.
    ///
    /// The last is the enclosing positions, one row of the induction store each; anything
    /// before it **stands above** — levels the induction store sits under and leaves standing,
    /// which a nest deeper than two has. Depth lives in this list's length and nowhere in the code that walks it.
    pub rows: Vec<Extent>,
    /// The enclosing value `ᴘ` paired with each inner position when the window renders.
    pub param: Tiling,
}

/// A **nested** writer's body takes `((ᴘ, Pos), slots)` where a top-level one takes
/// `slots`: everything it reads from the enclosing position arrives as a slot, but the
/// parameter elimination gave it keeps the enclosing pair, so nothing is rewritten and
/// each level's body is exactly what the level above produced. This is that wrap, and
/// `None` is the top-level case.
fn wrap_enclosing_tiling(enclosing: Option<&Tiling>, domain: &Extent, slots: Tiling) -> Tiling {
    match enclosing {
        None => slots,
        Some(param) => Tiling::Record(HashMap::from([
            (
                tuple_field(0),
                Tiling::Record(HashMap::from([
                    (tuple_field(0), param.clone()),
                    (tuple_field(1), Tiling::cells(domain.clone())),
                ])),
            ),
            (tuple_field(1), slots),
        ])),
    }
}

/// The tiling of the items a drive's source delivers: the source's codomain past the
/// `levels` the drive itself walks — one for a flat drive, and for a nested one its rows
/// and the positions beneath them.
///
/// The body's item slot is that tiling, so an item is handed on exactly as the source
/// shaped it. Deriving it from the item's extent instead lands somewhere else for a record:
/// [`Tiling::from_extent`] answers for a **store read**, where a record with no collection
/// in it is one column of record values, while a source delivers it as a column per field.
fn source_item_tiling(source: &Tiling, levels: usize) -> Tiling {
    let mut at = source;
    for _ in 0..levels {
        let Tiling::DataFunction { codomain, .. } = at else {
            panic!(
                "a drive's source is a collection at each of the {levels} levels it walks, got {at}"
            )
        };
        at = codomain;
    }
    at.clone()
}

/// The body-input codomain fields `{_0..._{r-1}: read, _r: item}`, built over either
/// tilings or tiles. `r = read_extents.len()`.
///
/// A read slot is built from its extent, which is what the store says a key holds; the
/// item is passed ready-made, because what the source delivers says its shape and no
/// extent does ([`source_item_tiling`]).
///
/// The layout — read fields in order, then the item — is the contract between the
/// tiling a driver declares and the tile it renders, so both go through here. Two
/// spellings of it could drift into a tile that does not match its own tiling.
fn body_input_fields<T>(
    read_extents: &[Extent],
    item: T,
    read: impl Fn(usize, &Extent) -> T,
) -> HashMap<SmolStr, T> {
    let mut fields: HashMap<SmolStr, T> = HashMap::with_capacity(read_extents.len() + 1);
    for (i, ext) in read_extents.iter().enumerate() {
        fields.insert(tuple_field(i), read(i, ext));
    }
    fields.insert(tuple_field(read_extents.len()), item);
    fields
}

#[cfg(test)]
fn driver_row<'a>(driver_tile: &'a Tile, pos: &Position) -> (usize, &'a HashMap<SmolStr, Tile>) {
    let Tile::DataFunction {
        domain, codomain, ..
    } = driver_tile
    else {
        panic!("a transaction driver renders a collection of rows, got {driver_tile:?}")
    };
    let row = (0..domain.len())
        .find(|&i| &domain.index_at(i) == pos.value())
        .unwrap_or_else(|| panic!("the attempt {pos} is a row of its driver"));
    let Tile::Record { fields, .. } = codomain.as_ref() else {
        panic!("a transaction driver's row is a record of its slots")
    };
    (row, fields)
}

/// The `` `fired `` tag of a write's or a tap's `` {`fired{𝑉} | `idle} ``, matched by name
/// so a variant materialized in any arm order reads the same.
fn is_fired_tag(tag: &crate::ccl::FieldKey) -> bool {
    matches!(tag, crate::ccl::FieldKey::Name(n) if n == crate::ccl::V_FIRED)
}

/// Finds the newest attempt and the last step it supersedes. A body can reorder
/// its rows, so the last physical row need not carry the greatest step.
fn newest_attempt(tile: &Tile) -> Option<(AttemptKey, Option<u64>)> {
    let Tile::DataFunction { domain, .. } = tile else {
        return None;
    };
    let steps = AttemptKey::steps(domain);
    let (row, step) = steps.iter().enumerate().max_by_key(|(_, s)| *s)?;
    let older = steps.iter().copied().filter(|s| s < step).max();
    Some((AttemptKey::at(domain, row), older))
}

/// The transaction clock is dense. An empty write set still occupies a tick.
fn release_store_below(store: &mut dyn TileProducer, oldest: u64) {
    if let Some(through) = oldest.checked_sub(1) {
        store.release(TileGuard::Function(FunctionGuard::Domain(
            Predicate::at_or_below(Value::UInt(through)),
        )));
    }
}

/// Every position of a collection tile's domain. Empty for any other tile.
#[cfg(test)]
fn domain_positions(tile: &Tile) -> Vec<Position> {
    let Tile::DataFunction { domain, .. } = tile else {
        return Vec::new();
    };
    (0..domain.len())
        .map(|i| Position::new(domain.index_at(i)))
        .collect()
}

/// Every path a body has decided, in **drive order**, with the flat index of its decision
/// in the deepest level.
///
/// The path is one component per level of the tile — the rows down to a store, then the
/// position within it — read off the levels rather than composed into a value. The nesting
/// is the path, which is what keeps a product domain's predicate off a sequenced one, and
/// why a third level needs nothing added here. A body with one level answers paths of one
/// component, which is the whole of this at depth zero.
///
/// Sorted rather than taken in the tile's own order: an async source's domain arrives
/// unordered, and [`CommitEngine::step`] takes positions strictly ascending. [`Path`]
/// orders lexicographically with each component compared as a position of its level, which
/// is drive order.
fn decided_paths(tile: &Tile) -> Vec<(Path, usize)> {
    fn walk(
        level: &Tile,
        run: std::ops::Range<usize>,
        prefix: &mut Vec<Value>,
        out: &mut Vec<(Path, usize)>,
    ) {
        let Tile::DataFunction {
            domain, codomain, ..
        } = level
        else {
            return;
        };
        for k in run {
            prefix.push(domain.index_at(k));
            if codomain.is_data_function() {
                let (from, to) = codomain.row_run(k);
                walk(codomain, from..to, prefix, out);
            } else {
                out.push((Path::from(prefix.clone()), k));
            }
            prefix.pop();
        }
    }
    let Tile::DataFunction { domain, .. } = tile else {
        return Vec::new();
    };
    let mut out = Vec::new();
    walk(tile, 0..domain.len(), &mut Vec::new(), &mut out);
    out.sort_by(|(a, _), (b, _)| a.cmp(b));
    out
}

/// A complete body row. A projected root has its assignments in `changes` and no whole
/// value. An idle root has neither.
struct BodyDecision {
    writes: HashMap<Value, Value>,
    entry_accesses: Option<Value>,
    changes: HashMap<Value, Change>,
}

/// Read a decision only when every operand for this attempt is available.
fn body_decision_at(
    tile: &Tile,
    step: u64,
    write_keys: &[Value],
    tap_fields: &[SmolStr],
) -> Option<BodyDecision> {
    if !tile.is_data_function() {
        return None;
    }
    let (tile, decisions) = whole_decisions(tile)?;
    let Tile::DataFunction { domain: keys, .. } = &tile else {
        unreachable!("keeping whole decisions leaves a collection a collection")
    };
    let row = AttemptKey::steps(keys).iter().position(|&s| s == step)?;
    let mut decision = DecisionRow::at(&decisions, row)?;
    let mut changes = HashMap::new();
    let mut writes = HashMap::new();
    decision_writes(
        &mut decision,
        write_keys,
        tap_fields,
        Some(&mut changes),
        |key, value| {
            if let Some(value) = value {
                writes.insert(key.clone(), value);
            }
        },
    )?;
    let accesses = F_ENTRY_ACCESSES.runtime_key();
    let entry_accesses = if decision.has(&accesses) {
        Some(decision.take(&accesses)?)
    } else {
        None
    };
    Some(BodyDecision {
        writes,
        entry_accesses,
        changes,
    })
}

/// The rows of `body_tile` whose decisions are complete, with those
/// decisions as one column, a decision per row; `None` for a tile with no decisions.
///
/// A store holds each write as one value, so a decision is read once it is whole. Collection
/// payloads grow beneath the decision's fields and variant arms
/// (`src/interpreter/design-operators.md`, "A variant's payload stays a tile"). Incomplete
/// decisions stay upstream for a later pull; complete decisions materialize as records.
fn whole_decisions(body_tile: &Tile) -> Option<(Tile, Tile)> {
    match body_tile.deepest_values() {
        column @ Tile::Scalar(_) => Some((body_tile.clone(), column.clone())),
        record @ Tile::Record { .. } if !record.holds_a_level() => {
            Some((body_tile.clone(), record.clone()))
        }
        Tile::Record { .. } | Tile::Union(_) => {
            let mut tile = body_tile.clone();
            let positions = CurryLevel::new(tile.innermost_depth()?);
            let complete = tile.complete_paths_at(positions);
            let paths = tile.paths_at(positions);
            let whole: Vec<bool> = paths
                .iter()
                .map(|path| complete.contains_path(path))
                .collect();
            tile.values_at_mut(positions).retain_keys(&whole);
            let column = materialize_collections(tile.deepest_values().clone());
            Some((tile, column))
        }
        _ => None,
    }
}

/// [`body_decision_at`] once the row is known. The induction store finds the row by walking
/// the decision stream's levels ([`decided_paths`]) rather than by looking a position up:
/// an inner position repeats across enclosing positions, so only the path identifies a
/// decision.
fn decision_at_index(
    decisions: &Tile,
    row: usize,
    write_keys: &[Value],
    tap_fields: &[SmolStr],
) -> Option<Vec<Option<Value>>> {
    let mut decision = DecisionRow::at(decisions, row)?;
    let mut writes = Vec::with_capacity(write_keys.len());
    decision_writes(&mut decision, write_keys, tap_fields, None, |_, value| {
        writes.push(value)
    })?;
    Some(writes)
}

/// A decision can arrive as a record of columns or as one packed record value.
enum DecisionRow<'a> {
    Columns(&'a Tile, usize),
    Packed(HashMap<SmolStr, Value>),
}

impl<'a> DecisionRow<'a> {
    fn at(tile: &'a Tile, row: usize) -> Option<Self> {
        match tile {
            Tile::Record { .. } => Some(Self::Columns(tile, row)),
            _ => Self::packed(tile.value_at(row)?),
        }
    }

    fn packed(value: Value) -> Option<Self> {
        match value {
            Value::Record(fields) => Some(Self::Packed(fields)),
            Value::Unit => Some(Self::Packed(HashMap::new())),
            _ => None,
        }
    }

    fn has(&self, name: &SmolStr) -> bool {
        match self {
            Self::Columns(Tile::Record { fields, .. }, _) => fields.contains_key(name),
            Self::Packed(fields) => fields.contains_key(name),
            _ => unreachable!(),
        }
    }

    fn take(&mut self, name: &SmolStr) -> Option<Value> {
        match self {
            Self::Columns(tile, row) => {
                let (field, slot) = tile.field_row(*row, name)?;
                field.value_at(slot)
            }
            Self::Packed(fields) => fields.remove(name),
        }
    }

    fn writes(&mut self) -> Option<Self> {
        let name = F_WRITES.runtime_key();
        match self {
            Self::Columns(tile, row) => {
                let (field, slot) = tile.field_row(*row, &name)?;
                Self::at(field, slot)
            }
            Self::Packed(fields) => Self::packed(fields.remove(&name)?),
        }
    }
}

fn decision_writes(
    decision: &mut DecisionRow<'_>,
    write_keys: &[Value],
    tap_fields: &[SmolStr],
    mut changes: Option<&mut HashMap<Value, Change>>,
    mut emit: impl FnMut(&Value, Option<Value>),
) -> Option<()> {
    // The write set is keyed by the variable written, so it is read back by name, in
    // `write_keys` order — the order the caller aligns with. A store key is the variable's
    // name as a tag over the data key it holds (`store_key`). Projected assignments carry
    // their entry keys inside that variable’s slot. `write_keys` is carry keys ++ tap keys (the layout
    // `build_induction_store_single` and `build_commit_store` both set).
    assert!(
        write_keys.len() >= tap_fields.len(),
        "write keys are the carry keys followed by one per tap: {} keys, {} taps",
        write_keys.len(),
        tap_fields.len(),
    );
    let n_carry = write_keys.len() - tap_fields.len();
    let mut writes_rec = decision.writes()?;
    let slots = match &writes_rec {
        DecisionRow::Columns(Tile::Record { fields, .. }, _) => fields.len(),
        DecisionRow::Packed(fields) => fields.len(),
        _ => unreachable!("a decision exposes its write slots as a record"),
    };
    assert_eq!(slots, n_carry, "a decision has one slot per carry key");
    for key in &write_keys[..n_carry] {
        let Value::Union {
            tag: crate::ccl::FieldKey::Name(name),
            ..
        } = key
        else {
            return None;
        };
        let slot = writes_rec.take(&name.runtime_key())?;
        if matches!(slot, Value::Record(_)) {
            let edits = changes.as_deref_mut()?;
            if let Some(change) =
                Change::from_write(slot).expect("a typed edit slot carries valid assignments")
            {
                edits.insert(key.clone(), change);
            }
            emit(key, None);
            continue;
        }
        let Value::Union { tag, inner } = slot else {
            return None;
        };
        emit(key, is_fired_tag(&tag).then_some(*inner));
    }
    for (key, tap) in write_keys[n_carry..].iter().zip(tap_fields) {
        let value = decision.take(tap)?;
        let Value::Union { tag, .. } = &value else {
            return None;
        };
        emit(key, is_fired_tag(tag).then_some(value));
    }
    Some(())
}

/// A writer appends a proposal for each complete body decision. The decision key identifies
/// the original item and snapshot even if another writer commits while the body evaluates.
/// Validation releases the attempt. The published outcome advances the driver to the next
/// item or makes it retry the same item at a newer tick.
pub struct TransactWriter {
    base: OperatorBase,
    body_op: std::sync::Arc<dyn TileOperator>,
    /// Runtime keys the body writes, aligned with the decision's `writes` tuple
    /// followed by the `tap_fields` taps (`write_keys[j]` ↦ the `j`-th committed
    /// value). A reply (`resps << e`) rides the writer body as a `__to_<defer>`
    /// decision field (a *tap*); op-conversion folds each tap into the committed
    /// write set as a write-only key, so the reply is committed atomically with
    /// the transaction.
    write_keys: Vec<Value>,
    /// Decision-record field names of the reply taps, in `write_keys` tail order.
    /// Each fired reply uses the item position of its attempt.
    tap_fields: Vec<SmolStr>,
    /// The extent of the transaction source's positions, which each proposal carries its
    /// item's in.
    item_positions: Extent,
    entry_extents: HashMap<Value, Extent>,
    entry_access_extent: Option<Extent>,
}

impl TransactWriter {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        body_op: std::sync::Arc<dyn TileOperator>,
        write_keys: Vec<Value>,
        tap_fields: Vec<SmolStr>,
        key_extent: Extent,
        value_extent: Extent,
        item_positions: Extent,
    ) -> Self {
        Self {
            base: OperatorBase::new(proposal_stream_tiling(
                &key_extent,
                &value_extent,
                &item_positions,
            )),
            body_op,
            write_keys,
            tap_fields,
            item_positions,
            entry_extents: HashMap::new(),
            entry_access_extent: None,
        }
    }
    pub(crate) fn with_entry_accesses(
        mut self,
        extent: Option<Extent>,
        slots: HashMap<Value, Extent>,
    ) -> Self {
        self.entry_extents = slots;
        let Some(Extent::Record(plan)) = extent else {
            return self;
        };
        let Some(Extent::Record(reads)) = plan.get(&F_ENTRY_READS.runtime_key()) else {
            return self;
        };
        if reads.is_empty() {
            return self;
        }
        let fields = reads
            .keys()
            .map(|name| {
                let key = store_key(&Label::from_runtime_key(name));
                (name.clone(), Change::extent(&self.entry_extents[&key]))
            })
            .collect();
        let Tiling::DataFunction { domain, codomain } = self.tiling() else {
            unreachable!("proposals form a collection")
        };
        let Tiling::Record(mut proposal) = (**codomain).clone() else {
            unreachable!("a proposal is a record")
        };
        let extent = Extent::Record(fields);
        proposal.insert(
            F_ENTRY_ACCESSES.runtime_key(),
            Tiling::cells(extent.clone()),
        );
        self.base = OperatorBase::new(Tiling::data_function(
            domain.clone(),
            Tiling::Record(proposal),
        ));
        self.entry_access_extent = Some(extent);
        self
    }
}

impl TileOperator for TransactWriter {
    impl_operator_base!();

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        visit(value("body_op", &*self.body_op));
    }
    fn subscribe(
        self: std::sync::Arc<Self>,
        _intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        let consumer = shared_consumer(consumer);
        let body_tiling = self.body_op.tiling().clone();
        let (entry, body_entry) =
            crate::interpreter::dispatcher::Entry::unplaced(body_tiling.clone());
        let body_producer =
            self.body_op
                .clone()
                .subscribe(body_tiling.universal_guard(), Box::new(entry), cx);
        crate::interpreter::tile_operators::share_breaker(TransactWriterProducer {
            base: ProducerBase::new(
                TransactWriterProducer::alloc_id(),
                self.tiling(),
                self.clone(),
                cx,
            )
            .breaking(consumer, body_entry),
            write_keys: self.write_keys.clone(),
            tap_fields: self.tap_fields.clone(),
            item_positions: self.item_positions.clone(),
            entry_extents: self.entry_extents.clone(),
            entry_access_extent: self.entry_access_extent.clone(),
            state: std::sync::Mutex::new(TransactionWriterState {
                body_producer,
                complete: Predicate::False,
                emitted: Vec::new(),
            }),
        })
    }
}

/// A proposal awaiting the operator's verdict.
///
/// The store checks the snapshot tick and any observed map entries. The source position
/// identifies the item in the published outcome. The driver position names the row to release.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
struct InFlightProposal {
    attempt: AttemptKey,
    /// Each cell or reply has one change.
    writes: HashMap<Value, Change>,
    entry_accesses: Option<Value>,
}

/// A [`TransactWriterProducer`]'s state as a checkpoint copies it out.
#[derive(serde::Serialize, serde::Deserialize)]
struct TransactWriterCheckpoint {
    complete: Predicate,
    emitted: Vec<InFlightProposal>,
}

struct TransactWriterProducer {
    base: ProducerBase,
    write_keys: Vec<Value>,
    /// Reply-tap decision fields, appended to each write set (see
    /// [`TransactWriter::tap_fields`]).
    tap_fields: Vec<SmolStr>,
    /// The extent of the transaction source's positions ([`TransactWriter::item_positions`]).
    item_positions: Extent,
    entry_extents: HashMap<Value, Extent>,
    entry_access_extent: Option<Extent>,
    state: std::sync::Mutex<TransactionWriterState>,
}
struct TransactionWriterState {
    body_producer: Box<dyn TileProducer>,
    /// Attempt keys whose proposals are decided, including keys without a row.
    complete: Predicate,
    emitted: Vec<InFlightProposal>,
}

impl TransactWriterProducer {
    fn render(&self, state: &TransactionWriterState) -> Tile {
        let writes = state
            .emitted
            .iter()
            .map(|p| StoreRow::Writes(p.writes.clone()));
        let mut fields = HashMap::from([(F_WRITES.runtime_key(), StoreRow::tile(writes))]);
        if let Some(extent) = &self.entry_access_extent {
            fields.insert(
                F_ENTRY_ACCESSES.runtime_key(),
                Tile::from_values(
                    state
                        .emitted
                        .iter()
                        .map(|p| {
                            p.entry_accesses
                                .clone()
                                .expect("a planned map decision has entry observations")
                        })
                        .collect(),
                    extent,
                ),
            );
        }
        Tile::data_function(
            AttemptKey::columns(
                state.emitted.iter().map(|p| &p.attempt),
                &self.item_positions,
            ),
            Box::new(Tile::record(fields)),
            state.complete.clone(),
            BitSet::new(),
        )
    }

    fn release_attempts_through(&self, state: &mut TransactionWriterState, step: u64) {
        let guard = TileGuard::Function(FunctionGuard::Domain(attempt_prefix(step)));
        state.body_producer.release(guard);
    }

    /// The proposal carries the bindings the body observed at its original tick.
    fn proposal(&self, decision: BodyDecision, attempt: AttemptKey) -> InFlightProposal {
        let mut writes = decision.writes;
        let (plan, originals) = decision
            .entry_accesses
            .map(EntryAccesses::from_value)
            .unwrap_or_default();
        let direct = EntryDecision {
            edits: decision.changes,
            ..Default::default()
        };
        let result = plan.project(&mut writes, direct, |key, entry| {
            originals[key]
                .iter()
                .find(|(k, _)| k == entry)
                .expect("each planned entry carries an observation")
                .1
                .clone()
        });
        let entry_accesses = self
            .entry_access_extent
            .as_ref()
            .map(|_| result.observations(&self.entry_extents));
        let writes = writes
            .into_iter()
            .map(|(key, v)| (key, Change::Replace(v)))
            .chain(result.edits)
            .collect();
        InFlightProposal {
            writes,
            entry_accesses,
            attempt,
        }
    }
}

impl TransactWriterProducer {
    fn debug_assert_position_invariant(&self, state: &mut TransactionWriterState) {
        // The proposal stream is append-only and consumer-indexed
        // (`CommitProducer` reads it by position), so a live window's entries stay
        // in emission order: each proposal is decided from a strictly later driver
        // position than the one before. A window that ever went backwards would
        // mean a position had shifted under the consumer's cursor. Driver positions
        // are the ordering because they are what the writer names an attempt by —
        // source positions identify items but do not order attempts.
        debug_assert!(
            state
                .emitted
                .windows(2)
                .all(|w| w[0].attempt.step < w[1].attempt.step),
            "the live proposal window is out of attempt order: {:?}",
            state
                .emitted
                .iter()
                .map(|p| p.attempt.step)
                .collect::<Vec<_>>()
        );
    }
}

impl Breaker for TransactWriterProducer {
    /// A writer proposes its attempts in order.
    fn consumes_concurrently(&self) -> bool {
        false
    }

    fn input_tiling(&self, _: InputId) -> Tiling {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;

        state.body_producer.tiling().clone()
    }

    fn input_released(&self, _: InputId) -> TileGuard {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;

        state.body_producer.obsolete_guard().clone()
    }

    fn as_producer(&self) -> Option<&dyn BreakingProducer> {
        Some(self)
    }

    fn consume_impl(&self, _: InputId, _: TileGuard) {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;

        let body_tile = state
            .body_producer
            .get(state.body_producer.tiling().universal_guard());
        let mut complete = body_tile.level_statement();
        let newest = newest_attempt(&body_tile);
        if let Some((_, Some(through))) = &newest {
            self.release_attempts_through(state, *through);
        }
        // A proposal settles its entire step even after release. A retry has a fresh step.
        if let Some((attempt, _)) = newest
            && !state.complete.contains(&attempt.value())
        {
            let step = attempt.step;
            // Every decision proposes, a deny and a grant that writes nothing included: a
            // transaction takes a tick whatever it writes, so the engine, and not this
            // writer's pull timing, places the snapshot it read
            // (`src/ccl/design/mutability.md`, "Every transaction takes a tick"). Validation
            // releases this attempt row. The outcome tells the driver whether to move past the
            // item or retry it at the current frontier.
            if let Some(decision) =
                body_decision_at(&body_tile, step, &self.write_keys, &self.tap_fields)
            {
                // The store releases the preceding proposal before publishing its outcome.
                debug_assert!(
                    state.emitted.is_empty(),
                    "a new attempt follows the release of its previous proposal"
                );
                // Only one proposal can occupy a step. Validation releases the entire
                // prefix, so the body may never wake us for its other, absent keys.
                complete = complete.union(&attempt_prefix(step));
                // The writer holds the attempt row until validation releases its proposal.
                state.emitted.push(self.proposal(decision, attempt));
            } else {
                // A visible key can still lack a decision. Only this attempt stays open.
                complete = complete.minus(&Predicate::point(attempt.value()));
                // A sibling loop can supply a final accumulator after this pull.
                // Once the body closes no further dependency can wake the writer.
                assert!(
                    !body_tile.is_terminal(),
                    "commit operator: decision body produced no scalar/record decision at step {step} — unsupported decision-body tile shape"
                );
            }
        }
        self.debug_assert_position_invariant(state);
        if !complete.subsumes(&state.complete) {
            complete = complete.union(&state.complete);
        }
        debug_assert!(
            state
                .emitted
                .iter()
                .all(|p| complete.contains(&p.attempt.value())),
            "each proposal is covered by its body's completion: {complete:?}"
        );
        // A body can close through several disjoint statements. No single
        // arm needs to be universal when their union covers every attempt.
        state.complete = complete;
        if state.emitted.is_empty() && state.complete.subsumes(&Predicate::True) {
            state.complete = Predicate::True;
            state
                .body_producer
                .release(state.body_producer.tiling().universal_guard());
        }
    }
}

impl BreakingProducer for TransactWriterProducer {
    fn retires_on_complete(&self) -> bool {
        true
    }

    fn complete(&self) -> TileGuard {
        let state = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        TileGuard::Function(FunctionGuard::Domain(state.complete.clone()))
    }
}

impl Checkpointed for TransactWriterProducer {
    /// The proposals the store still holds and the exact attempt domain.
    fn reserve_checkpoint(
        &self,
        mode: checkpoint::Reservation,
    ) -> Option<checkpoint::Reserved<'_>> {
        let state = mode.lock(&self.state)?;
        Some(Box::new(move || {
            let mut guards = Vec::new();
            self.visit_inputs_in_state(&state, &mut |_, p| guards.push(p.obsolete_guard()));
            checkpoint::detach(
                self.name(),
                TransactWriterCheckpoint {
                    complete: state.complete.clone(),
                    emitted: state.emitted.clone(),
                },
                guards,
            )
        }))
    }

    fn restore(&self, state: &[u8], _: &[TileGuard]) {
        let saved = checkpoint::decode::<TransactWriterCheckpoint>(&self.name(), state);
        let mut state = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        state.complete = saved.complete;
        state.emitted = saved.emitted;
    }
}

impl TransactWriterProducer {
    fn visit_inputs_in_state(
        &self,
        state: &TransactionWriterState,
        visit: &mut dyn FnMut(&str, &dyn TileProducer),
    ) {
        visit("body", &*state.body_producer);
    }
}

impl TileProducer for TransactWriterProducer {
    impl_producer_base!();

    fn as_breaking(&self) -> Option<&dyn BreakingProducer> {
        Some(self)
    }

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        let state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        self.visit_inputs_in_state(&state_guard, visit);
    }

    fn visit_diagnostic_inputs(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) -> bool {
        let Ok(state) = try_unpoison(self.state.try_lock()) else {
            return false;
        };
        self.visit_inputs_in_state(&state, visit);
        true
    }

    fn state_info(&self) -> ProducerStateInfo {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;

        ProducerStateInfo::holding(state.emitted.iter().map(|p| p.writes.len()).sum())
    }

    fn get_impl(&self, guard: TileGuard) -> Tile {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;

        // A release naming part of a proposal rather than the proposal leaves it in the
        // window (`release_impl`), so what it names is withheld here.
        let mut tile = self.render(state);
        tile.restrict_to(&guard.projection(&self.name()), self.tiling());
        tile.remove_guarded(self.obsolete_guard().clone());
        tile.compact();
        tile
    }

    fn release_impl(&self, obsolete_guard: TileGuard) {
        let mut state_guard = self
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state_guard;

        // Release the validated attempts' rows and compact the proposal prefix.
        self.debug_assert_position_invariant(state);
        //
        // The window holds rows, so it acts on the rows the release names whole. What the
        // release names of a row's values is withheld from the output (`get_impl`).
        let pred = &obsolete_guard.whole_keys();
        let drop = state
            .emitted
            .iter()
            .take_while(|p| pred.contains(&p.attempt.value()))
            .count();
        if drop > 0 {
            let step = state.emitted[drop - 1].attempt.step;
            self.release_attempts_through(state, step);
            state.emitted.drain(0..drop);
        }
    }
}

/// Delivered positions above the cursor. A source may still show a position after release.
fn unissued_positions<'a>(
    delivered: impl Iterator<Item = &'a Path>,
    cursor: Option<&Path>,
) -> Vec<&'a Path> {
    delivered
        .filter(|p| cursor.is_none_or(|last| *p > last))
        .collect()
}

/// The rows at `level` with no undecided position under them: every row of the level less the
/// row each undecided position lies in, named by its full prefix of enclosing rows. A row no
/// position names is in the predicate, including every row when `undecided` is empty.
fn rows_without_pending_positions(level: usize, undecided: &[&Path]) -> Predicate {
    let mut rows_of_undecided: Vec<&[Value]> = undecided
        .iter()
        .map(|p| {
            let (rows, _) = p
                .split_position()
                .unwrap_or_else(|| unreachable!("a source path names a position"));
            &rows[..=level]
        })
        .collect();
    // `undecided` lists the delivered paths in order, so their rows are grouped and one `minus`
    // answers for all the positions under a row. The emitted position follows them; a repeat
    // there is an idempotent `minus`.
    rows_of_undecided.dedup();
    rows_of_undecided
        .into_iter()
        .fold(Predicate::True, |folded, rows| {
            folded.minus(&Predicate::exactly(rows))
        })
}

#[cfg(test)]
mod tests {
    mod reference_tests;
    use super::*;
    use crate::ccl::provenance::NodeId;
    use crate::interpreter::tile_operators::test_helpers::ReadInPipeline as _;
    use crate::interpreter::tile_operators::{SlotReader, Version};
    // The consumer helpers own shared-cell construction for the operators here; the
    // fixtures below build their own recording cells, hence the direct imports.
    use crate::ccl::{FieldKey, TagMap, V_FIRED, V_IDLE};
    use crate::interpreter::tile_operators::{Constant, FanOut, Memo};
    use crate::interpreter::tiling::{one_row_decided, row_frontier};
    use crate::interpreter::validate_tile;
    use rstest::rstest;
    use std::sync::Arc;
    use std::sync::RwLock;

    #[test]
    fn only_a_position_closed_across_every_step_and_tick_is_finished() {
        let item = Predicate::point(Value::UInt(7));
        let steps = attempt_prefix(3);
        let past = for_items(item.clone());
        assert!(finished_items(&steps).is_false());
        assert_eq!(finished_items(&past), item);
        assert_eq!(finished_items(&steps.union(&past)), item);

        let through_tick = Predicate::record(HashMap::from([
            (tuple_field(0), Predicate::True),
            (tuple_field(1), item.clone()),
            (tuple_field(2), Predicate::at_or_below(Value::UInt(2))),
        ]));
        assert!(finished_items(&through_tick).is_false());
        assert!(finished_items(&steps.union(&through_tick)).is_false());
        assert_eq!(
            finished_items(&past.minus(&through_tick).union(&through_tick)),
            item
        );
    }

    struct DispatchedStore {
        _ctx: crate::ccl::context::GlobalContext,
        program: crate::ccl::context::CompiledProgram,
        fan: Arc<FanOut>,
        out: Arc<crate::interpreter::TestSink>,
    }

    impl std::ops::Deref for DispatchedStore {
        type Target = Arc<FanOut>;
        fn deref(&self) -> &Self::Target {
            &self.fan
        }
    }

    impl DispatchedStore {
        fn new(source: &str) -> Self {
            Self::with(source, |_| {})
        }

        fn with(source: &str, setup: impl FnOnce(&mut crate::ccl::context::GlobalContext)) -> Self {
            use crate::ccl::{
                context::{GlobalContext, compile_program},
                load::LoadedProgram,
            };
            let mut ctx = GlobalContext::default();
            setup(&mut ctx);
            let out = ctx.register_test_sink("out");
            let program = compile_program(&mut ctx, &LoadedProgram::test(source))
                .unwrap_or_else(|errors| panic!("{source}: {errors:?}"));
            let operators = ctx.take_operator_map();
            let mut stores = operators
                .operators()
                .into_iter()
                .filter(|fan| fan.store().is_some());
            let fan = stores.next().expect("the fixture declares a store");
            assert!(stores.next().is_none(), "the fixture declares one store");
            Self {
                _ctx: ctx,
                program,
                fan,
                out,
            }
        }

        fn run(&mut self) {
            crate::interpreter::dispatcher::run_program(&mut self.program, 1)
                .expect("the fixture dispatches");
        }

        fn poll(&mut self) {
            struct Pause;
            impl crate::interpreter::dispatcher::RunObserver for Pause {
                fn drained(&mut self, _: bool) -> std::ops::ControlFlow<()> {
                    std::ops::ControlFlow::Break(())
                }
            }
            let mut targets = crate::interpreter::dispatcher::Targets::default();
            targets.add_sinks(&self.program);
            targets.run(1, &mut Pause).expect("the fixture dispatches");
        }

        fn snapshot(&mut self) -> Tile {
            self.snapshot_with(Self::run)
        }

        fn snapshot_with(&mut self, run: impl FnOnce(&mut Self)) -> Tile {
            let reader = self.fan.slot();
            let producer = reader.clone().subscribe(
                reader.tiling().universal_guard(),
                Box::new(|| {}),
                &mut SubscribeContext::new(),
            );
            run(self);
            producer.get(producer.tiling().universal_guard())
        }
    }

    fn consume_input(fan: &Arc<FanOut>, input: usize, guard: TileGuard) {
        let cell = fan.store().expect("the store is subscribed");
        let store = cell.write();
        store
            .as_breaking()
            .unwrap()
            .consume_in_pipeline(InputId(input), guard);
    }

    /// Consume the breaker `reader` shares at the whole of its input, as the pipeline feeding it
    /// does, then read it: a breaker read inside a run answers from what it has consumed.
    fn consume_and_read(reader: &mut Box<dyn TileProducer>) -> Tile {
        consume_shared(&**reader, &mut |_| {});
        reader.get(reader.tiling().universal_guard())
    }

    /// Consume the breaker `reader` shares at the whole of its input, after `first` has run on
    /// the breaker.
    fn consume_shared(reader: &dyn TileProducer, first: &mut dyn FnMut(&dyn TileProducer)) {
        let mut reached = false;
        reader.visit_chain_inputs(&mut |role, breaker| {
            assert_eq!(role, "breaker", "the reader shares a breaker");
            first(breaker);
            let breaker = breaker
                .as_breaking()
                .expect("a shared breaker breaks a pipeline");
            let whole = breaker.input_tiling(InputId::ONLY).universal_guard();
            breaker.consume_in_pipeline(InputId::ONLY, whole);
            reached = true;
        });
        assert!(reached, "the reader shares a breaker");
    }

    /// The drive an induction store's body reads.
    fn drive_of(fan: &Arc<FanOut>) -> crate::interpreter::dispatcher::BreakerHandle {
        let cell = fan.store().expect("the store is subscribed");
        crate::interpreter::tile_operators::test_helpers::drive_of(&**cell.read())
    }

    /// Step the driver and store through `positions` of `domain`: open the store with
    /// a consume at no position, then at each position consume the drive, which emits it into the
    /// body once the store has decided the position before, and then the store.
    fn step_induction(fan: &Arc<FanOut>, domain: &Extent, positions: std::ops::Range<u64>) {
        let none = fan
            .store()
            .expect("the store is subscribed")
            .write()
            .as_breaking()
            .unwrap()
            .input_tiling(InputId::ONLY)
            .empty_guard();
        consume_input(fan, 0, none);
        let drive = drive_of(fan);
        for position in positions {
            let guard = TileGuard::Function(FunctionGuard::Domain(Predicate::point(
                domain.position(position),
            )));
            drive.consume_in_pipeline(InputId::ONLY, guard.clone());
            consume_input(fan, 0, guard);
        }
    }

    mod induction_run_lifecycle {
        use super::*;
        use crate::ccl::context::{CompiledProgram, GlobalContext, compile_program};
        use crate::ccl::load::LoadedProgram;
        use crate::interpreter::dispatcher::{Ended, RunObserver, Targets};
        use crate::interpreter::operator_conversion::OperatorMap;
        use crate::interpreter::tile_operators::StoreCell;
        use crate::interpreter::{TestDataSource, TestSink};
        use indoc::indoc;
        use std::ops::ControlFlow;
        use std::sync::Arc;

        struct Fixture {
            _ctx: GlobalContext,
            _operators: OperatorMap,
            program: CompiledProgram,
            feed: crate::ccl::SourceDefinition<TestDataSource>,
            sink: Arc<TestSink>,
            store: StoreCell,
        }

        impl Fixture {
            fn new() -> Self {
                let mut ctx = GlobalContext::default();
                let feed = TestDataSource::new(
                    "source1",
                    crate::ccl::Type::Base(BaseType::Int),
                    Extent::Base(BaseType::Int),
                );
                ctx.register_source(feed.clone());
                let sink = ctx.register_test_sink("out");
                let source = indoc! {"
                    out = test_sink()
                    total := 0
                    for x in source1():
                        total += x
                    out << total
                "};
                let program = compile_program(&mut ctx, &LoadedProgram::test(source))
                    .expect("the induction loop compiles");
                let operators = ctx.take_operator_map();
                let mut stores: Vec<_> = operators
                    .operators()
                    .into_iter()
                    .filter_map(|fan| fan.store())
                    .collect();
                assert_eq!(stores.len(), 1);
                Self {
                    _ctx: ctx,
                    _operators: operators,
                    program,
                    feed,
                    sink,
                    store: stores.remove(0),
                }
            }

            fn first_delivery(&self) {
                let mut feed = self
                    .feed
                    .write()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                feed.add_data(&[
                    (Value::UInt(0), Value::int(1)),
                    (Value::UInt(1), Value::int(2)),
                ]);
                feed.set_yield_predicate(Predicate::at_or_below(Value::UInt(1)));
            }

            fn targets(&self) -> Targets {
                let mut targets = Targets::default();
                targets.add_sinks(&self.program);
                targets
            }

            fn assert_run_cleared(&self) {
                let store = self.store.write();
                let store = store.as_induction_store().expect("an induction store");
                assert!(
                    store
                        .seed_placements
                        .iter()
                        .all(|placement| placement.get().is_none()),
                    "a finished run leaves no seed entry assigned to an old pipeline"
                );
            }
        }

        #[cfg(debug_assertions)]
        #[rstest_log::rstest]
        #[timeout(std::time::Duration::from_secs(10))]
        fn completeness_diagnostic_crosses_an_induction_feedback_edge() {
            use crate::interpreter::tile_operators::test_helpers::drive_of;
            use std::panic::{AssertUnwindSafe, catch_unwind};
            use std::sync::atomic::{AtomicBool, Ordering};

            struct ChangingAnswer {
                base: ProducerBase,
                input: crate::interpreter::dispatcher::BreakerHandle,
                answered: AtomicBool,
            }

            impl TileProducer for ChangingAnswer {
                impl_producer_base!();

                fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
                    visit("input", &*self.input);
                }

                fn get_impl(&self, _: TileGuard) -> Tile {
                    let value = i64::from(self.answered.swap(true, Ordering::Relaxed)) + 1;
                    Tile::Scalar(ColumnValue::ints(vec![value]))
                }

                fn release_impl(&self, _: TileGuard) {}
            }

            let fixture = Fixture::new();
            let store = fixture.store.read();
            let drive = drive_of(&**store);
            let store = store.as_induction_store().expect("an induction store");
            let _state = store.state.lock().unwrap();
            let _feed = fixture.feed.write().unwrap();
            let tiling = Tiling::cells(Extent::Base(BaseType::Int));
            let producer = ChangingAnswer {
                base: ProducerBase::unowned(ChangingAnswer::alloc_id(), &tiling),
                input: drive,
                answered: AtomicBool::new(false),
            };

            let panic = catch_unwind(AssertUnwindSafe(|| {
                crate::interpreter::dispatcher::in_a_run(|| {
                    producer.get(tiling.universal_guard());
                    producer.get(tiling.universal_guard());
                });
            }))
            .expect_err("the second pull changes a complete value");
            let message = panic.downcast_ref::<String>().expect("a panic message");
            assert!(message.contains("in the producer tree:"), "{message}");
            assert!(message.contains("InductionDriver"), "{message}");
            assert!(
                message
                    .lines()
                    .any(|line| line.contains("InductionStore") && line.contains("busy")),
                "{message}"
            );
            assert!(
                message
                    .lines()
                    .any(|line| line.contains("MapResultWithSource") && line.contains("busy")),
                "{message}"
            );
            assert!(message.contains("source:"), "{message}");
        }

        fn progress(store: &StoreCell) -> (Tile, TileGuard) {
            let store = store.write();
            let store = store.as_induction_store().expect("an induction store");
            let snapshot = store
                .state
                .lock()
                .unwrap()
                .breaker
                .snapshot
                .clone()
                .expect("the loop has stepped");
            (snapshot, store.input_released(InputId::ONLY))
        }

        struct AtBoundary {
            store: StoreCell,
            observed: Option<(Tile, TileGuard)>,
            panic: bool,
        }

        impl RunObserver for AtBoundary {
            fn drained(&mut self, _: bool) -> ControlFlow<()> {
                self.observed = Some(progress(&self.store));
                assert!(!self.panic, "intentional induction boundary failure");
                ControlFlow::Break(())
            }
        }

        #[rstest]
        fn scheduling_state_ends_with_the_run_and_progress_survives_replanning(
            #[values(1, usize::MAX)] rows: usize,
        ) {
            let fixture = Fixture::new();
            fixture.first_delivery();
            let mut observer = AtBoundary {
                store: fixture.store.clone(),
                observed: None,
                panic: false,
            };
            assert!(matches!(
                fixture.targets().run(rows, &mut observer).unwrap(),
                Ended::Paused
            ));
            fixture.assert_run_cleared();
            assert_eq!(progress(&fixture.store), observer.observed.unwrap());
            assert_eq!(store_frontier(&progress(&fixture.store).0), Some(pos(1)));

            let mut extra_ctx = GlobalContext::default();
            let extra_sink = extra_ctx.register_test_sink("extra");
            let extra = compile_program(
                &mut extra_ctx,
                &LoadedProgram::test(indoc! {"
                extra = test_sink()
                extra << 7
            "}),
            )
            .expect("the preceding root compiles");
            let _extra_operators = extra_ctx.take_operator_map();
            let mut targets = Targets::default();
            targets.add_sinks(&extra);
            targets.add_sinks(&fixture.program);
            {
                let mut feed = fixture
                    .feed
                    .write()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                feed.add_data(&[(Value::UInt(2), Value::int(3))]);
                feed.set_yield_predicate(Predicate::True);
            }
            let mut observer = AtBoundary {
                store: fixture.store.clone(),
                observed: None,
                panic: false,
            };
            assert!(matches!(
                targets.run(rows, &mut observer).unwrap(),
                Ended::Done
            ));
            fixture.assert_run_cleared();
            assert!(progress(&fixture.store).0.is_terminal());
            let written = fixture.sink.value().unwrap();
            assert_eq!(written.as_function().len(), 1);
            assert_eq!(written.as_function()[0].output, Value::int(6));
            assert_eq!(
                extra_sink.value().unwrap().as_function()[0].output,
                Value::int(7)
            );
        }

        #[test]
        fn scheduling_state_is_cleared_when_execution_unwinds() {
            let fixture = Fixture::new();
            fixture.first_delivery();
            let mut observer = AtBoundary {
                store: fixture.store.clone(),
                observed: None,
                panic: true,
            };
            let failed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                fixture.targets().run(1, &mut observer)
            }));
            let failure = match failed {
                Err(failure) => failure,
                Ok(_) => panic!("the boundary observer panics"),
            };
            assert_eq!(
                failure
                    .downcast_ref::<String>()
                    .map(String::as_str)
                    .or_else(|| failure.downcast_ref::<&str>().copied()),
                Some("intentional induction boundary failure")
            );
            fixture.assert_run_cleared();
            assert_eq!(progress(&fixture.store), observer.observed.unwrap());
        }
    }

    /// A fixture producer's answer with the released region subtracted — the
    /// post-condition [`TileProducer::get`] asserts. A fixture stands in for a real
    /// source or body, and its consumers reclaim what they have consumed, so handing
    /// back the whole tile every time would not be an honest stand-in for one.
    fn honoring_release(tile: &Tile, released: &TileGuard) -> Tile {
        let mut t = tile.clone();
        t.remove_guarded(released.clone());
        t.compact();
        t
    }

    fn int(n: i64) -> Value {
        Value::int(n)
    }

    fn attempt_key(step: u64, item: &Position, tick: &Position) -> Position {
        Position::new(
            AttemptKey {
                step,
                item: item.clone(),
                tick: tick.value().as_uint(),
            }
            .value(),
        )
    }

    fn newest_body_position(tile: &Tile) -> Option<Position> {
        newest_attempt(tile).map(|(key, _)| Position::new(key.value()))
    }

    /// A position of a store's domain, which every engine here runs on a `UInt`
    /// clock — an iteration position or a commit tick.
    fn pos(n: u64) -> Position {
        Position::new(Value::UInt(n))
    }

    /// The position of a loop over a list: its index.
    fn index_pos(n: u64) -> Position {
        Position::new(Value::index(n))
    }

    /// A store key: the variable's name tagged over the data key it holds
    /// ([`store_key`](crate::interpreter::operator_conversion::store_key)), which is the
    /// shape `body_decision_at` reads the write set's names back from.
    fn acct(name: &str) -> Value {
        store_key(&Label::new(name))
    }

    /// Build a read/write set or initial state from `(account, balance)` pairs.
    fn balances(pairs: &[(&str, i64)]) -> HashMap<Value, Value> {
        pairs.iter().map(|(k, v)| (acct(k), int(*v))).collect()
    }

    // ── Engines ──────────────────────────────────────────────────────────────

    fn int_map(entries: &[(i64, i64)]) -> Value {
        Value::Function(
            entries
                .iter()
                .map(|&(k, v)| crate::interpreter::FuncBinding {
                    input: Value::int(k),
                    output: Value::int(v),
                })
                .collect(),
        )
    }

    #[test]
    fn entry_history_survives_partial_release_and_replacement() {
        let map = acct("map");
        let mut engine = CommitEngine::new(HashMap::from([(map.clone(), int_map(&[(1, 10)]))]));
        for (i, change) in [
            Change::bindings(vec![(int(1), Some(int(11)))]),
            Change::bindings(vec![(int(1), None)]),
            Change::Replace(int_map(&[(2, 20)])),
            Change::bindings(vec![(int(1), Some(int(12)))]),
            Change::bindings(vec![(int(1), Some(int(12)))]),
        ]
        .into_iter()
        .enumerate()
        {
            engine.write_at(&pos(i as u64 + 1), [(map.clone(), change)]);
        }
        let expected = [Some(10), Some(11), None, None, Some(12), Some(12)];
        for released in 0..=5 {
            engine.gc_released_prefix(&pos(released));
            let log = engine.transactions();
            for tick in released..=5 {
                assert_eq!(
                    log.lookup(&engine, &map, &int(1), tick),
                    expected[tick as usize].map(int),
                    "a retained snapshot folds edits over the released base"
                );
            }
            assert_eq!(
                log.changed_since(&map, &int(1), released),
                released < 5,
                "a later same-value assignment survives release of the previous write"
            );
            assert_eq!(
                log.changed_since(&map, &int(99), released),
                released < 3,
                "whole replacement invalidates even an absent entry"
            );
            assert!(
                !log.changed_since(&map, &int(1), 5),
                "a snapshot includes its own tick"
            );
        }
    }

    #[test]
    fn releasing_a_whole_map_reuses_the_published_root() {
        let map = acct("map");
        let mut engine = CommitEngine::new(HashMap::from([(map.clone(), int_map(&[(1, 10)]))]));
        engine.write_at(
            &pos(1),
            [(map.clone(), Change::Replace(int_map(&[(2, 20)])))],
        );
        let published = engine.transactions().current(&map).unwrap().clone();
        engine.gc_released_prefix(&pos(1));
        let CellValue::Map(base) = &engine.base[&map] else {
            panic!("a released map keeps a map base")
        };
        assert!(
            base.shares_root(&published),
            "a full map release reuses the published root"
        );
    }

    #[test]
    fn map_entry_changelog_stores_edits_and_folds_released_changes() {
        let key = acct("map");
        let initial = int_map(&[(0, 10), (1, 20)]);
        let mut engine = CommitEngine::new(HashMap::from([(key.clone(), initial)]));
        let tiling = full_store_tiling(
            commit_clock_domain(),
            HashMap::from([(
                "map".into(),
                Tiling::Scalar(Extent::Function {
                    domain: Box::new(Extent::Base(BaseType::Int)),
                    codomain: Box::new(Extent::Base(BaseType::Int)),
                }),
            )]),
        );
        let patch = |engine: &mut CommitEngine, at, written, desired| {
            let observed = engine.read_as_of(&pos(at), &key).unwrap();
            let accesses = EntryAccesses {
                reads: HashMap::from([(key.clone(), Vec::new())]),
                writes: HashMap::from([(key.clone(), vec![int(written)])]),
            };
            assert_eq!(
                engine.attempt_with_entry_accesses(
                    Proposal {
                        snapshot: pos(at),
                        reads: HashMap::from([(key.clone(), observed)]),
                        writes: HashMap::from([(key.clone(), int_map(desired))]),
                    },
                    &accesses,
                ),
                CommitOutcome::Committed { ts: pos(at + 1) },
            );
        };
        patch(&mut engine, 0, 2, &[(0, 10), (1, 20), (2, 30)]);
        patch(&mut engine, 1, 0, &[(0, 11), (1, 20), (2, 30)]);
        let tile = engine.render_full_store_tile(&tiling);
        assert!(tile.check_from(&tiling));
        let (_, changes) = tile.store_changelog("map").unwrap();
        for (index, edit) in [(0, (int(2), Some(int(30)))), (1, (int(0), Some(int(11))))] {
            let Change::Entries(entries) = Change::from_tile(changes.index_at(index)) else {
                panic!("the keyed writes store entry changes");
            };
            assert_eq!(entries.len(), 1);
            assert!(
                matches!(entries.get(&edit.0),Some(Change::Replace(v)) if Some(v)==edit.1.as_ref())
            );
        }
        assert_eq!(
            fold_changelog_key_ascending(&tile, [pos(1), pos(2)], &key, true),
            [
                Some(int_map(&[(0, 10), (1, 20), (2, 30)])),
                Some(int_map(&[(0, 11), (1, 20), (2, 30)])),
            ],
        );
        engine.gc_released_prefix(&pos(1));
        assert!(!engine.records(&key).contains_key(&pos(1)));
        assert_eq!(
            engine.base[&key].materialize(),
            int_map(&[(0, 10), (1, 20), (2, 30)])
        );
        let tile = engine.render_full_store_tile(&tiling);
        assert_eq!(
            store_value_at(&tile, &pos(2), &key),
            Some(int_map(&[(0, 11), (1, 20), (2, 30)])),
        );

        engine.attempt(Proposal {
            snapshot: pos(2),
            reads: HashMap::new(),
            writes: HashMap::from([(key.clone(), int_map(&[(3, 40)]))]),
        });
        patch(&mut engine, 3, 2, &[(3, 40), (2, 50)]);
        engine.gc_released_prefix(&pos(2));
        assert_eq!(engine.records(&key).len(), 2);
        let tile = engine.render_full_store_tile(&tiling);
        assert_eq!(
            store_delta_at(&tile, &pos(4), &key),
            Some(ordered_map(int_map(&[(3, 40), (2, 50)])))
        );
        for (index, outcome) in [
            (0, CommitOutcome::Committed { ts: pos(5) }),
            (2, CommitOutcome::Stale),
        ] {
            let accesses = EntryAccesses {
                reads: HashMap::from([(key.clone(), vec![int(index)])]),
                writes: HashMap::new(),
            };
            assert_eq!(
                engine.attempt_with_entry_accesses(
                    Proposal {
                        snapshot: pos(3),
                        reads: HashMap::from([(key.clone(), int_map(&[(3, 40)]))]),
                        writes: HashMap::new(),
                    },
                    &accesses,
                ),
                outcome,
            );
        }

        // A proposal that drops a written entry stores a removal: nothing in CHL produces one
        // yet, so this is the only case that reaches the removal arms of the changelog.
        let accesses = EntryAccesses {
            reads: HashMap::from([(key.clone(), Vec::new())]),
            writes: HashMap::from([(key.clone(), vec![int(3)])]),
        };
        assert_eq!(
            engine.attempt_with_entry_accesses(
                Proposal {
                    snapshot: pos(5),
                    reads: HashMap::from([(key.clone(), int_map(&[(3, 40), (2, 50)]))]),
                    writes: HashMap::from([(key.clone(), int_map(&[(2, 50)]))]),
                },
                &accesses,
            ),
            CommitOutcome::Committed { ts: pos(6) },
        );
        let tile = engine.render_full_store_tile(&tiling);
        assert!(tile.check_from(&tiling));
        let (_, changes) = tile.store_changelog("map").unwrap();
        let Change::Entries(removal) = Change::from_tile(changes.index_at(changes.len() - 1))
        else {
            panic!("a dropped entry is stored as an entry edit");
        };
        assert_eq!(removal.len(), 1);
        assert!(matches!(removal.get(&int(3)), Some(Change::Remove)));
        assert_eq!(
            store_value_at(&tile, &pos(6), &key),
            Some(int_map(&[(2, 50)])),
        );
        // Reclamation removes the binding from the base.
        engine.gc_released_prefix(&pos(6));
        let tile = engine.render_full_store_tile(&tiling);
        assert!(tile.check_from(&tiling));
        assert_eq!(
            store_value_at(&tile, &pos(6), &key),
            Some(int_map(&[(2, 50)])),
        );
    }

    #[rstest::rstest]
    #[case::disjoint(&[(1, 10), (2, 20), (3, 99)], false, false)]
    #[case::insert_at_absent_read(&[(1, 10), (2, 20), (4, 99)], false, true)]
    #[case::changed_read(&[(1, 99), (2, 20)], false, true)]
    #[case::carried_candidate(&[(1, 10), (2, 99)], false, true)]
    #[case::whole_cell_changed(&[(1, 10), (2, 20), (3, 99)], true, true)]
    fn a_delayed_proposal_checks_its_entries_and_whole_reads_after_reclamation(
        #[case] latest: &[(i64, i64)],
        #[case] change_cell: bool,
        #[case] stale: bool,
    ) {
        let map = acct("map");
        let cell = acct("cell");
        let original = int_map(&[(1, 10), (2, 20), (3, 30)]);
        let mut engine = CommitEngine::new(balances(&[("cell", 0)]));
        let overwrite =
            |engine: &mut CommitEngine, value: Value, mut writes: HashMap<Value, Value>| {
                writes.insert(map.clone(), value);
                let result = engine.attempt(Proposal {
                    snapshot: engine.watermark(),
                    reads: HashMap::new(),
                    writes,
                });
                assert!(matches!(result, CommitOutcome::Committed { .. }));
            };
        overwrite(&mut engine, original.clone(), HashMap::new());
        let access = EntryAccesses {
            reads: HashMap::from([(map.clone(), vec![int(1), int(4)])]),
            writes: HashMap::from([(map.clone(), vec![int(2), int(5)])]),
        };
        let mut writes =
            HashMap::from([(map.clone(), int_map(&[(1, 10), (2, 20), (3, 30), (5, 50)]))]);
        let whole = access.project_values(&mut writes, |_| original.clone());
        let direct = EntryDecision {
            edits: HashMap::from([(map.clone(), Change::bindings(vec![(int(5), Some(int(50)))]))]),
            ..EntryDecision::default()
        };
        let decision = access.project(&mut writes, direct, |key, entry| {
            assert_eq!(key, &map);
            map_entry(&original, entry).cloned()
        });
        assert_eq!(decision.observed, whole.observed);
        assert_eq!(
            decision.edits[&map].clone().apply(Some(original.clone())),
            whole.edits[&map].clone().apply(Some(original.clone()))
        );
        assert!(
            writes.is_empty(),
            "an entry proposal carries no map replacement"
        );
        let extent = Extent::Function {
            domain: Box::new(Extent::Base(BaseType::Int)),
            codomain: Box::new(Extent::Base(BaseType::Int)),
        };
        let slots = HashMap::from([(map.clone(), extent)]);
        let observed = EntryDecision::decode(decision.observations(&slots));
        assert_eq!(
            observed[&map],
            [
                (int(1), Some(int(10))),
                (int(4), None),
                (int(2), Some(int(20))),
                (int(5), None)
            ]
        );
        assert!(
            matches!(&decision.edits[&map],Change::Entries(edits) if edits.len()==1 && matches!(edits.get(&int(5)),Some(Change::Replace(v)) if *v==int(50)))
        );
        let other_writes = if change_cell {
            balances(&[("cell", 1)])
        } else {
            HashMap::new()
        };
        let mut other = Effect::replacements(engine.watermark(), other_writes);
        let mut updates = HashMap::from([(map.clone(), int_map(latest))]);
        let changes = EntryAccesses {
            reads: HashMap::new(),
            writes: HashMap::from([(map.clone(), (1..=4).map(int).collect())]),
        }
        .project_values(&mut updates, |_| original.clone());
        other.writes.extend(changes.edits);
        assert!(matches!(
            engine.attempt_static(&[], other, None),
            CommitOutcome::Committed { .. }
        ));
        engine.gc_released_prefix(&pos(1));
        assert!(
            !engine.records(&map).contains_key(&pos(1)),
            "the proposed snapshot has been reclaimed"
        );
        let outcome = engine.attempt_static(
            &[map.clone(), cell],
            Effect {
                snapshot: pos(1),
                writes: decision.edits,
            },
            Some(observed),
        );
        if stale {
            assert_eq!(outcome, CommitOutcome::Stale);
            assert_eq!(engine.watermark(), pos(2), "a rejection consumes no tick");
            assert_eq!(engine.read_as_of(&pos(2), &map), Some(int_map(latest)));
        } else {
            assert_eq!(outcome, CommitOutcome::Committed { ts: pos(3) });
            assert_eq!(
                engine.read_as_of(&pos(3), &map),
                Some(int_map(&[(1, 10), (2, 20), (3, 99), (5, 50)]))
            );
        }
    }

    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "an unchanged map agrees with the writer's snapshot")]
    fn an_unchanged_map_rejects_an_incorrect_capture() {
        let key = store_key(&Label::fixed("map"));
        let mut engine = CommitEngine::new(HashMap::from([(key.clone(), int_map(&[(0, 10)]))]));
        let proposal = Proposal {
            snapshot: commit_clock_start(),
            reads: HashMap::from([(key.clone(), int_map(&[(0, 9)]))]),
            writes: HashMap::new(),
        };
        let accesses = EntryAccesses {
            reads: HashMap::from([(key, vec![int(0)])]),
            writes: HashMap::new(),
        };
        engine.attempt_with_entry_accesses(proposal, &accesses);
    }

    #[test]
    fn literal_entry_writes_from_the_same_snapshot_compose() {
        let label = Label::fixed("map");
        let key = store_key(&label);
        let initial = int_map(&[(0, 10)]);
        let mut engine = CommitEngine::new(HashMap::from([(key.clone(), initial.clone())]));
        for i in [1, 2] {
            let proposal = Proposal {
                snapshot: commit_clock_start(),
                reads: HashMap::from([(key.clone(), initial.clone())]),
                writes: HashMap::from([(key.clone(), int_map(&[(0, 10), (i, i * 10)]))]),
            };
            let accesses = EntryAccesses {
                reads: HashMap::from([(key.clone(), Vec::new())]),
                writes: HashMap::from([(key.clone(), vec![Value::int(i)])]),
            };
            assert!(matches!(
                engine.attempt_with_entry_accesses(proposal, &accesses),
                CommitOutcome::Committed { .. }
            ));
        }
        assert_eq!(
            engine.read_as_of(&engine.watermark(), &key),
            Some(int_map(&[(0, 10), (1, 10), (2, 20)]))
        );
    }

    #[test]
    fn release_includes_ticks_that_wrote_nothing() {
        use crate::interpreter::tile_operators::test_helpers::ProjectionSpy;
        let mut engine = CommitEngine::new(balances(&[("pool", 100)]));
        for tick in 0..8 {
            assert_eq!(
                engine.attempt(Proposal {
                    snapshot: pos(tick),
                    reads: HashMap::new(),
                    writes: HashMap::new()
                }),
                CommitOutcome::Committed { ts: pos(tick + 1) }
            );
        }
        let tiling = full_store_tiling(
            commit_clock_domain(),
            HashMap::from([("pool".into(), Tiling::cells(value_extent()))]),
        );
        let tile = engine.render_full_store_tile(&tiling);
        assert!(tile.store_change_positions().is_empty());
        let (mut slot, _, releases) = ProjectionSpy::new(tile, tiling);
        release_store_below(&mut slot, 0);
        release_store_below(&mut slot, 8);
        let guards = releases.read().unwrap();
        assert_eq!(guards.len(), 1, "tick zero has no predecessor");
        assert_eq!(
            guards[0].whole_keys(),
            Predicate::at_or_below(Value::UInt(7)),
            "an empty transaction advances the release prefix"
        );
    }

    #[test]
    fn reading_after_an_equal_assignment_preserves_only_the_fired_entry() {
        let mut fixture = DispatchedStore::new(indoc::indoc! {"
            out = test_sink()
            m: Cell(Map(Int, Int)) := box(map([(0, 10), (1, 11)]))
            for x in [1, 2]:
                with begin():
                    if x == 1:
                        m[0] := 10
                    else:
                        m[1] := 11
                    out << (m[0] == Option::some(10))
        "});
        let tile = fixture.snapshot();
        let (_, edits) = tile.store_changelog("m").expect("the program writes m");
        assert_eq!(
            edits.len(),
            2,
            "each same-value assignment writes a version"
        );
        for (row, key) in [(0, 0), (1, 1)] {
            let Change::Entries(entries) = changelog_change(edits, row).into_owned() else {
                panic!("a projected assignment remains an entry edit")
            };
            assert_eq!(
                entries.keys().collect::<Vec<_>>(),
                vec![&int(key)],
                "only the executed branch advances its entry version"
            );
        }
    }

    #[test]
    fn a_publication_during_a_pull_reclaims_the_value_log() {
        let store = Arc::new(CommitOperator::new(
            balances(&[("pool", 10)]),
            store_values(&["pool"]),
            vec![vec![acct("pool")]],
            vec![vec![acct("pool")]],
        ));
        let source = Arc::new(ItemSource::new(&[]));
        store.writer_input_setter(0)(source.clone());
        let fan = FanOut::new_cyclic(store);
        let slot = fan
            .view(StoreView::Decisions(0))
            .current_recurrence_slot()
            .subscribe(
                fan.tiling().universal_guard(),
                Box::new(|| {}),
                &mut SubscribeContext::new(),
            );
        let cell = fan.store().unwrap();
        let commit = |value| {
            let borrow = cell.write();
            let producer = borrow.as_transaction_store().unwrap();
            let mut state = producer.state.lock().unwrap();
            let p = Effect::replacements(
                state.engine.read().unwrap().watermark(),
                balances(&[("pool", value)]),
            );
            assert!(matches!(
                state.engine.write().unwrap().attempt_static(&[], p, None),
                CommitOutcome::Committed { .. }
            ));
            let tile = producer.render_store(&mut state);
            state.breaker.publish(tile);
        };
        let retained = || {
            let borrow = cell.read();
            let state = borrow.as_transaction_store().unwrap().state.lock().unwrap();
            state.engine.read().unwrap().transactions().commits.len()
        };
        commit(11);
        assert_eq!(retained(), 0, "an idle driver retains no history");
        let read = slot.snapshot_read().unwrap();
        let snapshot = slot.get(slot.tiling().universal_guard());
        assert_eq!(store_frontier(&snapshot), Some(pos(1)));
        commit(12);
        assert_eq!(retained(), 0, "a pull retains no value history");
        read.retain(1);
        drop(read);
        commit(13);
        assert_eq!(retained(), 0, "validation retains only write ticks");
        slot.release(TileGuard::Function(FunctionGuard::Domain(
            Predicate::at_or_below(Value::UInt(1)),
        )));
        assert_eq!(
            retained(),
            0,
            "the release catches up to the latest publication"
        );
        let floor = || {
            let borrow = cell.read();
            let state = borrow.as_transaction_store().unwrap().state.lock().unwrap();
            state.engine.read().unwrap().transactions().floor
        };
        let unused = slot.snapshot_read().unwrap();
        unused.pending(None);
        commit(14);
        assert_eq!(floor(), 1, "an active pull protects the earlier attempt");
        drop(unused);
        assert_eq!(
            floor(),
            4,
            "a pull without a pending attempt retires validation ticks"
        );
        assert_eq!(
            retained(),
            0,
            "a read without an attempt resumes automatic release"
        );
    }

    /// Writer zero holds the opening map while writer one changes a sibling entry.
    /// Each batch publishes a new frontier. The last release has no later publication
    /// to help it reclaim the history.
    #[rstest]
    fn a_silent_transaction_validates_after_full_reclamation(#[values(false, true)] gated: bool) {
        use crate::interpreter::durability::ReleaseGate;
        let map = acct("map");
        let extent = Extent::Function {
            domain: Box::new(Extent::Base(BaseType::Int)),
            codomain: Box::new(Extent::Base(BaseType::Int)),
        };
        let store = Arc::new(CommitOperator::new(
            HashMap::from([(map.clone(), int_map(&[(1, 10), (2, 20)]))]),
            HashMap::from([("map".into(), Tiling::cells(extent.clone()))]),
            vec![vec![map.clone()], vec![]],
            vec![vec![], vec![map.clone()]],
        ));
        let writers = [
            Arc::new(ItemSource::new(&[])),
            Arc::new(ItemSource::new(&[])),
        ];
        for (writer, source) in writers.iter().enumerate() {
            store.writer_input_setter(writer)(source.clone());
        }
        let fan = Arc::new(FanOut::new_cyclic(store));
        let driver = Arc::new(TransactDriver::new(
            fan.view(StoreView::Decisions(0)).current_recurrence_slot(),
            0,
            Arc::new(ItemSource::new(&[1])),
            vec![map.clone()],
            &[],
            vec![extent],
            value_extent(),
            None,
        ));
        let mut cx = SubscribeContext::new();
        let mut reader =
            driver
                .clone()
                .subscribe(driver.tiling().universal_guard(), Box::new(|| {}), &mut cx);
        let _other = fan
            .view(StoreView::Decisions(1))
            .current_recurrence_slot()
            .subscribe(fan.tiling().universal_guard(), Box::new(|| {}), &mut cx);
        let drive = reader.shared_breaker().unwrap().clone();
        if gated {
            drive.visit_input_producers(&mut |name, input| {
                if name == "store" {
                    let gate = Arc::new(ReleaseGate::new(input.obsolete_guard()));
                    gate.subscribe();
                    assert!(input.base().release_gate.set(gate).is_ok());
                }
            });
        }
        let first = advance_drive(&mut reader);
        assert_eq!(
            newest_body_position(&first),
            Some(attempt_key(0, &pos(0), &pos(0)))
        );
        let cell = fan.store().unwrap();
        let history = || {
            let borrow = cell.read();
            let state = borrow.as_transaction_store().unwrap().state.lock().unwrap();
            let guard = state.engine.read().unwrap();
            let engine = &*guard;
            let tick = engine.watermark().value().as_uint();
            let log = engine.transactions();
            assert_eq!(log.lookup(engine, &map, &int(2), tick), Some(int(4096)));
            let retained = log.commits.len();
            if retained > 0 {
                assert_eq!(log.lookup(engine, &map, &int(2), 0), Some(int(20)));
            }
            retained
        };
        for batch in 0..16 {
            let borrow = cell.write();
            let producer = borrow.as_transaction_store().unwrap();
            let mut state = producer.state.lock().unwrap();
            for value in 1..=256 {
                let edit = Change::bindings(vec![(int(2), Some(int(batch * 256 + value)))]);
                let p = Effect {
                    snapshot: state.engine.read().unwrap().watermark(),
                    writes: HashMap::from([(map.clone(), edit)]),
                };
                assert!(matches!(
                    state.engine.write().unwrap().attempt_static(&[], p, None),
                    CommitOutcome::Committed { .. }
                ));
            }
            let tile = producer.render_store(&mut state);
            state.breaker.publish(tile);
        }
        assert_eq!(history(), 0, "a silent body releases the entire log");
        reader.release(TileGuard::Function(FunctionGuard::Domain(attempt_prefix(
            0,
        ))));
        assert_eq!(history(), 0, "validation uses the independent entry ticks");
        {
            let borrow = cell.write();
            let producer = borrow.as_transaction_store().unwrap();
            let mut state = producer.state.lock().unwrap();
            let reads = HashMap::from([(map.clone(), vec![(int(1), Some(int(10)))])]);
            let p = Effect {
                snapshot: pos(0),
                writes: HashMap::new(),
            };
            assert_eq!(
                state.engine.write().unwrap().attempt_static(
                    std::slice::from_ref(&map),
                    p,
                    Some(reads)
                ),
                CommitOutcome::Committed { ts: pos(4097) }
            );
            let mut tile = producer.render_store(&mut state);
            set_test_outcome(&mut tile, 0, 0, true);
            state.breaker.publish(tile);
        }
        assert!(advance_drive(&mut reader).is_terminal());
        if gated {
            assert_eq!(history(), 0, "the checkpoint retains its own attempt");
            drive.visit_input_producers(&mut |name, input| {
                if name == "store" {
                    let gate = input.base().release_gate.get().unwrap();
                    gate.cover(&gate.issued());
                    input.deliver_release(gate.advance().unwrap());
                }
            });
        }
        assert_eq!(
            history(),
            0,
            "the final release catches up without another publication"
        );
    }

    #[test]
    fn entry_versions_detect_equal_writes_aba_and_replacements_covering_absence() {
        let map = acct("map");
        for (changes, entry) in [
            (vec![Change::bindings(vec![(int(1), Some(int(10)))])], 1),
            (
                vec![
                    Change::bindings(vec![(int(1), Some(int(9)))]),
                    Change::bindings(vec![(int(1), Some(int(10)))]),
                ],
                1,
            ),
            (vec![Change::Replace(int_map(&[(1, 10)]))], 2),
        ] {
            let mut engine = CommitEngine::new(HashMap::from([(map.clone(), int_map(&[(1, 10)]))]));
            for change in changes {
                let p = Effect {
                    snapshot: engine.watermark(),
                    writes: HashMap::from([(map.clone(), change)]),
                };
                assert!(matches!(
                    engine.attempt_static(&[], p, None),
                    CommitOutcome::Committed { .. }
                ));
            }
            assert_eq!(
                engine.transactions().lookup(
                    &engine,
                    &map,
                    &int(entry),
                    engine.watermark().value().as_uint()
                ),
                (entry == 1).then(|| int(10)),
                "the current entry agrees with the snapshot even though the version changed",
            );
            let reads = HashMap::from([(
                map.clone(),
                vec![(int(entry), (entry == 1).then(|| int(10)))],
            )]);
            let p = Effect {
                snapshot: pos(0),
                writes: HashMap::new(),
            };
            assert_eq!(
                engine.attempt_static(std::slice::from_ref(&map), p, Some(reads)),
                CommitOutcome::Stale,
                "a later entry version invalidates the snapshot even when its value matches"
            );
        }
    }

    #[test]
    fn literal_entry_absence_is_validated_against_insertions() {
        let label = Label::fixed("map");
        let key = store_key(&label);
        let initial = int_map(&[]);
        let observer = Proposal {
            snapshot: commit_clock_start(),
            reads: HashMap::from([(key.clone(), initial.clone())]),
            writes: HashMap::new(),
        };
        let accesses = EntryAccesses {
            reads: HashMap::from([(key.clone(), vec![Value::int(1)])]),
            writes: HashMap::new(),
        };
        for inserted in [1, 2] {
            let mut engine = CommitEngine::new(HashMap::from([(key.clone(), initial.clone())]));
            let writes = HashMap::from([(
                key.clone(),
                Change::bindings(vec![(int(inserted), Some(int(10)))]),
            )]);
            engine.attempt_static(
                &[],
                Effect {
                    snapshot: pos(0),
                    writes,
                },
                None,
            );
            let outcome = engine.attempt_with_entry_accesses(observer.clone(), &accesses);
            assert_eq!(matches!(outcome, CommitOutcome::Stale), inserted == 1);
        }
        let mut engine = CommitEngine::new(HashMap::new());
        engine.attempt(Proposal {
            snapshot: commit_clock_start(),
            reads: HashMap::new(),
            writes: HashMap::from([(key, int_map(&[(1, 10)]))]),
        });
        assert_eq!(
            engine.attempt_with_entry_accesses(
                Proposal {
                    reads: HashMap::new(),
                    ..observer
                },
                &accesses,
            ),
            CommitOutcome::Stale
        );
    }

    #[test]
    fn literal_entry_conditional_write_validates_carried_candidates() {
        let label = Label::fixed("map");
        let key = store_key(&label);
        let initial = int_map(&[(2, 10)]);
        let mut engine = CommitEngine::new(HashMap::from([(key.clone(), initial.clone())]));
        engine.attempt(Proposal {
            snapshot: commit_clock_start(),
            reads: HashMap::new(),
            writes: HashMap::from([(key.clone(), int_map(&[(2, 20)]))]),
        });
        let accesses = EntryAccesses {
            reads: HashMap::from([(key.clone(), Vec::new())]),
            writes: HashMap::from([(key.clone(), vec![Value::int(1), Value::int(2)])]),
        };
        let proposal = Proposal {
            snapshot: commit_clock_start(),
            reads: HashMap::from([(key.clone(), initial)]),
            writes: HashMap::from([(key, int_map(&[(2, 10), (1, 7)]))]),
        };
        assert_eq!(
            engine.attempt_with_entry_accesses(proposal, &accesses),
            CommitOutcome::Stale
        );
    }

    /// A lookup that creates a missing engine leaves other rows unopened.
    #[test]
    fn a_store_lookup_opens_the_requested_row() {
        let mut engines = Engines::Rows(Vec::new());
        let row = Value::UInt(0);
        assert!(engines.get(std::slice::from_ref(&row)).is_none());
        engines.store_at(std::slice::from_ref(&row), &mut || {
            CommitEngine::seeded_at(None, balances(&[("acc", 7)]))
        });
        let engine = engines
            .get(std::slice::from_ref(&row))
            .expect("the row is open once a position of it is reached");
        assert_eq!(
            engine.decided_watermark().as_ref(),
            None,
            "an induction row is undecided until it steps"
        );
    }

    #[test]
    fn a_reclaimed_carry_keeps_its_source_frontier() {
        let mut engine = CommitEngine::seeded_at(None, balances(&[("acc", 0)]));
        engine.step(pos(10), Some(balances(&[("acc", 5)])));
        engine.step(pos(50), None);
        engine.gc_released_prefix(&pos(50));
        assert_eq!(engine.decided_watermark(), Some(pos(50)));
    }

    #[test]
    fn closing_a_row_keeps_its_seed_decided_after_reclamation() {
        let uint = Extent::UInt;
        let tiling = nested_store_tiling(uint.clone(), uint, store_values(&["acc"]));
        let mut engines = Engines::unopened(&tiling);
        let row = Value::UInt(3);
        engines.store_at(std::slice::from_ref(&row), &mut || {
            CommitEngine::seeded_at(None, balances(&[("acc", 0)]))
        });
        let render = |engines: &Engines, closed| {
            let tile = render_engines(engines, &tiling, &[closed, Predicate::False]);
            seed_rows(&tile, CurryLevel::OUTERMOST)
        };
        let open = render(&engines, Predicate::False);
        assert!(open.contains(&row));
        assert!(!open.contains(&Value::UInt(4)));
        let closed = Predicate::point(row);
        engines.remove_covered(&TileGuard::Function(FunctionGuard::Domain(closed.clone())));
        assert_eq!(render(&engines, closed), open);
    }

    #[test]
    fn nested_store_completion_preserves_each_rows_frontier() {
        let uint = Extent::UInt;
        let tiling = nested_store_tiling(uint.clone(), uint, store_values(&["acc"]));
        let mut engines = Engines::unopened(&tiling);
        for (row, at) in [(0, 10), (1, 3)] {
            engines
                .store_at(&[Value::UInt(row)], &mut || {
                    CommitEngine::seeded_at(None, balances(&[("acc", 0)]))
                })
                .step(pos(at), None);
        }

        let snapshot = render_engines(&engines, &tiling, &[Predicate::False, Predicate::False]);
        let complete = snapshot.induction_completion();
        let covers = |path: &[u64]| {
            complete.covers_path(&path.iter().copied().map(Value::UInt).collect::<Vec<_>>())
        };
        assert!(covers(&[0, 10]));
        assert!(covers(&[1, 3]));
        assert!(!covers(&[1, 10]));
        assert!(!covers(&[0, 20]));
        assert!(!covers(&[0]));
    }

    /// Each row carries its own engine, so a write in one is not readable from another.
    /// That is the defect a flat log keyed by `(row, position)` pairs has: a row that
    /// writes nothing inherits the previous row's last write instead of its own seed.
    #[test]
    fn engines_keep_each_row_at_its_own_seed() {
        let mut engines = Engines::Rows(Vec::new());
        let seed = &mut || CommitEngine::seeded_at(None, balances(&[("acc", 0)]));
        engines
            .store_at(&[Value::UInt(0)], seed)
            .step(Position::new(Value::UInt(0)), Some(balances(&[("acc", 5)])));
        engines
            .store_at(&[Value::UInt(1)], seed)
            .step(Position::new(Value::UInt(0)), None);
        let untouched = engines
            .get(&[Value::UInt(1)])
            .expect("the second row is open");
        assert_eq!(
            untouched.read_as_of(&Position::new(Value::UInt(0)), &acct("acc")),
            Some(int(0)),
            "a row that wrote nothing holds its own seed, not its predecessor's write"
        );
    }

    /// A store under two levels of rows releases, under each running row, the positions
    /// strictly below that row's frontier, and nothing of a row the store states complete.
    #[test]
    fn current_values_release_names_each_running_row_below_its_frontier_at_any_depth() {
        let uint = || Extent::UInt;
        let tiling = Tiling::data_function(
            uint(),
            nested_store_tiling(uint(), uint(), store_values(&["acc"])),
        );
        let mut engines = Engines::unopened(&tiling);
        let seed = &mut || CommitEngine::seeded_at(None, balances(&[("acc", 0)]));
        // Row (0, 0) decided through position 2, row (0, 1) through 1, row (1, 0) through 0.
        for (path, through) in [([0, 0], 2), ([0, 1], 1), ([1, 0], 0)] {
            let path = path.map(Value::UInt);
            for p in 0..=through {
                engines
                    .store_at(&path, seed)
                    .step(pos(p), Some(balances(&[("acc", p as i64)])));
            }
        }
        let path = |p: [u64; 3]| p.map(Value::UInt);
        let released = |complete: &[Predicate]| {
            current_values_release(&render_engines(&engines, &tiling, complete), &tiling)
                .expect("a running row has decided a position")
        };
        let running = released(&[Predicate::False, Predicate::False, Predicate::False]);
        for (named, p) in [
            (true, [0, 0, 1]),
            (false, [0, 0, 2]),
            (true, [0, 1, 0]),
            (false, [0, 1, 1]),
            (false, [1, 0, 0]),
        ] {
            assert_eq!(running.covers_path(&path(p)), named, "{p:?} in {running:?}");
        }
        // Row (0, 0) complete: its prefix is an earlier publication's, so this one names none
        // of it.
        let complete = [
            Predicate::False,
            Predicate::exactly(&[Value::UInt(0), Value::UInt(0)]),
            Predicate::False,
        ];
        let one_done = released(&complete);
        assert!(!one_done.covers_path(&path([0, 0, 0])), "{one_done:?}");
        assert!(one_done.covers_path(&path([0, 1, 0])), "{one_done:?}");
    }

    /// Depth is not counted anywhere: a second level of rows is the same arm again, which
    /// is what lets a nest three deep reuse the induction store a nest two deep uses.
    #[test]
    fn engines_nest_to_any_depth_with_one_arm() {
        let mut engines = Engines::Rows(Vec::new());
        let path = [Value::UInt(0), Value::UInt(1), Value::UInt(2)];
        engines.store_at(&path, &mut || {
            CommitEngine::seeded_at(None, balances(&[("acc", 3)]))
        });
        assert!(
            engines.get(&path).is_some(),
            "three levels of rows need no third arm"
        );
        assert!(
            engines.get(&path[..2]).is_none(),
            "a path stopping at a level names no store"
        );
    }

    /// **A store whose keys hold different value types** renders each changelog at its own
    /// key's type: a `String` key's values are a string column and an `Int` key's an int
    /// column, base and changelog alike, where one shared codomain could only name their
    /// union. A tick writing one key appears in that key's changelog alone.
    #[test]
    fn a_store_renders_each_key_at_its_own_value_type() {
        let mut e = CommitEngine::new(HashMap::from([
            (acct("name"), Value::String("a".into())),
            (acct("count"), int(0)),
        ]));
        assert_eq!(
            e.attempt(Proposal {
                snapshot: pos(0),
                reads: HashMap::new(),
                writes: HashMap::from([(acct("count"), int(1))]),
            }),
            CommitOutcome::Committed { ts: pos(1) }
        );
        let tiling = full_store_tiling(
            commit_clock_domain(),
            HashMap::from([
                ("name".into(), Tiling::cells(Extent::Base(BaseType::String))),
                ("count".into(), Tiling::cells(value_extent())),
            ]),
        );
        let tile = e.render_full_store_tile(&tiling);
        assert!(validate_tile(&tile));
        let (name_ticks, name_values) = tile.store_changelog("name").expect("a key");
        let (count_ticks, count_values) = tile.store_changelog("count").expect("a key");
        assert!(name_ticks.is_empty(), "nothing wrote `name` after its seed");
        assert_eq!(*name_values, Tile::Scalar(ColumnValue::Strings(Vec::new())));
        assert_eq!(*count_ticks, Tile::from_uints(vec![1]));
        assert_eq!(*count_values, Tile::Scalar(ColumnValue::ints(vec![1])));
        let Tile::Store { base, .. } = &tile else {
            panic!("a render is a store: {tile:?}")
        };
        let Tile::Record { fields: bases, .. } = base.as_ref() else {
            panic!("a store's base is a record per key: {base:?}")
        };
        assert_eq!(
            bases["name"],
            Tile::Scalar(ColumnValue::Strings(vec!["a".into()]))
        );
        assert_eq!(bases["count"], Tile::Scalar(ColumnValue::ints(vec![0])));
    }

    /// Position-driven induction: `x := 0; for i in [1,2,3,4]: if i > 2: x += i`.
    /// The guard (`i > 2`) fires at positions 2 and 3; positions 0 and 1 carry.
    /// Modelled as sparse `step`s over the iteration extent — a change only where
    /// the guard fires, a carry (`None`) elsewhere — the changelog stays sparse
    /// while the frontier tracks the whole extent, and folded reads recover the
    /// carry-forward accumulator `[0, 0, 3, 7]`.
    #[test]
    fn induction_conditional_write_folds_carry_forward() {
        let acc = acct("acc");
        let mut e = CommitEngine::unopened();
        // prev read defaults to init (0) below the earliest change; the write at a
        // committing position is prev + item.
        e.step(pos(0), None); // i=1, guard false → carry (x_0 = 0)
        e.step(pos(1), None); // i=2, guard false → carry (x_1 = 0)
        e.step(pos(2), Some(balances(&[("acc", 3)]))); // i=3 → x_2 = 0 + 3
        e.step(pos(3), Some(balances(&[("acc", 7)]))); // i=4 → x_3 = 3 + 4

        assert_eq!(
            e.decided_watermark().as_ref(),
            Some(&pos(3)),
            "frontier reaches the final position, not the latest write"
        );
        // Folded reads: carries inherit (None → the reader's init default), writes resolve.
        assert_eq!(e.read_as_of(&pos(0), &acc), None); // carry → init 0
        assert_eq!(e.read_as_of(&pos(1), &acc), None); // carry → init 0
        assert_eq!(e.read_as_of(&pos(2), &acc), Some(int(3)));
        assert_eq!(e.read_as_of(&pos(3), &acc), Some(int(7))); // final total

        // The rendered store: a sparse changelog (2 change ticks) whose *length*
        // is the decided frontier region (4 positions), not the change count.
        let tile = e.render_full_store_tile(&store_tiling(&["acc"]));
        assert!(validate_tile(&tile));
        let Tile::Store { frontier, .. } = &tile else {
            panic!("induction render is a Store");
        };
        assert_eq!(
            tile.store_change_positions().len(),
            2,
            "only the two committing positions are changes"
        );
        assert_eq!(
            row_frontier(frontier, 0),
            Predicate::at_or_below(Value::UInt(3))
        );
        assert_eq!(
            store_frontier(&tile).map(Position::into_value),
            Some(Value::UInt(3)),
            "a store's decided region is [0, 3], not the change count"
        );
    }

    /// A store's parts state what is final under each store's own row. Two rows decided to
    /// different watermarks restart their positions, so position 1 is final under the row
    /// decided through 2 and not under the row decided through 0. The frontier's watermarks
    /// still move, so it calls nothing final until the store is terminal.
    #[test]
    fn a_store_states_its_parts_complete_under_each_row() {
        let (mut ahead, mut behind) = (CommitEngine::unopened(), CommitEngine::unopened());
        for p in 0..=2 {
            ahead.step(pos(p), Some(balances(&[("acc", p as i64)])));
        }
        behind.step(pos(0), Some(balances(&[("acc", 10)])));
        let tiling = store_tiling(&["acc"]);
        let rows = [
            (vec![Value::UInt(0)], &ahead),
            (vec![Value::UInt(1)], &behind),
        ];
        let statement = |tile: &Tile| {
            let Tile::Store {
                state,
                decided,
                frontier,
                ..
            } = tile
            else {
                panic!("renders a store")
            };
            let Tile::Record { fields: logs, .. } = &**state else {
                panic!("a store's state is a record of changelogs")
            };
            let of = |t: &Tile| match t {
                Tile::DataFunction {
                    domain_predicate, ..
                } => domain_predicate.clone(),
                other => panic!("a store's parts are collections, got {other:?}"),
            };
            (of(&logs["acc"]), of(decided), of(frontier))
        };

        let (changelog, decided, frontier) =
            statement(&super::store_tile(&rows, &tiling, false, None));
        for pred in [&changelog, &decided] {
            assert!(pred.contains_path(&[Value::UInt(0), Value::UInt(2)]));
            assert!(pred.contains_path(&[Value::UInt(1), Value::UInt(0)]));
            assert!(
                !pred.contains_path(&[Value::UInt(1), Value::UInt(1)]),
                "the row decided through 0 has not decided position 1: {pred:?}"
            );
        }
        assert_eq!(frontier, Predicate::False);

        let (changelog, decided, frontier) =
            statement(&super::store_tile(&rows, &tiling, true, None));
        assert_eq!(
            (changelog, decided, frontier),
            (Predicate::True, Predicate::True, Predicate::True),
            "a terminal store decides nothing more anywhere"
        );
    }

    /// A test iteration source: one terminal `DataFunction(pos → item)` tile
    /// over a fixed item list (the loop extent), mirroring a lowered `cast(iter,
    /// …)` loop source.
    struct ItemSource {
        tiling: Tiling,
        tile: Tile,
    }

    impl ItemSource {
        /// The items at a source's positions from 0.
        fn new(items: &[i64]) -> Self {
            Self::over(Extent::UInt, items)
        }

        /// The items of a list.
        fn list(items: &[i64]) -> Self {
            Self::over(Extent::uint_range(items.len() as u64), items)
        }

        fn over(domain: Extent, items: &[i64]) -> Self {
            let keys = (0..items.len() as u64)
                .map(|at| domain.position(at))
                .collect();
            let tile = Tile::data_function(
                Tile::from_values(keys, &domain),
                Box::new(Tile::from_values(
                    items.iter().map(|n| int(*n)).collect(),
                    &value_extent(),
                )),
                Predicate::True,
                BitSet::new(),
            );
            let tiling = Tiling::data_function(domain, Tiling::cells(value_extent()));
            Self { tiling, tile }
        }
    }

    impl TileOperator for ItemSource {
        // A test double holds no operator, and no session walks one.
        fn visit_inputs(&self, _visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {}
        fn tiling(&self) -> &Tiling {
            &self.tiling
        }
        fn subscribe(
            self: Arc<Self>,
            _intent_guard: TileGuard,
            consumer: Box<dyn Consumer>,
            _cx: &mut SubscribeContext,
        ) -> Box<dyn TileProducer> {
            crate::interpreter::dispatcher::notify_for_test(&*consumer, &Projection::Everything);
            Box::new(FixedSourceProducer {
                base: ProducerBase::unowned(FixedSourceProducer::alloc_id(), &self.tiling),
                tile: self.tile.clone(),
            })
        }
    }

    /// A filtered live source records every release it receives. The default
    /// fixture marks every row deleted and complete while the source stays open.
    struct FilteredLiveSource {
        tiling: Tiling,
        tile: Tile,
        released: Arc<RwLock<Vec<TileGuard>>>,
    }

    impl FilteredLiveSource {
        fn new(items: &[i64]) -> Self {
            let tiling = Tiling::data_function(Extent::UInt, Tiling::cells(value_extent()));
            let tile = Tile::data_function(
                Tile::uints_from_rows(0..items.len()),
                Box::new(Tile::from_values(
                    items.iter().map(|n| int(*n)).collect(),
                    &value_extent(),
                )),
                Predicate::at_or_below(Value::uint_from_row(items.len() - 1)),
                (0..items.len()).collect(),
            );
            Self {
                tiling,
                tile,
                released: Arc::default(),
            }
        }
    }

    impl TileOperator for FilteredLiveSource {
        // A test double holds no operator, and no session walks one.
        fn visit_inputs(&self, _visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {}
        fn tiling(&self) -> &Tiling {
            &self.tiling
        }
        fn subscribe(
            self: Arc<Self>,
            _intent_guard: TileGuard,
            consumer: Box<dyn Consumer>,
            _cx: &mut SubscribeContext,
        ) -> Box<dyn TileProducer> {
            crate::interpreter::dispatcher::notify_for_test(&*consumer, &Projection::Everything);
            Box::new(RecordingSourceProducer {
                base: ProducerBase::unowned(RecordingSourceProducer::alloc_id(), &self.tiling),
                tile: self.tile.clone(),
                released: self.released.clone(),
            })
        }
    }

    struct RecordingSourceProducer {
        base: ProducerBase,
        tile: Tile,
        released: Arc<RwLock<Vec<TileGuard>>>,
    }

    impl TileProducer for RecordingSourceProducer {
        fn base(&self) -> &ProducerBase {
            &self.base
        }
        fn base_mut(&mut self) -> &mut ProducerBase {
            &mut self.base
        }
        // A `Restrict` keeps a filtered row's key, marked deleted, in every tile it
        // emits, so this offers the tile as built.
        fn get_impl(&self, _projection_guard: TileGuard) -> Tile {
            self.tile.clone()
        }
        fn release_impl(&self, obsolete_guard: TileGuard) {
            self.released
                .write()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .push(obsolete_guard);
        }
    }

    #[test]
    fn induction_states_a_gap_beyond_a_pending_item_without_releasing_it_again() {
        let source = FilteredLiveSource {
            tiling: Tiling::data_function(Extent::UInt, Tiling::cells(value_extent())),
            tile: Tile::data_function(
                Tile::from_uints(vec![0, 2]),
                Box::new(Tile::from_ints(vec![10, 20])),
                Predicate::at_or_below(Value::UInt(2)).union(&Predicate::point(Value::UInt(4))),
                BitSet::new(),
            ),
            released: Arc::default(),
        };
        let released = source.released.clone();
        let (fan, _reader) = induction_reader(source);
        step_induction(&fan, &Extent::UInt, 0..0);
        let drive = drive_of(&fan);
        for _ in 0..2 {
            drive.consume_in_pipeline(
                InputId::ONLY,
                drive.input_tiling(InputId::ONLY).universal_guard(),
            );
            let complete = drive
                .get_impl(drive.tiling().universal_guard())
                .level_statement();
            for key in 0..=4 {
                assert_eq!(
                    complete.contains(&Value::UInt(key)),
                    matches!(key, 0 | 1 | 4),
                    "the emitted position and proven gaps stay complete at {key}"
                );
            }
        }
        let releases = released.read().unwrap();
        assert_eq!(
            releases
                .iter()
                .filter(|guard| guard.covers_path(&[Value::UInt(4)]))
                .count(),
            1,
            "a wake without source news does not release the scattered gap again"
        );
    }

    fn induction_reader(
        source: impl TileOperator + 'static,
    ) -> (Arc<FanOut>, Box<dyn TileProducer>) {
        induction_reader_after(source, None)
    }

    fn induction_reader_after(
        source: impl TileOperator + 'static,
        after: Option<Position>,
    ) -> (Arc<FanOut>, Box<dyn TileProducer>) {
        let acc = acct("acc");
        let store = InductionStore::new(
            vec![(acc.clone(), Arc::new(Constant::new(int(0), value_extent())))],
            vec![acc.clone()],
            Vec::new(),
            full_store_tiling(Extent::UInt, store_values(&["acc"])),
            after.clone(),
        );
        let set_body = store.body_input_setter();
        let fan = Arc::new(FanOut::new_cyclic(Arc::new(store)));
        let driver = InductionDriver::new(
            fan.slot(),
            Arc::new(source),
            None,
            vec![acc.clone()],
            vec![value_extent()],
            value_extent(),
            Extent::UInt,
            after,
        );
        set_body(Arc::new(AddIfBody::new(Arc::new(driver), i64::MIN, "acc")));
        let op = fan.slot();
        let guard = op.tiling().universal_guard();
        let mut cx = SubscribeContext::new();
        let producer = op.clone().subscribe(guard, Box::new(|| {}), &mut cx);
        (fan, producer)
    }

    fn capture_drive(drive: &dyn BreakingProducer) -> checkpoint::Snapshot {
        let detached = {
            let mut reserve = drive
                .reserve_checkpoint(checkpoint::Reservation::Independent)
                .unwrap();
            reserve()
        };
        detached()
    }

    #[rstest::rstest]
    fn induction_store_recovery_before_the_first_decision(#[values(false, true)] seeded: bool) {
        let make = || induction_reader(ItemSource::new(&[5]));
        let (fan, _reader) = make();
        if seeded {
            step_induction(&fan, &Extent::UInt, 0..0);
        }
        let (before, cut) = {
            let cell = fan.store().unwrap();
            let input = cell.read();
            let store = input.as_induction_store().unwrap();
            (
                store.get_impl(store.tiling().universal_guard()),
                capture_drive(store),
            )
        };
        let guards: Vec<TileGuard> = checkpoint::decode("input guards", &cut.guards);
        let parts = cut
            .parts
            .into_iter()
            .map(|(key, value)| (key, value.unwrap()))
            .collect();
        let (fresh, _restored_reader) = make();
        {
            let cell = fresh.store().unwrap();
            let input = cell.read();
            let store = input.as_induction_store().unwrap();
            store.restore_parts(&cut.state, parts, &guards).unwrap();
            assert_eq!(
                store.get_impl(store.tiling().universal_guard()),
                before,
                "before the first decision recovery preserves an absent or present seed"
            );
            assert!(
                store.complete().is_empty(),
                "a seed alone decides no iteration"
            );
        }
        step_induction(&fresh, &Extent::UInt, 0..1);
        let cell = fresh.store().unwrap();
        let input = cell.read();
        let store = input.as_induction_store().unwrap();
        assert!(
            store.complete().is_universal(),
            "the recovered cycle can finish on the first input"
        );
    }

    #[test]
    fn induction_recovery_keeps_a_partial_row_distinct_from_a_completed_row() {
        let guard = domain_prefix_over(vec![Value::UInt(1), Value::UInt(3)], &[]);
        let complete = released_completion(&guard, 1).unwrap();
        assert!(
            complete[0].contains(&Value::UInt(0)),
            "the preceding row is settled"
        );
        assert!(
            !complete[0].contains(&Value::UInt(1)),
            "the current row can receive another item"
        );
        assert!(
            complete[1].contains_path(&[Value::UInt(1), Value::UInt(3)]),
            "the released position stays complete"
        );
        assert!(
            !complete[1].contains_path(&[Value::UInt(1), Value::UInt(4)]),
            "a later position still needs a decision"
        );
    }

    #[rstest::rstest]
    fn induction_recovery_rebuilds_an_outstanding_row_and_its_gaps_without_source_input(
        #[values(false, true)] scattered: bool,
    ) {
        // Position 0 is in flight, 1 is absent, 2 is pending and 3 is unknown.
        let mut complete = Predicate::at_or_below(Value::UInt(2));
        if scattered {
            complete = complete.union(&Predicate::point(Value::UInt(4)));
        }
        let mut source = ItemSource::new(&[10, 20]);
        source.tile = Tile::data_function(
            Tile::from_uints(vec![0, 2]),
            Box::new(Tile::from_values(vec![int(10), int(20)], &value_extent())),
            complete,
            BitSet::new(),
        );
        let (fan, _reader) = induction_reader(source);
        step_induction(&fan, &Extent::UInt, 0..0);
        let drive = drive_of(&fan);
        drive.consume_in_pipeline(
            InputId::ONLY,
            drive.input_tiling(InputId::ONLY).universal_guard(),
        );
        let before = drive.get_impl(drive.tiling().universal_guard());
        let checkpoint = capture_drive(&*drive);
        let guards: Vec<TileGuard> = checkpoint::decode("input guards", &checkpoint.guards);
        let saved: InductionDriverCheckpoint = checkpoint::decode("driver", &checkpoint.state);
        assert!(
            guards[1].covers_path(&[Value::UInt(0)]) && !guards[1].covers_path(&[Value::UInt(2)]),
            "the driver releases the emitted item and keeps the pending source item"
        );
        assert!(
            saved.skipped_through.is_none() && saved.released_ahead.is_none(),
            "a single cursor covers the pushed, emitted and released prefix"
        );
        let mut offline = ItemSource::new(&[]);
        offline.tile = offline.tiling.empty_tile();
        let (fresh, _restored_reader) = induction_reader(offline);
        step_induction(&fresh, &Extent::UInt, 0..0);
        let target = drive_of(&fresh);
        target.restore(&checkpoint.state, &guards);
        target.recovered();
        let after = target.get_impl(target.tiling().universal_guard());
        assert_eq!(
            before, after,
            "recovery reproduces the outstanding row and its exact completion"
        );
        target.consume_in_pipeline(
            InputId::ONLY,
            target.input_tiling(InputId::ONLY).universal_guard(),
        );
        let statement = target
            .get_impl(target.tiling().universal_guard())
            .level_statement();
        for i in 0..5 {
            assert_eq!(
                statement.contains(&Value::UInt(i)),
                matches!(i, 0 | 1) || (scattered && i == 4),
                "the emitted position and only proven gaps are complete at {i}"
            );
        }
    }

    #[test]
    fn induction_recovery_keeps_a_released_source_closed_without_a_fresh_statement() {
        let (fan, _reader) = induction_reader(ItemSource::new(&[5]));
        step_induction(&fan, &Extent::UInt, 0..1);
        let cut = capture_drive(&*drive_of(&fan));
        let guards: Vec<TileGuard> = checkpoint::decode("input guards", &cut.guards);
        assert!(
            guards[1].is_universal(),
            "the last item releases the source"
        );

        let mut offline = ItemSource::new(&[]);
        offline.tile = offline.tiling.empty_tile();
        let (fresh, _restored_reader) = induction_reader(offline);
        step_induction(&fresh, &Extent::UInt, 0..0);
        let target = drive_of(&fresh);
        target.restore(&cut.state, &guards);
        target.recovered();
        target.consume_in_pipeline(
            InputId::ONLY,
            target.input_tiling(InputId::ONLY).universal_guard(),
        );
        assert!(
            target
                .get_impl(target.tiling().universal_guard())
                .is_terminal(),
            "a fully released source stays closed even when its next read would be empty"
        );
    }

    #[test]
    fn induction_recovery_keeps_the_prefix_inherited_on_reload() {
        let (fan, _reader) = induction_reader_after(ItemSource::new(&[]), Some(pos(0)));
        let cut = capture_drive(&*drive_of(&fan));
        let guards: Vec<TileGuard> = checkpoint::decode("input guards", &cut.guards);
        assert!(
            guards[1].is_empty(),
            "a replacement has issued no release yet"
        );

        let mut suffix = ItemSource::new(&[]);
        suffix.tile = Tile::data_function(
            Tile::from_uints(vec![1]),
            Box::new(Tile::from_values(vec![int(5)], &value_extent())),
            Predicate::point(Value::UInt(1)),
            BitSet::new(),
        );
        let (fresh, _restored_reader) = induction_reader(suffix);
        step_induction(&fresh, &Extent::UInt, 0..0);
        let target = drive_of(&fresh);
        target.restore(&cut.state, &guards);
        target.recovered();
        target.consume_in_pipeline(
            InputId::ONLY,
            target.input_tiling(InputId::ONLY).universal_guard(),
        );
        let tile = target.get_impl(target.tiling().universal_guard());
        assert_eq!(
            tile.paths_at(CurryLevel::OUTERMOST),
            vec![vec![Value::UInt(1)]],
            "the first new item runs without redelivery of the inherited prefix"
        );
    }

    /// The induction driver releases the rows a filter removed once it reads past them, as
    /// the transaction driver does: no decision is emitted for one, so no store release ever
    /// reaches it. Over a live source filtered to nothing, it releases both rows.
    #[test]
    fn induction_driver_releases_filtered_rows_it_reads_past() {
        let source = FilteredLiveSource::new(&[10, 20]);
        let released = source.released.clone();
        let (fan, _reader) = induction_reader(source);
        step_induction(&fan, &Extent::UInt, 0..2);
        let checkpoint = capture_drive(&*drive_of(&fan));
        let saved: InductionDriverCheckpoint = checkpoint::decode("driver", &checkpoint.state);
        assert!(
            saved.highest_pushed.is_none() && saved.skipped_through.is_none(),
            "a filtered source emits no body positions"
        );
        assert_eq!(
            saved.released_ahead,
            Some(position_path(&[1])),
            "the checkpoint keeps the filtered prefix ahead of the emission cursor"
        );
        let both = |g: &TileGuard| (0..2).all(|p| g.covers_path(&[Value::UInt(p)]));
        assert!(
            released
                .read()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .iter()
                .any(both),
            "the driver releases both filtered rows: {:?}",
            released
                .read()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
        );
    }

    /// The decision extent for a single-key writer, `{writes: {acc: {`fired{value} | `idle}}}`.
    ///
    /// The write set is keyed by the variable written, so these fixtures name the key the same
    /// way the CCL side does, and the tags by name, so the order they are listed in is
    /// immaterial.
    fn decision_extent(key: &str) -> Extent {
        let write = Extent::Union(TagMap::from_arms(vec![
            (FieldKey::Name(V_FIRED), value_extent()),
            (FieldKey::Name(V_IDLE), Extent::Base(BaseType::Unit)),
        ]));
        Extent::Record(HashMap::from([(
            F_WRITES.runtime_key(),
            Extent::Record(HashMap::from([(SmolStr::from(key), write)])),
        )]))
    }

    /// A decision value writing `write` to `key`, or nothing where `write` is `None`.
    fn decision_value(key: &str, write: Option<Value>) -> Value {
        let write = match write {
            Some(v) => Value::Union {
                tag: FieldKey::Name(V_FIRED),
                inner: Box::new(v),
            },
            None => Value::Union {
                tag: FieldKey::Name(V_IDLE),
                inner: Box::new(Value::Unit),
            },
        };
        Value::Record(HashMap::from([(
            F_WRITES.runtime_key(),
            Value::Record(HashMap::from([(SmolStr::from(key), write)])),
        )]))
    }

    /// Each pull states only the current position. Once the first position is
    /// released, the store needs its own prefix to close the two-tag domain.
    #[test]
    fn an_induction_store_closes_on_the_last_tag_without_a_terminal_body() {
        use crate::interpreter::tile_operators::test_helpers::NotifyingOp;

        let domain = Extent::Union(TagMap::from_positional(vec![
            Extent::Base(BaseType::Unit);
            2
        ]));
        let decisions = decision_extent("acc");
        let tiling = Tiling::data_function(domain.clone(), Tiling::cells(decisions.clone()));
        let (body, _, current, _) = NotifyingOp::scripted(tiling.empty_tile(), tiling);
        let seed = Arc::new(Constant::new(int(0), value_extent()));
        let store = InductionStore::new(
            vec![(acct("acc"), seed)],
            vec![acct("acc")],
            Vec::new(),
            full_store_tiling(domain.clone(), store_values(&["acc"])),
            None,
        );
        store.body_input_setter()(Arc::new(body));
        let fan = Arc::new(FanOut::new_cyclic(Arc::new(store)));
        let op = fan.slot();
        let reader = op.clone().subscribe(
            op.tiling().universal_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );
        for (index, value) in [(0, 7), (1, 11)] {
            let key = Value::Union {
                tag: FieldKey::Index(index),
                inner: Box::new(Value::Unit),
            };
            let point = Predicate::point(key.clone());
            let tile = Tile::data_function(
                Tile::from_values(vec![key], &domain),
                Box::new(Tile::from_values(
                    vec![decision_value("acc", Some(int(value)))],
                    &decisions,
                )),
                point.clone(),
                BitSet::new(),
            );
            assert!(!tile.is_terminal());
            *current.write().unwrap() = tile;
            consume_input(&fan, 0, TileGuard::Function(FunctionGuard::Domain(point)));
            let result = reader.get(reader.tiling().universal_guard());
            assert_eq!(result.is_terminal(), index == 1);
            assert_eq!(
                store_current(&result, &acct("acc")).map(|(_, v)| v),
                Some(int(value))
            );
        }
    }

    /// A nested store closes a row once the keys stated for it cover the inner extent, though
    /// no statement of the row is `True`. Over two rows of the inner extent `0..3`, row 0
    /// decides positions 0 and 1. The next pull omits that released prefix and states position 2
    /// of row 0 complete with no decision. Row 0 is then complete and released whole, and row 1,
    /// with no position stated, stays open.
    #[test]
    fn a_nested_store_closes_a_row_its_statements_cover() {
        use crate::interpreter::tile_operators::test_helpers::NotifyingOp;

        let (rows, positions) = (Extent::uint_range(2), Extent::uint_range(3));
        let decisions = decision_extent("acc");
        let tiling = Tiling::data_function(
            rows.clone(),
            Tiling::data_function(positions.clone(), Tiling::cells(decisions.clone())),
        );
        let (body, _, current, _) = NotifyingOp::scripted(tiling.empty_tile(), tiling);
        let released = body.released();
        let (seed, _) = NotifyingOp::new(
            Tile::data_function(
                Tile::from_indices(vec![0, 1]),
                Box::new(Tile::from_ints(vec![0, 0])),
                Predicate::True,
                BitSet::new(),
            ),
            Tiling::data_function(rows.clone(), Tiling::cells(value_extent())),
        );
        let store = InductionStore::new(
            vec![(acct("acc"), Arc::new(seed))],
            vec![acct("acc")],
            Vec::new(),
            nested_store_tiling(rows, positions.clone(), store_values(&["acc"])),
            None,
        );
        store.body_input_setter()(Arc::new(body));
        let fan = Arc::new(FanOut::new_cyclic(Arc::new(store)));
        let op = fan.slot();
        let reader = op.clone().subscribe(
            op.tiling().universal_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );
        let row = |positions: Vec<u64>, values: Vec<Value>, stated: Predicate| {
            Tile::data_function(
                Tile::from_indices(vec![0]),
                Box::new(Tile::grouped(
                    vec![0],
                    Tile::from_indices(positions),
                    Box::new(Tile::from_values(values, &decisions)),
                    stated,
                    BitSet::new(),
                )),
                Predicate::False,
                BitSet::new(),
            )
        };
        let row_0 = Predicate::point(Value::index(0));
        let pull = |tile: Tile| {
            *current.write().unwrap() = tile;
            let arrived = fan
                .store()
                .expect("the store is subscribed")
                .write()
                .as_breaking()
                .unwrap()
                .input_tiling(InputId::ONLY)
                .universal_guard();
            consume_input(&fan, 0, arrived);
            reader.get(reader.tiling().universal_guard())
        };
        let first = pull(row(
            vec![0, 1],
            vec![
                decision_value("acc", Some(int(1))),
                decision_value("acc", Some(int(2))),
            ],
            Predicate::qualified(row_0.clone(), Predicate::at_or_below(Value::index(1))),
        ));
        // The rows before row 0 hold nothing, so the store states them complete.
        assert_eq!(
            first.completion_at(CurryLevel::new(0)),
            Predicate::below(Value::index(0)),
            "row 0 has stated positions 0 and 1 of 0..3: {first:?}"
        );
        let second = pull(row(
            Vec::new(),
            Vec::new(),
            Predicate::qualified(row_0.clone(), Predicate::point(Value::index(2))),
        ));
        assert_eq!(
            second.completion_at(CurryLevel::new(0)),
            Predicate::at_or_below(Value::index(0)),
            "row 0 is complete and row 1 is open: {second:?}"
        );
        assert!(
            released
                .read()
                .unwrap()
                .iter()
                .any(|guard| guard.covers_path(&[Value::index(0)])),
            "row 0 is released whole: {:?}",
            released.read().unwrap()
        );
    }

    /// A single-key decision body: over its `(read, item)` input (a driver's tile), writes
    /// `read + item` where `item > threshold`, and nothing elsewhere.
    ///
    /// Serves both drivers, because the body shape is the same on both sides: for
    /// induction it models `for i in xs: if guard(i): acc += i`, a position that writes
    /// nothing being a carry the accumulator holds through; for a transaction it is a
    /// drawdown of a negative item against the read snapshot, with `i64::MIN`
    /// making every attempt a grant so contention is the only thing under test.
    struct AddIfBody {
        input: Arc<dyn TileOperator>,
        tiling: Tiling,
        /// The accumulator this body writes. The write set is keyed by the
        /// variable written, so a fixture has to name its key the same way the
        /// writer that consumes the decision does.
        key: String,
        /// The guard threshold: a write iff `item > threshold` (`i64::MIN` ⇒ an
        /// unconditional loop, a write everywhere).
        threshold: i64,
    }

    impl AddIfBody {
        fn new(input: Arc<dyn TileOperator>, threshold: i64, key: &str) -> Self {
            let Tiling::DataFunction { domain, .. } = input.tiling() else {
                panic!("a body reads a collection")
            };
            let tiling = Tiling::data_function(domain.clone(), Tiling::cells(decision_extent(key)));
            Self {
                input,
                tiling,
                threshold,
                key: key.to_string(),
            }
        }
    }

    impl TileOperator for AddIfBody {
        // A test double holds no operator, and no session walks one.
        fn visit_inputs(&self, _visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {}
        fn tiling(&self) -> &Tiling {
            &self.tiling
        }
        fn subscribe(
            self: Arc<Self>,
            _intent_guard: TileGuard,
            consumer: Box<dyn Consumer>,
            cx: &mut SubscribeContext,
        ) -> Box<dyn TileProducer> {
            let input =
                self.input
                    .clone()
                    .subscribe(self.input.tiling().universal_guard(), consumer, cx);
            Box::new(AddIfBodyProducer {
                key: self.key.clone(),
                base: ProducerBase::unowned(AddIfBodyProducer::alloc_id(), &self.tiling),
                input,
                threshold: self.threshold,
            })
        }
    }

    struct AddIfBodyProducer {
        base: ProducerBase,
        input: Box<dyn TileProducer>,
        threshold: i64,
        key: String,
    }

    impl TileProducer for AddIfBodyProducer {
        fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
            visit("input", &*self.input);
        }

        impl_producer_base!();
        fn get_impl(&self, _projection_guard: TileGuard) -> Tile {
            let in_tile = self.input.get(self.input.tiling().universal_guard());
            let Tile::DataFunction {
                domain,
                codomain,
                domain_predicate,
                ..
            } = in_tile
            else {
                panic!("AddIfBody input is a collection");
            };
            let Tile::Record { fields, .. } = *codomain else {
                panic!("AddIfBody input codomain is a Record {{_0: prev, _1: item}}");
            };
            let prev = record_field(&fields, &tuple_field(0));
            let item = record_field(&fields, &tuple_field(1));
            // Per row: `item > threshold` → a write of `prev + item`, else nothing (a carry).
            let mut rows = Vec::with_capacity(domain.len());
            for j in 0..domain.len() {
                let (Value::Int(p), Value::Int(i)) = (prev.index_at(j), item.index_at(j)) else {
                    panic!("AddIfBody prev/item are Ints");
                };
                rows.push(decision_value(
                    &self.key,
                    (i > self.threshold).then(|| Value::Int(p + i)),
                ));
            }
            Tile::data_function(
                *domain,
                Box::new(Tile::from_values(rows, &decision_extent(&self.key))),
                // A per-position decision map: the decision stream is final
                // exactly when its input is, as a compiled body's operator chain
                // propagates it. The store reads this to close its frontier.
                domain_predicate,
                BitSet::new(),
            )
        }

        fn release_impl(&self, obsolete_guard: TileGuard) {
            // Forward the store's decision release to the driver, which compacts
            // its emitted window and releases the loop source in turn.
            self.input.release(obsolete_guard);
        }
    }

    /// Wire a single-accumulator induction cycle: store → body → driver → cyclic
    /// fan → store. Returns the fan (its slots are the store's readers) and
    /// the accumulator key.
    fn induction_cycle(items: &[i64], threshold: i64, init: i64) -> (DispatchedStore, Value) {
        let condition = if threshold == i64::MIN {
            "1 == 1".to_string()
        } else {
            format!("i > {threshold}")
        };
        let source = indoc::formatdoc! {r#"
            out = test_sink()
            acc := {init}
            for i in {items:?}:
                if {condition}:
                    acc += i
            out << acc
        "#};
        (DispatchedStore::new(&source), acct("acc"))
    }

    fn snapshot_after_run(
        fixture: &mut DispatchedStore,
        producer: &mut Box<dyn TileProducer>,
    ) -> Tile {
        fixture.run();
        let tile = producer.read_in_pipeline(producer.tiling().universal_guard());
        assert!(tile.is_terminal(), "the dispatched fixture finishes");
        tile
    }

    /// Convergence bound for the test cycles here — far above any test's
    /// iteration count, so exceeding it means the cycle stopped converging.
    const MAX_CYCLE_PULLS: usize = 64;

    /// Drive an `InductionStore` for a single-accumulator loop end-to-end through
    /// the tile protocol and return the converged store tile.
    fn drive_induction(items: &[i64], threshold: i64, init: i64) -> Tile {
        let (mut fan, _acc) = induction_cycle(items, threshold, init);
        let op = fan.slot();
        let guard = op.tiling().universal_guard();
        let mut cx = SubscribeContext::new();
        let mut producer = op.clone().subscribe(guard, Box::new(|| {}), &mut cx);
        snapshot_after_run(&mut fan, &mut producer)
    }

    /// `acc := 0; for i in [1,2,3,4]: if i > 2: acc += i` driven through the whole
    /// induction-store operator: the guard fires at positions 2,3 (items 3,4); the
    /// changelog carries a sparse two-change history but the accumulator folds to
    /// the carry-forward total `7`, and the frontier covers the full extent.
    #[test]
    fn induction_store_conditional_write_e2e() {
        let tile = drive_induction(&[1, 2, 3, 4], 2, 0);
        assert!(validate_tile(&tile));
        assert!(
            tile.is_terminal(),
            "a complete batch source drives the store terminal"
        );
        let acc = acct("acc");
        // Final accumulator value: 0 (carry) → 0 (carry) → 3 → 7.
        assert_eq!(store_current(&tile, &acc).map(|(_, v)| v), Some(int(7)));
        assert_eq!(
            tile.store_change_positions(),
            vec![index_pos(2), index_pos(3)],
            "the two firing positions (items 3, 4); the rest carry, and the init is the \
             store's seed rather than a change"
        );
    }

    /// A plain (unconditional) `mut` loop writes at every position: `acc := 10; for i in [1,2,3]:
    /// acc += i` → 16, a dense changelog.
    #[test]
    fn induction_store_unconditional_write_e2e() {
        let tile = drive_induction(&[1, 2, 3], i64::MIN, 10);
        assert!(validate_tile(&tile));
        assert!(tile.is_terminal());
        assert_eq!(
            store_current(&tile, &acct("acc")).map(|(_, v)| v),
            Some(int(16))
        );
        assert_eq!(
            tile.store_change_positions(),
            vec![index_pos(0), index_pos(1), index_pos(2)],
            "every committing position (a dense changelog), with the init held as the \
             store's seed rather than a change"
        );
    }

    /// Releasing a reader's consumed prefix bounds the changelog: the store GCs
    /// the FanOut-intersected prefix, **keeping the carry source a live position reads**, so a
    /// long-lived loop's retained changelog is O(keys) rather than O(positions).
    /// `acc := 10; for i in [1,2,3]: acc += i` renders a 3-position dense changelog;
    /// after a reader releases through position 1, only the latest write survives —
    /// and the accumulator still reads its correct final value.
    #[test]
    fn induction_store_release_bounds_changelog_keeping_latest() {
        let (mut fan, acc) = induction_cycle(&[1, 2, 3], i64::MIN, 10); // unconditional
        let op = fan.slot();
        let guard = op.tiling().universal_guard();
        let mut cx = SubscribeContext::new();
        let mut producer = op.clone().subscribe(guard, Box::new(|| {}), &mut cx);

        let full = snapshot_after_run(&mut fan, &mut producer);
        assert_eq!(
            full.store_change_positions().len(),
            3,
            "full dense changelog: one write per position"
        );

        let store = fan.store().expect("the fixture subscribed its store");
        let before = store.read().state_info().values;
        // A reader consumed loop positions ≤ 1.
        producer.release(TileGuard::Function(FunctionGuard::Domain(
            Predicate::at_or_below(Value::index(1)),
        )));

        let bounded = producer.read_in_pipeline(producer.tiling().universal_guard());
        assert!(validate_tile(&bounded));
        assert_eq!(
            store_current(&bounded, &acc).map(|(_, v)| v),
            Some(int(16)),
            "the accumulator still reads its correct final value after GC"
        );
        assert_eq!(
            store.read().state_info().values,
            3,
            "the engine retains its seed, final change and final decided position"
        );
        assert!(
            store.read().state_info().values < before,
            "release reclaims engine state without a stepping read"
        );
    }

    /// Build an `InductionStore` behind a fan and read `acc` densely over the loop
    /// extent via `StoreDenseRead`; return the dense `Fun(D, V)` values in order.
    fn dense_read(items: &[i64], threshold: i64, init: i64) -> Vec<i64> {
        let (mut fan, acc) = induction_cycle(items, threshold, init);
        let reader = Arc::new(StoreDenseRead::new(fan.slot(), acc, value_extent(), true));
        let guard = reader.tiling().universal_guard();
        let mut cx = SubscribeContext::new();
        let mut producer = reader.clone().subscribe(guard, Box::new(|| {}), &mut cx);
        // The cycle advances one position per pull, so the dense read converges
        // over several pulls rather than one.
        let tile = snapshot_after_run(&mut fan, &mut producer);
        assert!(validate_tile(&tile));
        let Tile::DataFunction { codomain, .. } = tile else {
            panic!("dense read is a Function");
        };
        let col @ Tile::Scalar(_) = *codomain else {
            panic!("dense read codomain is a scalar column");
        };
        (0..col.len())
            .map(|i| match col.index_at(i) {
                Value::Int(v) => v.to_i64().unwrap(),
                other => panic!("dense read value is an Int, got {other:?}"),
            })
            .collect()
    }

    /// The dense per-position read of a **conditional** accumulator: the guard
    /// (`i > 2`) fires at positions 2, 3, so `acc` is `[0, 0, 3, 7]` — leading
    /// carries fold to the `init` (0), then the running total. This is the shape a
    /// co-iterated read (`zip(iter, acc)`) consumes, recovered from the sparse
    /// two-change changelog by folding at every extent position.
    #[test]
    fn dense_read_conditional_accumulator_carries_forward() {
        assert_eq!(dense_read(&[1, 2, 3, 4], 2, 0), vec![0, 0, 3, 7]);
    }

    /// The dense read of a plain (unconditional) accumulator: every position
    /// writes, so `acc := 10; acc += i` over `[1,2,3]` reads `[11, 13, 16]` — a
    /// dense function with no carries.
    #[test]
    fn dense_read_unconditional_accumulator() {
        assert_eq!(dense_read(&[1, 2, 3], i64::MIN, 10), vec![11, 13, 16]);
    }

    /// The shared single-pass fold ([`fold_changelog_key_ascending`]) agrees with
    /// the per-tick oracle at every query tick ([`store_value_at`] for a carry,
    /// [`store_delta_at`] for a tap). Uses a sparse changelog so the
    /// carry-forward vs exact-delta distinction is exercised.
    #[test]
    fn fold_changelog_ascending_matches_per_tick() {
        let mut e = CommitEngine::new(balances(&[("acc", 0)]));
        e.attempt(Proposal {
            snapshot: pos(0),
            reads: balances(&[("acc", 0)]),
            writes: balances(&[("acc", 5)]),
        }); // tick 1: acc = 5
        e.attempt(Proposal {
            snapshot: pos(1),
            reads: HashMap::new(),
            writes: balances(&[("other", 9)]),
        }); // tick 2: a different key (acc carries)
        e.attempt(Proposal {
            snapshot: pos(2),
            reads: balances(&[("acc", 5)]),
            writes: balances(&[("acc", 8)]),
        }); // tick 3: acc = 8
        let store = e.render_full_store_tile(&store_tiling(&["acc", "other"]));
        let acc = acct("acc");
        let queries: Vec<u64> = (0..=4).collect();
        for carry in [true, false] {
            let batched =
                fold_changelog_key_ascending(&store, queries.iter().copied().map(pos), &acc, carry);
            let per_tick: Vec<Option<Value>> = queries
                .iter()
                .map(|t| {
                    if carry {
                        store_value_at(&store, &pos(*t), &acc)
                    } else {
                        store_delta_at(&store, &pos(*t), &acc)
                    }
                })
                .collect();
            assert_eq!(batched, per_tick, "ascending fold diverges (carry={carry})");
        }
    }

    /// A **carry** dense reader must not over-release the changelog. A sparse
    /// accumulator writes at position 0 (tick 1) and position 3 (tick 4), carrying
    /// positions 1, 2 from the *tick-1* write. Releasing the leading positions must
    /// not strand tick 1 (positions 1, 2's carry source): the reader forwards a
    /// store release that stops *below* the earliest still-needed carry source, so
    /// tick 1 survives and a re-read after releasing position 0 still folds
    /// positions 1, 2 to the tick-1 write (5), not the seed (0).
    #[test]
    fn carry_dense_reader_does_not_over_release_store() {
        // Writes iff `item > 3`: over [5, 1, 1, 9] that fires at positions 0 and 3.
        let (mut fan, acc) = induction_cycle(&[5, 1, 1, 9], 3, 0);
        let reader = Arc::new(StoreDenseRead::new(fan.slot(), acc, value_extent(), true));
        let guard = reader.tiling().universal_guard();
        let mut cx = SubscribeContext::new();
        let mut producer = reader.clone().subscribe(guard, Box::new(|| {}), &mut cx);

        fan.run();
        let read_values = |p: &mut Box<dyn TileProducer>| -> Vec<(u64, i64)> {
            // The cycle advances one position per pull, so the first full read
            // converges over several pulls; a later re-read is already terminal
            // and returns immediately.
            let tile = p.read_in_pipeline(p.tiling().universal_guard());
            let Tile::DataFunction {
                domain, codomain, ..
            } = tile
            else {
                panic!("dense read is a Function");
            };
            let col @ Tile::Scalar(_) = *codomain else {
                panic!("dense read values is a scalar column");
            };
            (0..domain.len())
                .map(|i| match (domain.index_at(i), col.index_at(i)) {
                    (p @ Value::Int(_), Value::Int(v)) => (p.as_position(), v.to_i64().unwrap()),
                    other => panic!("unexpected dense read entry {other:?}"),
                })
                .collect()
        };

        // Full read: acc = 5 (pos 0), 5, 5 (carries), 14 (pos 3).
        assert_eq!(
            read_values(&mut producer),
            vec![(0, 5), (1, 5), (2, 5), (3, 14)]
        );
        // Release the leading position, then re-read. The carry source (tick 1)
        // must survive so positions 1, 2 still fold to 5 — not the seed 0.
        producer.release(TileGuard::Function(FunctionGuard::Domain(
            Predicate::at_or_below(Value::index(0)),
        )));
        let after = read_values(&mut producer);
        for (p, v) in [(1u64, 5i64), (2, 5), (3, 14)] {
            assert!(
                after.contains(&(p, v)),
                "position {p} must still read {v} after releasing position 0; got {after:?}"
            );
        }
    }

    #[test]
    fn a_dense_reader_reclaims_whole_positions_in_a_mixed_field_release() {
        let value = Extent::Record(
            [
                ("sku".into(), value_extent()),
                ("qty".into(), value_extent()),
            ]
            .into(),
        );
        let store = full_store_tiling(
            commit_clock_domain(),
            [("acc".into(), Tiling::cells(value.clone()))].into(),
        );
        let (input, _, releases) =
            crate::interpreter::tile_operators::test_helpers::ProjectionSpyOp::new(
                store.empty_tile(),
                store,
            );
        let op = Arc::new(StoreDenseRead::new(
            Arc::new(input),
            acct("acc"),
            value,
            true,
        ));
        let whole = op.tiling().universal_guard();
        let reader = op.subscribe(whole, Box::new(|| {}), &mut SubscribeContext::new());
        let pos = TileGuard::Function(FunctionGuard::Domain(Predicate::point(Value::UInt(2))));
        let sku = TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
            [
                ("sku".into(), TileGuard::Scalar(Predicate::True)),
                ("qty".into(), TileGuard::Scalar(Predicate::False)),
            ]
            .into(),
        ))));
        reader.release(pos.union(&sku));
        assert!(reader.obsolete_guard().subsumes(&sku));
        assert_eq!(releases.read().unwrap().as_slice(), [pos]);
    }

    /// A dense reader's release is exact: releasing position 2 alone leaves positions 0, 1 and
    /// 3 to emit. A reader that replaces one across a reload starts at the release its slot
    /// inherits, so after a predecessor released `{0, 2}` it emits positions 1 and 3.
    #[test]
    fn a_dense_reader_drops_exactly_the_positions_it_released() {
        let points = |at: &[u64]| {
            TileGuard::Function(FunctionGuard::Domain(Predicate::union_all(
                at.iter()
                    .map(|&p| Predicate::point(Value::index(p)))
                    .collect(),
            )))
        };
        let positions = |p: &mut Box<dyn TileProducer>| -> Vec<u64> {
            let Tile::DataFunction { domain, .. } =
                p.read_in_pipeline(p.tiling().universal_guard())
            else {
                panic!("dense read is a Function");
            };
            (0..domain.len())
                .map(|i| match domain.index_at(i) {
                    p @ Value::Int(_) => p.as_position(),
                    other => panic!("a position, got {other:?}"),
                })
                .collect()
        };

        let (mut fan, acc) = induction_cycle(&[5, 1, 1, 9], 3, 0);
        let reader = Arc::new(StoreDenseRead::new(fan.slot(), acc, value_extent(), true));
        let guard = reader.tiling().universal_guard();
        let mut producer =
            reader
                .clone()
                .subscribe(guard, Box::new(|| {}), &mut SubscribeContext::new());
        fan.run();
        assert_eq!(positions(&mut producer), vec![0, 1, 2, 3]);
        producer.release(points(&[2]));
        assert_eq!(positions(&mut producer), vec![0, 1, 3]);

        let (mut fan, acc) = induction_cycle(&[5, 1, 1, 9], 3, 0);
        let version = Version::default();
        let first = SlotReader::new(NodeId::fresh());
        let predecessor = Arc::new(StoreDenseRead::new(
            fan.slot_read_by(first, None, &version),
            acc.clone(),
            value_extent(),
            true,
        ));
        let guard = predecessor.tiling().universal_guard();
        let mut producer =
            predecessor
                .clone()
                .subscribe(guard, Box::new(|| {}), &mut SubscribeContext::new());
        fan.run();
        assert_eq!(positions(&mut producer), vec![0, 1, 2, 3]);
        producer.release(points(&[0, 2]));
        drop(producer);
        fan.reopen();
        let replacement = SlotReader::new(NodeId::fresh());
        let resumed = Arc::new(StoreDenseRead::new(
            fan.slot_read_by(replacement, Some(first), &version),
            acc,
            value_extent(),
            true,
        ));
        let guard = resumed.tiling().universal_guard();
        let mut producer =
            resumed
                .clone()
                .subscribe(guard, Box::new(|| {}), &mut SubscribeContext::new());
        fan.run();
        assert_eq!(positions(&mut producer), vec![1, 3]);
    }

    /// Records the domain-release watermarks a producer receives — lets a test
    /// observe what `StoreDenseRead` forwards to the store *without* a second
    /// FanOut slot (which would perturb GC via the release intersection).
    /// A guard naming a row whole takes that row's store out of the tree, and leaves a
    /// row it names only part of alone. This is what keeps the render and the engines
    /// saying the same thing: the render walks the tree, so a row dropped here is a row
    /// the next render cannot rebuild.
    #[test]
    fn remove_covered_drops_the_rows_the_guard_names_whole() {
        let mut engines = Engines::Rows(Vec::new());
        let mut seed = || CommitEngine::new(balances(&[("n", 0)]));
        for row in 0..3u64 {
            engines.store_at(&[Value::UInt(row)], &mut seed);
        }
        // Rows 0 and 1 whole; row 2 only at its first position, which names part of it.
        engines.remove_covered(&TileGuard::Or(vec![
            TileGuard::Function(FunctionGuard::Domain(Predicate::at_or_below(Value::UInt(
                1,
            )))),
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Function(
                FunctionGuard::Domain(Predicate::qualified(
                    Predicate::point(Value::UInt(2)),
                    Predicate::at_or_below(Value::UInt(0)),
                )),
            )))),
        ]));
        let left: Vec<&Value> = engines.rows().iter().map(|(row, _)| row).collect();
        assert_eq!(left, vec![&Value::UInt(2)]);
    }

    /// A released prefix does not strand the carry it holds. Over `[5, 1, 1, 9]` gated by
    /// `item > 3`, `acc` writes at positions 0 and 3 and carries between, so positions 1
    /// and 2 read the write at position 0 — which a release of position 0 puts inside the
    /// reclaimed prefix. They still read 5, because the reclaim keeps the boundary carry
    /// source ([`CommitEngine::gc_released_prefix`]) rather than the reader holding a
    /// bound of its own back.
    #[test]
    fn a_released_prefix_does_not_strand_a_live_carry() {
        let (mut fan, acc) = induction_cycle(&[5, 1, 1, 9], 3, 0);
        let reader = Arc::new(StoreDenseRead::new(fan.slot(), acc, value_extent(), true));
        let guard = reader.tiling().universal_guard();
        let mut cx = SubscribeContext::new();
        let mut producer = reader.clone().subscribe(guard, Box::new(|| {}), &mut cx);

        // The cycle advances one position per pull, so drive the fold to convergence.
        let tile = snapshot_after_run(&mut fan, &mut producer);
        assert_eq!(dense_values(&tile), vec![5, 5, 5, 14]);

        producer.release(TileGuard::Function(FunctionGuard::Domain(
            Predicate::at_or_below(Value::index(0)),
        )));
        let tile = producer.read_in_pipeline(producer.tiling().universal_guard());
        assert_eq!(
            dense_values(&tile),
            vec![5, 5, 14],
            "positions 1 and 2 carry the write at the released position 0"
        );

        producer.release(TileGuard::Function(FunctionGuard::Domain(
            Predicate::at_or_below(Value::index(2)),
        )));
        let tile = producer.read_in_pipeline(producer.tiling().universal_guard());
        assert_eq!(dense_values(&tile), vec![14]);
    }

    /// Two writers touch the *same* key from the same snapshot: the first
    /// commits, the second is stale (no tick consumed) and must retry.
    #[test]
    fn overlapping_keys_conflict() {
        let mut e = CommitEngine::new(balances(&[("alice", 100)]));
        assert_eq!(
            e.attempt(Proposal {
                snapshot: pos(0),
                reads: balances(&[("alice", 100)]),
                writes: balances(&[("alice", 70)]),
            }),
            CommitOutcome::Committed { ts: pos(1) }
        );
        // B read alice @snap 0, but alice was written at tick 1 → stale.
        assert_eq!(
            e.attempt(Proposal {
                snapshot: pos(0),
                reads: balances(&[("alice", 100)]),
                writes: balances(&[("alice", 50)]),
            }),
            CommitOutcome::Stale
        );
        assert_eq!(e.decided_watermark().as_ref(), Some(&pos(1)));
        assert_eq!(e.read_as_of(&pos(1), &acct("alice")), Some(int(70)));
    }

    /// A transaction that writes nothing, a deny or a read-only grant, takes a tick like any
    /// other: the tick is decided and every key's value carries across it.
    #[test]
    fn an_empty_write_set_takes_a_tick() {
        let mut e = CommitEngine::new(balances(&[("alice", 100)]));
        assert_eq!(
            e.attempt(Proposal {
                snapshot: pos(0),
                reads: balances(&[("alice", 100)]),
                writes: HashMap::new(),
            }),
            CommitOutcome::Committed { ts: pos(1) }
        );
        assert_eq!(e.decided_watermark().as_ref(), Some(&pos(1)));
        assert_eq!(e.read_as_of(&pos(1), &acct("alice")), Some(int(100)));
    }

    /// A deny read what it decided on, so a commit to that key after its snapshot makes it
    /// stale, and it retries as a grant does: at the moved frontier it may decide otherwise.
    #[test]
    fn a_deny_whose_read_moved_is_stale() {
        let mut e = CommitEngine::new(balances(&[("alice", 100)]));
        assert_eq!(
            e.attempt(Proposal {
                snapshot: pos(0),
                reads: balances(&[("alice", 100)]),
                writes: balances(&[("alice", 30)]),
            }),
            CommitOutcome::Committed { ts: pos(1) }
        );
        assert_eq!(
            e.attempt(Proposal {
                snapshot: pos(0),
                reads: balances(&[("alice", 100)]),
                writes: HashMap::new(),
            }),
            CommitOutcome::Stale
        );
        assert_eq!(e.decided_watermark().as_ref(), Some(&pos(1)));
    }

    /// Two writers touch *disjoint* keys from the same snapshot: both commit, no
    /// conflict — concurrency for free.
    #[test]
    fn disjoint_keys_commit_concurrently() {
        let mut e = CommitEngine::new(balances(&[("alice", 100), ("bob", 50)]));
        assert_eq!(
            e.attempt(Proposal {
                snapshot: pos(0),
                reads: balances(&[("alice", 100)]),
                writes: balances(&[("alice", 70)]),
            }),
            CommitOutcome::Committed { ts: pos(1) }
        );
        // B read/write bob @snap 0; A wrote alice, not bob → no conflict.
        assert_eq!(
            e.attempt(Proposal {
                snapshot: pos(0),
                reads: balances(&[("bob", 50)]),
                writes: balances(&[("bob", 80)]),
            }),
            CommitOutcome::Committed { ts: pos(2) }
        );
        assert_eq!(e.read_as_of(&pos(2), &acct("alice")), Some(int(70)));
        assert_eq!(e.read_as_of(&pos(2), &acct("bob")), Some(int(80)));
    }

    /// A per-key read folds past ticks that wrote *other* keys — those ticks are
    /// decided-absent for this key, their value holding from the latest earlier
    /// change.
    #[test]
    fn read_folds_past_other_keys() {
        let mut e = CommitEngine::new(balances(&[("alice", 100), ("bob", 50)]));
        e.attempt(Proposal {
            snapshot: pos(0),
            reads: balances(&[("alice", 100)]),
            writes: balances(&[("alice", 70)]),
        }); // tick 1: alice
        e.attempt(Proposal {
            snapshot: pos(1),
            reads: balances(&[("bob", 50)]),
            writes: balances(&[("bob", 20)]),
        }); // tick 2: bob

        // alice as of 2 folds past tick 2 (which wrote bob) back to tick 1.
        assert_eq!(e.read_as_of(&pos(2), &acct("alice")), Some(int(70)));
        assert_eq!(e.read_as_of(&pos(2), &acct("bob")), Some(int(20)));

        // The rendered store confirms tick 2 is decided-absent for alice — the
        // frontier snapshot still folds her value forward from tick 1.
        let tile = e.render_full_store_tile(&store_tiling(&["alice", "bob"]));
        assert_eq!(
            store_current(&tile, &acct("alice")),
            Some((pos(2), int(70)))
        );
        assert_eq!(store_current(&tile, &acct("bob")), Some((pos(2), int(20))));
    }

    #[test]
    fn gc_released_prefix_keeps_latest_drops_released_history() {
        let mut e = CommitEngine::new(balances(&[("n", 0)]));
        // Three sequential writes — ticks 1, 2, 3 all write `n`.
        for i in 1..=3i64 {
            let snap = e.decided_watermark().expect("a commit engine is decided");
            assert_eq!(
                e.attempt(Proposal {
                    snapshot: snap.clone(),
                    reads: balances(&[("n", i - 1)]),
                    writes: balances(&[("n", i)]),
                }),
                CommitOutcome::Committed { ts: pos(i as u64) }
            );
        }
        // Tick 2 becomes the base even though the next write replaces it.
        e.gc_released_prefix(&pos(2));
        assert_eq!(e.read_as_of(&pos(3), &acct("n")), Some(int(3)));
        assert_eq!(e.base[&acct("n")].materialize(), int(2));
        assert_eq!(e.records(&acct("n")).len(), 1);
        // Re-running with the same prefix is a no-op (idempotent).
        e.gc_released_prefix(&pos(2));
        assert_eq!(e.read_as_of(&pos(3), &acct("n")), Some(int(3)));
    }

    /// A key whose carry source lies inside the released prefix. The engine runs
    /// positions 1 to 5, writing `n` at 1 and 5 and carrying between; a release through 3
    /// leaves position 4 live, and position 4's value is the write at 1 — inside the
    /// released prefix, and not `n`'s latest.
    #[test]
    fn gc_released_prefix_keeps_a_live_positions_carry_source() {
        let mut e = CommitEngine::seeded_at(None, balances(&[("n", 0)]));
        for tick in 1..=5 {
            let write = match tick {
                1 => Some(balances(&[("n", 10)])),
                5 => Some(balances(&[("n", 50)])),
                _ => None,
            };
            e.step(pos(tick), write);
        }
        e.gc_released_prefix(&pos(3));
        assert_eq!(e.read_as_of(&pos(4), &acct("n")), Some(int(10)));
    }

    /// Every decided position released while the loop runs on. The key's last write is at
    /// or below the boundary, so the position the store runs next folds back to it — the
    /// case where "no live position reaches it" would be read off a domain that has not
    /// caught up rather than off one that never will.
    #[test]
    fn gc_released_prefix_keeps_a_carry_source_a_later_position_will_read() {
        let mut e = CommitEngine::seeded_at(None, balances(&[("n", 0)]));
        for tick in 1..=3 {
            e.step(pos(tick), Some(balances(&[("n", tick as i64 * 10)])));
        }
        e.gc_released_prefix(&pos(3));
        e.step(pos(4), None);
        assert_eq!(e.read_as_of(&pos(4), &acct("n")), Some(int(30)));
    }

    /// The same shape with nothing left to read the prefix entry: `n` is written at every
    /// position, so the earliest live position reads its own write and the carry source at
    /// the boundary is reachable from nowhere. It goes with the rest of the prefix.
    #[test]
    fn gc_released_prefix_drops_a_carry_source_no_live_position_reaches() {
        let mut e = CommitEngine::seeded_at(None, balances(&[("n", 0)]));
        for tick in 1..=5 {
            e.step(pos(tick), Some(balances(&[("n", tick as i64 * 10)])));
        }
        e.gc_released_prefix(&pos(3));
        assert_eq!(e.read_as_of(&pos(5), &acct("n")), Some(int(50)));
        assert_eq!(e.read_as_of(&pos(4), &acct("n")), Some(int(40)));
        // Nothing at or below the boundary survives: every live position writes its own.
        assert_eq!(e.read_as_of(&pos(3), &acct("n")), Some(int(0)));
    }

    /// Repeated writes to one key, each reading the prior commit: every attempt
    /// commits, so the timestamp domain stays dense — the uncontended degeneration
    /// of allocate-on-validate, where the tick sequence has no gaps because nothing
    /// ever goes stale.
    #[test]
    fn repeated_writes_to_one_key_are_dense() {
        let mut e = CommitEngine::new(balances(&[("n", 0)]));
        for i in 1..=4 {
            let snap = e.decided_watermark().expect("a commit engine is decided");
            let Value::Int(prev) = e.read_as_of(&snap, &acct("n")).unwrap() else {
                unreachable!()
            };
            let prev = prev.to_i64().unwrap();
            assert_eq!(
                e.attempt(Proposal {
                    snapshot: snap.clone(),
                    reads: balances(&[("n", prev)]),
                    writes: balances(&[("n", prev + 1)]),
                }),
                CommitOutcome::Committed { ts: pos(i) }
            );
        }
        assert_eq!(e.decided_watermark().as_ref(), Some(&pos(4)));
        assert_eq!(e.read_as_of(&pos(4), &acct("n")), Some(int(4)));
    }

    /// Serializability property (seeded, deterministic — no threads, no `rand`):
    /// drive the OCC engine with many random multi-writer schedules and assert
    /// the committed history is observationally equivalent to a **serial**
    /// execution. Every round takes one shared snapshot and proposes *all* pending
    /// transactions against it (concurrent writers racing from one frontier); the
    /// engine commits the winners and marks the rest stale to retry — the exact
    /// contention the hand-written cases can't cover. The oracle replays the
    /// committed transactions in commit-tick order against a fresh serial store
    /// and requires the final state to match, which is the "serial denotation,
    /// concurrent engine" invariant the whole design rests on.
    #[test]
    fn occ_serializable_under_random_schedules() {
        // Tiny xorshift64 PRNG — fully reproducible, no dependency.
        struct Rng(u64);
        impl Rng {
            fn next_u64(&mut self) -> u64 {
                let mut x = self.0;
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                self.0 = x;
                x
            }
            fn below(&mut self, n: u64) -> usize {
                (self.next_u64() % n) as usize
            }
        }

        const KEYS: u64 = 4;
        let key = |i: usize| store_key(&Label::new(format!("k{i}")));
        let read_int = |m: &HashMap<Value, Value>, k: usize| match &m[&key(k)] {
            Value::Int(n) => n.to_i64().unwrap(),
            other => unreachable!("key holds an int, got {other:?}"),
        };

        // A transaction's footprint: keys it reads and keys it writes. The body is
        // pure: each written key gets `1 + Σ(read values)`, so a write depends on
        // the reads and a concurrent commit to a read key genuinely invalidates it.
        struct Txn {
            reads: Vec<usize>,
            writes: Vec<usize>,
        }

        for seed in 1..=300u64 {
            let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);

            let n_txns = 3 + rng.below(7);
            let txns: Vec<Txn> = (0..n_txns)
                .map(|_| {
                    let nr = 1 + rng.below(3);
                    let nw = 1 + rng.below(3);
                    let reads: Vec<usize> = (0..nr).map(|_| rng.below(KEYS)).collect();
                    let writes: Vec<usize> = (0..nw).map(|_| rng.below(KEYS)).collect();
                    Txn { reads, writes }
                })
                .collect();

            let init: HashMap<Value, Value> = (0..KEYS as usize)
                .map(|i| (key(i), Value::int(0)))
                .collect();
            let mut engine = CommitEngine::new(init.clone());

            // Drive to completion. Each round snapshots the frontier once and
            // proposes every pending txn against it; the first always validates
            // (nothing committed since the snapshot when it is attempted), so at
            // least one commits per round and the loop makes progress.
            let mut pending: Vec<usize> = (0..n_txns).collect();
            let mut commit_order: Vec<usize> = Vec::new();
            while !pending.is_empty() {
                let snap = engine.watermark();
                let proposals: Vec<(usize, Proposal)> = pending
                    .iter()
                    .map(|&ti| {
                        let t = &txns[ti];
                        let reads: HashMap<Value, Value> = t
                            .reads
                            .iter()
                            .map(|&k| (key(k), engine.read_as_of(&snap, &key(k)).unwrap()))
                            .collect();
                        let sum: i64 = t.reads.iter().map(|&k| read_int(&reads, k)).sum();
                        let writes: HashMap<Value, Value> = t
                            .writes
                            .iter()
                            .map(|&k| (key(k), Value::int(sum + 1)))
                            .collect();
                        (
                            ti,
                            Proposal {
                                snapshot: snap.clone(),
                                reads,
                                writes,
                            },
                        )
                    })
                    .collect();

                let mut next_pending = Vec::new();
                for (ti, p) in proposals {
                    match engine.attempt(p) {
                        CommitOutcome::Committed { .. } => commit_order.push(ti),
                        CommitOutcome::Stale => next_pending.push(ti),
                    }
                }
                assert!(
                    next_pending.len() < pending.len(),
                    "seed {seed}: a round made no progress (should be impossible)"
                );
                pending = next_pending;
            }

            // Oracle: replay the committed transactions serially in commit-tick
            // order against a fresh store. Backward validation guarantees each
            // committed txn read the same values it would read here, so the writes
            // recompute identically — the final states must match key for key.
            let mut serial = init.clone();
            for &ti in &commit_order {
                let t = &txns[ti];
                let sum: i64 = t.reads.iter().map(|&k| read_int(&serial, k)).sum();
                for &k in &t.writes {
                    serial.insert(key(k), Value::int(sum + 1));
                }
            }

            let wm = engine.watermark();
            for i in 0..KEYS as usize {
                assert_eq!(
                    engine.read_as_of(&wm, &key(i)),
                    Some(serial[&key(i)].clone()),
                    "seed {seed}, key {i}: engine state diverged from the serial replay"
                );
            }
        }
    }

    /// The full multi-key store renders as `Position ⇀ {key: value}`: one
    /// changelog per key, so a tick whose write set names some keys and not others is a
    /// tick those keys' changelogs carry and the rest omit. Heterogeneity per tick needs
    /// no encoding of its own — it is which changelogs a tick appears in.
    #[test]
    fn full_store_renders_heterogeneous_write_sets() {
        let mut e = CommitEngine::new(balances(&[("alice", 100), ("bob", 50)]));
        e.attempt(Proposal {
            snapshot: pos(0),
            reads: balances(&[("alice", 100)]),
            writes: balances(&[("alice", 70)]),
        }); // tick 1: writes only alice
        e.attempt(Proposal {
            snapshot: pos(0),
            reads: balances(&[("bob", 50)]),
            writes: balances(&[("alice", 70), ("bob", 30)]),
        }); // tick 2: writes alice AND bob (different key set than tick 1)

        let tile = e.render_full_store_tile(&store_tiling(&["alice", "bob"]));
        assert!(validate_tile(&tile));
        let Tile::Store { frontier, .. } = &tile else {
            panic!("expected Store");
        };
        assert_eq!(
            row_frontier(frontier, 0),
            Predicate::at_or_below(Value::UInt(2))
        );
        // The init is the store's seed, not a change. Tick 1 = {alice}; tick 2 =
        // {alice, bob}. So alice's changelog carries every tick and bob's skips the
        // one that passed him over — the tick numbering is shared, the ticks held are
        // not.
        assert_eq!(seed_of(&tile, "alice"), Some(int(100)));
        assert_eq!(seed_of(&tile, "bob"), Some(int(50)));
        assert_eq!(
            changelog_of(&tile, "alice"),
            vec![(1, int(70)), (2, int(70))]
        );
        assert_eq!(changelog_of(&tile, "bob"), vec![(2, int(30))]);
    }

    /// A store key's seed — its value before any change.
    fn seed_of(tile: &Tile, key: &str) -> Option<Value> {
        store_base_value(tile, &store_key(&Label::new(key)))
    }

    /// A store key's changelog as `(tick, value)` pairs.
    fn changelog_of(tile: &Tile, key: &str) -> Vec<(u64, Value)> {
        let runtime = acct(key);
        let (ticks, _) = tile.store_changelog(key).expect("a key of this store");
        (0..ticks.len())
            .map(|i| match ticks.index_at(i) {
                Value::UInt(t) => (t, store_value_at(tile, &pos(t), &runtime).unwrap()),
                other => panic!("a change tick is a UInt; got {other:?}"),
            })
            .collect()
    }

    // --- The engine as a live tile operator ---------------------------------

    /// Balances are ints; they type a proposal's writes, which ride one cell per
    /// attempt.
    fn value_extent() -> Extent {
        Extent::Base(BaseType::Int)
    }

    /// A store's per-key value tilings over `accounts`: one key each, holding a balance.
    fn store_values(accounts: &[&str]) -> HashMap<SmolStr, Tiling> {
        accounts
            .iter()
            .map(|a| ((*a).into(), Tiling::cells(value_extent())))
            .collect()
    }

    /// The whole store tiling over `accounts`, which a render needs to name its keys.
    fn store_tiling(accounts: &[&str]) -> Tiling {
        full_store_tiling(commit_clock_domain(), store_values(accounts))
    }

    /// The decoded store: per-tick delta maps, sorted by tick.
    type StoreEntries = Vec<(Position, HashMap<Value, Value>)>;

    /// Decode a full store tile into `(frontier, entries)`, or `None` if the
    /// store is not yet decided (empty / undecided). Reassembles the per-tick write sets
    /// from the per-key changelogs — the writer-side counterpart of
    /// [`CommitEngine::render_full_store_tile`].
    fn decode_store(tile: &Tile) -> Option<(Position, StoreEntries)> {
        let frontier = store_frontier(tile)?;
        // The store's value before any change leads the fold: on the commit clock the
        // seed is what tick 0 — the state after no transaction — holds.
        let seed: HashMap<Value, Value> = tile
            .store_keys()
            .filter_map(|name| {
                let key = store_key(&Label::from_runtime_key(name));
                Some((key.clone(), store_base_value(tile, &key)?))
            })
            .collect();
        let entries = std::iter::once((commit_clock_start(), seed))
            .chain(tile.store_change_positions().into_iter().map(|tick| {
                let delta = tile
                    .store_keys()
                    .filter_map(|name| {
                        let key = store_key(&Label::from_runtime_key(name));
                        Some((key.clone(), store_delta_at(tile, &tick, &key)?))
                    })
                    .collect();
                (tick, delta)
            }))
            .collect();
        Some((frontier, entries))
    }

    /// Fold the per-tick deltas with `tick ≤ t` into the cumulative state map.
    /// Later ticks overwrite earlier keys; ticks that wrote only other keys are
    /// folded past (decided-absent for the keys they omit).
    fn state_as_of(
        entries: &[(Position, HashMap<Value, Value>)],
        t: &Position,
    ) -> HashMap<Value, Value> {
        let mut state = HashMap::new();
        for (tick, delta) in entries {
            if tick > t {
                break;
            }
            for (k, v) in delta {
                state.insert(k.clone(), v.clone());
            }
        }
        state
    }

    /// `(frontier, value of `key`)` from a full store tile — fold the cumulative
    /// state at the frontier and read `key` as an int. `None` if undecided or the
    /// key has no int value there.
    fn store_at(tile: &Tile, key: &Value) -> Option<(Position, i64)> {
        let (frontier, entries) = decode_store(tile)?;
        match state_as_of(&entries, &frontier).get(key) {
            Some(Value::Int(v)) => Some((frontier, v.to_i64().unwrap())),
            _ => None,
        }
    }

    /// The conflict scenario, run through a dispatched store: the store consumes the writer's
    /// map-encoded proposals into the engine and publishes the full store tile.
    #[test]
    fn live_producer_conflict() {
        let tile = DispatchedStore::new(indoc::indoc! {r#"
            out = test_sink()
            pool: Cell(Int) := 100
            for cost in [70]:
                with begin():
                    if pool >= cost:
                        pool := pool - cost
            for cost in [50]:
                with begin():
                    if pool >= cost:
                        pool := pool - cost
            out << await_final(pool)
        "#})
        .snapshot();
        assert!(validate_tile(&tile));
        assert!(tile.is_terminal());
        let (frontier, value) = store_at(&tile, &acct("pool")).expect("pool is decided");
        assert_eq!(frontier, pos(2), "the grant and deny each take a tick");
        assert!(
            [30, 50].contains(&value),
            "the stale draw retries and denies"
        );
    }

    /// The store orders changes by commit tick. Each reply is keyed by the site and source
    /// item that produced it. Record the item in a blind write alongside x to relate the two.
    #[test]
    fn a_blind_write_serializes_with_concurrent_increments() {
        let mut store = DispatchedStore::new(indoc::indoc! {r#"
            out = test_sink()
            x: Cell(Int) := 0
            item: Cell(Int) := 0
            for r in [-1, -2, -3, -4, -5]:
                with begin():
                    x := 0
                    item := r
                    out << 0
            for r in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]:
                with begin():
                    x := x + 1
                    item := r
                    out << x
        "#});
        let tile = store.snapshot();
        let changes = changelog_of(&tile, "x");
        let items = changelog_of(&tile, "item");
        let mut pending: BTreeSet<i64> = (-5..=-1).chain(1..=10).collect();
        assert_eq!(changes.len(), pending.len());
        assert_eq!(items.len(), changes.len());
        let mut expected_replies = HashMap::new();
        let mut current = 0;
        for (index, ((tick, value), (item_tick, item))) in
            changes.into_iter().zip(items).enumerate()
        {
            assert_eq!(tick, index as u64 + 1);
            assert_eq!(item_tick, tick);
            let Value::Int(item) = item else {
                panic!("expected an integer item")
            };
            let item = item.to_i64().unwrap();
            assert!(pending.remove(&item), "unexpected or repeated item {item}");
            let site = if item < 0 {
                current = 0;
                "out<<"
            } else {
                current += 1;
                "out<<#1"
            };
            assert_eq!(
                value,
                int(current),
                "store value at tick {tick} for item {item}"
            );
            let key = Value::Union {
                tag: FieldKey::Name(site.into()),
                inner: Box::new(Value::index(item.unsigned_abs() - 1)),
            };
            expected_replies.insert(key, value);
        }

        let Value::Function(replies) = store.out.value().expect("a complete reply stream") else {
            panic!("expected replies keyed by source item")
        };
        for reply in replies {
            assert_eq!(
                expected_replies.remove(&reply.input),
                Some(reply.output),
                "reply at {:?}",
                reply.input
            );
        }
        assert!(
            expected_replies.is_empty(),
            "missing replies: {expected_replies:?}"
        );
    }

    /// An increment planned before the intervening reset must retry at the reset's tick.
    #[test]
    fn an_increment_retries_after_a_blind_reset_between_increments() {
        let mut engine = CommitEngine::new(balances(&[("x", 0)]));
        let increment = |tick, previous| Proposal {
            snapshot: pos(tick),
            reads: balances(&[("x", previous)]),
            writes: balances(&[("x", previous + 1)]),
        };
        assert_eq!(
            engine.attempt(increment(0, 0)),
            CommitOutcome::Committed { ts: pos(1) }
        );
        let next = increment(1, 1);
        let reset = Proposal {
            snapshot: pos(0),
            reads: HashMap::new(),
            writes: balances(&[("x", 0)]),
        };
        assert_eq!(
            engine.attempt(reset),
            CommitOutcome::Committed { ts: pos(2) }
        );
        assert_eq!(engine.attempt(next), CommitOutcome::Stale);
        assert_eq!(
            engine.attempt(increment(2, 0)),
            CommitOutcome::Committed { ts: pos(3) }
        );
        let tile = engine.render_full_store_tile(&store_tiling(&["x"]));
        assert_eq!(
            changelog_of(&tile, "x"),
            vec![(1, int(1)), (2, int(0)), (3, int(1))]
        );
    }

    /// Sequential (non-conflicting) writers drive a dense store through the operator.
    #[test]
    fn live_producer_sequential() {
        let tile = DispatchedStore::new(indoc::indoc! {r#"
            out = test_sink()
            pool: Cell(Int) := 100
            for value in [30, 20]:
                with begin():
                    pool := value
            out << await_final(pool)
        "#})
        .snapshot();
        assert!(validate_tile(&tile));
        assert!(tile.is_terminal());
        assert_eq!(seed_of(&tile, "pool"), Some(int(100)));
        assert_eq!(
            changelog_of(&tile, "pool"),
            vec![(1, int(30)), (2, int(20))]
        );
        assert_eq!(store_at(&tile, &acct("pool")), Some((pos(2), 20)));
    }

    // --- The body↔store cycle -----------------------------------------------

    /// A test writer body that models a single-writer counter loop on one store
    /// `key`: each pull it folds the store to read `key`'s value and proposes
    /// `value + 1`, reporting the frontier it observed as its snapshot. Appends
    /// one proposal per pull, up to `n` steps. It reads the store through its
    /// `store_op` input — which, in the cycle, is a slot of the commit
    /// operator's own output.
    /// A single writer reads the store and proposes increments through the
    /// commit operator, reading its own committed output back via a cyclic
    /// `FanOut`. Each pull advances the cycle one step (the first pull
    /// bootstraps: the body sees the empty cached store and proposes nothing).
    #[test]
    fn single_writer_cycle() {
        let latest = DispatchedStore::new(indoc::indoc! {r#"
            out = test_sink()
            n: Cell(Int) := 0
            for i in [1, 2, 3]:
                with begin():
                    n := n + 1
            out << await_final(n)
        "#})
        .snapshot();
        assert_eq!(store_at(&latest, &acct("n")), Some((pos(3), 3)));
    }

    /// The single-writer counter loop, run to its end, with the reader slot that pulls its
    /// store.
    fn finished_counter() -> (DispatchedStore, Box<dyn TileProducer>, TileGuard) {
        let mut store = DispatchedStore::new(indoc::indoc! {r#"
            out = test_sink()
            n: Cell(Int) := 0
            for i in [1, 2, 3]:
                with begin():
                    n := n + 1
            out << await_final(n)
        "#});
        let reader = store.fan.slot();
        let whole = reader.tiling().universal_guard();
        let producer =
            reader.subscribe(whole.clone(), Box::new(|| {}), &mut SubscribeContext::new());
        store.run();
        (store, producer, whole)
    }

    /// An attempt whose only change to the store is a reclaim does not progress. The release
    /// reclaims a commit tick between the attempt's begin and its completion, and the attempt
    /// commits nothing, finds nothing stale and moves no release.
    #[test]
    fn a_reclaim_alone_is_not_progress() {
        let (store, producer, whole) = finished_counter();
        let cell = store.fan.store().expect("the store is subscribed");
        let ticks = |tile: &Tile| changelog_of(tile, "n");
        let begun = store.fan.cached_tile().expect("a cyclic fan-out");
        producer.get(whole);
        producer.release(TileGuard::Function(FunctionGuard::Domain(
            Predicate::at_or_below(Value::UInt(2)),
        )));
        cell.write()
            .as_transaction_store()
            .unwrap()
            .validate_ready(&proposal_input_tiling(1).universal_guard());
        let completed = store.fan.cached_tile().expect("a cyclic fan-out");
        assert_ne!(
            ticks(&completed),
            ticks(&begun),
            "the release reclaims a tick during the attempt"
        );
        assert_eq!(store_frontier(&completed), store_frontier(&begun));
    }

    #[test]
    fn decision_positions_start_with_the_snapshot_and_include_rejections() {
        let (store, _reader, _) = finished_counter();
        use crate::interpreter::dispatcher::{Dispatcher, PipelineId};
        use crate::interpreter::tile_operators::test_helpers::RegionLog;
        let observe = |fan: &FanOut| {
            let (consumer, log) = RegionLog::new();
            let slot = fan.slot().subscribe(
                fan.tiling().universal_guard(),
                Box::new(consumer),
                &mut SubscribeContext::new(),
            );
            (slot, log)
        };
        let (_clock, ticks) = observe(&store.fan);
        let (_driver, wakes) = observe(&store.fan.view(StoreView::Decisions(0)));
        let (_final, finals) = observe(&store.fan.view(StoreView::Final(acct("n"))));
        let cell = store.fan.store().unwrap();
        let producer = cell.write();
        let producer = producer.as_transaction_store().unwrap();
        let dispatcher = Dispatcher::new(vec![vec![], vec![0]], usize::MAX).with_source(producer);
        let mut state = producer.state.lock().unwrap();
        state.writer_terminal[0] = false;
        state.published_terminal[0] = false;
        let mut tile = state.breaker.offer();
        let Tile::Store {
            closures, attempts, ..
        } = &mut tile
        else {
            panic!("a transaction store reports proposal outcomes")
        };
        *closures = crate::interpreter::StoreClosures::Uniform(crate::interpreter::StoreClosure {
            terminal: false,
            closed_keys: vec![],
        });
        *attempts = vec![None];
        let decisions = StoreView::Decisions(0);
        drop(state);
        for position in 0..=2 {
            let mut state = producer.state.lock().unwrap();
            if position > 0 {
                set_test_outcome(&mut tile, position - 1, 0, false);
            }
            state.breaker.snapshot = Some(tile.clone());
            assert_eq!(
                decisions.complete(producer, &state),
                TileGuard::Function(FunctionGuard::Domain(Predicate::at_or_below(Value::UInt(
                    position
                )))),
                "each rejected attempt advances the decision prefix once"
            );
            drop(state);
            let mut pushes = dispatcher.pushes(PipelineId(0));
            producer.push_output(&mut pushes);
            dispatcher.land(pushes);
            assert_eq!(
                wakes.read().unwrap().len(),
                position as usize + 1,
                "each decision wakes the driver"
            );
            assert_eq!(
                ticks.read().unwrap().len(),
                1,
                "rejection publishes no new tick"
            );
            assert!(
                finals.read().unwrap().is_empty(),
                "rejection leaves the key open"
            );
        }
    }

    #[test]
    fn closing_a_key_without_a_write_completes_only_its_observers() {
        let (store, _reader, _) = finished_counter();
        let cell = store.fan.store().unwrap();
        let producer = cell.write();
        let producer = producer.as_transaction_store().unwrap();
        let mut state = producer.state.lock().unwrap();
        let mut tile = state.breaker.offer();
        let before = store_frontier(&tile);
        let key = acct("n");
        let scalar = StoreView::Final(key.clone());
        let Tile::Store { closures, .. } = &mut tile else {
            panic!("a store tile")
        };
        *closures = crate::interpreter::StoreClosures::Uniform(crate::interpreter::StoreClosure {
            terminal: false,
            closed_keys: vec![],
        });
        state.breaker.snapshot = Some(tile.clone());
        assert!(scalar.complete(producer, &state).is_empty());
        let Tile::Store { closures, .. } = &mut tile else {
            unreachable!()
        };
        *closures = crate::interpreter::StoreClosures::Uniform(crate::interpreter::StoreClosure {
            terminal: false,
            closed_keys: vec![key],
        });
        state.breaker.snapshot = Some(tile);
        assert!(scalar.complete(producer, &state).is_universal());
        assert!(
            StoreView::Final(acct("other"))
                .complete(producer, &state)
                .is_empty()
        );
        assert!(!producer.complete_in_state(&state).is_universal());
        assert_eq!(
            store_frontier(&state.breaker.offer()),
            before,
            "key closure consumes no tick"
        );
    }

    #[test]
    fn dropping_a_reader_before_replanning_preserves_the_other_ports() {
        use crate::interpreter::dispatcher::{Dispatcher, Entry, Landing, Next, PipelineId};
        let fan = FanOut::new_cyclic(Arc::new(CommitOperator::new(
            HashMap::new(),
            HashMap::new(),
            vec![],
            vec![],
        )));
        let tiling = fan.tiling().clone();
        let dispatcher = Dispatcher::new(vec![vec![], vec![0], vec![0]], 1);
        let subscribe = |signal, id| {
            fan.view(signal).slot().subscribe(
                tiling.universal_guard(),
                Box::new(Entry::new(PipelineId(id), tiling.clone())),
                &mut SubscribeContext::new(),
            )
        };
        let reader = subscribe(StoreView::Final(acct("n")), 1);
        let _driver = subscribe(StoreView::Decisions(0), 2);
        let cell = fan.store().unwrap();
        let earlier = cell.write().as_transaction_store().unwrap().outputs();
        drop(reader);
        fan.reopen();
        let _added = subscribe(StoreView::Final(acct("other")), 1);
        fan.settle_handover();
        let later = cell.write().as_transaction_store().unwrap().outputs();
        assert_eq!((earlier.len(), later.len()), (3, 4));
        for plan in [earlier, later] {
            for port in &plan[..3] {
                crate::interpreter::notifications::notify_shared(
                    &port.downstream,
                    &Projection::Everything,
                    &mut Landing::push(&dispatcher, PipelineId(0)),
                );
            }
            let Next::Morsel(m) = dispatcher.try_claim(None) else {
                panic!("the decision reaches its driver")
            };
            assert_eq!(m.pipeline, PipelineId(2));
            dispatcher.acknowledge(m);
            assert!(
                matches!(dispatcher.try_claim(None), Next::Wait(_)),
                "an abandoned slot cannot notify a reader"
            );
        }
    }

    #[test]
    fn readers_of_one_store_view_share_a_port_and_release_independently() {
        let fan = FanOut::new_cyclic(Arc::new(CommitOperator::new(
            HashMap::new(),
            HashMap::new(),
            vec![],
            vec![],
        )));
        let whole = fan.tiling().universal_guard();
        let subscribe = || {
            fan.view(StoreView::Final(acct("n"))).slot().subscribe(
                whole.clone(),
                Box::new(|| {}),
                &mut SubscribeContext::new(),
            )
        };
        let first = subscribe();
        let second = subscribe();
        let cell = fan.store().unwrap();
        assert_eq!(
            cell.write().as_transaction_store().unwrap().outputs().len(),
            2,
            "the clock and one shared final-value view have two ports"
        );
        first.release(whole.clone());
        assert!(
            !fan.released_in_full(),
            "the second slot still holds the store"
        );
        second.release(whole.clone());
        assert!(fan.released_in_full(), "both slots released the same store");
    }

    #[test]
    fn an_outcome_notification_reaches_only_its_writer_subscription() {
        use crate::interpreter::dispatcher::{Dispatcher, Entry, Landing, Next, PipelineId};
        let fan = FanOut::new_cyclic(Arc::new(CommitOperator::new(
            HashMap::new(),
            HashMap::new(),
            vec![],
            vec![],
        )));
        let tiling = fan.tiling().clone();
        let dispatcher = Dispatcher::new(vec![vec![], vec![0], vec![0], vec![0]], 1);
        let _slots = [
            StoreView::Decisions(0),
            StoreView::Decisions(1),
            StoreView::Final(Value::UInt(0)),
        ]
        .into_iter()
        .enumerate()
        .map(|(i, signal)| {
            fan.view(signal).slot().subscribe(
                tiling.universal_guard(),
                Box::new(Entry::new(PipelineId(i + 1), tiling.clone())),
                &mut SubscribeContext::new(),
            )
        })
        .collect::<Vec<_>>();
        let outputs = fan
            .store()
            .unwrap()
            .write()
            .as_transaction_store()
            .unwrap()
            .outputs();
        crate::interpreter::notifications::notify_shared(
            &outputs[2].downstream,
            &Projection::Everything,
            &mut Landing::push(&dispatcher, PipelineId(0)),
        );

        let Next::Morsel(morsel) = dispatcher.try_claim(None) else {
            panic!("the outcome queues a read");
        };
        assert_eq!(morsel.pipeline, PipelineId(2));
        dispatcher.acknowledge(morsel);
        assert!(matches!(dispatcher.try_claim(None), Next::Wait(_)));
    }

    #[test]
    fn duplicate_wake_while_the_first_terminal_checkpoint_is_pending() {
        use crate::interpreter::durability::{bind_transactions, committer::CheckpointCommitter};
        let (store, _reader, _) = finished_counter();
        let cell = store.fan.store().unwrap();
        let writer = Arc::new(CheckpointCommitter::in_memory());
        writer.open(1127).unwrap();
        writer.commit_at_steps();
        bind_transactions(writer.clone(), &[(cell.clone(), vec![])]);
        let reader = cell.read();
        let tx = reader.as_transaction_store().unwrap();
        // Keep a finished engine but hold back its first publication.
        tx.state.lock().unwrap().breaker.snapshot = None;
        tx.checkpoint_input().unwrap().subscribe(Box::new(|result| {
            result.unwrap();
        }));
        let group = tx.checkpoint.get().unwrap();
        let wake = proposal_input_tiling(1).empty_guard();
        group.consume(tx, &wake);
        group.consume(tx, &wake);
        {
            let state = tx.state.lock().unwrap();
            assert_eq!(
                state.unpublished.len(),
                1,
                "the terminal prefix is submitted once"
            );
            assert!(
                !state.dirty,
                "a duplicate wake cannot create work after the terminal prefix"
            );
        }
        writer.flush();
        group.consume(
            tx,
            &TileGuard::Function(FunctionGuard::Domain(Predicate::point(Value::index(1)))),
        );
        assert!(
            tx.state.lock().unwrap().breaker.terminal(),
            "coverage publishes the last outstanding prefix"
        );
    }

    #[test]
    fn only_a_published_seed_wakes_its_writer() {
        let (store, _reader, _) = finished_counter();
        let cell = store.fan.store().unwrap();
        let producer = cell.write();
        let producer = producer.as_transaction_store().unwrap();
        let mut state = producer.state.lock().unwrap();
        let key = producer.writer_reads[0][0].clone();
        let decisions = StoreView::Decisions(0);
        *state.engine.write().unwrap() = CommitEngine::new(HashMap::new());
        state.writer_terminal.fill(false);
        state.published_terminal.fill(false);
        state.attempts.fill(None);
        state.breaker.snapshot = Some(producer.render_store(&mut state));
        state
            .engine
            .write()
            .unwrap()
            .base
            .insert(key, CellValue::Whole(Value::int(10)));
        assert!(
            decisions.complete(producer, &state).is_empty(),
            "an installed seed must wait for checkpoint coverage"
        );
        state.breaker.snapshot = Some(producer.render_store(&mut state));
        assert!(
            !decisions.complete(producer, &state).is_empty(),
            "a covered seed publishes availability without a tick"
        );
    }

    #[test]
    fn a_rejected_proposal_is_released_without_advancing_the_commit_clock() {
        use crate::interpreter::tile_operators::test_helpers::ProjectionSpy;

        let (store, _reader, _) = finished_counter();
        let cell = store.fan.store().unwrap();
        let producer = cell.write();
        let producer = producer.as_transaction_store().unwrap();
        let uint = Extent::UInt;
        let keys = Extent::Union(TagMap::from_arms(vec![(
            FieldKey::Name(Label::new("n")),
            Extent::Base(BaseType::Unit),
        )]));
        let tiling = proposal_stream_tiling(&keys, &value_extent(), &uint);
        let step = 3;
        let item = pos(4);
        let proposal = Tile::data_function(
            AttemptKey::columns(
                [&AttemptKey {
                    step,
                    item: item.clone(),
                    tick: 0,
                }]
                .into_iter(),
                &uint,
            ),
            Box::new(Tile::record(HashMap::from([(
                F_WRITES.runtime_key(),
                StoreRow::tile(vec![StoreRow::Writes(HashMap::from([(
                    acct("n"),
                    Change::Replace(int(1)),
                )]))]),
            )]))),
            Predicate::True,
            BitSet::new(),
        );
        let (writer, _, released) = ProjectionSpy::new(proposal, tiling);
        let before = {
            let mut state = producer.state.lock().unwrap();
            state.writer_producers[0] = Box::new(writer);
            state.engine.read().unwrap().watermark()
        };
        let proposals = proposal_input_tiling(1).universal_guard();
        producer.validate_ready(&proposals);
        producer.validate_ready(&proposals);
        let tile = producer.state.lock().unwrap().breaker.offer();
        assert_eq!(store_frontier(&tile), Some(before));
        let Tile::Store { attempts, .. } = tile else {
            panic!("a transaction store publishes attempt outcomes");
        };
        assert_eq!(
            attempts,
            vec![Some(crate::interpreter::StoreAttempt {
                step,
                item,
                snapshot: pos(0),
                committed: false,
            })]
        );
        assert_eq!(
            *released.read().unwrap(),
            vec![TileGuard::Function(FunctionGuard::Domain(attempt_prefix(
                step
            ),))]
        );
    }

    #[test]
    fn attempt_columns_preserve_composite_items_when_the_body_reorders_rows() {
        let uint = Extent::UInt;
        let items = Extent::record(HashMap::from([
            (tuple_field(0), uint.clone()),
            (tuple_field(1), uint),
        ]));
        let item = Position::new(Value::Record(HashMap::from([
            (tuple_field(0), Value::UInt(900)),
            (tuple_field(1), Value::UInt(3)),
        ])));
        let keys = [
            AttemptKey {
                step: 7,
                item: item.clone(),
                tick: 23,
            },
            AttemptKey {
                step: 4,
                item: item.clone(),
                tick: 11,
            },
        ];
        let domain = AttemptKey::columns(keys.iter(), &items);
        let expected = Tile::from_values(
            keys.iter().map(AttemptKey::value).collect(),
            &attempt_domain(&items),
        );
        assert_eq!(
            domain, expected,
            "typed columns preserve the body's tuple domain"
        );
        let body = Tile::data_function(
            domain,
            Box::new(Tile::from_uints(vec![1, 2])),
            Predicate::True,
            BitSet::new(),
        );
        let (latest, older) = newest_attempt(&body).unwrap();
        assert_eq!(latest.step, 7);
        assert_eq!(latest.item, item);
        assert_eq!(latest.tick, 23);
        assert_eq!(older, Some(4), "only the older live step is superseded");
    }

    #[test]
    fn attempt_release_follows_steps_across_sparse_items_and_retries() {
        let first = attempt_key(0, &pos(900), &pos(7));
        let retry = attempt_key(1, &pos(900), &pos(12));
        let next = attempt_key(2, &pos(3), &pos(13));
        assert!(
            first < retry && retry < next,
            "attempt order follows the step"
        );
        let release = TileGuard::Function(FunctionGuard::Domain(attempt_prefix(1)));
        for key in [&first, &retry] {
            assert!(release.covers_path(std::slice::from_ref(key.value())));
        }
        assert!(!release.covers_path(std::slice::from_ref(next.value())));
    }

    /// A resumed drive skips the source prefix whose decisions committed before the reload
    /// boundary.
    #[test]
    fn a_resumed_drive_starts_after_its_committed_prefix() {
        let tiling = store_tiling(&["pool"]);
        let store = CommitEngine::new(balances(&[("pool", 100)])).render_full_store_tile(&tiling);
        let drive = Arc::new(TransactDriver::new(
            Arc::new(ItemSource {
                tiling,
                tile: store,
            }),
            0,
            Arc::new(ItemSource::new(&[1, 2])),
            vec![acct("pool")],
            &[],
            vec![value_extent()],
            value_extent(),
            Some(Predicate::at_or_below(Value::UInt(0))),
        ));
        let mut cx = SubscribeContext::new();
        let guard = drive.tiling().universal_guard();
        let mut producer = drive
            .clone()
            .subscribe(guard.clone(), Box::new(|| {}), &mut cx);
        producer.visit_chain_inputs(&mut |_, input| {
            let breaker = input
                .as_breaking()
                .expect("the canonical transaction driver");
            let whole = breaker.input_tiling(InputId::ONLY).universal_guard();
            breaker.consume_in_pipeline(InputId::ONLY, whole);
        });
        let rows = producer.read_in_pipeline(guard);
        assert_eq!(
            newest_body_position(&rows),
            Some(attempt_key(0, &pos(1), &pos(0)))
        );
    }

    /// Six writers each draw 1 from a pool of 100, each reading and writing the one key `pool`.
    /// Every draw commits exactly once: the pool ends at 94. With one worker at least one draw goes
    /// stale and is retried, so the drive windows' bound, which every advance asserts in a debug
    /// build (`TransactDriverProducer::debug_assert_window_invariants`), holds under contention. A
    /// lone driver's window under repeated retries is
    /// `a_repeatedly_retried_item_keeps_the_drive_window_flat`.
    ///
    /// A draw of `r` reads the item and the snapshot of `pool` from the driver's row, and a draw
    /// of `1` reads only the snapshot. Under either body the commit-ack reaches the drive only as
    /// the body chain forwards the writer's release to the driver's slot; a body that dropped it
    /// would leave the item in flight and the run would not finish.
    #[rstest]
    fn contending_writers_each_commit_their_draw_once(
        #[values(1, 4)] workers: usize,
        #[values("r", "1")] draw: &str,
    ) {
        use crate::ccl::{
            context::{GlobalContext, compile_program},
            load::LoadedProgram,
        };
        let writer = indoc::formatdoc! {"
            for r in [1]:
                with begin():
                    pool := pool - {draw}
        "};
        let source = indoc::formatdoc! {"
            out = test_sink()
            pool: Cell(Int) := 100
            {writers}out << await_final(pool)
        ", writers = writer.repeat(6)};
        let source = source.as_str();
        let mut ctx = GlobalContext::default();
        let sink = ctx.register_test_sink("out");
        let mut program = compile_program(&mut ctx, &LoadedProgram::test(source)).unwrap();
        use crate::interpreter::operator_graph::GraphNode;
        let mut writers = 0;
        for node in program.operator_graph.nodes() {
            if let GraphNode::Operator {
                kind: "TransactWriter",
                inputs,
                ..
            } = node
            {
                writers += 1;
                assert_eq!(inputs.len(), 1, "a whole-value writer reads only its body");
            }
        }
        assert_eq!(writers, 6, "each transaction site has a writer");
        crate::interpreter::dispatcher::run_program_with_workers(&mut program, 1, workers)
            .expect("contending writers dispatch");
        let Ok(Value::Function(bindings)) = sink.value() else {
            panic!("a completed pool: {:?}", sink.value())
        };
        let [binding] = &bindings[..] else {
            panic!("the sink holds one value: {bindings:?}")
        };
        assert_eq!(binding.output, Value::int(94), "{source}");
    }

    /// Have `driver` read its inputs and advance, and answer what it emits.
    fn advance_drive(driver: &mut Box<dyn TileProducer>) -> Tile {
        advance_drive_in_place(&**driver)
    }

    fn set_test_outcome(tile: &mut Tile, step: u64, snapshot: u64, committed: bool) {
        let Tile::Store { attempts, .. } = tile else {
            panic!("an attempt outcome belongs to a store");
        };
        *attempts = vec![Some(crate::interpreter::StoreAttempt {
            step,
            item: pos(0),
            snapshot: pos(snapshot),
            committed,
        })];
    }

    /// [`advance_drive`] of a drive reached through the producers above it.
    fn advance_drive_in_place(driver: &dyn TileProducer) -> Tile {
        driver.visit_chain_inputs(&mut |_, producer| {
            let breaker = producer
                .as_breaking()
                .expect("the canonical transaction driver");
            let whole = breaker.input_tiling(InputId::ONLY).universal_guard();
            breaker.consume_in_pipeline(InputId::ONLY, whole);
        });
        crate::interpreter::dispatcher::read_for_test(driver, driver.tiling().universal_guard())
    }

    #[test]
    fn validation_accepts_an_unordered_map_of_records_captured_by_the_driver() {
        use crate::interpreter::tile_operators::test_helpers::NotifyingOp;
        let key = acct("xs");
        let value = Tile::data_function(
            Tile::from_uints(vec![2, 1]),
            Box::new(Tile::record(HashMap::from([(
                Label::new("x").runtime_key(),
                Tile::from_ints(vec![20, 10]),
            )]))),
            Predicate::True,
            BitSet::new(),
        );
        let extent = Tiling::data_function(
            Extent::UInt,
            Tiling::Record(HashMap::from([(
                Label::new("x").runtime_key(),
                Tiling::cells(value_extent()),
            )])),
        )
        .extent();
        // A map's equality ignores the order of its bindings, so the order is compared as a
        // sequence of bindings.
        let in_order = |map: &Value| -> Vec<(Value, Value)> {
            let Value::Function(bindings) = map else {
                panic!("expected a map, found {map:?}")
            };
            bindings
                .iter()
                .map(|binding| (binding.input.clone(), binding.output.clone()))
                .collect()
        };
        // `materialize_collections` puts a map's bindings in key order, so the seed is put out of
        // it here.
        let Value::Function(mut bindings) = seed_value(&value).unwrap() else {
            panic!("the seed is a map")
        };
        bindings.reverse();
        let seed = Value::Function(bindings);
        assert_ne!(
            in_order(&seed.clone().in_key_order()),
            in_order(&seed),
            "the seed arrives out of key order"
        );
        let mut engine = CommitEngine::new(HashMap::from([(key.clone(), seed.clone())]));
        let tiling = full_store_tiling(
            commit_clock_domain(),
            HashMap::from([("xs".into(), Tiling::cells(extent.clone()))]),
        );
        let subscribe = || {
            let (store, _) =
                NotifyingOp::new(engine.render_full_store_tile(&tiling), tiling.clone());
            let driver = Arc::new(TransactDriver::new(
                Arc::new(store),
                0,
                Arc::new(ItemSource::new(&[1])),
                vec![key.clone()],
                &[],
                vec![extent.clone()],
                value_extent(),
                None,
            ));
            driver.clone().subscribe(
                driver.tiling().universal_guard(),
                Box::new(|| {}),
                &mut SubscribeContext::new(),
            )
        };
        let mut reader = subscribe();
        let attempt = advance_drive(&mut reader);
        let captured = |tile: &Tile| {
            let key = attempt_key(0, &pos(0), &pos(0));
            let (row, fields) = driver_row(tile, &key);
            (
                materialized_row(fields[&tuple_field(0)].select_rows(&[row])),
                Value::UInt(
                    newest_attempt(tile)
                        .expect("the driver retains its attempt")
                        .0
                        .tick,
                ),
            )
        };
        assert_eq!(captured(&attempt), (seed.in_key_order(), Value::UInt(0)));
        let mut detached = None;
        reader.visit_chain_inputs(&mut |_, p| {
            let b = p.as_breaking().unwrap();
            let mut reserve = b
                .reserve_checkpoint(checkpoint::Reservation::Independent)
                .unwrap();
            detached = Some(reserve());
        });
        let (bytes, guards) = detached.unwrap()().whole();
        let restored = subscribe();
        restored.visit_chain_inputs(&mut |_, p| {
            let b = p.as_breaking().unwrap();
            b.restore(
                &bytes,
                &checkpoint::decode::<Vec<TileGuard>>("guards", &guards),
            );
            b.recovered();
        });
        let recovered = crate::interpreter::dispatcher::read_for_test(
            &*restored,
            restored.tiling().universal_guard(),
        );
        assert_eq!(
            captured(&recovered),
            captured(&attempt),
            "recovery preserves the body value and original snapshot together"
        );
        assert!(matches!(
            engine.attempt_static(
                &[key],
                Effect {
                    snapshot: pos(0),
                    writes: HashMap::new()
                },
                None
            ),
            CommitOutcome::Committed { .. }
        ));
    }

    #[test]
    #[should_panic(expected = "every static transaction read has a seed provider")]
    fn a_read_without_a_seed_provider_is_rejected_at_subscribe() {
        let store = Arc::new(CommitOperator::new(
            HashMap::new(),
            store_values(&["pool"]),
            vec![vec![acct("pool")]],
            vec![vec![]],
        ));
        let writer = Arc::new(ItemSource::new(&[]));
        store.writer_input_setter(0)(writer.clone());
        let guard = store.tiling().universal_guard();
        let _reader = store.subscribe(guard, Box::new(|| {}), &mut SubscribeContext::new());
    }

    #[test]
    fn a_late_write_target_wakes_its_driver_without_a_tick() {
        use crate::interpreter::dispatcher::{Dispatcher, Next, PipelineId};
        use crate::interpreter::tile_operators::test_helpers::NotifyingOp;

        let target = acct("target");
        let (ready, _) = counting_seed(10);
        let tiling = Tiling::cells(value_extent());
        let (pending, _, seed, _) = NotifyingOp::scripted(tiling.empty_tile(), tiling);
        let store = Arc::new(CommitOperator::with_seed_ops(
            vec![
                (acct("ready"), Arc::new(ready)),
                (target.clone(), Arc::new(pending)),
            ],
            store_values(&["ready", "target"]),
            vec![vec![acct("ready")]],
            vec![vec![target.clone()]],
        ));
        let writer = Arc::new(ItemSource::new(&[]));
        store.writer_input_setter(0)(writer.clone());
        let fan = Arc::new(FanOut::new_cyclic(store));
        let driver = Arc::new(TransactDriver::new(
            fan.view(StoreView::Decisions(0)).current_recurrence_slot(),
            0,
            Arc::new(ItemSource::new(&[1])),
            vec![acct("ready")],
            std::slice::from_ref(&target),
            vec![value_extent()],
            value_extent(),
            None,
        ));
        let mut cx = SubscribeContext::new();
        let mut reader =
            driver
                .clone()
                .subscribe(driver.tiling().universal_guard(), Box::new(|| {}), &mut cx);
        // advance_drive places the driver at pipeline zero. It reads the store at one.
        let dispatcher = Dispatcher::new(vec![vec![1], vec![]], 1).with_source_at(
            PipelineId(1),
            fan.store().unwrap().write().as_transaction_store().unwrap(),
        );
        let publish = || {
            let cell = fan.store().unwrap();
            let producer = cell.write();
            let producer = producer.as_transaction_store().unwrap();
            let mut pushes = dispatcher.pushes(PipelineId(1));
            producer.push_output(&mut pushes);
            dispatcher.land(pushes);
            let state = producer.state.lock().unwrap();
            assert_eq!(store_frontier(&state.breaker.offer()), Some(pos(0)));
            StoreView::Decisions(0).complete(producer, &state)
        };
        let seed_delivery = || {
            consume_input(
                &fan,
                0,
                TileGuard::Function(FunctionGuard::Domain(Predicate::False)),
            )
        };
        seed_delivery();
        assert!(
            publish().is_empty(),
            "the driver waits for the missing target"
        );
        assert!(matches!(dispatcher.try_claim(None), Next::Wait(_)));
        assert!(
            advance_drive(&mut reader).is_empty(),
            "a source wake cannot bypass the target seed"
        );
        *seed.write().unwrap() = Tile::single(int(20));
        seed_delivery();
        let zero = Predicate::at_or_below(Value::UInt(0));
        assert_eq!(
            publish().whole_keys(),
            zero,
            "the driver gains position zero"
        );
        let Next::Morsel(wake) = dispatcher.try_claim(None) else {
            panic!("the late seed wakes the driver");
        };
        assert_eq!(wake.pipeline, PipelineId(0));
        dispatcher.acknowledge(wake);
        assert!(
            !advance_drive(&mut reader).is_empty(),
            "the buffered item can start"
        );
    }

    #[rstest]
    fn transaction_source_closure_keeps_an_earlier_item_waiting_for_its_seed(
        #[values(false, true)] bounded: bool,
    ) {
        use crate::interpreter::tile_operators::test_helpers::{NotifyingOp, notify_input};
        let tiling = store_tiling(&["pool"]);
        let empty = CommitEngine::unopened();
        let (store, _, seed, _) =
            NotifyingOp::scripted(empty.render_full_store_tile(&tiling), tiling.clone());
        let extent = if bounded {
            Extent::uint_range(3)
        } else {
            Extent::UInt
        };
        let source_tiling = Tiling::data_function(extent.clone(), Tiling::cells(value_extent()));
        let tile = Tile::data_function(
            Tile::from_values(vec![extent.position(0), extent.position(2)], &extent),
            Box::new(Tile::from_ints(vec![10, 30])),
            // The held scalar alone settles position zero.
            Predicate::True.minus(&Predicate::point(extent.position(0))),
            BitSet::new(),
        );
        let (source, news, _, reads) = NotifyingOp::scripted(tile, source_tiling);
        let driver = Arc::new(TransactDriver::new(
            Arc::new(store),
            0,
            Arc::new(source),
            vec![acct("pool")],
            &[],
            vec![value_extent()],
            value_extent(),
            None,
        ));
        let mut reader = driver.clone().subscribe(
            driver.tiling().universal_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );
        let first = Predicate::point(extent.position(0));
        for _ in 0..2 {
            notify_input(&news, &Projection::admitting(first.clone()));
            assert!(advance_drive(&mut reader).is_empty());
        }
        let closing = if bounded {
            Predicate::at_or_below(extent.position(2))
        } else {
            Predicate::True
        };
        notify_input(&news, &Projection::admitting(closing.clone()));
        let pending = advance_drive(&mut reader);
        let finished = finished_items(&pending.level_statement());
        assert!(
            !finished.contains(&extent.position(0)),
            "the earlier item still needs an attempt"
        );
        assert!(
            finished.contains(&extent.position(1)),
            "the closing pull settles the gap"
        );
        assert!(
            !finished.contains(&extent.position(2)),
            "the later item still needs an attempt"
        );
        notify_input(&news, &Projection::Everything);
        let repeated = advance_drive(&mut reader);
        assert!(
            finished_items(&repeated.level_statement()).contains(&extent.position(1)),
            "a repeated notification preserves a finished gap"
        );
        *seed.write().unwrap() =
            CommitEngine::new(balances(&[("pool", 100)])).render_full_store_tile(&tiling);
        let attempt = advance_drive(&mut reader);
        let (row, fields) = driver_row(
            &attempt,
            &attempt_key(0, &Position::new(extent.position(0)), &pos(0)),
        );
        assert_eq!(fields[&tuple_field(1)].index_at(row), Value::int(10));
        let reads = reads.read().unwrap();
        assert_eq!(reads.len(), 2, "repeat and seed wakes reuse decoded items");
        assert_eq!(reads[0].whole_keys(), first);
        assert_eq!(reads[1].whole_keys(), closing.minus(&first));
    }

    #[test]
    fn a_pending_read_cannot_substitute_the_item_for_a_missing_seed() {
        use crate::interpreter::tile_operators::test_helpers::NotifyingOp;
        let tiling = store_tiling(&["pool", "absent"]);
        let engine = CommitEngine::new(balances(&[("pool", 100)]));
        let (store, _) = NotifyingOp::new(engine.render_full_store_tile(&tiling), tiling);
        let keys = vec![acct("pool"), acct("absent")];
        let driver = Arc::new(TransactDriver::new(
            Arc::new(store),
            0,
            Arc::new(ItemSource::new(&[100])),
            keys.clone(),
            &[],
            vec![value_extent(), value_extent()],
            value_extent(),
            None,
        ));
        let mut reader = driver.clone().subscribe(
            driver.tiling().universal_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );
        let tile = advance_drive(&mut reader);
        assert!(tile.is_empty(), "a pending read cannot issue an attempt");
        let done = finished_items(&tile.level_statement());
        assert!(
            done.contains(&Value::UInt(1)),
            "a terminal source settles absent positions while a seed is pending"
        );
        assert!(
            !done.contains(&Value::UInt(0)),
            "an item waiting for its seed can still issue an attempt"
        );
    }

    #[rstest::rstest]
    fn a_pending_attempt_recovers_its_item_and_completion(
        #[values(false, true)] released: bool,
        #[values(false, true)] terminal: bool,
    ) {
        use crate::interpreter::tile_operators::test_helpers::NotifyingOp;
        let tiling = store_tiling(&["pool"]);
        let mut engine = CommitEngine::new(balances(&[("pool", 100)]));
        let commit = |engine: &mut CommitEngine, tick, balance| {
            assert!(matches!(
                engine.attempt(Proposal {
                    snapshot: pos(tick),
                    reads: balances(&[("pool", balance)]),
                    writes: balances(&[("pool", balance - 1)]),
                }),
                CommitOutcome::Committed { .. }
            ));
        };
        commit(&mut engine, 0, 100);
        let make = |source: ItemSource| {
            let (store, _, snapshot, _) =
                NotifyingOp::scripted(engine.render_full_store_tile(&tiling), tiling.clone());
            let driver = Arc::new(TransactDriver::new(
                Arc::new(store),
                0,
                Arc::new(source),
                vec![acct("pool")],
                &[],
                vec![value_extent()],
                value_extent(),
                None,
            ));
            let reader = driver.clone().subscribe(
                driver.tiling().universal_guard(),
                Box::new(|| {}),
                &mut SubscribeContext::new(),
            );
            (reader, snapshot)
        };
        let mut source = ItemSource::new(&[42]);
        if !terminal {
            source.tile = Tile::data_function(
                Tile::from_uints(vec![0]),
                Box::new(Tile::from_values(vec![int(42)], &value_extent())),
                Predicate::at_or_below(Value::UInt(1)),
                BitSet::new(),
            );
        }
        let (mut reader, _) = make(source);
        let before = advance_drive(&mut reader).level_statement();
        if released {
            reader.release(TileGuard::Function(FunctionGuard::Domain(attempt_prefix(
                0,
            ))));
        }
        let cut = capture_drive(&**reader.shared_breaker().unwrap());
        let guards: Vec<TileGuard> = checkpoint::decode("input guards", &cut.guards);
        let saved: TransactDriverCheckpoint = checkpoint::decode("driver", &cut.state);
        assert_eq!(
            matches!(saved.pending, PendingAttempt::Retained),
            !released,
            "only a live attempt supplies its pending item from the window"
        );
        assert_eq!(
            matches!(saved.progress, AttemptProgress::Released),
            !terminal,
            "the live gap matches the release while terminal absences extend beyond it"
        );
        let mut offline = ItemSource::new(&[]);
        offline.tile = offline.tiling.empty_tile();
        let (mut fresh, snapshot) = make(offline);
        let drive = fresh.shared_breaker().unwrap().clone();
        drive.restore(&cut.state, &guards);
        drive.recovered();
        assert_eq!(
            advance_drive(&mut fresh).level_statement(),
            before,
            "an offline source preserves the attempt prefix and all completed gaps"
        );
        let again: TransactDriverCheckpoint =
            checkpoint::decode("driver", &capture_drive(&*drive).state);
        let item = match again.pending {
            PendingAttempt::Retained => &again.rows.last().unwrap().item,
            PendingAttempt::Released { ref value, .. } => value.as_ref(),
            PendingAttempt::None => panic!("a pending attempt survives until its outcome"),
        };
        assert_eq!(
            item,
            &Tile::from_values(vec![int(42)], &value_extent()),
            "an offline retry keeps the original item"
        );
        commit(&mut engine, 1, 99);
        let mut rejected = engine.render_full_store_tile(&tiling);
        set_test_outcome(&mut rejected, 0, 1, false);
        *snapshot.write().unwrap() = rejected;
        assert_eq!(
            newest_body_position(&advance_drive(&mut fresh)),
            Some(attempt_key(1, &pos(0), &pos(2))),
            "a rejection at the saved tick retries the offline item at the new frontier"
        );
    }

    /// The driver retries an item at each new frontier after a rejection. Releasing superseded
    /// rows keeps the window within [`MAX_LIVE_ATTEMPTS`]. The final validation releases the
    /// newest row and the committed outcome finishes the item and the drive.
    #[test]
    fn a_repeatedly_retried_item_keeps_the_drive_window_flat() {
        use crate::interpreter::tile_operators::test_helpers::{NotifyingOp, SnapshotHook};
        let tiling = store_tiling(&["pool"]);
        let mut engine = CommitEngine::new(balances(&[("pool", 100)]));
        let (mut store, _, snapshot, _) =
            NotifyingOp::scripted(engine.render_full_store_tile(&tiling), tiling.clone());
        let during_read = SnapshotHook::default();
        store.after_snapshot = Some(during_read.clone());
        let driver = Arc::new(TransactDriver::new(
            Arc::new(store),
            0,
            Arc::new(ItemSource::new(&[-1])),
            vec![acct("pool")],
            &[],
            vec![value_extent()],
            value_extent(),
            None,
        ));
        let mut driver = driver.clone().subscribe(
            driver.tiling().universal_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );
        for retry in 0..=8u64 {
            if retry > 0 {
                let mut early = engine.render_full_store_tile(&tiling);
                set_test_outcome(&mut early, retry - 1, retry - 1, false);
                *snapshot.write().unwrap() = early;
                assert_eq!(
                    newest_body_position(&advance_drive(&mut driver)),
                    Some(attempt_key(retry - 1, &pos(0), &pos(retry - 1))),
                    "rejection requires a newer visible snapshot before retry"
                );
                let mut wrong = engine.render_full_store_tile(&tiling);
                set_test_outcome(&mut wrong, retry, retry - 1, true);
                *snapshot.write().unwrap() = wrong;
                assert_eq!(
                    newest_body_position(&advance_drive(&mut driver)),
                    Some(attempt_key(retry - 1, &pos(0), &pos(retry - 1))),
                    "only the pending proposal step can acknowledge this item"
                );
                assert!(matches!(
                    engine.attempt(Proposal {
                        snapshot: pos(retry - 1),
                        reads: balances(&[("pool", 101 - retry as i64)]),
                        writes: balances(&[("pool", 100 - retry as i64)]),
                    }),
                    CommitOutcome::Committed { .. }
                ));
                let mut published = engine.render_full_store_tile(&tiling);
                if retry == 1 {
                    // The read captures tick 0 before the verdict for its attempt is published.
                    set_test_outcome(&mut published, retry - 1, retry - 1, false);
                    let cell = snapshot.clone();
                    let published = published.clone();
                    *during_read.lock().unwrap() = Some(Box::new(move || {
                        *cell.write().unwrap() = published;
                    }));
                } else {
                    *snapshot.write().unwrap() = published.clone();
                }
                assert_eq!(
                    newest_body_position(&advance_drive(&mut driver)),
                    Some(attempt_key(retry - 1, &pos(0), &pos(retry - 1))),
                    "the read has no verdict for the current attempt"
                );
                if retry > 1 {
                    set_test_outcome(&mut published, retry - 1, retry - 1, false);
                    *snapshot.write().unwrap() = published;
                }
                driver.release(TileGuard::Function(FunctionGuard::Domain(attempt_prefix(
                    retry - 1,
                ))));
            }
            let rows = advance_drive(&mut driver);
            let Tile::DataFunction { domain, .. } = &rows else {
                panic!("attempt rows")
            };
            assert_eq!(domain.len(), 1, "retry {retry}: {rows:?}");
            assert_eq!(
                newest_body_position(&rows),
                Some(attempt_key(retry, &pos(0), &pos(retry)))
            );
        }
        let mut published = engine.render_full_store_tile(&tiling);
        set_test_outcome(&mut published, 8, 8, true);
        *snapshot.write().unwrap() = published;
        driver.release(TileGuard::Function(FunctionGuard::Domain(attempt_prefix(
            8,
        ))));
        let rows = advance_drive(&mut driver);
        assert!(
            rows.is_terminal(),
            "the committed item finishes the drive: {rows:?}"
        );
        assert_eq!(newest_body_position(&rows), None);
    }

    #[test]
    fn writer_rejects_a_same_value_overwrite_after_reclamation() {
        let mut engine = CommitEngine::new(balances(&[("pool", 0)]));
        for n in 0..3 {
            let _ = engine.attempt(Proposal {
                snapshot: pos(n),
                reads: HashMap::new(),
                writes: balances(&[("pool", 42)]),
            });
        }
        engine.gc_released_prefix(&pos(2));
        assert_eq!(
            engine.attempt_static(
                &[acct("pool")],
                Effect::replacements(pos(1), balances(&[("pool", 99)])),
                None
            ),
            CommitOutcome::Stale,
            "a later write conflicts even after reclaiming the read version"
        );
        assert_eq!(engine.watermark(), pos(3), "rejection consumes no tick");
    }

    /// Run `at` on the drive that `writer` reads through its body.
    fn drive_under_writer(
        writer: &mut Box<dyn TileProducer>,
        at: &mut dyn FnMut(&dyn TileProducer),
    ) {
        writer.visit_chain_inputs(&mut |_, breaker| {
            breaker.visit_chain_inputs(&mut |name, slot| {
                assert_eq!(
                    name, "body",
                    "a whole-value writer subscribes only to its body"
                );
                if slot.shared_breaker().is_some() {
                    at(slot);
                } else {
                    slot.visit_chain_inputs(&mut |_, drive| at(drive));
                }
            });
        });
    }

    /// The body forwards the attempt rows without deciding them. Superseding a row
    /// releases it through the body, even if the same item keeps retrying.
    #[test]
    fn a_superseded_attempt_is_released_on_the_writers_body() {
        use crate::interpreter::tile_operators::test_helpers::NotifyingOp;
        let tiling = store_tiling(&["pool"]);
        let mut engine = CommitEngine::new(balances(&[("pool", 100)]));
        let (store, _, snapshot, _) =
            NotifyingOp::scripted(engine.render_full_store_tile(&tiling), tiling.clone());
        let store: Arc<dyn TileOperator> = Arc::new(store);
        let driver = Arc::new(TransactDriver::new(
            store.clone(),
            0,
            Arc::new(ItemSource::new(&[-1])),
            vec![acct("pool")],
            &[],
            vec![value_extent()],
            value_extent(),
            None,
        ));
        let writer = Arc::new(TransactWriter::new(
            driver,
            vec![acct("pool")],
            Vec::new(),
            Extent::Base(BaseType::Unit),
            value_extent(),
            Extent::UInt,
        ));
        let mut writer = writer.clone().subscribe(
            writer.tiling().universal_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );
        for retry in 0..=4u64 {
            if retry > 0 {
                assert!(matches!(
                    engine.attempt(Proposal {
                        snapshot: pos(retry - 1),
                        reads: balances(&[("pool", 101 - retry as i64)]),
                        writes: balances(&[("pool", 100 - retry as i64)])
                    }),
                    CommitOutcome::Committed { .. }
                ));
            }
            let mut published = engine.render_full_store_tile(&tiling);
            if retry > 0 {
                set_test_outcome(&mut published, retry - 1, retry - 1, false);
            }
            *snapshot.write().unwrap() = published;
            let mut newest = None;
            drive_under_writer(&mut writer, &mut |drive| {
                newest = newest_body_position(&advance_drive_in_place(drive));
            });
            assert_eq!(
                newest,
                Some(attempt_key(retry, &pos(0), &pos(retry))),
                "the drive retries the item"
            );
            writer.visit_chain_inputs(&mut |_, breaker| {
                let breaker = breaker.as_breaking().expect("the writer is a breaker");
                let whole = breaker.input_tiling(InputId::ONLY).universal_guard();
                breaker.consume_in_pipeline(InputId::ONLY, whole);
                assert!(
                    !breaker
                        .complete()
                        .whole_keys()
                        .contains(attempt_key(retry, &pos(0), &pos(retry)).value()),
                    "a visible attempt without a decision cannot complete its proposal"
                );
            });
            let mut live = Vec::new();
            drive_under_writer(&mut writer, &mut |drive| {
                live = domain_positions(&crate::interpreter::dispatcher::read_for_test(
                    drive,
                    drive.tiling().universal_guard(),
                ));
            });
            assert_eq!(
                live,
                vec![attempt_key(retry, &pos(0), &pos(retry))],
                "retry {retry}: the writer's supersession leaves only the newest attempt live"
            );
        }
    }

    #[test]
    fn a_held_decision_completes_its_proposal_without_an_explicit_statement() {
        use crate::interpreter::tile_operators::test_helpers::NotifyingOp;
        let uint = Extent::UInt;
        let attempt = AttemptKey {
            step: 0,
            item: pos(3),
            tick: 0,
        };
        let decision = decision_extent("pool");
        let body = Tiling::data_function(attempt_domain(&uint), Tiling::cells(decision.clone()));
        let row = Tile::data_function(
            AttemptKey::columns([&attempt].into_iter(), &uint),
            Box::new(Tile::from_values(
                vec![decision_value("pool", Some(int(9)))],
                &decision,
            )),
            Predicate::False,
            BitSet::new(),
        );
        let (source, _, snapshot, _) = NotifyingOp::scripted(row, body.clone());
        let op = Arc::new(TransactWriter::new(
            Arc::new(source),
            vec![acct("pool")],
            Vec::new(),
            Extent::Base(BaseType::Unit),
            value_extent(),
            uint,
        ));
        let writer = op.clone().subscribe(
            op.tiling().universal_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );
        let breaker = writer.shared_breaker().unwrap().clone();
        let pull = || breaker.consume_in_pipeline(InputId::ONLY, body.universal_guard());
        pull();
        let complete = breaker.complete().whole_keys();
        assert!(
            complete.subsumes(&attempt_prefix(0)),
            "a proposal settles every key at the step that validation releases"
        );
        assert!(!complete.is_true());
        pull();
        let saved: TransactWriterCheckpoint =
            checkpoint::decode("writer", &capture_drive(&*breaker).state);
        assert_eq!(
            saved.emitted.len(),
            1,
            "a repeated body delivery proposes only once"
        );
        writer.release(TileGuard::Function(FunctionGuard::Domain(attempt_prefix(
            0,
        ))));
        pull();
        let saved: TransactWriterCheckpoint =
            checkpoint::decode("writer", &capture_drive(&*breaker).state);
        assert!(
            saved.emitted.is_empty(),
            "a released step cannot propose again"
        );
        *snapshot.write().unwrap() = body.empty_tile();
        pull();
        assert!(breaker.complete().whole_keys().contains(&attempt.value()));
    }

    /// The body alone propagates the release of a validated attempt to the driver.
    #[test]
    fn a_commit_ack_reaches_the_drive_through_the_writers_body() {
        use crate::interpreter::tile_operators::test_helpers::NotifyingOp;
        let tiling = store_tiling(&["pool"]);
        let mut engine = CommitEngine::new(balances(&[("pool", 100)]));
        let (store, _, snapshot, _) =
            NotifyingOp::scripted(engine.render_full_store_tile(&tiling), tiling.clone());
        let store: Arc<dyn TileOperator> = Arc::new(store);
        let driver = Arc::new(TransactDriver::new(
            store.clone(),
            0,
            Arc::new(ItemSource::new(&[-1])),
            vec![acct("pool")],
            &[],
            vec![value_extent()],
            value_extent(),
            None,
        ));
        let writer = Arc::new(TransactWriter::new(
            Arc::new(AddIfBody::new(driver, i64::MIN, "pool")),
            vec![acct("pool")],
            Vec::new(),
            Extent::Base(BaseType::Unit),
            value_extent(),
            Extent::UInt,
        ));
        let mut writer = writer.clone().subscribe(
            writer.tiling().universal_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );
        let mut drive_handle = None;
        drive_under_writer(&mut writer, &mut |drive| {
            drive_handle = drive.shared_breaker().cloned();
        });
        let drive = drive_handle.unwrap();
        assert!(matches!(
            engine.attempt(Proposal {
                snapshot: pos(0),
                reads: balances(&[("pool", 100)]),
                writes: balances(&[("pool", 90)])
            }),
            CommitOutcome::Committed { .. }
        ));
        let published = engine.render_full_store_tile(&tiling);
        let writer_breaker = writer.shared_breaker().unwrap().clone();
        writer_breaker.consume_in_pipeline(
            InputId::ONLY,
            writer_breaker.input_tiling(InputId::ONLY).universal_guard(),
        );
        let initial = writer.read_in_pipeline(writer.tiling().universal_guard());
        assert!(
            domain_positions(&initial).is_empty(),
            "the writer cannot propose before the driver captures a row"
        );
        *snapshot.write().unwrap() = published.clone();
        let all = drive.input_tiling(InputId::ONLY).universal_guard();
        drive.consume_in_pipeline(InputId::ONLY, all);
        // No subsequent store read by the writer can supply the old value.
        *snapshot.write().unwrap() = tiling.empty_tile();
        writer.visit_chain_inputs(&mut |_, breaker| {
            let breaker = breaker.as_breaking().expect("the writer is a breaker");
            let whole = breaker.input_tiling(InputId::ONLY).universal_guard();
            breaker.consume_in_pipeline(InputId::ONLY, whole);
        });
        let proposals = writer.read_in_pipeline(writer.tiling().universal_guard());
        assert_eq!(
            domain_positions(&proposals),
            vec![attempt_key(0, &pos(0), &pos(1))],
            "the proposal carries the original step, item and snapshot"
        );
        let mut merged = writer.tiling().empty_tile();
        merged.merge(proposals.clone());
        assert_eq!(
            merged, proposals,
            "the first proposal fills its declared empty tile"
        );
        let mut published = published;
        set_test_outcome(&mut published, 0, 1, true);
        *snapshot.write().unwrap() = published;
        let proposed = writer_breaker.complete();
        writer.release(TileGuard::Function(FunctionGuard::Domain(attempt_prefix(
            0,
        ))));
        assert_eq!(
            writer_breaker.complete(),
            proposed,
            "reclaiming a validated proposal preserves its completion"
        );
        let mut rows = None;
        drive_under_writer(&mut writer, &mut |drive| {
            rows = Some(advance_drive_in_place(drive));
        });
        let rows = rows.expect("the writer reads a drive");
        assert!(
            rows.is_terminal(),
            "the acknowledged item finishes the drive: {rows:?}"
        );
        assert_eq!(newest_body_position(&rows), None);
    }

    #[test]
    fn an_idle_writer_cannot_pin_the_active_writers_changelog() {
        use crate::ccl::{BaseType as CclBase, Type};
        use crate::interpreter::TestDataSource;
        let idle = TestDataSource::new("source1", Type::Base(CclBase::Int), value_extent());
        let mut fixture = DispatchedStore::with(
            indoc::indoc! {r#"
                out = test_sink()
                pool: Cell(Int) := 100
                for r in source1():
                    with begin():
                        pool := pool - r
                for r in [1,2,3,4,5,6,7,8]:
                    with begin():
                        pool := pool - r
                out << await_final(pool)
            "#},
            |ctx| ctx.register_source(idle.clone()),
        );
        fixture.poll();
        let tile = fixture
            .fan
            .cached_tile()
            .expect("a running transaction store");
        assert_eq!(store_frontier(&tile), Some(pos(8)));
        assert!(
            tile.store_change_positions().len() <= 2,
            "an idle driver retains only current values: {:?}",
            tile.store_change_positions()
        );
        assert_eq!(store_value_now(&tile, &acct("pool")), Some(int(64)));
        let mut source = idle.write().unwrap();
        source.add_data(&[(Value::UInt(0), int(1))]);
        source.set_yield_predicate(Predicate::True);
        drop(source);
        fixture.run();
        assert_eq!(
            store_value_now(&fixture.fan.cached_tile().unwrap(), &acct("pool")),
            Some(int(63))
        );
    }

    #[test]
    fn current_values_allow_history_reclamation_after_a_lagging_reader_releases() {
        use crate::ccl::{BaseType as CclBase, Type};
        use crate::interpreter::TestDataSource;
        let source = TestDataSource::new("source1", Type::Base(CclBase::Int), value_extent());
        let mut fixture = DispatchedStore::with(
            indoc::indoc! {r#"
            out = test_sink()
            acc := 0
            for i in source1():
                acc += i
            out << acc
        "#},
            |ctx| ctx.register_source(source.clone()),
        );
        let history = fixture.slot();
        let mut history = history.clone().subscribe(
            history.tiling().universal_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );
        source
            .write()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .add_data(&[
                (Value::UInt(0), int(1)),
                (Value::UInt(1), int(2)),
                (Value::UInt(2), int(3)),
            ]);
        source
            .write()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .set_yield_predicate(Predicate::at_or_below(Value::UInt(2)));
        fixture.poll();
        let tile = history.read_in_pipeline(history.tiling().universal_guard());
        assert_eq!(
            tile.store_change_positions().len(),
            3,
            "the historical reader retains every change"
        );
        let store = fixture.store().unwrap();
        let before = store.read().state_info().values;
        history.release(TileGuard::Function(FunctionGuard::Domain(
            Predicate::at_or_below(Value::UInt(1)),
        )));
        assert!(
            store.read().state_info().values < before,
            "a history reader's release permits reclamation"
        );
        source
            .write()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .set_yield_predicate(Predicate::True);
        fixture.run();
        assert_eq!(
            store_value_now(
                &history.read_in_pipeline(history.tiling().universal_guard()),
                &acct("acc")
            ),
            Some(int(6))
        );
    }

    #[rstest]
    #[case(indoc::indoc! {r#"
        out = test_sink()
        acc := 0
        for i in [1, 2, 3]:
            acc += i
        out << acc
    "#})]
    #[case(indoc::indoc! {r#"
        out = test_sink()
        acc: Cell(Int) := 0
        for i in [1, 2, 3]:
            with begin():
                acc += i
        out << await_final(acc)
    "#})]
    fn store_reads_do_not_advance_execution(#[case] source: &str) {
        let mut fixture = DispatchedStore::new(source);
        let reader = fixture.slot();
        let reader = reader.clone().subscribe(
            reader.tiling().universal_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );
        for _ in 0..3 {
            assert!(store_frontier(&reader.get(reader.tiling().universal_guard())).is_none());
        }
        fixture.run();
        for _ in 0..3 {
            let tile = reader.get(reader.tiling().universal_guard());
            assert!(tile.is_terminal());
            assert_eq!(store_value_now(&tile, &acct("acc")), Some(int(6)));
        }
    }

    /// Two concurrent writers draw from a shared pool of 100: A wants 70, B wants
    /// 50. They read the same snapshot and both propose grants; the operator
    /// commits A and finds B stale (no tick). B retries, now sees pool = 30 < 50,
    /// and proposes a deny, which takes the second tick. The pool never goes negative: it
    /// ends at 30.
    #[test]
    fn token_pool_two_writers() {
        let latest = DispatchedStore::new(indoc::indoc! {r#"
            out = test_sink()
            pool: Cell(Int) := 100
            for cost in [70]:
                with begin():
                    if pool >= cost:
                        pool := pool - cost
            for cost in [50]:
                with begin():
                    if pool >= cost:
                        pool := pool - cost
            out << await_final(pool)
        "#})
        .snapshot();
        assert!(latest.is_terminal());
        let (frontier, pool) = store_at(&latest, &acct("pool")).expect("pool decided");
        assert_eq!(frontier, pos(2), "a grant and a deny, a tick each");
        assert!(
            (0..=100).contains(&pool),
            "the token pool cannot be oversold"
        );
        assert!([30, 50].contains(&pool));
    }

    /// A stale deny retries against the advanced snapshot and can then grant.
    #[test]
    fn a_stale_deny_retries_and_grants() {
        let mut engine = CommitEngine::new(balances(&[("pool", 20)]));
        assert_eq!(
            engine.attempt(Proposal {
                snapshot: pos(0),
                reads: balances(&[("pool", 20)]),
                writes: balances(&[("pool", 80)]),
            }),
            CommitOutcome::Committed { ts: pos(1) }
        );
        assert_eq!(
            engine.attempt(Proposal {
                snapshot: pos(0),
                reads: balances(&[("pool", 20)]),
                writes: HashMap::new(),
            }),
            CommitOutcome::Stale
        );
        assert_eq!(
            engine.attempt(Proposal {
                snapshot: pos(1),
                reads: balances(&[("pool", 80)]),
                writes: balances(&[("pool", 30)]),
            }),
            CommitOutcome::Committed { ts: pos(2) }
        );
        assert_eq!(engine.decided_watermark().as_ref(), Some(&pos(2)));
        assert_eq!(engine.read_as_of(&pos(2), &acct("pool")), Some(int(30)));
    }

    /// Two writers each handle a *stream* of requests against a shared pool of
    /// 100, exercising per-request advancement via `release`. A = [70, 40],
    /// B = [50, 30]. Under the round-robin drain the serialization — hence which
    /// draws fit — is schedule-dependent (e.g. A's 70 then B's 30, ending 0; or
    /// B's 50 then A's 40, ending 10). The invariant that holds under *every*
    /// serialization is the token-pool safety property: a draw commits only when
    /// it fits the pool it read, so the pool never goes negative or exceeds 100.
    #[test]
    fn token_pool_multi_request() {
        let latest = DispatchedStore::new(indoc::indoc! {r#"
            out = test_sink()
            pool: Cell(Int) := 100
            for cost in [70, 40]:
                with begin():
                    if pool >= cost:
                        pool := pool - cost
            for cost in [50, 30]:
                with begin():
                    if pool >= cost:
                        pool := pool - cost
            out << await_final(pool)
        "#})
        .snapshot();
        assert!(latest.is_terminal());
        let (frontier, pool) = store_at(&latest, &acct("pool")).expect("pool decided");
        assert!(
            (0..=100).contains(&pool),
            "the token pool cannot be oversold"
        );
        assert_eq!(
            frontier,
            pos(4),
            "every request takes a tick, grant or deny"
        );
    }

    // --- Prefix-reactive read (`read as of t`) ------------------------------

    /// A reader that resolves to `key`'s value as of `t` once the watermark
    /// covers `t`, and is empty (non-terminal) until then. Folding `state_as_of`
    /// at `t` walks past ticks that wrote *other* keys (decided-absent for this
    /// key) — the multi-key store is where that fold does real work. Reads the
    /// store through a slot of the commit operator's output; pulling it also
    /// drives the cycle.
    struct StoreReadAsOf {
        tiling: Tiling,
        store_op: Arc<dyn TileOperator>,
        key: Value,
        t: u64,
    }

    impl StoreReadAsOf {
        fn new(store_op: Arc<dyn TileOperator>, key: Value, t: u64) -> Self {
            Self {
                tiling: Tiling::cells(value_extent()),
                store_op,
                key,
                t,
            }
        }
    }

    impl TileOperator for StoreReadAsOf {
        // A test double holds no operator, and no session walks one.
        fn visit_inputs(&self, _visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {}
        fn tiling(&self) -> &Tiling {
            &self.tiling
        }
        fn subscribe(
            self: Arc<Self>,
            _intent_guard: TileGuard,
            _consumer: Box<dyn Consumer>,
            cx: &mut SubscribeContext,
        ) -> Box<dyn TileProducer> {
            let store_guard = self.store_op.tiling().universal_guard();
            let store_producer =
                self.store_op
                    .clone()
                    .clone()
                    .subscribe(store_guard, Box::new(|| {}), cx);
            Box::new(StoreReadAsOfProducer {
                base: ProducerBase::unowned(StoreReadAsOfProducer::alloc_id(), &self.tiling),
                store_producer,
                key: self.key.clone(),
                t: self.t,
            })
        }
    }

    struct StoreReadAsOfProducer {
        base: ProducerBase,
        store_producer: Box<dyn TileProducer>,
        key: Value,
        t: u64,
    }

    impl TileProducer for StoreReadAsOfProducer {
        fn base(&self) -> &ProducerBase {
            &self.base
        }
        fn base_mut(&mut self) -> &mut ProducerBase {
            &mut self.base
        }
        fn get_impl(&self, _projection_guard: TileGuard) -> Tile {
            let store = self
                .store_producer
                .get(self.store_producer.tiling().universal_guard());
            // ⊥ (empty) until the watermark covers `t`; then `key`'s value there.
            let resolved = match decode_store(&store) {
                Some((frontier, entries)) if frontier >= pos(self.t) => {
                    match state_as_of(&entries, &pos(self.t)).get(&self.key) {
                        Some(Value::Int(v)) => Some(v.clone()),
                        _ => None,
                    }
                }
                _ => None,
            };
            match resolved {
                Some(v) => Tile::Scalar(ColumnValue::from_int_values(vec![v])),
                None => Tile::from_ints(vec![]),
            }
        }
        fn release_impl(&self, _obsolete_guard: TileGuard) {}
    }

    /// A read as of timestamp 2 against a counter that climbs to 3: it stays
    /// empty until the watermark reaches 2, then resolves to the value at tick 2
    /// without waiting for the writer to finish.
    #[test]
    fn read_as_of_resolves_at_watermark() {
        use crate::interpreter::TestDataSource;
        let source = TestDataSource::new(
            "source1",
            crate::ccl::Type::Base(BaseType::Int),
            Extent::Base(BaseType::Int),
        );
        let mut fixture = DispatchedStore::with(
            indoc::indoc! {r#"
            out = test_sink()
            n: Cell(Int) := 0
            for x in source1():
                with begin():
                    n := n + 1
            out << await_final(n)
        "#},
            |ctx| ctx.register_source(source.clone()),
        );
        let reader = Arc::new(StoreReadAsOf::new(fixture.slot(), acct("n"), 2));
        let mut producer = reader.clone().subscribe(
            reader.tiling().universal_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );
        assert!(
            producer
                .read_in_pipeline(producer.tiling().universal_guard())
                .is_empty()
        );
        source
            .write()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .add_data(&[(Value::UInt(0), int(1)), (Value::UInt(1), int(2))]);
        source
            .write()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .set_yield_predicate(Predicate::at_or_below(Value::UInt(1)));
        fixture.poll();
        let latest = producer.read_in_pipeline(producer.tiling().universal_guard());
        let cv @ Tile::Scalar(_) = latest else {
            panic!("a scalar as-of read")
        };
        assert_eq!(cv.as_single(), Some(int(2)));
        assert!(
            !fixture.fan.cached_tile().unwrap().is_terminal(),
            "the writer remains live"
        );
    }

    // --- Multi-key cycle: a bank ledger -------------------------------------

    /// A test writer that processes a stream of transfers `(from, to, amount)`
    /// against a multi-key ledger. Each pull, for the current transfer, it folds
    /// the store to read both balances: if `from ≥ amount` it proposes a
    /// two-key write set `{from: from-amount, to: to+amount}` over the read set
    /// `{from, to}`; if `from < amount` it denies *locally* and advances. A
    /// `release` means the current transfer committed → advance. Transfers over
    /// disjoint account pairs commit concurrently; overlapping ones conflict and
    /// the loser retries against the advanced store.
    fn run_bank_transactions(
        init: HashMap<Value, Value>,
        a: Vec<(Value, Value, i64)>,
        b: Vec<(Value, Value, i64)>,
    ) -> HashMap<SmolStr, i64> {
        use crate::ccl::{
            context::{GlobalContext, compile_program},
            load::LoadedProgram,
        };
        let mut source = indoc::indoc! {r#"
            out = test_sink()
        "#}
        .to_string();
        let mut accounts: Vec<_> = init.iter().collect();
        accounts.sort_by_key(|(key, _)| key.to_string());
        for (key, value) in &accounts {
            let name = store_key_name(key).expect("a named account");
            source.push_str(&indoc::formatdoc! {r#"
                {name}: Cell(Int) := {value}
            "#});
        }
        for (writer, transfers) in [a, b].into_iter().enumerate() {
            let [(from, to, amount)] = transfers.as_slice() else {
                panic!("one transfer per writer")
            };
            let from = store_key_name(from).unwrap();
            let to = store_key_name(to).unwrap();
            source.push_str(&indoc::formatdoc! {r#"
                for amount{writer} in [{amount}]:
                    with begin():
                        {from} := {from} - amount{writer}
                        {to} := {to} + amount{writer}
            "#});
        }
        let fields = accounts
            .iter()
            .map(|(key, _)| {
                let name = store_key_name(key).unwrap();
                format!("{name}=await_final({name})")
            })
            .collect::<Vec<_>>()
            .join(", ");
        source.push_str(&indoc::formatdoc! {r#"
            out << ({fields})
        "#});
        let mut ctx = GlobalContext::default();
        let sink = ctx.register_test_sink("out");
        let mut program = compile_program(&mut ctx, &LoadedProgram::test(&source)).unwrap();
        crate::interpreter::dispatcher::run_program(&mut program, 1)
            .expect("bank transactions dispatch");
        let Value::Function(bindings) = sink.value().expect("a completed bank snapshot") else {
            panic!("the sink is keyed")
        };
        assert_eq!(bindings.len(), 1);
        let Value::Record(fields) = &bindings[0].output else {
            panic!("all accounts form a record")
        };
        fields
            .iter()
            .map(|(name, value)| {
                let Value::Int(value) = value else {
                    panic!("an account holds an integer")
                };
                (name.clone(), value.to_i64().unwrap())
            })
            .collect()
    }

    /// Both disjoint multi-key transfers commit and conserve the balance.
    #[test]
    fn bank_transfer_disjoint_commit() {
        let accounts = run_bank_transactions(
            balances(&[("alice", 100), ("bob", 100), ("carol", 100), ("dave", 100)]),
            vec![(acct("alice"), acct("bob"), 30)],
            vec![(acct("carol"), acct("dave"), 40)],
        );
        assert_eq!(accounts["alice"], 70);
        assert_eq!(accounts["bob"], 130);
        assert_eq!(accounts["carol"], 60);
        assert_eq!(accounts["dave"], 140);
        assert_eq!(accounts.values().sum::<i64>(), 400);
    }

    /// Overlapping transfers retry against the committed balance and conserve it.
    #[test]
    fn bank_transfer_overlap_conflict_and_retry() {
        let accounts = run_bank_transactions(
            balances(&[("alice", 100), ("bob", 100), ("carol", 100)]),
            vec![(acct("alice"), acct("bob"), 30)],
            vec![(acct("alice"), acct("carol"), 50)],
        );
        assert_eq!(accounts["alice"], 20);
        assert_eq!(accounts["bob"], 130);
        assert_eq!(accounts["carol"], 150);
        assert_eq!(accounts.values().sum::<i64>(), 300);
    }

    /// A test source returning a fixed tile on every pull.
    struct FixedSource {
        tiling: Tiling,
        tile: Tile,
    }
    struct FixedSourceProducer {
        base: ProducerBase,
        tile: Tile,
    }
    impl TileOperator for FixedSource {
        // A test double holds no operator, and no session walks one.
        fn visit_inputs(&self, _visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {}
        fn tiling(&self) -> &Tiling {
            &self.tiling
        }
        fn subscribe(
            self: Arc<Self>,
            _intent_guard: TileGuard,
            _consumer: Box<dyn Consumer>,
            _cx: &mut SubscribeContext,
        ) -> Box<dyn TileProducer> {
            Box::new(FixedSourceProducer {
                base: ProducerBase::unowned(FixedSourceProducer::alloc_id(), &self.tiling),
                tile: self.tile.clone(),
            })
        }
    }
    impl TileProducer for FixedSourceProducer {
        fn base(&self) -> &ProducerBase {
            &self.base
        }
        fn base_mut(&mut self) -> &mut ProducerBase {
            &mut self.base
        }
        fn get_impl(&self, guard: TileGuard) -> Tile {
            let mut tile = honoring_release(&self.tile, &self.obsolete_guard());
            tile.restrict_to(&guard.projection_for(self), self.tiling());
            tile
        }
        fn release_impl(&self, _obsolete_guard: TileGuard) {}
    }

    // --- Engine render → step-function fold ---------------------------------

    /// A rendered [`Tile::Store`] folds consistently whether live or terminal.
    /// Terminality is a *separate* flag from the watermark: the numeric `frontier`
    /// predicate `≤ w` is kept in both states, and setting the `terminal` flag
    /// only signals "no more writes" — it does not rewrite the frontier.
    #[test]
    fn render_folds_consistently_live_and_terminal() {
        let mut e = CommitEngine::new(balances(&[("alice", 100), ("bob", 50)]));
        e.attempt(Proposal {
            snapshot: pos(0),
            reads: balances(&[("alice", 100)]),
            writes: balances(&[("alice", 70)]),
        }); // tick 1: alice
        e.attempt(Proposal {
            snapshot: pos(1),
            reads: balances(&[("bob", 50)]),
            writes: balances(&[("bob", 20)]),
        }); // tick 2: bob

        // Live: `frontier` carries the watermark `≤ 2`. `carol` is a key of the store
        // that nothing has written, so her changelog is present and empty.
        let live = e.render_full_store_tile(&store_tiling(&["alice", "bob", "carol"]));
        assert_eq!(store_frontier(&live), Some(pos(2)));
        // `store_current` folds past tick 2 (which wrote only bob) back to tick 1
        // for alice, and reads bob directly at tick 2.
        assert_eq!(
            store_current(&live, &acct("alice")),
            Some((pos(2), int(70)))
        );
        assert_eq!(store_current(&live, &acct("bob")), Some((pos(2), int(20))));
        assert_eq!(store_current(&live, &acct("carol")), None); // never written
        // The frontier snapshot is cross-key consistent.
        assert_eq!(
            store_snapshot_at(&live, &pos(2)),
            balances(&[("alice", 70), ("bob", 20)])
        );

        // Terminal: closing the whole domain (the numeric frontier `≤ 2` is kept, not
        // rewritten) must fold identically.
        let mut terminal = live.clone();
        if let Tile::Store { closures, .. } = &mut terminal {
            *closures = crate::interpreter::StoreClosures::uniform(true);
        }
        assert_eq!(store_frontier(&terminal), Some(pos(2)));
        assert_eq!(
            store_current(&terminal, &acct("alice")),
            Some((pos(2), int(70)))
        );
    }

    /// A non-store / undecided tile reads to `None` (the fallback every store
    /// read relies on).
    #[test]
    fn store_reads_reject_non_store_and_undecided() {
        assert_eq!(store_frontier(&Tile::from_ints(vec![1])), None);
        // A store nothing has written yet is undecided → no frontier.
        let undecided = store_tiling(&["alice"]).empty_tile();
        assert_eq!(store_frontier(&undecided), None);
    }

    /// `seed_value` refuses a value-shaped tile that is carrying nothing yet and a collection
    /// whose key set is still open: a store seeded from either would hold a value the program
    /// never had.
    #[test]
    fn seed_value_refuses_a_pull_that_is_not_the_whole_value() {
        // A non-empty scalar is the value.
        assert!(matches!(seed_value(&Tile::from_ints(vec![7])), Some(v) if v == int(7)));
        // An empty one has not arrived.
        assert!(seed_value(&Tile::from_ints(vec![])).is_none());
        // A collection is the whole map only once its domain is closed: an open one is a
        // partial map presented as the value before any position.
        let open = Tile::data_function(
            Tile::from_uints(vec![1]),
            Box::new(Tile::from_ints(vec![10])),
            Predicate::at_or_below(Value::UInt(1)),
            BitSet::new(),
        );
        assert!(seed_value(&open).is_none());
        let closed = Tile::data_function(
            Tile::from_uints(vec![1]),
            Box::new(Tile::from_ints(vec![10])),
            Predicate::True,
            BitSet::new(),
        );
        let Some(Value::Function(bindings)) = seed_value(&closed) else {
            panic!("a decided collection seeds as the one map it is")
        };
        assert_eq!(bindings.len(), 1);
        // A decided collection with no keys is the empty map, which is a value.
        let empty_map = Tile::data_function(
            Tile::from_uints(vec![]),
            Box::new(Tile::from_ints(vec![])),
            Predicate::True,
            BitSet::new(),
        );
        assert!(matches!(seed_value(&empty_map), Some(Value::Function(b)) if b.is_empty()));
        // A record is the value once every field is: a scalar beside a collection that has
        // its row may still be unfilled, and a released cell leaves its field without one.
        let record = |n: Vec<i64>| {
            Tile::record(HashMap::from([
                (SmolStr::new("xs"), closed.clone()),
                (SmolStr::new("n"), Tile::from_ints(n)),
            ]))
        };
        assert!(seed_value(&record(vec![])).is_none());
        assert!(matches!(
            seed_value(&record(vec![3])),
            Some(Value::Record(_))
        ));
        let released = Tile::Record {
            fields: HashMap::from([(SmolStr::new("n"), Tile::from_ints(vec![]))]),
            absent: HashMap::from([(SmolStr::new("n"), BitSet::from_iter([0]))]),
        };
        assert!(seed_value(&released).is_none());
    }

    /// A collection-valued final read keeps projected completeness bounded and released keys absent.
    #[test]
    fn a_final_collection_read_projects_and_releases_its_keys() {
        let value_tiling =
            Tiling::data_function(Extent::UInt, Tiling::cells(Extent::Base(BaseType::Int)));
        let value = Tile::data_function(
            Tile::from_uints(vec![0, 1, 2]),
            Box::new(Tile::from_ints(vec![10, 20, 30])),
            Predicate::True,
            BitSet::new(),
        );
        let value_extent = value_tiling.extent();
        let key = acct("xs");
        let engine = CommitEngine::new(HashMap::from([(
            key.clone(),
            seed_value(&value).expect("a closed collection is a value"),
        )]));
        let store_tiling = full_store_tiling(
            commit_clock_domain(),
            HashMap::from([("xs".into(), Tiling::cells(value_extent.clone()))]),
        );
        let mut tile = engine.render_full_store_tile(&store_tiling);
        let Tile::Store { closures, .. } = &mut tile else {
            unreachable!()
        };
        *closures = crate::interpreter::StoreClosures::uniform(true);
        let read = Arc::new(StoreFinalRead::new(
            Arc::new(FixedSource {
                tiling: store_tiling,
                tile,
            }),
            key,
            value_extent,
        ));
        let mut cx = Default::default();
        let mut producer =
            read.clone()
                .subscribe(read.tiling().universal_guard(), Box::new(|| {}), &mut cx);
        for key in [1, 2] {
            let projection = Projection::admitting(Predicate::point(Value::UInt(key)));
            let guard = projection.guard(producer.tiling());
            let mut expected = value.clone();
            expected.restrict_to(&projection, producer.tiling());
            assert_eq!(producer.read_in_pipeline(guard.clone()), expected);
            producer.release(guard.clone());
            assert!(producer.read_in_pipeline(guard).is_empty());
        }
    }

    /// A flat settled read reads through the store fan's current slot. Each publication of the
    /// store widens that slot's release through the frontier, and the read itself releases the
    /// store only once it retires.
    ///
    /// The publication's release is the fan's (`Cycle::publish`), which this test pins together
    /// with a read that adds nothing to it; the same holds of a read that also releases its own
    /// frontier. The store state a run holds is pinned by
    /// `a_flat_loop_holds_the_same_store_state_at_any_length`
    /// (`src/interpreter/design-operators.md`, "Reclaiming the changelog").
    #[test]
    fn a_published_store_releases_the_history_below_the_frontier_through_a_current_slot() {
        let mut cx = SubscribeContext::new();
        let mut live = store_tile(
            &["alice"],
            &[("alice", 100)],
            &[(1, &[("alice", 70)]), (2, &[("alice", 40)])],
            Predicate::at_or_below(Value::UInt(2)),
        );
        // Settled, so the read answers the key's value.
        let Tile::Store { closures, .. } = &mut live else {
            unreachable!("a store tile")
        };
        *closures = crate::interpreter::StoreClosures::uniform(true);
        let recorder = Arc::new(RwLock::new(Vec::new()));
        let cycle = Arc::new(RwLock::new(None));
        let fan = FanOut::new_cyclic(Arc::new(RecordingSource {
            tiling: store_tiling(&["alice"]),
            tile: live.clone(),
            released: recorder.clone(),
            cycle: cycle.clone(),
        }));
        let read = Arc::new(StoreFinalRead::new(
            fan.current_slot(),
            acct("alice"),
            value_extent(),
        ));
        let g = read.tiling().universal_guard();
        let mut producer = read.clone().subscribe(g, Box::new(|| {}), &mut cx);
        let released = || {
            recorder
                .read()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .clone()
        };
        let below_frontier = TileGuard::Function(FunctionGuard::Domain(Predicate::at_or_below(
            Value::UInt(2),
        )));
        cycle
            .read()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .as_ref()
            .expect("the fan hands its store a cycle")
            .publish(&live);
        assert_eq!(
            released(),
            std::slice::from_ref(&below_frontier),
            "the publication releases through the frontier"
        );
        let answer = producer.read_in_pipeline(producer.tiling().universal_guard());
        assert_eq!(answer, Tile::from_ints(vec![40]));
        producer.release(producer.tiling().empty_guard());
        assert_eq!(
            released(),
            std::slice::from_ref(&below_frontier),
            "a read and a release of nothing add nothing to the publication's release"
        );
        // A scalar the consumer has read is complete, so what it took is everything.
        producer.release(answer.to_guard());
        assert!(
            released().last().is_some_and(TileGuard::is_universal),
            "the retired read releases the store: {:?}",
            released()
        );
    }

    /// A per-row current-value slot that replaces a reader across a reload starts at the
    /// predecessor's release, publications included: the replacement withholds the prefix a
    /// publication released for its predecessor, though a complete row names nothing in later
    /// publications.
    #[test]
    fn a_per_row_current_slot_inherits_the_release_its_publications_widened() {
        let uint = || Extent::UInt;
        let tiling = nested_store_tiling(uint(), uint(), store_values(&["acc"]));
        let mut engines = Engines::unopened(&tiling);
        let step = |engines: &mut Engines, p: u64| {
            engines
                .store_at(&[Value::UInt(0)], &mut || {
                    CommitEngine::seeded_at(None, balances(&[("acc", 0)]))
                })
                .step(pos(p), Some(balances(&[("acc", p as i64)])));
        };
        for p in 0..=2 {
            step(&mut engines, p);
        }
        let running = render_engines(&engines, &tiling, &[Predicate::False, Predicate::False]);
        let recorder = Arc::new(RwLock::new(Vec::new()));
        let cycle = Arc::new(RwLock::new(None));
        let fan = FanOut::new_cyclic(Arc::new(RecordingSource {
            tiling: tiling.clone(),
            tile: running.clone(),
            released: recorder,
            cycle: cycle.clone(),
        }));
        let publish = |tile: &Tile| {
            cycle
                .read()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .as_ref()
                .expect("the fan hands its store a cycle")
                .publish(tile);
        };
        let version = Version::default();
        let first = SlotReader::new(NodeId::fresh());
        let mut cx = SubscribeContext::new();
        let subscribe = |slot: Arc<dyn TileOperator>, cx: &mut SubscribeContext| {
            let g = slot.tiling().universal_guard();
            slot.subscribe(g, Box::new(|| {}), cx)
        };
        // A reader that releases nothing keeps the fan from reclaiming anything, so a slot that
        // replaces no reader starts at nothing.
        let _holding = subscribe(
            fan.slot_read_by(SlotReader::new(NodeId::fresh()), None, &version),
            &mut cx,
        );
        let predecessor = subscribe(fan.current_slot_read_by(first, None, &version), &mut cx);
        publish(&running);
        let at = |p: u64| [Value::UInt(0), Value::UInt(p)];
        assert!(predecessor.withheld_guard().covers_path(&at(1)));
        assert!(!predecessor.withheld_guard().covers_path(&at(2)));
        drop(predecessor);
        fan.reopen();
        let replacement = subscribe(
            fan.current_slot_read_by(SlotReader::new(NodeId::fresh()), Some(first), &version),
            &mut cx,
        );
        let withheld = replacement.withheld_guard();
        assert!(
            withheld.covers_path(&at(1)) && !withheld.covers_path(&at(2)),
            "the replacement starts at its predecessor's release: {withheld:?}"
        );
        // The row runs to position 3 and completes; the publication names nothing of it, and
        // the replacement keeps what it inherited.
        step(&mut engines, 3);
        publish(&render_engines(
            &engines,
            &tiling,
            &[Predicate::point(Value::UInt(0)), Predicate::False],
        ));
        let withheld = replacement.withheld_guard();
        assert!(
            withheld.covers_path(&at(1)) && !withheld.covers_path(&at(3)),
            "{withheld:?}"
        );
    }

    /// A nested store read through a per-row current-value slot holds the same number of values
    /// after every publication, however many positions its rows run. Each publication releases the
    /// positions strictly below each running row's frontier, and the store reclaims them as
    /// `InductionStoreProducer::release_impl` does. Over two rows of 𝑛 positions, with 𝑛 of 5, 10
    /// and 20, every publication leaves the same count, and each row still holds its frontier.
    /// Read through an ordinary slot, which releases nothing while the rows run, the store holds
    /// every position, so its peak grows with 𝑛.
    #[test]
    fn a_per_row_current_slot_bounds_a_running_store_at_every_publication() {
        let uint = || Extent::UInt;
        let tiling = nested_store_tiling(uint(), uint(), store_values(&["acc"]));
        let rows = [Value::UInt(0), Value::UInt(1)];
        // The values the store holds after each publication.
        let held = |n: u64, current: bool| -> Vec<usize> {
            let mut engines = Engines::unopened(&tiling);
            let released = Arc::new(RwLock::new(Vec::new()));
            let cycle = Arc::new(RwLock::new(None));
            let fan = FanOut::new_cyclic(Arc::new(RecordingSource {
                tiling: tiling.clone(),
                tile: render_engines(&engines, &tiling, &[Predicate::False, Predicate::False]),
                released: released.clone(),
                cycle: cycle.clone(),
            }));
            let reader = SlotReader::new(NodeId::fresh());
            let version = Version::default();
            let slot = if current {
                fan.current_slot_read_by(reader, None, &version)
            } else {
                fan.slot_read_by(reader, None, &version)
            };
            let mut cx = SubscribeContext::new();
            let _read =
                slot.clone()
                    .subscribe(slot.tiling().universal_guard(), Box::new(|| {}), &mut cx);
            let mut held = Vec::new();
            for p in 0..n {
                for row in &rows {
                    engines
                        .store_at(std::slice::from_ref(row), &mut || {
                            CommitEngine::seeded_at(None, balances(&[("acc", 0)]))
                        })
                        .step(pos(p), Some(balances(&[("acc", p as i64)])));
                }
                cycle
                    .read()
                    .unwrap_or_else(std::sync::PoisonError::into_inner)
                    .as_ref()
                    .expect("the fan hands its store a cycle")
                    .publish(&render_engines(
                        &engines,
                        &tiling,
                        &[Predicate::False, Predicate::False],
                    ));
                for guard in released
                    .write()
                    .unwrap_or_else(std::sync::PoisonError::into_inner)
                    .drain(..)
                {
                    engines.reclaim_released(&guard);
                }
                // A release that reached the frontier would release the row whole, and the
                // store would drop a row the per-row read has not answered.
                let mut open = 0;
                engines.for_each_store_mut(&mut |_, engine| {
                    assert_eq!(engine.positions().next_back().as_ref(), Some(&pos(p)));
                    open += 1;
                });
                assert_eq!(open, rows.len(), "every running row stays open at {p}");
                held.push(engines.held_values());
            }
            held
        };
        let first = held(5, true)[0];
        for n in [5, 10, 20] {
            assert!(
                held(n, true).iter().all(|&h| h == first),
                "a publication over {n} positions holds more than the first: {:?}",
                held(n, true)
            );
        }
        let peak = |n| held(n, false).into_iter().max();
        assert!(
            peak(5) < peak(10) && peak(10) < peak(20),
            "an ordinary slot holds every position of a running row"
        );
    }

    /// A [`FixedSource`] that records what its consumer released, and the cycle a cyclic fan-out
    /// over it hands it.
    struct RecordingSource {
        tiling: Tiling,
        tile: Tile,
        released: Arc<RwLock<Vec<TileGuard>>>,
        cycle: Arc<RwLock<Option<Cycle>>>,
    }
    struct RecordingProducer {
        base: ProducerBase,
        tile: Tile,
        released: Arc<RwLock<Vec<TileGuard>>>,
        cycle: Arc<RwLock<Option<Cycle>>>,
    }
    impl TileOperator for RecordingSource {
        fn visit_inputs(&self, _visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {}
        fn tiling(&self) -> &Tiling {
            &self.tiling
        }
        fn subscribe(
            self: Arc<Self>,
            _intent_guard: TileGuard,
            _consumer: Box<dyn Consumer>,
            _cx: &mut SubscribeContext,
        ) -> Box<dyn TileProducer> {
            Box::new(RecordingProducer {
                base: ProducerBase::unowned(RecordingProducer::alloc_id(), &self.tiling),
                tile: self.tile.clone(),
                released: self.released.clone(),
                cycle: self.cycle.clone(),
            })
        }
    }
    impl TileProducer for RecordingProducer {
        fn enter_cycle(&mut self, cycle: Cycle) {
            *self
                .cycle
                .write()
                .unwrap_or_else(std::sync::PoisonError::into_inner) = Some(cycle);
        }
        fn base(&self) -> &ProducerBase {
            &self.base
        }
        fn base_mut(&mut self) -> &mut ProducerBase {
            &mut self.base
        }
        fn get_impl(&self, _projection_guard: TileGuard) -> Tile {
            self.tile.clone()
        }
        fn release_impl(&self, obsolete_guard: TileGuard) {
            self.released
                .write()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .push(obsolete_guard);
        }
    }

    /// A record-valued map's seed reads the same from either representation of
    /// its codomain: boxed, as a `Tile::Scalar` over `Tile::Record`, or
    /// struct-of-arrays, as a `Tile::Record`. A value carried whole arrives
    /// boxed and a comprehension over that value arrives struct-of-arrays, so a
    /// drain taking only one of them never settles on the other.
    #[test]
    fn a_record_valued_map_seeds_the_same_either_way() {
        let seed = |codomain: Tile| {
            let tile = Tile::data_function(
                Tile::from_values(
                    vec![Value::String("btc".into()), Value::String("eth".into())],
                    &Extent::Base(BaseType::String),
                ),
                Box::new(codomain),
                Predicate::True,
                BitSet::new(),
            );
            seed_value(&tile).expect("a decided seed is a value")
        };

        fn field<T>(t: T) -> HashMap<SmolStr, T> {
            HashMap::from([("units".into(), t)])
        }
        // A column of record values, and a record of columns over the fields.
        let units = Tile::from_ints(vec![2, 1]);
        let boxed = seed(Tile::record(field(units.clone())));
        let struct_of_arrays = seed(Tile::record(field(units)));

        // The seed is a map, so its bindings carry no order; compare the entries.
        let entries = |seed: Value| {
            let Value::Function(bindings) = seed else {
                panic!("a map seeds as a function from keys to values");
            };
            let mut out: Vec<(String, i64)> = bindings
                .into_iter()
                .map(|b| match (b.input, b.output) {
                    (Value::String(k), Value::Record(fields)) => match fields["units"] {
                        Value::Int(ref n) => (k.to_string(), n.to_i64().unwrap()),
                        ref other => panic!("`units` is an Int, got {other:?}"),
                    },
                    other => panic!("expected String to a record, got {other:?}"),
                })
                .collect();
            out.sort();
            out
        };
        let expected = vec![("btc".into(), 2), ("eth".into(), 1)];
        assert_eq!(entries(boxed), expected);
        assert_eq!(entries(struct_of_arrays), expected);
    }

    // ── Tile::Store step-function reads (Stage 2) ─────────────────────────────

    /// Build a `Tile::Store` over `accounts` from `(tick, &[(account, balance)])` write
    /// sets (ticks must be strictly ascending), holding `base` before any of them and
    /// decided through `frontier`.
    ///
    /// `accounts` is the key space, spelled out because it is static: two fragments of
    /// one store hold the same keys whatever either of them has been written, which is
    /// what lets them merge. A fragment that is not the first passes an empty `base`,
    /// the way a store's later tiles carry no base of their own.
    fn store_tile(
        accounts: &[&str],
        base: &[(&str, i64)],
        entries: &[(u64, &[(&str, i64)])],
        frontier: Predicate,
    ) -> Tile {
        let mut written: HashMap<&str, Vec<(u64, i64)>> =
            accounts.iter().map(|a| (*a, Vec::new())).collect();
        for (tick, writes) in entries {
            for (account, balance) in *writes {
                written
                    .get_mut(account)
                    .unwrap_or_else(|| panic!("{account} is not one of this store's keys"))
                    .push((*tick, *balance));
            }
        }
        let state = written
            .into_iter()
            .map(|(account, log)| {
                let tile = Tile::data_function(
                    Tile::from_uints(log.iter().map(|(t, _)| *t).collect()),
                    Box::new(Tile::from_ints(log.iter().map(|(_, b)| *b).collect())),
                    // As `CommitEngine` renders one: complete where the store has decided.
                    frontier.clone(),
                    BitSet::new(),
                );
                (account.into(), tile)
            })
            .collect();
        let base_record = accounts
            .iter()
            .map(|a| {
                let column = match base.iter().find(|(k, _)| k == a) {
                    Some((_, v)) => Tile::from_ints(vec![*v]),
                    None => Tile::from_ints(vec![]),
                };
                ((*a).into(), column)
            })
            .collect();
        let tile = Tile::Store {
            base_tick: None,
            state: Box::new(Tile::record(state)),
            base: Box::new(Tile::record(base_record)),
            // The domain a hand-built store stands over: its change positions, since
            // these fixtures record no carry.
            decided: Box::new(one_row_decided(Tile::from_uints(
                entries.iter().map(|(t, _)| *t).collect(),
            ))),
            frontier: Box::new(one_row_decided(match frontier.as_at_or_below() {
                Some(Value::UInt(w)) => Tile::from_uints(vec![w]),
                _ => Tile::from_uints(vec![]),
            })),
            closures: crate::interpreter::StoreClosures::uniform(false),
            attempts: Vec::new(),
        };
        assert!(validate_tile(&tile), "store_tile built an invalid tile");
        tile
    }

    /// A three-tick store: the seed holds both accounts, tick 1 writes only
    /// `alice`, tick 2 writes only `bob`. Completion through the watermark `w`.
    fn skew_store(w: u64) -> Tile {
        store_tile(
            &["alice", "bob"],
            &[("alice", 100), ("bob", 50)],
            &[(1, &[("alice", 70)]), (2, &[("bob", 40)])],
            Predicate::at_or_below(Value::UInt(w)),
        )
    }

    /// A flat induction store over untagged positions pushes its positions as it decides them; a
    /// store with rows above its positions, and one over a concatenation's tagged positions at
    /// the top or inside a record, holds nothing short of terminal.

    #[test]
    fn store_frontier_reads_watermark_and_terminal() {
        let live = skew_store(2);
        assert_eq!(store_frontier(&live), Some(pos(2)));
        // A terminal store keeps its `at_or_below(w)` watermark (terminality is the
        // separate flag), so `store_frontier` reads `w` directly — even when the
        // watermark is *past the latest change tick* (trailing carries). Here the
        // latest change is at tick 3 but the decided watermark is 5: the frontier is
        // 5, not 3 (the former `True`-reconstruction undercounted to the latest
        // change).
        let done = store_tile(
            &["alice"],
            &[("alice", 100)],
            &[(3, &[("alice", 70)])],
            Predicate::at_or_below(Value::UInt(5)),
        );
        assert_eq!(store_frontier(&done), Some(pos(5)));
        // The decided region spans the trailing carries at ticks 4 and 5 — the frontier
        // is 5, not the latest change tick (3) the former `True`-reconstruction would
        // have given.
        assert_eq!(done.store_change_positions(), vec![pos(3)]);
        // A store that has recorded no change at all is decided wherever its frontier
        // says: the changelog is sparse, so an empty one is a run of carries over the
        // seed. Only an undecided frontier, and a tile that is not a store, have none.
        assert_eq!(
            store_frontier(&store_tile(
                &["alice"],
                &[("alice", 100)],
                &[],
                Predicate::at_or_below(Value::UInt(4))
            )),
            Some(pos(4))
        );
        assert_eq!(
            store_frontier(&store_tile(&["alice"], &[], &[], Predicate::False)),
            None
        );
        assert_eq!(
            store_frontier(&Tile::Scalar(ColumnValue::ints(vec![1]))),
            None
        );
    }

    #[test]
    fn store_value_at_folds_step_interpolation() {
        let s = skew_store(2);
        // `alice`: the seed's 100 below tick 1, 70 from tick 1 on.
        assert_eq!(store_value_at(&s, &pos(0), &acct("alice")), Some(int(100)));
        assert_eq!(store_value_at(&s, &pos(1), &acct("alice")), Some(int(70)));
        assert_eq!(store_value_at(&s, &pos(2), &acct("alice")), Some(int(70)));
        // `bob`: the seed's 50 holds across tick 1 (which wrote only alice), 40 from
        // tick 2.
        assert_eq!(store_value_at(&s, &pos(0), &acct("bob")), Some(int(50)));
        assert_eq!(store_value_at(&s, &pos(1), &acct("bob")), Some(int(50)));
        assert_eq!(store_value_at(&s, &pos(2), &acct("bob")), Some(int(40)));
        // A key outside the store's key space is absent regardless of `t`.
        assert_eq!(store_value_at(&s, &pos(2), &acct("carol")), None);
    }

    #[test]
    fn store_snapshot_at_is_cross_key_consistent() {
        let s = skew_store(2);
        // Each snapshot is a coherent record at one commit time — the property a
        // bank of independent per-key reads (read-skew) cannot guarantee.
        assert_eq!(
            store_snapshot_at(&s, &pos(0)),
            balances(&[("alice", 100), ("bob", 50)])
        );
        assert_eq!(
            store_snapshot_at(&s, &pos(1)),
            balances(&[("alice", 70), ("bob", 50)])
        );
        assert_eq!(
            store_snapshot_at(&s, &pos(2)),
            balances(&[("alice", 70), ("bob", 40)])
        );
    }

    #[test]
    fn store_current_reads_a_live_undecided_store() {
        // The C1 property: `store_current` resolves against the *decided*
        // frontier of a store that is still live (watermark predicate, not the
        // terminal `True`) — where an `ExtractFinal` would hang waiting for
        // termination that never comes.
        let live = skew_store(2);
        assert!(!live.is_terminal(), "watermark store must not be terminal");
        assert_eq!(
            store_current(&live, &acct("alice")),
            Some((pos(2), int(70)))
        );
        assert_eq!(store_current(&live, &acct("bob")), Some((pos(2), int(40))));
        // An undecided store (nothing committed yet) has no current value.
        let undecided = store_tile(&["alice"], &[("alice", 100)], &[], Predicate::False);
        assert_eq!(store_current(&undecided, &acct("alice")), None);
    }

    #[test]
    fn induction_pulls_only_the_missing_positions_and_keeps_items_beyond_a_gap() {
        use crate::interpreter::tile_operators::test_helpers::ProjectionSpy;
        let tiling = Tiling::data_function(Extent::UInt, Tiling::cells(value_extent()));
        let tile = Tile::data_function(
            Tile::from_uints(vec![0, 1, 2]),
            Box::new(Tile::from_ints(vec![10, 20, 30])),
            Predicate::True,
            BitSet::new(),
        );
        let (source, reads, _) = ProjectionSpy::new(tile, tiling);
        let mut pending = DecodedSource::default();
        let point = |k| Predicate::point(Value::UInt(k));
        let sparse = point(0).union(&point(2));
        let first = Projection::admitting(sparse.clone());
        pending.read_new(&source, 0, first.clone(), None).unwrap();
        let key = |k| Path::from(vec![Value::UInt(k)]);
        assert_eq!(
            pending.items.remove(&key(0)),
            Some(Tile::from_ints(vec![10]))
        );
        pending.forget_through(&key(0));
        assert!(pending.read_new(&source, 0, first, Some(&sparse)).is_none());
        let last = pending
            .read_new(&source, 0, Projection::Everything, Some(&sparse))
            .unwrap();
        let reads = reads.read().unwrap();
        assert_eq!(
            reads.len(),
            2,
            "a repeated notification needs no source read"
        );
        assert_eq!(reads[0].whole_keys(), sparse);
        assert_eq!(reads[1].whole_keys(), Predicate::True.minus(&sparse));
        assert!(
            sparse.union(&last.level_statement()).is_true(),
            "the closing read settles the gap and the tail"
        );
        assert_eq!(
            pending.items.keys().cloned().collect::<Vec<_>>(),
            [key(1), key(2)]
        );
        assert_eq!(pending.items[&key(2)], Tile::from_ints(vec![30]));
    }

    #[test]
    fn a_nested_drive_closes_over_a_held_scalar_and_its_later_complement() {
        use crate::interpreter::tile_operators::test_helpers::{NotifyingOp, notify_input};
        let acc = acct("acc");
        let uint = Extent::UInt;
        let pair = Extent::Record(HashMap::from([
            (tuple_field(0), uint.clone()),
            (tuple_field(1), uint.clone()),
        ]));
        let tiling = nested_store_tiling(uint.clone(), uint.clone(), store_values(&["acc"]));
        let mut engines = Engines::unopened(&tiling);
        engines.store_at(&[Value::UInt(0)], &mut || {
            CommitEngine::seeded_at(None, HashMap::from([(acc.clone(), int(0))]))
        });
        let store = ItemSource {
            tile: render_engines(&engines, &tiling, &[Predicate::False, Predicate::False]),
            tiling,
        };
        let (nested, inner) =
            InductionDriver::nested_parts(Arc::new(ItemSource::new(&[100])), Vec::new(), &pair);
        let tiling = Tiling::data_function(
            uint.clone(),
            Tiling::data_function(uint, Tiling::cells(value_extent())),
        );
        let held = Predicate::exactly(&position_path(&[0, 2]));
        let rest = Predicate::True.minus(&held);
        let tile = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::grouped(
                vec![0],
                Tile::from_uints(vec![2]),
                Box::new(Tile::from_ints(vec![10])),
                rest.clone(),
                BitSet::new(),
            )),
            Predicate::True.minus(&Predicate::point(Value::UInt(0))),
            BitSet::new(),
        );
        assert!(tile.is_terminal());
        let (source, news) = NotifyingOp::new(tile, tiling);
        let driver = Arc::new(InductionDriver::new(
            Arc::new(store),
            Arc::new(source),
            Some(nested),
            vec![acc],
            vec![value_extent()],
            value_extent(),
            inner,
            None,
        ));
        let mut reader = driver.clone().subscribe(
            driver.tiling().universal_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );
        let deliver = |keys| notify_input(&news, &Projection::keys_at(CurryLevel::new(1), keys));
        deliver(held);
        assert!(consume_and_read(&mut reader).is_empty());
        deliver(rest);
        let output = consume_and_read(&mut reader);
        assert_eq!(
            output.paths_at(CurryLevel::new(1)),
            [vec![Value::UInt(0), Value::UInt(2)]]
        );
        assert!(
            output.is_terminal(),
            "the two reads cover every position: {output:?}"
        );
    }

    #[test]
    fn settling_an_inner_key_excludes_it_only_in_its_enclosing_row() {
        use crate::interpreter::tile_operators::test_helpers::ProjectionSpy;

        let first = position_path(&[0, 2]);
        let second = position_path(&[1, 2]);
        let known = Predicate::exactly(&first);
        let both = known.union(&Predicate::exactly(&second));
        let tiling = Tiling::data_function(
            Extent::UInt,
            Tiling::data_function(Extent::UInt, Tiling::cells(value_extent())),
        );
        let tile = Tile::data_function(
            Tile::from_uints(vec![0, 1]),
            Box::new(Tile::grouped(
                vec![0, 1],
                Tile::from_uints(vec![2, 2]),
                Box::new(Tile::from_ints(vec![10, 20])),
                both.clone(),
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let (source, reads, _) = ProjectionSpy::new(tile, tiling);
        let mut pending = DecodedSource::default();
        let positions = |keys| Projection::keys_at(CurryLevel::new(1), keys);
        pending
            .read_new(&source, 1, positions(known.clone()), None)
            .unwrap();
        assert_eq!(pending.items.len(), 1);
        pending
            .read_new(&source, 1, positions(both), Some(&known))
            .unwrap();
        let reads = reads.read().unwrap();
        assert!(
            !reads[1].covers_path(&first),
            "a settled path needs no second pull"
        );
        assert!(
            reads[1].covers_path(&second),
            "the other row still needs its item"
        );
        assert_eq!(pending.items[&first], Tile::from_ints(vec![10]));
        assert_eq!(pending.items[&second], Tile::from_ints(vec![20]));
    }

    #[test]
    fn induction_rereads_the_whole_pending_item_when_a_child_arrives() {
        use crate::interpreter::tile_operators::test_helpers::ProjectionSpy;

        let tiling = Tiling::data_function(
            Extent::UInt,
            Tiling::data_function(Extent::UInt, Tiling::cells(value_extent())),
        );
        let item = |keys: Vec<u64>| {
            Tile::data_function(
                Tile::from_uints(keys.clone()),
                Box::new(Tile::from_ints(vec![1; keys.len()])),
                Predicate::False,
                BitSet::new(),
            )
        };
        let delivery = |keys| {
            Tile::data_function(
                Tile::from_uints(vec![2]),
                Box::new(item(keys)),
                Predicate::False,
                BitSet::new(),
            )
        };
        let (source, script) = ProjectionSpy::scripted(delivery(vec![10]), tiling);
        let mut pending = DecodedSource::default();
        let child = |key| {
            Projection::keys_at(
                CurryLevel::new(1),
                Predicate::exactly(&position_path(&[2, key])),
            )
        };
        pending.read_new(&source, 0, child(10), None).unwrap();
        let path = position_path(&[2]);
        assert_eq!(pending.items[&path], item(vec![10]));
        *script.write().unwrap() = delivery(vec![10, 20]);
        pending.read_new(&source, 0, child(20), None).unwrap();
        assert_eq!(
            source.pulled.read().unwrap()[1].whole_keys(),
            Predicate::point(Value::UInt(2)),
            "a child update requests the entire pending position"
        );
        assert_eq!(pending.items[&path], item(vec![10, 20]));
    }

    #[test]
    fn decode_source_paths_skips_deleted_rows() {
        // A `Restrict` marks a row deleted and keeps its key, so the decode is what drops
        // it: the recurrence runs over the positions the source still has.
        let mut deleted = BitSet::new();
        deleted.insert(1);
        let tile = Tile::data_function(
            Tile::from_uints(vec![0, 1, 2]),
            Box::new(Tile::from_ints(vec![10, 20, 30])),
            Predicate::True,
            deleted,
        );
        assert_eq!(
            decode_source_paths(&tile, 1),
            vec![
                (Path::from(vec![Value::UInt(0)]), Tile::from_ints(vec![10])),
                (Path::from(vec![Value::UInt(2)]), Tile::from_ints(vec![30])),
            ],
        );
    }

    #[test]
    fn decode_source_paths_pairs_by_domain_and_sorts() {
        // An async source's domain arrives unordered (it enumerates a set of
        // arrived keys), and the codomain aligns to the domain *column*, not to
        // position. Decoding must pair each item with its actual domain position
        // and sort — otherwise the position-driven driver reads the wrong item at
        // each position.
        let tile = Tile::data_function(
            Tile::from_uints(vec![2, 0, 1]),
            Box::new(Tile::from_ints(vec![30, 10, 20])),
            Predicate::True,
            BitSet::new(),
        );
        // Each item is its own one-row slice of the codomain, so the column order the
        // domain arrived in is gone by the time the driver reads it.
        assert_eq!(
            decode_source_paths(&tile, 1),
            vec![
                (Path::from(vec![Value::UInt(0)]), Tile::from_ints(vec![10])),
                (Path::from(vec![Value::UInt(1)]), Tile::from_ints(vec![20])),
                (Path::from(vec![Value::UInt(2)]), Tile::from_ints(vec![30])),
            ],
            "items must be paired with their domain position and sorted ascending"
        );
    }

    #[test]
    #[should_panic(expected = "merged store fragments share a base tick")]
    fn store_merge_rejects_replaying_a_write_against_its_own_base() {
        let mut engine = CommitEngine::new(balances(&[("alice", 100)]));
        engine.attempt(Proposal {
            snapshot: pos(0),
            reads: HashMap::new(),
            writes: balances(&[("alice", 100)]),
        });
        let tiling = store_tiling(&["alice"]);
        let mut held = engine.render_full_store_tile(&tiling);
        engine.gc_released_prefix(&pos(1));
        held.merge(engine.render_full_store_tile(&tiling));
    }

    #[test]
    #[should_panic(expected = "stays fixed")]
    fn store_merge_rejects_a_changed_seed() {
        let part = |value| {
            store_tile(
                &["alice"],
                &[("alice", value)],
                &[],
                Predicate::at_or_below(Value::UInt(0)),
            )
        };
        part(7).merge(part(8));
    }

    #[test]
    fn store_merge_installs_a_late_seed_without_losing_a_commit() {
        let keys = &["alice", "bob"];
        let mut store = store_tile(
            keys,
            &[("alice", 7)],
            &[(1, &[("alice", 9)])],
            Predicate::at_or_below(Value::UInt(1)),
        );
        store.merge(store_tile(
            keys,
            &[("bob", 8)],
            &[],
            Predicate::at_or_below(Value::UInt(0)),
        ));
        assert_eq!(store_frontier(&store), Some(pos(1)));
        assert_eq!(
            store_value_at(&store, &pos(1), &acct("alice")),
            Some(int(9))
        );
        assert_eq!(store_value_at(&store, &pos(1), &acct("bob")), Some(int(8)));
    }

    #[test]
    fn store_merge_accepts_seeds_in_either_order() {
        let keys = &["alice", "bob"];
        let part = |name, value| {
            store_tile(
                keys,
                &[(name, value)],
                &[],
                Predicate::at_or_below(Value::UInt(0)),
            )
        };
        for (mut left, right) in [
            (part("alice", 7), part("bob", 8)),
            (part("bob", 8), part("alice", 7)),
        ] {
            left.merge(right);
            assert_eq!(store_base_value(&left, &acct("alice")), Some(int(7)));
            assert_eq!(store_base_value(&left, &acct("bob")), Some(int(8)));
        }
    }

    #[test]
    fn store_merge_appends_changes_and_advances_frontier() {
        // Two changelog fragments — a decided prefix and a later commit — merge
        // by appending ticks and unioning the frontier to the larger watermark.
        let mut s = store_tile(
            &["alice", "bob"],
            &[("alice", 100), ("bob", 50)],
            &[(1, &[("alice", 70)])],
            Predicate::at_or_below(Value::UInt(1)),
        );
        s.merge(store_tile(
            &["alice", "bob"],
            &[],
            &[(2, &[("bob", 40)])],
            Predicate::at_or_below(Value::UInt(2)),
        ));
        // The merged changelog reads identically to a store built in one shot
        // (compared semantically — delta cells are `map_to_value` of a `HashMap`,
        // whose binding order is not significant).
        assert_eq!(store_frontier(&s), Some(pos(2)));
        assert_eq!(
            store_snapshot_at(&s, &pos(0)),
            balances(&[("alice", 100), ("bob", 50)])
        );
        assert_eq!(
            store_snapshot_at(&s, &pos(1)),
            balances(&[("alice", 70), ("bob", 50)])
        );
        assert_eq!(
            store_snapshot_at(&s, &pos(2)),
            balances(&[("alice", 70), ("bob", 40)])
        );
        assert_eq!(store_current(&s, &acct("bob")), Some((pos(2), int(40))));
    }

    #[test]
    fn validate_tile_rejects_malformed_store() {
        // Built as literals: `Tile::data_function` validates what it builds, so a malformed
        // changelog cannot be constructed through it.
        let log = |ticks: Vec<u64>, values: Vec<i64>| Tile::DataFunction {
            row_starts: vec![0],
            domain: Box::new(Tile::from_uints(ticks)),
            codomain: Box::new(Tile::from_ints(values)),
            domain_predicate: Predicate::False,
            deleted: BitSet::new(),
            keys_follow_beneath: crate::interpreter::tiling::KeysFollow::Unstated,
        };
        let store = |state: Tile| Tile::Store {
            base_tick: None,
            state: Box::new(state),
            base: Box::new(Tile::record(HashMap::new())),
            decided: Box::new(one_row_decided(Tile::from_uints(vec![]))),
            frontier: Box::new(one_row_decided(Tile::from_uints(vec![]))),
            closures: crate::interpreter::StoreClosures::uniform(false),
            attempts: Vec::new(),
        };
        let one_key = |log: Tile| store(Tile::record(HashMap::from([("a".into(), log)])));
        // Non-ascending change ticks.
        assert!(!validate_tile(&one_key(log(vec![2, 1], vec![1, 2]))));
        // More values than ticks to hold them.
        assert!(!validate_tile(&one_key(log(vec![0], vec![1, 2]))));
        // A state that is not a record of changelogs.
        assert!(!validate_tile(&store(Tile::from_ints(vec![1]))));
        // A position decided above the frontier, and one decided with no frontier at all.
        let decided_through = |decided: Vec<u64>, frontier: Vec<u64>| Tile::Store {
            base_tick: None,
            state: Box::new(Tile::record(HashMap::new())),
            base: Box::new(Tile::record(HashMap::new())),
            decided: Box::new(one_row_decided(Tile::from_uints(decided))),
            frontier: Box::new(one_row_decided(Tile::from_uints(frontier))),
            closures: crate::interpreter::StoreClosures::uniform(false),
            attempts: Vec::new(),
        };
        assert!(validate_tile(&decided_through(vec![0, 1], vec![1])));
        assert!(!validate_tile(&decided_through(vec![0, 2], vec![1])));
        assert!(!validate_tile(&decided_through(vec![0], vec![])));
    }
    /// Two memo'd readers of one cyclic store both end at the final state, in whichever
    /// order they are pulled.
    ///
    /// Two memo readers of a dispatched cycle observe the same final snapshot regardless of
    /// which reader queries it first.
    #[rstest]
    #[case::laggard_first(true)]
    #[case::leader_first(false)]
    fn both_memo_readers_of_one_cycle_reach_the_final_state(#[case] laggard_first: bool) {
        let (mut fan, acc) = induction_cycle(&[1, 2, 3], i64::MIN, 0); // unconditional
        let mut cx = SubscribeContext::new();
        let subscribe = |cx: &mut SubscribeContext| {
            let reader = StoreDenseRead::new(fan.slot(), acc.clone(), value_extent(), true);
            let memo = Arc::new(Memo::new(Arc::new(reader)));
            let guard = memo.tiling().universal_guard();
            memo.clone().subscribe(guard, Box::new(|| {}), cx)
        };
        let mut lagging = subscribe(&mut cx);
        let mut leading = subscribe(&mut cx);

        // Both readers pull each lap, in the order under test, until the one pulled
        // second closes the cycle.
        fan.run();
        let mut closing = consume_and_read(&mut leading);
        for _ in 0..MAX_CYCLE_PULLS {
            if closing.is_terminal() {
                break;
            }

            if laggard_first {
                let _ = consume_and_read(&mut lagging);
                closing = consume_and_read(&mut leading);
            } else {
                closing = consume_and_read(&mut leading);
                let _ = consume_and_read(&mut lagging);
            }
        }
        assert!(closing.is_terminal(), "the closing reader converged");

        // The sibling now gets only what the runtime would deliver — no further pull of
        // the other reader to drive the cycle on its behalf.
        let mut lagged = consume_and_read(&mut lagging);
        for _ in 0..MAX_CYCLE_PULLS {
            if lagged.is_terminal() {
                break;
            }

            lagged = consume_and_read(&mut lagging);
        }
        assert_eq!(
            dense_values(&lagged),
            vec![1, 3, 6],
            "the sibling answered a pre-final cache the closing pull left it holding"
        );
    }

    /// The `Int` codomain of a dense read, in domain order.
    fn dense_values(tile: &Tile) -> Vec<i64> {
        let Tile::DataFunction { codomain, .. } = tile else {
            panic!("dense read is a Function");
        };
        let col @ Tile::Scalar(_) = codomain.as_ref() else {
            panic!("dense read codomain is a scalar column");
        };
        (0..col.len())
            .map(|i| match col.index_at(i) {
                Value::Int(v) => v.to_i64().unwrap(),
                other => panic!("unexpected dense value {other:?}"),
            })
            .collect()
    }

    /// A `Memo` over a dense read of a *live* store must never cache a value the
    /// store has not decided yet.
    ///
    /// The composition is the hazard: `Memo` merges each pull's tile and then
    /// *releases* what it merged, and the dense read forwards that release to its
    /// trigger — so a position emitted once is never offered again. If the read
    /// emitted undecided positions, the very first pull would hand over every
    /// position folded to the seed, the `Memo` would latch those, and the store
    /// going terminal later would publish the stale cache as complete. The store
    /// advances one position per pull, so nothing else prevents that.
    #[test]
    fn a_memo_over_a_live_dense_read_caches_only_decided_positions() {
        let (mut fan, acc) = induction_cycle(&[1, 2, 3], i64::MIN, 0); // unconditional
        let reader = StoreDenseRead::new(fan.slot(), acc, value_extent(), true);
        let memo = Arc::new(Memo::new(Arc::new(reader)));
        let guard = memo.tiling().universal_guard();
        let mut cx = SubscribeContext::new();
        let mut producer = memo.clone().subscribe(guard, Box::new(|| {}), &mut cx);
        fan.run();
        let tile = consume_and_read(&mut producer);
        assert!(tile.is_terminal(), "the dispatched fixture finishes");
        let Tile::DataFunction { codomain, .. } = &tile else {
            panic!("dense read is a Function");
        };
        let col @ Tile::Scalar(_) = codomain.as_ref() else {
            panic!("dense read codomain is a scalar column");
        };
        let got: Vec<i64> = (0..col.len())
            .map(|i| match col.index_at(i) {
                Value::Int(v) => v.to_i64().unwrap(),
                other => panic!("unexpected dense value {other:?}"),
            })
            .collect();
        assert_eq!(
            got,
            vec![1, 3, 6],
            "the memo cached partially-decided folds instead of the accumulator"
        );
    }

    /// A fixture whose tile the test changes between pulls.
    struct SharedSource {
        tiling: Tiling,
        tile: Arc<RwLock<Tile>>,
    }
    struct SharedSourceProducer {
        base: ProducerBase,
        tile: Arc<RwLock<Tile>>,
    }
    impl TileOperator for SharedSource {
        fn visit_inputs(&self, _visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {}
        fn tiling(&self) -> &Tiling {
            &self.tiling
        }
        fn subscribe(
            self: Arc<Self>,
            _intent_guard: TileGuard,
            consumer: Box<dyn Consumer>,
            _cx: &mut SubscribeContext,
        ) -> Box<dyn TileProducer> {
            crate::interpreter::dispatcher::notify_for_test(&*consumer, &Projection::Everything);
            Box::new(SharedSourceProducer {
                base: ProducerBase::unowned(SharedSourceProducer::alloc_id(), &self.tiling),
                tile: self.tile.clone(),
            })
        }
    }
    impl TileProducer for SharedSourceProducer {
        fn base(&self) -> &ProducerBase {
            &self.base
        }
        fn base_mut(&mut self) -> &mut ProducerBase {
            &mut self.base
        }
        fn get_impl(&self, _projection_guard: TileGuard) -> Tile {
            honoring_release(
                &self
                    .tile
                    .read()
                    .unwrap_or_else(std::sync::PoisonError::into_inner),
                &self.obsolete_guard(),
            )
        }
        fn release_impl(&self, _obsolete_guard: TileGuard) {}
    }

    fn position_path(components: &[u64]) -> Path {
        Path::from(
            components
                .iter()
                .map(|c| Value::UInt(*c))
                .collect::<Vec<_>>(),
        )
    }

    fn row_folded(folded: &Predicate, row: &[u64]) -> bool {
        folded.contains_path(&row.iter().map(|c| Value::UInt(*c)).collect::<Vec<_>>())
    }

    /// A delivered path at or below the cursor is a position the drive already emitted that the
    /// source has not yet dropped, so it keeps no row unfolded.
    #[test]
    fn a_stale_delivered_path_at_or_below_the_cursor_is_not_undecided() {
        let emitted = position_path(&[0, 2]);
        let delivered = [
            position_path(&[0, 1]),
            position_path(&[0, 2]),
            position_path(&[1, 0]),
        ];
        let positions = unissued_positions(delivered.iter(), Some(&emitted));
        assert_eq!(positions, [&position_path(&[1, 0])]);
        let folded = rows_without_pending_positions(0, &positions);
        assert!(row_folded(&folded, &[0]) && !row_folded(&folded, &[1]));
    }

    /// A row with no position under it is folded, at every level, and with no position at
    /// all every row is.
    #[test]
    fn a_row_with_no_position_under_it_is_folded() {
        let delivered = [position_path(&[1, 4, 0])];
        let positions = unissued_positions(delivered.iter(), None);
        let level0 = rows_without_pending_positions(0, &positions);
        assert!(row_folded(&level0, &[0]) && !row_folded(&level0, &[1]));
        let level1 = rows_without_pending_positions(1, &positions);
        assert!(
            row_folded(&level1, &[1, 3]),
            "a sibling row at the level below"
        );
        assert!(
            row_folded(&level1, &[0, 4]),
            "the same key under another enclosing row"
        );
        assert!(!row_folded(&level1, &[1, 4]));
        let none = unissued_positions(std::iter::empty(), None);
        assert!(row_folded(&rows_without_pending_positions(0, &none), &[7]));
        assert!(row_folded(
            &rows_without_pending_positions(1, &none),
            &[7, 7]
        ));
    }

    #[test]
    fn recovery_waits_for_the_source_to_restate_the_unreleased_part_of_a_row() {
        // All of row 0 and the first position of row 1 have been consumed. Before the
        // crash the driver knew every position of row 1, but its source may restore behind it.
        let released = domain_prefix_over(vec![Value::UInt(1), Value::UInt(0)], &[]);
        let complete = released_completion(&released, 1).unwrap();
        assert!(
            complete[0].contains(&Value::UInt(0)),
            "the earlier released row stays closed"
        );
        assert!(
            !complete[0].contains(&Value::UInt(1)),
            "an empty read cannot finish the partial row"
        );
        assert!(
            complete[1].contains_path(&position_path(&[1, 0])),
            "the emitted position stays decided"
        );
        assert!(
            !complete[1].contains_path(&position_path(&[1, 1])),
            "the next position needs redelivery"
        );
    }

    #[test]
    fn recovery_keeps_a_whole_row_released_in_overlapping_parts() {
        let first = Predicate::at_or_below(Value::UInt(1));
        let second = Predicate::point(Value::UInt(1)).union(&Predicate::point(Value::UInt(2)));
        let zero = Predicate::point(Value::UInt(0));
        let keys = Predicate::qualified(first, zero.clone())
            .union(&Predicate::qualified(second, Predicate::True.minus(&zero)));
        let release =
            CurryLevel::new(1).wrap_guard(TileGuard::Function(FunctionGuard::Domain(keys)));
        let complete = released_completion(&release, 1).unwrap();
        assert_eq!(
            complete[0],
            Predicate::point(Value::UInt(1)),
            "only row 1 was released at every child key"
        );
    }

    /// A source that delivered row 1 before row 0 leaves row 1 unfolded and has no say about
    /// row 0, which the source's own completeness decides.
    #[test]
    fn an_out_of_order_delivery_leaves_only_the_delivered_row_unfolded() {
        let delivered = [position_path(&[1, 0]), position_path(&[1, 1])];
        let positions = unissued_positions(delivered.iter(), None);
        let folded = rows_without_pending_positions(0, &positions);
        assert!(row_folded(&folded, &[0]) && !row_folded(&folded, &[1]));
    }

    #[test]
    fn a_flat_window_keeps_absolute_positions_and_completion_after_reclamation() {
        let mut window = DriverWindow::new(
            Extent::UInt,
            None,
            vec![],
            Tiling::cells(value_extent()),
            None,
        );
        for key in [2, 5, 8] {
            window.push(
                vec![],
                Tile::from_ints(vec![1]),
                None,
                None,
                DriverKey::Induction(pos(key)),
            );
        }
        let release =
            |key| TileGuard::Function(FunctionGuard::Domain(Predicate::point(Value::UInt(key))));
        window.reclaim(&TileGuard::Or(vec![release(2), release(8)]));
        let rendered = window.render(false, &[], &Predicate::False);
        assert_eq!(
            rendered.paths_at(CurryLevel::OUTERMOST),
            vec![vec![Value::UInt(5)]]
        );
        window.reclaim(&release(5));
        assert_eq!(window.held_values(), 0);
        let empty = window.render(false, &[], &Predicate::False);
        assert_eq!(
            empty.level_statement(),
            Predicate::at_or_below(Value::UInt(8)),
            "reclaiming every row preserves the emitted prefix"
        );
    }

    #[test]
    fn releasing_one_attempt_preserves_the_retry_of_the_same_item() {
        let uint = Extent::UInt;
        let mut window = DriverWindow::new(
            attempt_domain(&uint),
            None,
            vec![],
            Tiling::cells(value_extent()),
            Some(uint),
        );
        for step in 0..2 {
            window.push(
                vec![],
                Tile::from_ints(vec![1]),
                None,
                None,
                DriverKey::Attempt(AttemptKey {
                    step,
                    item: pos(7),
                    tick: step + 10,
                }),
            );
        }
        window.reclaim(&TileGuard::Function(FunctionGuard::Domain(attempt_prefix(
            0,
        ))));
        assert_eq!(window.attempt_rows().len(), 1);
        let rendered = window.render(false, &[], &Predicate::False);
        assert_eq!(
            newest_body_position(&rendered),
            Some(attempt_key(1, &pos(7), &pos(11)))
        );
    }

    #[test]
    fn a_nested_window_keeps_one_enclosing_value_until_its_last_position_leaves() {
        let uint = Extent::UInt;
        let mut window = DriverWindow::new(
            uint.clone(),
            Some(NestedBody {
                rows: vec![uint],
                param: Tiling::cells(value_extent()),
            }),
            vec![],
            Tiling::cells(value_extent()),
            None,
        );
        let push = |window: &mut DriverWindow, row, at, value| {
            window.push(
                vec![],
                Tile::from_ints(vec![1]),
                Some(Tile::from_ints(vec![value])),
                Some(position_path(&[row])),
                DriverKey::Induction(pos(at)),
            );
        };
        push(&mut window, 0, 2, 10);
        push(&mut window, 0, 5, 10);
        push(&mut window, 1, 2, 20);
        assert_eq!(
            window.held_values(),
            5,
            "three items share two enclosing values"
        );
        let bytes = checkpoint::encode("groups", &window.rows);
        window.rows = checkpoint::decode("groups", &bytes);
        let render = |window: &DriverWindow| {
            let tile = window.render(false, &[Predicate::False], &Predicate::False);
            let Tile::Record { fields, .. } = tile.values_at(CurryLevel::new(2)) else {
                panic!("a nested body pairs the enclosing parameter with its slots")
            };
            fields[&tuple_field(0)].clone()
        };
        let pair = |values, positions| {
            Tile::record(HashMap::from([
                (tuple_field(0), Tile::from_ints(values)),
                (tuple_field(1), Tile::from_uints(positions)),
            ]))
        };
        assert_eq!(render(&window), pair(vec![10, 10, 20], vec![2, 5, 2]));
        for at in [2, 5] {
            let key = Predicate::exactly(&position_path(&[0, at]));
            window.reclaim(
                &CurryLevel::new(1).wrap_guard(TileGuard::Function(FunctionGuard::Domain(key))),
            );
            if at == 2 {
                assert_eq!(render(&window), pair(vec![10, 20], vec![5, 2]));
            }
        }
        let rendered = window.render(false, &[Predicate::False], &Predicate::False);
        assert_eq!(
            rendered.paths_at(CurryLevel::OUTERMOST),
            [vec![Value::UInt(0)], vec![Value::UInt(1)]],
            "an empty group still owes its outer key"
        );
        assert_eq!(
            window.held_values(),
            2,
            "only the second group holds values"
        );
        assert_eq!(render(&window), pair(vec![20], vec![2]));
    }

    /// A nested drive stays in a row until the source calls it complete: a position the row
    /// gains after the drive left it would be below the cursor and never run.
    #[test]
    fn a_nested_drive_stays_in_a_row_until_it_is_complete() {
        let acc = acct("acc");
        let uint = Extent::UInt;
        let pair_extent = Extent::Record(HashMap::from([
            (tuple_field(0), uint.clone()),
            (tuple_field(1), uint.clone()),
        ]));
        // The curried source: rows 0 and 1, one position each, no row complete yet.
        let source_of = |row0: Vec<u64>, items0: Vec<i64>| {
            let n0 = row0.len();
            let mut positions = row0;
            positions.push(0);
            let mut items = items0;
            items.push(10);
            Tile::data_function(
                Tile::from_uints(vec![0, 1]),
                Box::new(Tile::grouped(
                    vec![0, n0],
                    Tile::from_uints(positions),
                    Box::new(Tile::from_ints(items)),
                    Predicate::False,
                    BitSet::new(),
                )),
                Predicate::False,
                BitSet::new(),
            )
        };
        let source_tiling = Tiling::data_function(
            uint.clone(),
            Tiling::data_function(uint.clone(), Tiling::cells(value_extent())),
        );
        let source = Arc::new(RwLock::new(source_of(vec![0], vec![1])));
        let store_tiling = nested_store_tiling(uint.clone(), uint.clone(), store_values(&["acc"]));
        let mut engines = Engines::unopened(&store_tiling);
        // Row 1 opens first. Its seed must neither supply row 0 nor hide its decision.
        engines.store_at(&[Value::UInt(1)], &mut || {
            CommitEngine::seeded_at(None, HashMap::from([(acc.clone(), int(99))]))
        });
        engines.store_at(&[Value::UInt(0)], &mut || {
            CommitEngine::seeded_at(None, HashMap::from([(acc.clone(), int(0))]))
        });
        let render =
            |e: &Engines| render_engines(e, &store_tiling, &[Predicate::False, Predicate::False]);
        let store = Arc::new(RwLock::new(render(&engines)));
        let (nested, inner) = InductionDriver::nested_parts(
            Arc::new(SharedSource {
                tiling: Tiling::data_function(uint.clone(), Tiling::cells(value_extent())),
                tile: Arc::new(RwLock::new(Tile::data_function(
                    Tile::from_uints(vec![0, 1]),
                    Box::new(Tile::from_ints(vec![100, 200])),
                    Predicate::True,
                    BitSet::new(),
                ))),
            }),
            Vec::new(),
            &pair_extent,
        );
        let driver = Arc::new(InductionDriver::new(
            Arc::new(SharedSource {
                tiling: store_tiling.clone(),
                tile: store.clone(),
            }),
            Arc::new(SharedSource {
                tiling: source_tiling,
                tile: source.clone(),
            }),
            Some(nested),
            vec![acc.clone()],
            vec![value_extent()],
            value_extent(),
            inner,
            None,
        ));
        let g = driver.tiling().universal_guard();
        let mut cx = SubscribeContext::new();
        let mut producer = driver.clone().subscribe(g, Box::new(|| {}), &mut cx);
        let emitted = |t: &Tile| -> Vec<Vec<Value>> {
            decided_paths(t)
                .into_iter()
                .map(|(p, _)| p.to_vec())
                .collect()
        };
        let first = consume_and_read(&mut producer);
        assert_eq!(emitted(&first), vec![vec![Value::UInt(0), Value::UInt(0)]]);
        // The store decides (0, 0).
        engines
            .store_at(&[Value::UInt(0)], &mut || {
                CommitEngine::seeded_at(None, HashMap::from([(acc.clone(), int(0))]))
            })
            .step(pos(0), Some(HashMap::from([(acc.clone(), int(1))])));
        *store
            .write()
            .unwrap_or_else(std::sync::PoisonError::into_inner) = render(&engines);

        assert_eq!(
            frontier_path(&render(&engines)),
            Some(Path::from(vec![Value::UInt(0), Value::UInt(0)]))
        );
        let selected = row_store(render(&engines), &[Value::UInt(0)]).unwrap();
        assert_eq!(store_value_now(&selected, &acc), Some(int(1)));
        let second = consume_and_read(&mut producer);
        let paths = emitted(&second);
        assert!(
            !paths.contains(&vec![Value::UInt(1), Value::UInt(0)]),
            "the drive entered row 1 while the source had not called row 0 complete: {paths:?}"
        );
    }

    /// A nested drive leaves a row the source states through its last position, though no
    /// statement of the row is `True`: over the inner extent `0..2`, row 0 states positions 0 and
    /// 1 complete, and once the store decides both the drive enters row 1.
    #[test]
    fn a_nested_drive_leaves_a_row_stated_through_its_last_position() {
        let acc = acct("acc");
        let uint = Extent::UInt;
        let positions = Extent::uint_range(2);
        let pair_extent = Extent::Record(HashMap::from([
            (tuple_field(0), uint.clone()),
            (tuple_field(1), positions.clone()),
        ]));
        let row_0 = Predicate::point(Value::UInt(0));
        // Row 0 holds positions 0 and 1 and states both; row 1 holds position 0 and states none.
        let source = Arc::new(RwLock::new(Tile::data_function(
            Tile::from_uints(vec![0, 1]),
            Box::new(Tile::grouped(
                vec![0, 2],
                Tile::from_indices(vec![0, 1, 0]),
                Box::new(Tile::from_ints(vec![1, 2, 10])),
                Predicate::qualified(row_0.clone(), Predicate::at_or_below(Value::index(1))),
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        )));
        let source_tiling = Tiling::data_function(
            uint.clone(),
            Tiling::data_function(positions.clone(), Tiling::cells(value_extent())),
        );
        let store_tiling =
            nested_store_tiling(uint.clone(), positions.clone(), store_values(&["acc"]));
        let mut engines = Engines::unopened(&store_tiling);
        // Row 1 opens first. Its seed must neither supply row 0 nor hide its decision.
        engines.store_at(&[Value::UInt(1)], &mut || {
            CommitEngine::seeded_at(None, HashMap::from([(acc.clone(), int(99))]))
        });
        engines.store_at(&[Value::UInt(0)], &mut || {
            CommitEngine::seeded_at(None, HashMap::from([(acc.clone(), int(0))]))
        });
        let render =
            |e: &Engines| render_engines(e, &store_tiling, &[Predicate::False, Predicate::False]);
        let store = Arc::new(RwLock::new(render(&engines)));
        let (nested, inner) = InductionDriver::nested_parts(
            Arc::new(SharedSource {
                tiling: Tiling::data_function(uint.clone(), Tiling::cells(value_extent())),
                tile: Arc::new(RwLock::new(Tile::data_function(
                    Tile::from_uints(vec![0, 1]),
                    Box::new(Tile::from_ints(vec![100, 200])),
                    Predicate::True,
                    BitSet::new(),
                ))),
            }),
            Vec::new(),
            &pair_extent,
        );
        let driver = Arc::new(InductionDriver::new(
            Arc::new(SharedSource {
                tiling: store_tiling.clone(),
                tile: store.clone(),
            }),
            Arc::new(SharedSource {
                tiling: source_tiling,
                tile: source.clone(),
            }),
            Some(nested),
            vec![acc.clone()],
            vec![value_extent()],
            value_extent(),
            inner,
            None,
        ));
        let g = driver.tiling().universal_guard();
        let mut cx = SubscribeContext::new();
        let mut producer = driver.clone().subscribe(g, Box::new(|| {}), &mut cx);
        let emitted = |t: &Tile| -> Vec<Vec<Value>> {
            decided_paths(t)
                .into_iter()
                .map(|(p, _)| p.to_vec())
                .collect()
        };
        // The store decides each position of row 0 the drive emits.
        for position in 0..2 {
            let paths = emitted(&consume_and_read(&mut producer));
            assert!(
                paths.contains(&vec![Value::UInt(0), Value::index(position)]),
                "the drive emits position {position} of row 0: {paths:?}"
            );
            engines
                .store_at(&[Value::UInt(0)], &mut || {
                    CommitEngine::seeded_at(None, HashMap::from([(acc.clone(), int(0))]))
                })
                .step(
                    Position::new(Value::index(position)),
                    Some(HashMap::from([(acc.clone(), int(1))])),
                );
            *store
                .write()
                .unwrap_or_else(std::sync::PoisonError::into_inner) = render(&engines);
        }
        let paths = emitted(&consume_and_read(&mut producer));
        assert!(
            paths.contains(&vec![Value::UInt(1), Value::index(0)]),
            "the drive enters row 1 once row 0 is stated through its last position: {paths:?}"
        );
    }

    /// A reseed holding a collection still arriving is not yet a value, so the position
    /// entering its row waits for it, as a row whose seed has not arrived does, rather than
    /// handing the body part of a collection.
    #[test]
    fn a_nested_drive_waits_for_a_reseed_still_arriving() {
        let acc = acct("acc");
        let uint = Extent::UInt;
        let pair_extent = Extent::Record(HashMap::from([
            (tuple_field(0), uint.clone()),
            (tuple_field(1), uint.clone()),
        ]));
        // One row, one position, the row complete.
        let source = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::grouped(
                vec![0],
                Tile::from_uints(vec![0]),
                Box::new(Tile::from_ints(vec![10])),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let source_tiling = Tiling::data_function(
            uint.clone(),
            Tiling::data_function(uint.clone(), Tiling::cells(value_extent())),
        );
        let enclosing_tiling = Tiling::data_function(uint.clone(), Tiling::cells(value_extent()));
        let enclosing = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::from_ints(vec![100])),
            Predicate::True,
            BitSet::new(),
        );
        // Row 0's reseed is a collection whose keys are still open: no level calls it
        // complete, the row's own included, since completeness closes downward.
        let reseed = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::grouped(
                vec![0],
                Tile::from_uints(vec![0]),
                Box::new(Tile::from_ints(vec![1])),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        assert!(decode_row_seeds(&reseed, 1).is_empty());
        let store_tiling = nested_store_tiling(uint.clone(), uint.clone(), store_values(&["acc"]));
        let engines = Engines::unopened(&store_tiling);
        let store = render_engines(
            &engines,
            &store_tiling,
            &[Predicate::False, Predicate::False],
        );
        let (nested, inner) = InductionDriver::nested_parts(
            Arc::new(SharedSource {
                tiling: enclosing_tiling,
                tile: Arc::new(RwLock::new(enclosing)),
            }),
            Vec::new(),
            &pair_extent,
        );
        let driver = Arc::new(InductionDriver::new(
            Arc::new(SharedSource {
                tiling: store_tiling.clone(),
                tile: Arc::new(RwLock::new(store)),
            }),
            Arc::new(SharedSource {
                tiling: source_tiling,
                tile: Arc::new(RwLock::new(source)),
            }),
            Some(nested),
            vec![acc],
            vec![value_extent()],
            value_extent(),
            inner,
            None,
        ));
        let g = driver.tiling().universal_guard();
        let mut cx = SubscribeContext::new();
        let mut producer = driver.clone().subscribe(g, Box::new(|| {}), &mut cx);
        let first = consume_and_read(&mut producer);
        assert!(
            decided_paths(&first).is_empty(),
            "the drive ran a position whose reseed is part of a collection: {first:?}"
        );
    }

    /// A seed stand-in counting its pulls and recording what it was released.
    struct CountingSeed {
        tiling: Tiling,
        value: Value,
        gets: Arc<RwLock<usize>>,
        released: Arc<RwLock<Vec<TileGuard>>>,
    }
    struct CountingSeedProducer {
        base: ProducerBase,
        value: Value,
        gets: Arc<RwLock<usize>>,
        released: Arc<RwLock<Vec<TileGuard>>>,
    }
    impl TileOperator for CountingSeed {
        fn visit_inputs(&self, _visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {}
        fn tiling(&self) -> &Tiling {
            &self.tiling
        }
        fn subscribe(
            self: Arc<Self>,
            _intent_guard: TileGuard,
            _consumer: Box<dyn Consumer>,
            _cx: &mut SubscribeContext,
        ) -> Box<dyn TileProducer> {
            Box::new(CountingSeedProducer {
                base: ProducerBase::unowned(CountingSeedProducer::alloc_id(), &self.tiling),
                value: self.value.clone(),
                gets: self.gets.clone(),
                released: self.released.clone(),
            })
        }
    }
    impl TileProducer for CountingSeedProducer {
        fn base(&self) -> &ProducerBase {
            &self.base
        }
        fn base_mut(&mut self) -> &mut ProducerBase {
            &mut self.base
        }
        fn get_impl(&self, _projection_guard: TileGuard) -> Tile {
            *self
                .gets
                .write()
                .unwrap_or_else(std::sync::PoisonError::into_inner) += 1;
            if self.obsolete_guard().is_universal() {
                return self.tiling().empty_tile();
            }
            Tile::single(self.value.clone())
        }
        fn release_impl(&self, obsolete_guard: TileGuard) {
            self.released
                .write()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .push(obsolete_guard);
        }
    }

    type Counters = (Arc<RwLock<usize>>, Arc<RwLock<Vec<TileGuard>>>);

    fn counting_seed(init: i64) -> (CountingSeed, Counters) {
        let gets = Arc::new(RwLock::new(0));
        let released = Arc::new(RwLock::new(Vec::new()));
        (
            CountingSeed {
                tiling: Tiling::cells(value_extent()),
                value: int(init),
                gets: gets.clone(),
                released: released.clone(),
            },
            (gets, released),
        )
    }

    /// A flat induction store reads its seed once, when it opens, and releases it there.
    #[test]
    fn an_open_induction_store_reads_and_releases_its_seed_once() {
        let items = [1, 2, 3, 4, 5, 6];
        let acc = acct("acc");
        let (seed, (gets, released)) = counting_seed(0);
        let store = InductionStore::new(
            vec![(acc.clone(), Arc::new(seed))],
            vec![acc.clone()],
            Vec::new(),
            full_store_tiling(
                Extent::uint_range(uint_of_row(items.len())),
                store_values(&["acc"]),
            ),
            None,
        );
        let set_body = store.body_input_setter();
        let fan = Arc::new(FanOut::new_cyclic(Arc::new(store)));
        let driver = InductionDriver::new(
            fan.slot(),
            Arc::new(ItemSource::list(&items)),
            None,
            vec![acc.clone()],
            vec![value_extent()],
            value_extent(),
            Extent::uint_range(uint_of_row(items.len())),
            None,
        );
        set_body(Arc::new(AddIfBody::new(Arc::new(driver), i64::MIN, "acc")));
        let op = fan.slot();
        let guard = op.tiling().universal_guard();
        let mut cx = SubscribeContext::new();
        let producer = op.clone().subscribe(guard, Box::new(|| {}), &mut cx);
        step_induction(
            &fan,
            &Extent::uint_range(uint_of_row(items.len())),
            0..items.len() as u64,
        );
        let gets_at_open = *gets
            .read()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        for _ in 0..4 {
            assert!(
                producer
                    .get(producer.tiling().universal_guard())
                    .is_terminal()
            );
        }
        assert_eq!(
            *gets
                .read()
                .unwrap_or_else(std::sync::PoisonError::into_inner),
            gets_at_open,
            "snapshot reads never read the seed again"
        );
        assert!(
            !released
                .read()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .is_empty(),
            "the seed is released after opening"
        );
    }

    /// A seed whose outer keys follow a complete inner level is the whole value although its outer
    /// predicate states no key complete (`Tile::is_terminal`), so the store opens on it at the
    /// first attempt and stays open at the second. A seed whose inner level is still open, or
    /// whose outer keys do not follow the inner level, keeps the store waiting at both attempts.
    #[test]
    fn a_seed_whose_keys_follow_a_complete_level_opens_the_store() {
        use crate::interpreter::tile_operators::test_helpers::NotifyingOp;
        use crate::interpreter::tiling::KeysFollow;
        let tiling = Tiling::data_function(
            Extent::UInt,
            Tiling::data_function(Extent::UInt, Tiling::cells(value_extent())),
        );
        let seed = |inner: Predicate, follow: KeysFollow| {
            Tile::data_function(
                Tile::from_uints(vec![0]),
                Box::new(Tile::data_function(
                    Tile::from_uints(vec![0, 1]),
                    Box::new(Tile::from_ints(vec![10, 20])),
                    inner,
                    BitSet::new(),
                )),
                Predicate::False,
                BitSet::new(),
            )
            .with_keys_follow(CurryLevel::new(0), follow)
        };
        let opens = |tile: Tile| -> [bool; 2] {
            let (op, _) = NotifyingOp::new(tile, tiling.clone());
            let store = Arc::new(CommitOperator::with_seed_ops(
                vec![(acct("xs"), Arc::new(op))],
                HashMap::from([(SmolStr::new("xs"), tiling.clone())]),
                Vec::new(),
                Vec::new(),
            ));
            let producer = store.clone().subscribe(
                store.tiling().universal_guard(),
                Box::new(|| {}),
                &mut SubscribeContext::new(),
            );
            let store = producer
                .as_transaction_store()
                .expect("a transaction store");
            let mut state = store
                .state
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            std::array::from_fn(|_| {
                state.install_seeds();
                state.seeded()
            })
        };
        assert_eq!(
            opens(seed(Predicate::True, KeysFollow::Follows)),
            [true, true]
        );
        assert_eq!(
            opens(seed(
                Predicate::at_or_below(Value::UInt(1)),
                KeysFollow::Follows
            )),
            [false, false],
            "an open inner level keeps the seed undecided"
        );
        assert_eq!(
            opens(seed(Predicate::True, KeysFollow::DoesNot)),
            [false, false],
            "outer keys that do not follow the inner level leave the outer level open"
        );
    }

    #[test]
    fn a_concrete_commit_seed_is_readable_when_the_cycle_is_attached() {
        let op = CommitOperator::new(
            balances(&[("acc", 7)]),
            store_values(&["acc"]),
            Vec::new(),
            Vec::new(),
        );
        let fan = Arc::new(FanOut::new_cyclic(Arc::new(op)));
        let reader = fan.slot();
        let guard = reader.tiling().universal_guard();
        let _producer = reader.subscribe(guard, Box::new(|| {}), &mut SubscribeContext::new());
        let snapshot = fan
            .cached_tile()
            .expect("a cyclic store publishes its opening snapshot");
        assert_eq!(store_value_now(&snapshot, &acct("acc")), Some(int(7)));
        assert!(snapshot.is_terminal(), "no writer can change the seed");
    }

    /// A commit store releases its seed stream once it has opened on it.
    #[test]
    fn an_open_commit_store_releases_its_seed() {
        let acc = acct("acc");
        let (seed, (gets, released)) = counting_seed(7);
        let op = CommitOperator::with_seed_ops(
            vec![(acc.clone(), Arc::new(seed))],
            store_values(&["acc"]),
            Vec::new(),
            Vec::new(),
        );
        let fan = Arc::new(FanOut::new_cyclic(Arc::new(op)));
        let reader = fan.slot();
        let mut producer = reader.clone().subscribe(
            reader.tiling().universal_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );
        consume_input(&fan, 0, proposal_input_tiling(0).universal_guard());
        let last = producer.read_in_pipeline(producer.tiling().universal_guard());
        assert!(last.is_terminal(), "a store with no writers is terminal");
        assert_eq!(store_value_now(&last, &acc), Some(int(7)));
        assert!(
            *gets
                .read()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                > 0
        );
        assert!(
            !released
                .read()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .is_empty(),
            "the seed is released after opening"
        );
    }

    /// A reclaim takes the prefix of decided positions the meet covers and stops at the
    /// first it does not: a reader that released positions 0 and 2 still reads 1.
    #[test]
    fn a_reclaim_stops_at_the_first_position_still_read() {
        let (mut fan, _acc) = induction_cycle(&[1, 2, 3, 4], i64::MIN, 0);
        let reader = fan.slot();
        let guard = reader.tiling().universal_guard();
        let mut cx = SubscribeContext::new();
        let mut producer = reader.clone().subscribe(guard, Box::new(|| {}), &mut cx);
        let tile = snapshot_after_run(&mut fan, &mut producer);
        let Tile::Store { decided, .. } = &tile else {
            panic!("a store")
        };
        assert_eq!(
            store_decided_positions(decided, 0),
            vec![index_pos(0), index_pos(1), index_pos(2), index_pos(3)]
        );
        // The drive has released through the frontier; this reader releases 0 and 2.
        producer.release(TileGuard::Function(FunctionGuard::Domain(
            Predicate::from_column_value(&Tile::from_indices(vec![0, 2])),
        )));

        let tile = producer.read_in_pipeline(producer.tiling().universal_guard());
        let Tile::Store { decided, .. } = &tile else {
            panic!("a store")
        };
        let now = store_decided_positions(decided, 0);
        assert!(
            now.contains(&index_pos(1)),
            "position 1 was never released by this reader but left the domain: {now:?}"
        );
    }

    /// A record seed is the whole value only once each of its collection fields is complete.
    #[test]
    fn a_record_seed_waits_for_its_open_collection_field() {
        let open = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::from_ints(vec![10])),
            Predicate::at_or_below(Value::UInt(0)),
            BitSet::new(),
        );
        let seed = Tile::record(HashMap::from([
            (tuple_field(0), open),
            (tuple_field(1), Tile::from_ints(vec![0])),
        ]));
        let got = seed_value(&seed);
        assert!(
            got.is_none(),
            "a record seed with an open collection field seeded as {got:?}"
        );
    }

    /// A row's seed holding a collection is ready once the collection is whole, which a
    /// complete key above says as well as its own level would: row 0's pair key is
    /// complete, so its seed is whole though its own level states nothing; row 1's is not
    /// and waits.
    #[test]
    fn a_row_seed_holding_a_collection_waits_until_it_is_whole() {
        // A seed is keyed by the enclosing position it seeds.
        let seeds = |complete: Predicate| {
            Tile::data_function(
                Tile::from_uints(vec![0, 1]),
                Box::new(Tile::grouped(
                    vec![0, 1],
                    Tile::from_uints(vec![0, 0]),
                    Box::new(Tile::Scalar(ColumnValue::ints(vec![7, 8]))),
                    Predicate::False,
                    BitSet::new(),
                )),
                complete,
                BitSet::new(),
            )
        };
        let rows = |tile: &Tile| -> Vec<Path> {
            let mut rows: Vec<Path> = decode_row_seeds(tile, 1)
                .into_iter()
                .map(|(row, _)| row)
                .collect();
            rows.sort();
            rows
        };
        let row = |r: u64| Path::from(vec![Value::UInt(r)]);
        assert_eq!(rows(&seeds(Predicate::True)), vec![row(0), row(1)]);
        let first = Predicate::from_column_value(&Tile::from_uints(vec![0]));
        assert_eq!(rows(&seeds(first)), vec![row(0)]);
        assert_eq!(rows(&seeds(Predicate::False)), Vec::<Path>::new());
    }

    /// A row's record seed waits for its scalar field although its collection field is whole:
    /// a scalar beside a collection that has its rows may still be unfilled.
    #[test]
    fn a_row_record_seed_waits_for_its_scalar_field() {
        let seeds = |n: Vec<i64>| {
            Tile::data_function(
                Tile::from_uints(vec![0, 1]),
                Box::new(Tile::record(HashMap::from([
                    (
                        SmolStr::new("xs"),
                        Tile::grouped(
                            vec![0, 1],
                            Tile::from_uints(vec![0, 0]),
                            Box::new(Tile::Scalar(ColumnValue::ints(vec![7, 8]))),
                            Predicate::True,
                            BitSet::new(),
                        ),
                    ),
                    (SmolStr::new("n"), Tile::from_ints(n)),
                ]))),
                Predicate::False,
                BitSet::new(),
            )
        };
        assert!(decode_row_seeds(&seeds(vec![]), 1).is_empty());
        assert_eq!(decode_row_seeds(&seeds(vec![3, 4]), 1).len(), 2);
    }
}
