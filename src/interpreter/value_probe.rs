//! Probes: what each producer returned, rendered and bounded, for the live
//! value pane.
//!
//! Every producer holds the [`ProbeSlot`] of the subscribe context it was built under.
//! While the slot holds a table, each producer's probe takes a [`Reading`] of
//! each result
//! [`TileProducer::get`](crate::interpreter::tile_operators::TileProducer::get)
//! returns. Every operator-to-operator handoff passes through `get`, so a probe
//! observes a call the program already makes. Calling `get` from an observer is
//! not an alternative: it takes `&mut self`, and `MemoProducer::get_impl`
//! releases its input on what it just took, so the observer would discard the
//! data it was reading.
//!
//! "Probe" here is an observation point on an operator's output. It is unrelated
//! to the probe side of a hash join (`JoinPlan::Hash`).
//!
//! A reading is rendered and truncated when it is taken. A probe holds at most
//! two readings, its newest and its last flow, and one `DataFunction` off a join
//! carries as many rows as the join produced, so the row cap is what bounds the
//! rows held, to `probes × 2 × rows`. [`CHARS_PER_CELL`] bounds each rendered
//! key, value, completeness and obsolete guard, however deeply the value nests.
//! Rendering stops at the budget, so its cost is bounded by it too rather than
//! by the value's length. A reading is rendered on the thread that runs the
//! `get`, and no tile is cloned; a frame is rendered from the readings on the
//! thread that publishes it.
//!
//! A pane asks what flowed through a node, which the newest reading cannot
//! answer: empty readings outnumber row-carrying ones by orders of magnitude.
//! Each probe therefore holds its last row-carrying reading beside its newest.

#[cfg(test)]
use crate::interpreter::ColumnValue;
use smol_str::SmolStr;
use std::{
    collections::{HashMap, hash_map::Entry},
    fmt::{self, Write as _},
    sync::{
        Arc, Mutex, MutexGuard, PoisonError,
        atomic::{AtomicBool, Ordering},
    },
};

use crate::{
    ccl::provenance::NodeId,
    interpreter::tiling::{Tile, TileGuard, Tiling, running_frontier},
};

/// Rows kept per reading.
pub const ROWS_PER_READING: usize = 32;

/// Characters kept per rendered key or value, however deeply the value nests.
pub const CHARS_PER_CELL: usize = 256;

/// The probe table of one program's producers, or nothing while no one is
/// watching.
///
/// Every producer holds a clone, taken from its [`SubscribeContext`] when it is built,
/// so one [`enable`](Self::enable) or [`disable`](Self::disable) switches
/// probing for all of them at once. While probing is off a
/// `TileProducer::get` costs one atomic load.
///
/// The slot is shared with the thread that publishes the inspector's frames,
/// which switches probing and copies the table on a timer of its own
/// (`src/inspector_model/design.md`, "Probing follows the live route"). Each
/// holder takes the table's lock for one reading, one switch or one copy, so a
/// switch or a copy lands between two readings, never inside one.
///
/// [`SubscribeContext`]: crate::interpreter::SubscribeContext
#[derive(Clone, Default)]
pub struct ProbeSlot(
    // shared-state-ok: the observation boundary. A producer writes what it has
    // already returned to its consumer, rendered; nothing reads it back into
    // the graph, and no operator reaches another operator's rows. Shared
    // because the publisher reads one table and every producer writes it, and
    // the producer graph has no `&self` traversal that would let the publisher
    // collect per-producer buffers instead.
    Arc<Probes>,
);

/// What a [`ProbeSlot`] shares: whether probing is on, and the table while it
/// is.
#[derive(Default)]
struct Probes {
    /// Whether a table is installed, read without the lock on every `get`.
    enabled: AtomicBool,
    /// The installed table, which every producer writes and the publisher reads.
    // shared-state-ok: the observation boundary, as on `ProbeSlot`: what crosses it is a rendered
    // row a producer has already returned, never a tile passed between operators.
    table: Mutex<Option<ProbeTable>>,
}

impl Probes {
    fn lock(&self) -> MutexGuard<'_, Option<ProbeTable>> {
        self.table.lock().unwrap_or_else(PoisonError::into_inner)
    }
}

impl ProbeSlot {
    /// Start probing with an empty [`ProbeTable`], if not already probing.
    pub fn enable(&self) {
        let mut table = self.0.lock();
        table.get_or_insert_with(ProbeTable::with_defaults);
        self.0.enabled.store(true, Ordering::Release);
    }

    /// Stop probing and drop every reading taken so far.
    pub fn disable(&self) {
        let mut table = self.0.lock();
        self.0.enabled.store(false, Ordering::Release);
        *table = None;
    }

    /// Whether producers are taking readings.
    pub fn is_enabled(&self) -> bool {
        self.0.enabled.load(Ordering::Acquire)
    }

    /// Read the table, or `None` while probing is off.
    pub fn with_table<R>(&self, read: impl FnOnce(&ProbeTable) -> R) -> Option<R> {
        self.0.lock().as_ref().map(read)
    }

    /// A copy of the table, or `None` while probing is off. The readings are shared, so the copy
    /// costs one entry per probe, and a frame rendered from it holds no lock a `get` waits on.
    pub fn snapshot(&self) -> Option<ProbeTable> {
        self.0.lock().clone()
    }

    /// Take a reading of `tile`, whose tiling is `tiling`, for one producer. A no-op while
    /// probing is off.
    pub(crate) fn observe_named(
        &self,
        node_id: Option<NodeId>,
        producer_id: usize,
        name: impl FnOnce() -> String,
        tile: &Tile,
        tiling: &Tiling,
        obsolete: &TileGuard,
    ) {
        if !self.is_enabled() {
            return;
        }
        if let Some(table) = self.0.lock().as_mut() {
            table.observe_named(node_id, producer_id, name, tile, tiling, obsolete);
        }
    }

    /// Detach one producer's probe, when that producer is dropped.
    ///
    /// The lock is held only for a reading, a switch or a copy, none of which
    /// builds or drops a producer, so a drop waits only on another thread. A drop
    /// inside one of them would wait on its own thread forever.
    pub(crate) fn detach(&self, node_id: Option<NodeId>, producer_id: usize) {
        if !self.is_enabled() {
            return;
        }
        if let Some(table) = self.0.lock().as_mut() {
            table.detach(node_id, producer_id);
        }
    }
}

/// One row of a probed tile.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReadingRow {
    /// The domain key this row sits at, or `None` for a shape whose positions
    /// are implicit.
    pub key: Option<String>,
    /// The value at that position, rendered.
    pub value: String,
    /// Whether the tile marks this position deleted.
    ///
    /// Rendered rather than omitted: a `DataFunction` carries `deleted`
    /// alongside a column that still holds the value, and a `Restrict` and the
    /// `Memo` below it disagree on that representation for the same rows.
    /// Hiding it makes two producers look alike where they differ.
    pub deleted: bool,
}

/// What one `get` returned.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Reading {
    /// Position in the probe table's total order, so a consumer can tell
    /// "nothing arrived" from "readings were evicted".
    pub seq: u64,
    /// The operator that built the producer, or `None` for a producer built
    /// outside any subscribe.
    pub node_id: Option<NodeId>,
    /// The producer instance, since one operator can build several.
    pub producer_id: usize,
    /// The producer's display name, e.g. `"MapResultWithSource#1"`, shared by
    /// every reading of one probe.
    pub producer: Arc<str>,
    /// The tile's variant name.
    pub shape: &'static str,
    /// The region of the domain the output is complete for, in its `Debug`
    /// form, advancing from `False` through a prefix of the domain to `True`: a
    /// collection's `domain_predicate`, or a store's running row's frontier
    /// (`True` once the store is terminal). An aggregation reports whether it
    /// is terminal. `None` for a shape carrying no such region.
    pub completeness: Option<String>,
    /// The producer's obsolete guard at the read wrapper's field cleanup, in its `Debug`
    /// form: the region its consumer has released, which the producer never
    /// returns again. `completeness` says how much of the output is final; this
    /// says how much of it the consumer is done with.
    ///
    /// `None` when the guard is empty: the consumer has released nothing, which
    /// is the common case and not worth a rendering.
    pub obsolete: Option<String>,
    /// Why this reading carries no rows, when the shape is one that is not
    /// rendered.
    pub note: Option<&'static str>,
    /// The rows kept, oldest first.
    pub rows: Vec<ReadingRow>,
    /// Rows the tile held, of which `rows` is the last `rows.len()`.
    pub total: usize,
}

impl Reading {
    /// Rows the tile held that this reading does not carry.
    pub fn dropped(&self) -> usize {
        self.total.saturating_sub(self.rows.len())
    }

    /// Whether the call returned nothing. A producer pulled twice in one pass
    /// answers the second call empty.
    pub fn is_empty(&self) -> bool {
        self.total == 0
    }
}

/// Every attached probe, keyed by `(operator, producer instance)`.
///
/// Keyed by instance as well as operator because one operator can build
/// several producers. Which of them a reader is shown is a rendering choice,
/// and keeping both keys leaves it open.
#[derive(Clone)]
pub struct ProbeTable {
    next_seq: u64,
    next_flow: u64,
    rows_per_reading: usize,
    probes: HashMap<(Option<NodeId>, usize), Probe>,
}

/// One producer's probe: its newest reading, and the last reading that
/// carried rows.
///
/// The two answer different questions. `last_flow` answers what flowed through
/// the producer, and is where a frame takes its rows. `newest` answers how far
/// the producer has got, and is where a frame takes its completeness and
/// obsolete guard: a producer's terminal answer is usually empty, and its
/// consumer releases after the `get` that carried the rows, so both advance on
/// readings that carry nothing.
///
/// A reading is held behind an `Arc`, so the two share one allocation when the
/// newest reading carried rows.
#[derive(Clone)]
struct Probe {
    /// The producer's display name, computed once when the probe is attached.
    name: Arc<str>,
    /// The newest reading, empty or not.
    newest: Arc<Reading>,
    /// The newest reading that carried rows.
    last_flow: Option<Arc<Reading>>,
}

/// One probe's last flow, and its newest reading beside it.
#[derive(Debug, Clone, Copy)]
pub struct Flow<'a> {
    /// The newest reading that carried rows.
    pub rows: &'a Reading,
    /// The newest reading, which is `rows` unless later calls carried nothing.
    pub newest: &'a Reading,
}

impl Flow<'_> {
    /// Whether readings newer than the rows exist that carried nothing.
    pub fn stale(&self) -> bool {
        self.rows.seq != self.newest.seq
    }
}

impl ProbeTable {
    /// A probe table keeping `rows_per_reading` rows per reading.
    pub fn new(rows_per_reading: usize) -> Self {
        Self {
            next_seq: 0,
            next_flow: 0,
            rows_per_reading,
            probes: HashMap::new(),
        }
    }

    /// A probe table with [`ROWS_PER_READING`].
    pub fn with_defaults() -> Self {
        Self::new(ROWS_PER_READING)
    }

    /// Readings that carried rows, since this table was built. Monotone.
    ///
    /// Probe publishing compares this against the count it last published at.
    /// A count of all readings would advance on every poll of the driver's
    /// sink loop, since a poll that delivers nothing still takes an empty
    /// reading from every producer it pulls.
    pub fn flows(&self) -> u64 {
        self.next_flow
    }

    /// Render `tile`, whose tiling is `tiling`, and the `obsolete` guard the producer held when
    /// it returned it, as a reading of this producer's probe, evicting the probe's oldest reading
    /// once the ring is full.
    pub fn observe(
        &mut self,
        node_id: Option<NodeId>,
        producer_id: usize,
        producer: &str,
        tile: &Tile,
        tiling: &Tiling,
        obsolete: &TileGuard,
    ) {
        self.observe_named(
            node_id,
            producer_id,
            || producer.to_string(),
            tile,
            tiling,
            obsolete,
        );
    }

    /// [`observe`](Self::observe) over the tiling `tile` is held as
    /// ([`Tiling::held_by`]).
    #[cfg(test)]
    pub(crate) fn observe_held(
        &mut self,
        node_id: Option<NodeId>,
        producer_id: usize,
        producer: &str,
        tile: &Tile,
        obsolete: &TileGuard,
    ) {
        self.observe(
            node_id,
            producer_id,
            producer,
            tile,
            &Tiling::held_by(tile),
            obsolete,
        );
    }

    /// [`observe`](Self::observe), computing the producer's display name only
    /// when its probe is first attached. `TileProducer::get` calls this on every
    /// pull, and a name is a fresh `String` each time it is asked for.
    pub(crate) fn observe_named(
        &mut self,
        node_id: Option<NodeId>,
        producer_id: usize,
        name: impl FnOnce() -> String,
        tile: &Tile,
        tiling: &Tiling,
        obsolete: &TileGuard,
    ) {
        let rendered = render(tile, tiling, self.rows_per_reading);
        let key = (node_id, producer_id);
        let name = match self.probes.get(&key) {
            Some(probe) => {
                // `alloc_id` counts per producer type, so two types built for
                // one operator could share this key and interleave readings.
                // An operator builds one producer per subscribe; a second name
                // under one key is that rule breaking.
                debug_assert_eq!(
                    &*probe.name,
                    name(),
                    "two producers share the probe key ({node_id:?}, {producer_id})",
                );
                Arc::clone(&probe.name)
            }
            None => name().into(),
        };
        let reading = Arc::new(Reading {
            seq: self.next_seq,
            node_id,
            producer_id,
            producer: Arc::clone(&name),
            shape: rendered.shape,
            completeness: rendered.completeness,
            obsolete: (!obsolete.is_empty()).then(|| bounded(|out| write!(out, "{obsolete:?}"))),
            note: rendered.note,
            rows: rendered.rows,
            total: rendered.total,
        });
        self.next_seq += 1;
        let flow = (!reading.is_empty()).then(|| Arc::clone(&reading));
        if flow.is_some() {
            self.next_flow += 1;
        }
        match self.probes.entry(key) {
            Entry::Occupied(mut entry) => {
                let probe = entry.get_mut();
                probe.newest = reading;
                if flow.is_some() {
                    probe.last_flow = flow;
                }
            }
            Entry::Vacant(entry) => {
                entry.insert(Probe {
                    name,
                    newest: reading,
                    last_flow: flow,
                });
            }
        }
    }

    /// Detach a producer's probe, dropping its readings.
    ///
    /// Called from [`ProducerBase`](crate::interpreter::tile_operators::ProducerBase)'s
    /// `Drop`, so a replaced version's probes go at the moment its producers
    /// do. `LiveProgram::reload` tears down exactly the producers it could not
    /// keep, so a kept operator's producer is never dropped and its readings
    /// continue across the swap.
    ///
    /// Nothing else detaches a probe. A running producer whose probe was
    /// detached would read on the wire as a node that has produced nothing,
    /// which is what an idle node looks like.
    pub fn detach(&mut self, node_id: Option<NodeId>, producer_id: usize) {
        self.probes.remove(&(node_id, producer_id));
    }

    /// The key of every attached probe.
    pub fn probe_keys(&self) -> impl Iterator<Item = (Option<NodeId>, usize)> + '_ {
        self.probes.keys().copied()
    }

    /// One probe's newest reading that carried rows, beside its newest reading.
    ///
    /// Held apart from the newest reading, so a producer that answered with
    /// rows once and empty a thousand times since still reports the rows.
    ///
    /// The winning reading is chosen, not merged: a producer pulled twice in
    /// one pass answers the second call empty, and another answers with the
    /// same tile twice, so neither last-write-wins nor `Tile::merge` is
    /// correct. Two consumers pulling with different projection guards could
    /// return disjoint partial answers, of which this keeps the later.
    pub fn last_flow(&self, node_id: Option<NodeId>, producer_id: usize) -> Option<Flow<'_>> {
        let probe = self.probes.get(&(node_id, producer_id))?;
        Some(Flow {
            rows: probe.last_flow.as_deref()?,
            newest: &probe.newest,
        })
    }
}

/// A source's retained window, rendered.
///
/// Not a probe reading: a source has no producer and takes no `get`. Its window is
/// what has arrived and not yet been released, read through `&self`, so
/// sampling it moves nothing.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceWindow {
    /// The `IterateExtent`s over the source's domain, which is what a click on
    /// the window resolves to: a source is not a node of the operator graph.
    pub node_ids: Vec<NodeId>,
    /// The source's registered name, e.g. `"stdin"`.
    pub name: String,
    /// The retained keys and their values, truncated to the last `limit`.
    pub rows: Vec<ReadingRow>,
    /// Keys the window held, of which `rows` is the last `rows.len()`.
    pub total: usize,
}

impl SourceWindow {
    /// Keys the window held that this does not carry.
    pub fn dropped(&self) -> usize {
        self.total.saturating_sub(self.rows.len())
    }
}

/// The last `limit` indices of a source's retained `window`: the keys a
/// sample fetches, so its cost is bounded by `limit` rather than by how much
/// the source retains.
pub fn window_tail(window: std::ops::Range<u64>, limit: usize) -> std::ops::Range<u64> {
    window
        .end
        .saturating_sub(super::uint_of_row(limit))
        .max(window.start)..window.end
}

/// Render the tail of a source's retained window.
///
/// `keys` and `values` are the part of the window the caller fetched, through
/// the source's own `retained_window` and `get`, both `&self`. The caller
/// fetches the window's last keys, following the rule a reading uses: a source
/// domain is index-ordered, so the last keys are the most recent arrivals.
/// `total` is the whole window's length, of which `keys` is the end.
pub fn render_source_window(
    node_ids: Vec<NodeId>,
    name: &str,
    total: usize,
    keys: &Tile,
    values: &Tile,
) -> SourceWindow {
    debug_assert!(
        keys.len() <= total,
        "a window's fetched tail is longer than the window: {} of {total}",
        keys.len(),
    );
    SourceWindow {
        node_ids,
        name: name.to_string(),
        rows: (0..keys.len())
            .map(|i| ReadingRow {
                key: Some(cell(keys, i)),
                value: cell(values, i),
                deleted: false,
            })
            .collect(),
        total,
    }
}

/// A rendered tile, before it is stamped with its sequence number.
struct Rendered {
    shape: &'static str,
    completeness: Option<String>,
    note: Option<&'static str>,
    rows: Vec<ReadingRow>,
    total: usize,
}

/// The last `limit` rows of `tile`, whose tiling is `tiling`, rendered.
fn render(tile: &Tile, tiling: &Tiling, limit: usize) -> Rendered {
    match tile {
        column @ Tile::Scalar(_) => {
            let total = column.len();
            Rendered {
                shape: "Scalar",
                completeness: None,
                note: None,
                rows: tail(total, limit)
                    .map(|i| ReadingRow {
                        key: None,
                        value: cell(column, i),
                        deleted: false,
                    })
                    .collect(),
                total,
            }
        }
        Tile::Record { fields, .. } => {
            let mut names: Vec<&SmolStr> = fields.keys().collect();
            // `Tile::Record` is a `HashMap`, whose iteration order varies
            // between runs of one program. Sorting is what makes a rendering
            // reproducible.
            names.sort();
            let total = names.len();
            Rendered {
                shape: "Record",
                completeness: None,
                note: None,
                rows: names
                    .into_iter()
                    .skip(total.saturating_sub(limit))
                    .map(|name| ReadingRow {
                        key: Some(name.to_string()),
                        value: bounded(|out| write_field(tile, name, 0, out)),
                        deleted: false,
                    })
                    .collect(),
                total,
            }
        }
        // One row per row the union stands over, each its tag around its payload.
        Tile::Union(_) => {
            let total = tile.rows();
            Rendered {
                shape: "Union",
                completeness: None,
                note: None,
                rows: tail(total, limit)
                    .map(|i| ReadingRow {
                        key: None,
                        value: position(tile, i),
                        deleted: false,
                    })
                    .collect(),
                total,
            }
        }
        Tile::DataFunction {
            domain,
            codomain,
            domain_predicate,
            deleted,
            ..
        } => {
            let total = domain.len();
            Rendered {
                shape: "DataFunction",
                completeness: Some(bounded(|out| write!(out, "{domain_predicate:?}"))),
                note: None,
                rows: tail(total, limit)
                    .map(|i| ReadingRow {
                        key: Some(cell(domain, i)),
                        value: position(codomain, i),
                        deleted: deleted.contains(i),
                    })
                    .collect(),
                total,
            }
        }
        Tile::Aggregation {
            kind,
            accumulator,
            terminal,
        } => Rendered {
            shape: "Aggregation",
            completeness: Some(format!(
                "terminal: {}",
                terminal
                    .first()
                    .map_or_else(|| "<absent>".to_owned(), bool::to_string)
            )),
            note: None,
            rows: vec![ReadingRow {
                key: Some(format!("{kind:?}")),
                value: position(accumulator, 0),
                deleted: false,
            }],
            total: 1,
        },
        Tile::Store {
            frontier, closures, ..
        } => {
            // One row per key, holding the change events themselves rather than
            // the step function they decide: what a reader asks of a slot is what
            // was written to it and when, and that is the changelog unfolded.
            let names = sorted_store_keys(tile);
            let total = names.len();
            // A terminal store is decided everywhere; a live one through its
            // running row's watermark.
            let completeness = if closures.terminal() {
                "True".to_string()
            } else {
                let domain = tiling.domain().expect("a store's tiling has a domain");
                bounded(|out| write!(out, "{:?}", running_frontier(frontier, domain)))
            };
            Rendered {
                shape: "Store",
                completeness: Some(completeness),
                note: None,
                rows: names
                    .into_iter()
                    .skip(total.saturating_sub(limit))
                    .map(|name| ReadingRow {
                        key: Some(name.to_string()),
                        value: bounded(|out| write_changelog(tile, name, out)),
                        deleted: false,
                    })
                    .collect(),
                total,
            }
        }
    }
}

/// The last `limit` of `total` positions, oldest first.
///
/// A source-derived domain is index-ordered, so its last positions are its most
/// recent rows.
fn tail(total: usize, limit: usize) -> std::ops::Range<usize> {
    total.saturating_sub(limit)..total
}

/// One position of a column, rendered within [`CHARS_PER_CELL`].
fn cell(column: &Tile, i: usize) -> String {
    bounded(|out| write_cell(column, i, out))
}

/// One codomain position, rendered within [`CHARS_PER_CELL`] however deep it
/// nests.
fn position(tile: &Tile, i: usize) -> String {
    bounded(|out| write_position(tile, i, out))
}

/// What `write` renders, cut at [`CHARS_PER_CELL`] characters.
///
/// A cut ends in `…`, followed by how many entries it passed over in the
/// outermost collection that has any left.
fn bounded(write: impl FnOnce(&mut Bounded) -> fmt::Result) -> String {
    let mut out = Bounded {
        text: String::new(),
        remaining: CHARS_PER_CELL,
        passed_over: None,
    };
    if write(&mut out).is_err() {
        out.text.push('…');
        if let Some(entries) = out.passed_over {
            out.text.push_str(&format!("<+{entries} entries>"));
        }
    }
    out.text
}

/// A `fmt::Write` sink that stops at a character budget.
///
/// It fails the write that crosses the budget, which aborts the formatting
/// that called it. A value is therefore rendered in time proportional to the
/// budget rather than to its length: `Value`'s `Display` writes a string's
/// content in one `write_str`, of which this copies a prefix.
struct Bounded {
    text: String,
    remaining: usize,
    /// Entries left unrendered in the outermost collection a cut fell inside.
    passed_over: Option<usize>,
}

impl fmt::Write for Bounded {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        // `nth` stops at the budget, so a long `s` is not scanned to its end.
        match s.char_indices().nth(self.remaining) {
            None => {
                self.text.push_str(s);
                // At most `remaining` characters, or `nth` would have found one.
                self.remaining -= s.chars().count();
                Ok(())
            }
            Some((cut, _)) => {
                self.text.push_str(&s[..cut]);
                self.remaining = 0;
                Err(fmt::Error)
            }
        }
    }
}

fn write_cell(column: &Tile, i: usize, out: &mut Bounded) -> fmt::Result {
    if i < column.len() {
        write!(out, "{}", column.index_at(i))
    } else {
        // The column is shorter than the domain beside it.
        out.write_str("<absent>")
    }
}

/// A codomain position, descending into every level it holds.
///
/// A nested collection renders its entries as `[key ↦ value, …]`, and a nested
/// store its changelog the same way, drawing on the one budget the enclosing
/// cell was given. The budget is what bounds the rendering, not the depth.
fn write_position(tile: &Tile, i: usize, out: &mut Bounded) -> fmt::Result {
    match tile {
        column @ Tile::Scalar(_) => write_cell(column, i, out),
        Tile::Record { fields, .. } => {
            let mut names: Vec<&SmolStr> = fields.keys().collect();
            names.sort();
            write_fields(names, out, |name, out| write_field(tile, name, i, out))
        }
        Tile::DataFunction {
            domain,
            codomain,
            deleted,
            ..
        } if i < tile.rows() => {
            let (start, end) = tile.row_run(i);
            write_entries(start..end, out, |j, out| {
                write_cell(domain, j, out)?;
                out.write_str(" ↦ ")?;
                write_position(codomain, j, out)?;
                if deleted.contains(j) {
                    out.write_str(" (deleted)")?;
                }
                Ok(())
            })
        }
        Tile::DataFunction { .. } => out.write_str("<absent>"),
        Tile::Union(_) => match tile.union_arm_at(i) {
            Some((tag, arm, slot)) => {
                write!(out, "`{tag}(")?;
                write_position(&arm.tile, slot, out)?;
                out.write_str(")")
            }
            None => out.write_str("<absent>"),
        },
        Tile::Aggregation { accumulator, .. } => write_position(accumulator, i, out),
        // A store is a whole value, so it stands at one row.
        Tile::Store { .. } if i < tile.rows() => {
            write_fields(sorted_store_keys(tile), out, |name, out| {
                write_changelog(tile, name, out)
            })
        }
        Tile::Store { .. } => out.write_str("<absent>"),
    }
}

/// `(name: …, …)` over `names`, each value written by `write_value`.
fn write_fields(
    names: Vec<&SmolStr>,
    out: &mut Bounded,
    mut write_value: impl FnMut(&str, &mut Bounded) -> fmt::Result,
) -> fmt::Result {
    out.write_str("(")?;
    for (n, name) in names.into_iter().enumerate() {
        if n > 0 {
            out.write_str(", ")?;
        }
        write!(out, "{name}: ")?;
        write_value(name, out)?;
    }
    out.write_str(")")
}

/// Field `name` of `record` at row `i`. A field absent at some rows holds the
/// other rows' cells in order, so row `i` sits at `i` less the absent rows
/// below it.
fn write_field(record: &Tile, name: &str, i: usize, out: &mut Bounded) -> fmt::Result {
    let Tile::Record { fields, absent } = record else {
        unreachable!("a field is read off a record, got {record:?}")
    };
    let absent = absent.get(name);
    if absent.is_some_and(|rows| rows.contains(i)) {
        return out.write_str("<absent>");
    }
    let below = absent.map_or(0, |rows| rows.iter().take_while(|&row| row < i).count());
    write_position(&fields[name], i - below, out)
}

/// A store's keys, sorted: its state is a `HashMap`, whose iteration order
/// varies between runs.
fn sorted_store_keys(store: &Tile) -> Vec<&SmolStr> {
    let mut names: Vec<&SmolStr> = store.store_keys().collect();
    names.sort();
    names
}

/// Store key `name`'s changelog as `[position ↦ change, …]`: a change is the value written, or
/// for a collection's entry edit its puts and removals, `edit(+k ↦ v, -k)`, as the changelog
/// holds it and not the collection it folds to.
fn write_changelog(store: &Tile, name: &str, out: &mut Bounded) -> fmt::Result {
    use crate::interpreter::store_change::StoreChange;
    let (positions, values) = store
        .store_changelog(name)
        .unwrap_or_else(|| unreachable!("{name} is one of the store's own keys"));
    write_entries(0..positions.len(), out, |j, out| {
        write_cell(positions, j, out)?;
        out.write_str(" ↦ ")?;
        let cell = values.index_at(j);
        if !StoreChange::encoded(&cell) {
            return write_position(values, j, out);
        }
        match StoreChange::from_tile(cell) {
            StoreChange::Replace(value) => write!(out, "{value}"),
            StoreChange::Entries(edits) => {
                out.write_str("edit(")?;
                for (n, (key, value)) in edits.iter().enumerate() {
                    if n > 0 {
                        out.write_str(", ")?;
                    }
                    match value {
                        Some(value) => write!(out, "+{key} ↦ {value}")?,
                        None => write!(out, "-{key}")?,
                    }
                }
                out.write_str(")")
            }
        }
    })
}

/// `[e₀, e₁, …]` over `entries`, recording how many a cut passes over.
///
/// Each enclosing collection with entries left overwrites the count as the cut
/// unwinds through it, so the count left is the outermost nonzero one.
fn write_entries(
    entries: std::ops::Range<usize>,
    out: &mut Bounded,
    mut write_entry: impl FnMut(usize, &mut Bounded) -> fmt::Result,
) -> fmt::Result {
    let end = entries.end;
    out.write_str("[")?;
    for (n, j) in entries.enumerate() {
        let written =
            if n > 0 { out.write_str(", ") } else { Ok(()) }.and_then(|()| write_entry(j, out));
        if written.is_err() {
            let passed_over = end - j - 1;
            if passed_over > 0 {
                out.passed_over = Some(passed_over);
            }
            return written;
        }
    }
    out.write_str("]")
}

/// A one-row store holding one key, `key`, written `values` at `positions` and
/// decided through `watermark`, for fixtures that render one.
#[cfg(test)]
pub(crate) fn one_key_store(
    key: &str,
    positions: Vec<u64>,
    values: Tile,
    watermark: Option<u64>,
    terminal: bool,
) -> Tile {
    use std::collections::HashMap;

    use bit_set::BitSet;

    use crate::interpreter::tiling::{Predicate, one_row_decided};

    let decided = positions.clone();
    Tile::Store {
        state: Box::new(Tile::record(HashMap::from([(
            SmolStr::from(key),
            Tile::data_function(
                Tile::Scalar(ColumnValue::UInts(positions)),
                Box::new(values),
                Predicate::False,
                BitSet::new(),
            ),
        )]))),
        seed: Box::new(Tile::record(HashMap::from([(
            SmolStr::from(key),
            Tile::Scalar(ColumnValue::Units(0)),
        )]))),
        decided: Box::new(one_row_decided(Tile::Scalar(ColumnValue::UInts(decided)))),
        frontier: Box::new(one_row_decided(Tile::Scalar(ColumnValue::UInts(
            watermark.into_iter().collect(),
        )))),
        closures: crate::interpreter::StoreClosures::uniform(terminal),
        attempts: Vec::new(),
    }
}

#[cfg(test)]
mod tests {
    use bit_set::BitSet;

    use super::*;
    use crate::interpreter::{
        tiling::{FunctionGuard, Predicate},
        types::Value,
    };

    fn strings(values: &[&str]) -> Tile {
        Tile::Scalar(ColumnValue::Strings(
            values.iter().map(|s| (*s).into()).collect(),
        ))
    }

    fn uints(values: &[u64]) -> Tile {
        Tile::Scalar(ColumnValue::UInts(values.to_vec()))
    }

    fn collection(domain: &[u64], values: &[&str], deleted: &[usize]) -> Tile {
        Tile::data_function(
            uints(domain),
            Box::new(strings(values)),
            Predicate::True,
            deleted.iter().copied().collect::<BitSet>(),
        )
    }

    fn values(reading: &Reading) -> Vec<String> {
        reading.rows.iter().map(|r| r.value.clone()).collect()
    }

    /// One probe's newest reading.
    fn newest(probes: &ProbeTable, node_id: Option<NodeId>, producer_id: usize) -> &Reading {
        &probes.probes[&(node_id, producer_id)].newest
    }

    /// The obsolete guard of a producer whose consumer has released nothing.
    fn unreleased() -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(Predicate::False))
    }

    #[test]
    fn a_reading_of_a_collection_keeps_its_keys_values_and_completeness() {
        let mut probes = ProbeTable::with_defaults();
        probes.observe_held(
            None,
            1,
            "MapResultWithSource#1",
            &collection(&[0, 1], &["a", "b"], &[]),
            &unreleased(),
        );

        let reading = newest(&probes, None, 1);
        assert_eq!(reading.shape, "DataFunction");
        assert_eq!(reading.completeness.as_deref(), Some("True"));
        assert_eq!(
            reading.rows,
            vec![
                ReadingRow {
                    key: Some("u0".into()),
                    value: "\"a\"".into(),
                    deleted: false
                },
                ReadingRow {
                    key: Some("u1".into()),
                    value: "\"b\"".into(),
                    deleted: false
                },
            ]
        );
        assert_eq!(reading.total, 2);
        assert_eq!(reading.dropped(), 0);
    }

    /// A `Restrict` marks a filtered row deleted while its column still holds
    /// the value, and the `Memo` below it has compacted the same rows away.
    /// Rendering the mark is what keeps the two distinguishable.
    #[test]
    fn a_deleted_position_is_rendered_and_marked() {
        let mut probes = ProbeTable::with_defaults();
        probes.observe_held(
            None,
            1,
            "Restrict#1",
            &collection(&[0, 1, 2], &["a", "skip", "c"], &[1]),
            &unreleased(),
        );

        let reading = newest(&probes, None, 1);
        let marked: Vec<bool> = reading.rows.iter().map(|r| r.deleted).collect();
        assert_eq!(marked, vec![false, true, false]);
        assert_eq!(values(reading), vec!["\"a\"", "\"skip\"", "\"c\""]);
    }

    /// A producer answers empty far more often than it answers with rows — an
    /// operator under a settling scheduler does so hundreds of times per row —
    /// so a probe's newest reading cannot be what the pane reads. Without the
    /// last flow held beside it, every such operator reports as though it had
    /// never been pulled.
    #[test]
    fn rows_survive_any_number_of_empty_readings() {
        let mut probes = ProbeTable::with_defaults();
        probes.observe_held(
            None,
            1,
            "Restrict#1",
            &collection(&[0], &["a"], &[]),
            &unreleased(),
        );
        for _ in 0..64 {
            probes.observe_held(
                None,
                1,
                "Restrict#1",
                &collection(&[], &[], &[]),
                &unreleased(),
            );
        }

        let flow = probes.last_flow(None, 1).expect("the rows are kept");
        assert_eq!(values(flow.rows), vec!["\"a\""]);
        assert!(
            flow.stale(),
            "newer calls carried nothing, so the rows are stale"
        );
        assert!(flow.newest.is_empty());
    }

    /// Probe publishing gates on readings that carried rows: a driver polling on
    /// a timer takes an empty reading per poll, and a frame published on one of
    /// those re-samples every source window after the pull that drained it.
    #[test]
    fn only_a_reading_carrying_rows_counts_as_a_flow() {
        let mut probes = ProbeTable::with_defaults();
        probes.observe_held(
            None,
            1,
            "Restrict#1",
            &collection(&[], &[], &[]),
            &unreleased(),
        );
        assert_eq!(probes.flows(), 0);

        probes.observe_held(
            None,
            1,
            "Restrict#1",
            &collection(&[0], &["a"], &[]),
            &unreleased(),
        );
        assert_eq!(probes.flows(), 1);
    }

    #[test]
    fn a_reading_keeps_the_last_rows_and_counts_the_rest() {
        let mut probes = ProbeTable::new(2);
        probes.observe_held(
            None,
            1,
            "P#1",
            &collection(&[0, 1, 2, 3], &["a", "b", "c", "d"], &[]),
            &unreleased(),
        );

        let reading = newest(&probes, None, 1);
        assert_eq!(
            values(reading),
            vec!["\"c\"", "\"d\""],
            "the most recent rows"
        );
        assert_eq!(reading.total, 4);
        assert_eq!(reading.dropped(), 2);
    }

    /// The shape the trace shows: a shared subtree is pulled once per consumer,
    /// and `IterateExtent` answers the second call empty. Rendering the newest
    /// reading would show nothing.
    #[test]
    fn a_producer_answering_empty_on_a_second_pull_still_reads_as_its_data() {
        let mut probes = ProbeTable::with_defaults();
        probes.observe_held(
            None,
            1,
            "IterateExtent#1",
            &collection(&[0], &["a"], &[]),
            &unreleased(),
        );
        probes.observe_held(
            None,
            1,
            "IterateExtent#1",
            &collection(&[], &[], &[]),
            &unreleased(),
        );

        let flow = probes.last_flow(None, 1).expect("observed");
        assert_eq!(values(flow.rows), vec!["\"a\""]);
        assert!(flow.stale(), "a newer reading carried nothing");
    }

    /// The other shape in the same trace: a `Memo` replays its cache, so the
    /// two calls carry the same tile. Merging them would render `["a", "a"]`.
    #[test]
    fn a_producer_answering_twice_alike_is_not_doubled() {
        let mut probes = ProbeTable::with_defaults();
        probes.observe_held(
            None,
            1,
            "Memo#2",
            &collection(&[0], &["a"], &[]),
            &unreleased(),
        );
        probes.observe_held(
            None,
            1,
            "Memo#2",
            &collection(&[0], &["a"], &[]),
            &unreleased(),
        );

        let flow = probes.last_flow(None, 1).expect("observed");
        assert_eq!(values(flow.rows), vec!["\"a\""]);
        assert!(!flow.stale(), "the newest reading carried the data");
    }

    #[test]
    fn one_operator_with_two_producers_keeps_them_apart() {
        let node = Some(NodeId::fresh());
        let mut probes = ProbeTable::with_defaults();
        probes.observe_held(node, 1, "FanOut#1", &strings(&["left"]), &unreleased());
        probes.observe_held(node, 2, "FanOut#1", &strings(&["right"]), &unreleased());

        assert_eq!(probes.probe_keys().count(), 2);
        assert_eq!(values(newest(&probes, node, 1)), vec!["\"left\""]);
        assert_eq!(values(newest(&probes, node, 2)), vec!["\"right\""]);
    }

    /// `Tile::Record` is a `HashMap`, whose iteration order varies between runs
    /// of one program, so an unsorted rendering is not reproducible.
    #[test]
    fn a_record_codomain_renders_its_fields_in_sorted_order() {
        let mut fields = HashMap::new();
        fields.insert("text".into(), strings(&["a"]));
        fields.insert("tagged".into(), strings(&["> a"]));
        let tile = Tile::data_function(
            uints(&[0]),
            Box::new(Tile::record(fields)),
            Predicate::True,
            BitSet::new(),
        );

        let mut probes = ProbeTable::with_defaults();
        probes.observe_held(None, 1, "FanIn#1", &tile, &unreleased());
        let reading = newest(&probes, None, 1);
        assert_eq!(values(reading), vec!["(tagged: \"> a\", text: \"a\")"]);
    }

    /// A nested collection renders its entries, so a reading below the top
    /// level shows the values and not only how many there are.
    #[test]
    fn a_nested_collection_renders_its_entries() {
        let inner = Tile::grouped(
            vec![0, 2],
            uints(&[0, 1, 0]),
            Box::new(strings(&["a", "b", "c"])),
            Predicate::True,
            BitSet::new(),
        );
        let tile = Tile::data_function(
            uints(&[0, 1]),
            Box::new(inner),
            Predicate::True,
            BitSet::new(),
        );

        let mut probes = ProbeTable::with_defaults();
        probes.observe_held(None, 1, "GroupBy#1", &tile, &unreleased());
        let reading = newest(&probes, None, 1);
        assert_eq!(reading.shape, "DataFunction");
        assert_eq!(
            values(reading),
            vec!["[u0 ↦ \"a\", u1 ↦ \"b\"]", "[u0 ↦ \"c\"]"]
        );
    }

    /// One long string is cut at the budget rather than held at full size in
    /// every reading that carries it.
    #[test]
    fn a_long_value_is_cut_at_the_cell_budget() {
        let long = "x".repeat(CHARS_PER_CELL * 4);
        let mut probes = ProbeTable::with_defaults();
        probes.observe_held(
            None,
            1,
            "Memo#1",
            &collection(&[0], &[&long], &[]),
            &unreleased(),
        );
        let reading = newest(&probes, None, 1);
        let value = &reading.rows[0].value;
        assert_eq!(value.chars().count(), CHARS_PER_CELL + 1, "{value}");
        assert!(value.starts_with("\"xxx"));
        assert!(value.ends_with('…'));
    }

    /// Nesting spends one budget, and a cut inside a collection says how many
    /// of its entries it passed over.
    #[test]
    fn a_cut_inside_a_nested_collection_counts_what_it_passed_over() {
        let entries = CHARS_PER_CELL;
        let inner = Tile::grouped(
            vec![0],
            Tile::uints_from_rows(0..entries),
            Box::new(strings(&vec!["v"; entries])),
            Predicate::True,
            BitSet::new(),
        );
        let tile =
            Tile::data_function(uints(&[0]), Box::new(inner), Predicate::True, BitSet::new());

        let mut probes = ProbeTable::with_defaults();
        probes.observe_held(None, 1, "GroupBy#1", &tile, &unreleased());
        let reading = newest(&probes, None, 1);
        let value = &reading.rows[0].value;
        let (shown, marker) = value.split_once('…').expect("the value was cut");
        assert_eq!(shown.chars().count(), CHARS_PER_CELL);
        // The cut falls inside the entry after the last whole one, so that
        // entry is started and not counted as passed over.
        let whole_entries = shown.matches('↦').count();
        assert_eq!(
            marker,
            format!("<+{} entries>", entries - whole_entries - 1),
            "{value}",
        );
    }

    /// A store nested in a codomain renders its changelog as entries, the way a
    /// nested collection does.
    #[test]
    fn a_nested_store_renders_its_changelog() {
        let store = one_key_store("acc", vec![0, 2], strings(&["a", "b"]), Some(2), false);
        let tile =
            Tile::data_function(uints(&[0]), Box::new(store), Predicate::True, BitSet::new());

        let mut probes = ProbeTable::with_defaults();
        probes.observe_held(None, 1, "Sink#1", &tile, &unreleased());
        let reading = newest(&probes, None, 1);
        assert_eq!(values(reading), vec!["(acc: [u0 ↦ \"a\", u2 ↦ \"b\"])"]);
    }

    /// A collection's changelog shows each change as it is stored: a replacement as the
    /// collection it writes, an entry edit as its puts and removals, not the map it folds to.
    #[test]
    fn a_collection_changelog_renders_its_edits() {
        use crate::interpreter::store_change::StoreChange;
        use crate::interpreter::types::{BaseType, Extent};
        let map = Extent::Function {
            domain: Box::new(Extent::Base(BaseType::Int)),
            codomain: Box::new(Extent::Base(BaseType::Int)),
        };
        let int_map = |pairs: &[(i64, i64)]| {
            Value::Function(
                pairs
                    .iter()
                    .map(|(k, v)| crate::interpreter::types::FuncBinding {
                        input: Value::int(*k),
                        output: Value::int(*v),
                    })
                    .collect(),
            )
        };
        let changes = [
            StoreChange::Replace(int_map(&[(0, 10), (1, 20)])),
            StoreChange::Entries(vec![
                (Value::int(2), Some(Value::int(30))),
                (Value::int(0), None),
            ]),
        ];
        // The changelog's cell tiling, as `Tiling::store_state` derives it.
        let cells = Tile::from_values(
            changes.iter().map(|c| c.to_tile(&map)).collect(),
            &Tiling::cells(StoreChange::extent(&map)).extent(),
        );
        let store = one_key_store("m", vec![0, 1], cells, Some(1), false);

        let mut probes = ProbeTable::with_defaults();
        probes.observe_held(None, 1, "Commit#1", &store, &unreleased());
        let reading = newest(&probes, None, 1);
        assert_eq!(
            reading.rows[0].value,
            format!(
                "[u0 ↦ {}, u1 ↦ edit(+2 ↦ 30, -0)]",
                int_map(&[(0, 10), (1, 20)])
            ),
        );
    }

    #[test]
    fn a_reading_of_a_store_keeps_each_keys_changelog_and_the_frontier_it_decided() {
        let mut probes = ProbeTable::with_defaults();
        let live = one_key_store("acc", vec![0, 1], strings(&["a", "b"]), Some(1), false);
        probes.observe_held(None, 1, "Commit#1", &live, &unreleased());

        let reading = newest(&probes, None, 1);
        assert_eq!(reading.shape, "Store");
        assert_eq!(reading.total, 1, "a store's rows are its keys");
        assert_eq!(reading.rows[0].key.as_deref(), Some("acc"));
        assert_eq!(reading.rows[0].value, "[u0 ↦ \"a\", u1 ↦ \"b\"]");
        assert_eq!(
            reading.completeness,
            Some(format!("{:?}", Predicate::at_or_below(Value::UInt(1)))),
            "a live store is decided through its watermark",
        );

        let done = one_key_store("acc", vec![0, 1], strings(&["a", "b"]), Some(1), true);
        probes.observe_held(None, 1, "Commit#1", &done, &unreleased());
        let reading = newest(&probes, None, 1);
        assert_eq!(reading.completeness.as_deref(), Some("True"));
    }

    /// A sample fetches the window's last keys, the same rule a reading uses:
    /// a source domain is index-ordered, so the last keys are the most recent
    /// arrivals.
    #[test]
    fn a_window_tail_is_the_last_keys_and_never_reaches_before_the_window() {
        assert_eq!(window_tail(2..5, 2), 3..5);
        assert_eq!(
            window_tail(2..5, 8),
            2..5,
            "a short window is fetched whole"
        );
        assert_eq!(window_tail(0..0, 8), 0..0);
        assert_eq!(window_tail(10_000..1_000_000, 32), 999_968..1_000_000);
    }

    /// A source window renders the tail it was handed against the whole
    /// window's length.
    #[test]
    fn a_source_window_renders_its_tail_and_counts_the_rest() {
        let keys = uints(&[3, 4]);
        let values = strings(&["d", "e"]);
        let window = render_source_window(Vec::new(), "stdin", 3, &keys, &values);

        assert_eq!(window.name, "stdin");
        assert_eq!(window.total, 3);
        assert_eq!(window.dropped(), 1);
        assert_eq!(
            window.rows,
            vec![
                ReadingRow {
                    key: Some("u3".into()),
                    value: "\"d\"".into(),
                    deleted: false
                },
                ReadingRow {
                    key: Some("u4".into()),
                    value: "\"e\"".into(),
                    deleted: false
                },
            ]
        );
    }

    /// A converged source holds nothing: a universal release closes the buffer.
    #[test]
    fn an_empty_source_window_carries_no_rows() {
        let window = render_source_window(
            Vec::new(),
            "stdin",
            0,
            &Tile::from_uints(Vec::new()),
            &strings(&[]),
        );
        assert_eq!(window.total, 0);
        assert_eq!(window.dropped(), 0);
        assert!(window.rows.is_empty());
    }

    #[test]
    fn a_sequence_number_orders_every_reading() {
        let mut probes = ProbeTable::with_defaults();
        probes.observe_held(None, 1, "A#1", &strings(&["x"]), &unreleased());
        probes.observe_held(None, 2, "B#1", &strings(&["y"]), &unreleased());
        probes.observe_held(None, 1, "A#1", &strings(&["z"]), &unreleased());

        let flow = probes.last_flow(None, 1).expect("observed");
        assert_eq!(flow.newest.seq, 2, "the gap is B's reading");
        assert_eq!(newest(&probes, None, 2).seq, 1);
    }

    /// The guard ships only once the consumer has released something, so a
    /// reader is not shown an empty region on every probe.
    #[test]
    fn an_obsolete_guard_is_reported_only_once_something_is_released() {
        let mut probes = ProbeTable::with_defaults();
        let tile = collection(&[0], &["a"], &[]);
        probes.observe_held(None, 1, "Memo#1", &tile, &unreleased());
        assert_eq!(newest(&probes, None, 1).obsolete, None);
        let released = TileGuard::Function(FunctionGuard::Domain(Predicate::at_or_below(
            Value::UInt(0),
        )));
        probes.observe_held(None, 1, "Memo#1", &tile, &released);

        assert_eq!(
            newest(&probes, None, 1).obsolete,
            Some(format!("{released:?}"))
        );
    }

    #[test]
    fn a_slot_takes_readings_only_while_enabled() {
        let slot = ProbeSlot::default();
        let tile = collection(&[0], &["a"], &[]);
        slot.observe_named(
            None,
            1,
            || "P#1".into(),
            &tile,
            &Tiling::held_by(&tile),
            &unreleased(),
        );
        assert!(
            slot.with_table(|table| table.probe_keys().count())
                .is_none(),
            "off: no table"
        );

        slot.enable();
        slot.observe_named(
            None,
            1,
            || "P#1".into(),
            &tile,
            &Tiling::held_by(&tile),
            &unreleased(),
        );
        assert_eq!(slot.with_table(|table| table.probe_keys().count()), Some(1));

        slot.disable();
        slot.enable();
        assert_eq!(
            slot.with_table(|table| table.probe_keys().count()),
            Some(0),
            "switching off drops the readings, and switching on starts empty",
        );
    }

    /// The publisher switches probing and reads the table from a thread of its own, while
    /// producers record on the run's thread.
    #[test]
    fn another_thread_switches_probing_and_reads_the_readings() {
        let slot = ProbeSlot::default();
        let publisher = slot.clone();
        std::thread::spawn(move || publisher.enable())
            .join()
            .expect("the switch does not panic");
        slot.observe_named(
            None,
            1,
            || "P#1".into(),
            &collection(&[0], &["a"], &[]),
            &Tiling::held_by(&collection(&[0], &["a"], &[])),
            &unreleased(),
        );
        let publisher = slot.clone();
        let flows = std::thread::spawn(move || publisher.with_table(ProbeTable::flows))
            .join()
            .expect("the read does not panic");
        assert_eq!(
            flows,
            Some(1),
            "the reading taken on this thread is read on the other"
        );
    }

    /// Readings taken while another thread switches probing on and off and copies the table
    /// neither panic nor lose count: each copy holds as many flows as readings it saw.
    #[test]
    fn readings_and_switches_on_two_threads_interleave() {
        let slot = ProbeSlot::default();
        slot.enable();
        let switching = slot.clone();
        let switcher = std::thread::spawn(move || {
            for round in 0..200 {
                if round % 3 == 0 {
                    switching.disable();
                } else {
                    switching.enable();
                }
                if let Some(table) = switching.snapshot() {
                    assert!(table.flows() <= 1000, "a copy counts the readings it saw");
                }
            }
        });
        let tile = collection(&[0], &["a"], &[]);
        for producer in 0..1000 {
            slot.observe_named(
                None,
                producer,
                || "P".into(),
                &tile,
                &Tiling::held_by(&tile),
                &unreleased(),
            );
        }
        switcher
            .join()
            .expect("the switching thread does not panic");
    }

    /// Every producer holds a clone of one slot, so one switch reaches all.
    #[test]
    fn enabling_one_clone_enables_every_clone() {
        let slot = ProbeSlot::default();
        let held_by_a_producer = slot.clone();
        slot.enable();
        assert!(held_by_a_producer.is_enabled());
    }

    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "two producers share the probe key")]
    fn two_names_under_one_probe_key_are_refused() {
        let mut probes = ProbeTable::with_defaults();
        let tile = collection(&[0], &["a"], &[]);
        probes.observe_held(None, 1, "Memo#1", &tile, &unreleased());
        probes.observe_held(None, 1, "Restrict#1", &tile, &unreleased());
    }
}
